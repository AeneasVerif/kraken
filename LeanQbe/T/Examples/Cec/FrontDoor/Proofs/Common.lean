/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Core
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.HdrRecord
public import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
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
# Front-Door Memory Bridges, `@[c0_load]`/`@[c0_store]` Accessors & Parser Lemmas (`Common.lean`)

Provides:
- `CecPairDescState` ↔ `Spec.CecPairDesc` & `FdCtxState` ↔ `Spec.FdCtx` bijections and
  `@[c0_load]`/`@[c0_store]` theorems (`cecPairDescMem`, `fdCtxMem`)
- `fdArenaMem` splitting, updating, and collapsing back to `bytesMem`
- Pure stepping lemmas for `parseDec`, `parseCh`, `parseVarint`, `rd32LE`, `encodeCecProbOf`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.FrontDoor.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.FrontDoor.Spec

/-! ## 1. `CecPairDescState` ↔ `Spec.CecPairDesc` & Accessors -/

/-- Convert logical `CecPairDescState` to `Spec.CecPairDesc`. -/
@[expose] public def toPairDesc (d : CecPairDescState) : Spec.CecPairDesc :=
  { aig0_ptr := d.aig0_ptr, aig0_len := d.aig0_len
  , aig1_ptr := d.aig1_ptr, aig1_len := d.aig1_len
  , rmap_ptr := d.rmap_ptr, rmap_len := d.rmap_len
  , work_ptr := d.work_ptr, work_cap := d.work_cap }

@[simp] public theorem cecPairDescState_u64s_len (d : CecPairDescState) : d.u64s.length = 8 := rfl

section DescAccessors
variable {dp : BitVec 64} {d : CecPairDescState} {R : Mem 64 → Prop} {m : Mem 64}

private theorem load_desc_u64 (i : Nat) (hi : i < 8) (off : BitVec 64)
    (hoff : off = BitVec.ofNat 64 (8 * i)) (hm : (cecPairDescMem dp d ⋆ R) m) :
    loadVal m i64 (dp + off) =
      some (d.u64s[i]'(by rw [cecPairDescState_u64s_len]; exact hi)) := by
  unfold cecPairDescMem at hm
  exact hoff ▸ loadVal_array64 (by rw [cecPairDescState_u64s_len]; exact hi) hm

@[c0_load] public theorem load_desc_aig0_ptr (hm : (cecPairDescMem dp d ⋆ R) m) :
    loadVal m i64 dp = some d.aig0_ptr := by
  have h := load_desc_u64 0 (by decide) 0 rfl hm
  rwa [show dp + 0 = dp from BitVec.add_zero dp] at h
@[c0_load] public theorem load_desc_aig0_ptr_off0 (hm : (cecPairDescMem dp d ⋆ R) m) :
    loadVal m i64 (dp + 0) = some d.aig0_ptr := load_desc_u64 0 (by decide) 0 rfl hm
@[c0_load] public theorem load_desc_aig0_len (hm : (cecPairDescMem dp d ⋆ R) m) :
    loadVal m i64 (dp + 8) = some d.aig0_len := load_desc_u64 1 (by decide) 8 rfl hm
@[c0_load] public theorem load_desc_aig1_ptr (hm : (cecPairDescMem dp d ⋆ R) m) :
    loadVal m i64 (dp + 16) = some d.aig1_ptr := load_desc_u64 2 (by decide) 16 rfl hm
@[c0_load] public theorem load_desc_aig1_len (hm : (cecPairDescMem dp d ⋆ R) m) :
    loadVal m i64 (dp + 24) = some d.aig1_len := load_desc_u64 3 (by decide) 24 rfl hm
@[c0_load] public theorem load_desc_rmap_ptr (hm : (cecPairDescMem dp d ⋆ R) m) :
    loadVal m i64 (dp + 32) = some d.rmap_ptr := load_desc_u64 4 (by decide) 32 rfl hm
@[c0_load] public theorem load_desc_rmap_len (hm : (cecPairDescMem dp d ⋆ R) m) :
    loadVal m i64 (dp + 40) = some d.rmap_len := load_desc_u64 5 (by decide) 40 rfl hm
@[c0_load] public theorem load_desc_work_ptr (hm : (cecPairDescMem dp d ⋆ R) m) :
    loadVal m i64 (dp + 48) = some d.work_ptr := load_desc_u64 6 (by decide) 48 rfl hm
@[c0_load] public theorem load_desc_work_cap (hm : (cecPairDescMem dp d ⋆ R) m) :
    loadVal m i64 (dp + 56) = some d.work_cap := load_desc_u64 7 (by decide) 56 rfl hm

end DescAccessors

/-! ## 2. `FdCtxState` ↔ `Spec.FdCtx` Bijection & Footprints -/

/-- Convert logical `FdCtxState` to `Spec.FdCtx`. -/
@[expose] public def toFdCtx (s : FdCtxState) : Spec.FdCtx :=
  { aig0_ptr := s.aig0_ptr, aig0_len := s.aig0_len, pos0 := s.pos0
  , aig1_ptr := s.aig1_ptr, aig1_len := s.aig1_len, pos1 := s.pos1
  , rmap_ptr := s.rmap_ptr, rmap_len := s.rmap_len, work_ptr := s.work_ptr
  , work_cap := s.work_cap, cec2_len := s.cec2_len, pi_val := s.pi_val
  , remap1_latch := s.remap1_latch, lnxt0 := s.lnxt0, out0 := s.out0
  , lnxt1 := s.lnxt1, out1 := s.out1
  , M0 := s.M0, I0 := s.I0, L0 := s.L0, O0 := s.O0, A0 := s.A0
  , M1 := s.M1, I1 := s.I1, L1 := s.L1, O1 := s.O1, A1 := s.A1
  , n_free := s.n_free, n_mapped := s.n_mapped, n_pi_const := s.n_pi_const
  , n_pi_m := s.n_pi_m, n_gates_m := s.n_gates_m, n_out_m := s.n_out_m }

/-- Convert `Spec.FdCtx` back to logical `FdCtxState`. -/
@[expose] public def ofFdCtx (r : Spec.FdCtx) : FdCtxState :=
  { aig0_ptr := r.aig0_ptr, aig0_len := r.aig0_len, pos0 := r.pos0
  , aig1_ptr := r.aig1_ptr, aig1_len := r.aig1_len, pos1 := r.pos1
  , rmap_ptr := r.rmap_ptr, rmap_len := r.rmap_len, work_ptr := r.work_ptr
  , work_cap := r.work_cap, cec2_len := r.cec2_len, pi_val := r.pi_val
  , remap1_latch := r.remap1_latch, lnxt0 := r.lnxt0, out0 := r.out0
  , lnxt1 := r.lnxt1, out1 := r.out1
  , M0 := r.M0, I0 := r.I0, L0 := r.L0, O0 := r.O0, A0 := r.A0
  , M1 := r.M1, I1 := r.I1, L1 := r.L1, O1 := r.O1, A1 := r.A1
  , n_free := r.n_free, n_mapped := r.n_mapped, n_pi_const := r.n_pi_const
  , n_pi_m := r.n_pi_m, n_gates_m := r.n_gates_m, n_out_m := r.n_out_m }

@[simp] public theorem ofFdCtx_toFdCtx (s : FdCtxState) : ofFdCtx (toFdCtx s) = s := by
  cases s; rfl
@[simp] public theorem toFdCtx_ofFdCtx (r : Spec.FdCtx) : toFdCtx (ofFdCtx r) = r := by
  cases r; rfl
@[simp] public theorem fdCtxState_u64s_len (s : FdCtxState) : s.u64s.length = 17 := rfl
@[simp] public theorem fdCtxState_u32s_len (s : FdCtxState) : s.u32s.length = 16 := rfl
@[simp] public theorem toFdCtx_toBytes_len (s : FdCtxState) :
    (toFdCtx s).toBytes.length = fdCtxBytesNat :=
  Spec.FdCtx.toBytes_length (toFdCtx s)

private theorem array64_eq_bytes_fd (a : BitVec 64) (xs : List (BitVec 64))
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

private theorem array32_eq_bytes_fd (a : BitVec 64) (xs : List (BitVec 32))
    (hfit : 4 * xs.length ≤ 2 ^ 64) :
    array (t := i32) a xs = bytes a (bytesOf (t := i32) xs) := by
  have hb4 : i32.bytes = 4 := by decide
  funext m; apply propext; constructor
  · intro hm; exact (array_eq_bytesOf (t := i32) a xs (hb4 ▸ hfit) hm).symm
  · intro hm; rw [← hm]; exact array_bytes (t := i32) a xs (hb4 ▸ hfit)

private theorem toInt_i64_sw (x : BitVec 64) :
    ((toBits i64 x).setWidth (8 * i64.bytes)).toInt = x.toInt := rfl

private theorem toInt_i32_sw (x : BitVec 32) :
    ((toBits i32 x).setWidth (8 * i32.bytes)).toInt = x.toInt := rfl

private theorem fdCtx_bytesOf_eq_toBytes (s : FdCtxState) :
    bytesOf (t := i64) s.u64s ++ bytesOf (t := i32) s.u32s = (toFdCtx s).toBytes := by
  have hb8 : i64.bytes = 8 := by decide
  have hb4 : i32.bytes = 4 := by decide
  simp only [FdCtxState.u64s, FdCtxState.u32s, bytesOf, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, toInt_i64_sw, toInt_i32_sw, hb8, hb4, Spec.FdCtx.toBytes, toFdCtx,
    List.append_assoc]

public theorem fdCtxMem_eq_At (cx : BitVec 64) (s : FdCtxState) :
    fdCtxMem cx s = Eq ((toFdCtx s).At cx) := by
  have hu64 : 8 * s.u64s.length ≤ 2 ^ 64 := by simp
  have hu32 : 4 * s.u32s.length ≤ 2 ^ 64 := by simp
  have hb8 : i64.bytes = 8 := by decide
  have hb4 : i32.bytes = 4 := by decide
  have hl1 : (bytesOf (t := i64) s.u64s).length = 136 := by
    rw [bytesOf_length, hb8, fdCtxState_u64s_len]
  have hl2 : (bytesOf (t := i32) s.u32s).length = 64 := by
    rw [bytesOf_length, hb4, fdCtxState_u32s_len]
  have h136 : (136#64 : BitVec 64) = BitVec.ofNat 64 (bytesOf (t := i64) s.u64s).length := by
    rw [hl1]
  unfold fdCtxMem
  rw [array64_eq_bytes_fd cx s.u64s hu64, array32_eq_bytes_fd (cx + 136#64) s.u32s hu32]
  rw [← bytesMem_eq_bytes cx _ (by omega), ← bytesMem_eq_bytes (cx + 136#64) _ (by omega)]
  rw [h136, ← bytesMem_append]
  rw [bytesMem_eq_bytes cx _ (by simp [hl1, hl2])]
  rw [fdCtx_bytesOf_eq_toBytes s]
  rfl

public theorem cecPairDescMem_eq_At (dp : BitVec 64) (d : CecPairDescState) :
    cecPairDescMem dp d = Eq ((toPairDesc d).At dp) := by
  have hb8 : i64.bytes = 8 := by decide
  have hu64 : 8 * d.u64s.length ≤ 2 ^ 64 := by simp
  unfold cecPairDescMem
  rw [array64_eq_bytes_fd dp d.u64s hu64]
  have hby : bytesOf (t := i64) d.u64s = (toPairDesc d).toBytes := by
    simp only [CecPairDescState.u64s, bytesOf, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, toInt_i64_sw, hb8, Spec.CecPairDesc.toBytes, toPairDesc,
      List.append_assoc]
  rw [hby]
  rfl

public theorem fdCtxMem_to_region {cx : BitVec 64} {s : FdCtxState} {m : Mem 64}
    (hm : fdCtxMem cx s m) : region cx fdCtxBytesNat m := by
  rw [fdCtxMem_eq_At] at hm
  change bytes cx (toFdCtx s).toBytes m at hm
  rw [← toFdCtx_toBytes_len s]
  exact bytes_to_region hm

public theorem region_to_fdCtxMem_frame {cx : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region cx fdCtxBytesNat ⋆ R) m) : ∃ s : FdCtxState, (fdCtxMem cx s ⋆ R) m := by
  obtain ⟨r, hr⟩ := Spec.FdCtx.of_region_frame hm
  refine ⟨ofFdCtx r, ?_⟩
  rwa [fdCtxMem_eq_At, toFdCtx_ofFdCtx]

public theorem fdCtxMem_to_bytesMem_frame {cx : BitVec 64} {s : FdCtxState} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (fdCtxMem cx s ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = fdCtxBytesNat ∧ (bytesMem cx bs ⋆ R) m := by
  refine ⟨(toFdCtx s).toBytes, toFdCtx_toBytes_len s, ?_⟩
  rw [fdCtxMem_eq_At] at hm
  exact sep_mono (fun _ h => bytes_to_bytesMem (by simp [fdCtxBytesNat]) h) hm

@[simp] public theorem toFdCtx_set_aig0_ptr (s : FdCtxState) (v : BitVec 64) :
    (toFdCtx s).set_aig0_ptr v = toFdCtx { s with aig0_ptr := v } := rfl
@[simp] public theorem toFdCtx_set_aig0_len (s : FdCtxState) (v : BitVec 64) :
    (toFdCtx s).set_aig0_len v = toFdCtx { s with aig0_len := v } := rfl
@[simp] public theorem toFdCtx_set_pos0 (s : FdCtxState) (v : BitVec 64) :
    (toFdCtx s).set_pos0 v = toFdCtx { s with pos0 := v } := rfl
@[simp] public theorem toFdCtx_set_aig1_ptr (s : FdCtxState) (v : BitVec 64) :
    (toFdCtx s).set_aig1_ptr v = toFdCtx { s with aig1_ptr := v } := rfl
@[simp] public theorem toFdCtx_set_aig1_len (s : FdCtxState) (v : BitVec 64) :
    (toFdCtx s).set_aig1_len v = toFdCtx { s with aig1_len := v } := rfl
@[simp] public theorem toFdCtx_set_pos1 (s : FdCtxState) (v : BitVec 64) :
    (toFdCtx s).set_pos1 v = toFdCtx { s with pos1 := v } := rfl
@[simp] public theorem toFdCtx_set_rmap_ptr (s : FdCtxState) (v : BitVec 64) :
    (toFdCtx s).set_rmap_ptr v = toFdCtx { s with rmap_ptr := v } := rfl
@[simp] public theorem toFdCtx_set_rmap_len (s : FdCtxState) (v : BitVec 64) :
    (toFdCtx s).set_rmap_len v = toFdCtx { s with rmap_len := v } := rfl
@[simp] public theorem toFdCtx_set_work_ptr (s : FdCtxState) (v : BitVec 64) :
    (toFdCtx s).set_work_ptr v = toFdCtx { s with work_ptr := v } := rfl
@[simp] public theorem toFdCtx_set_work_cap (s : FdCtxState) (v : BitVec 64) :
    (toFdCtx s).set_work_cap v = toFdCtx { s with work_cap := v } := rfl
@[simp] public theorem toFdCtx_set_cec2_len (s : FdCtxState) (v : BitVec 64) :
    (toFdCtx s).set_cec2_len v = toFdCtx { s with cec2_len := v } := rfl
@[simp] public theorem toFdCtx_set_pi_val (s : FdCtxState) (v : BitVec 64) :
    (toFdCtx s).set_pi_val v = toFdCtx { s with pi_val := v } := rfl
@[simp] public theorem toFdCtx_set_remap1_latch (s : FdCtxState) (v : BitVec 64) :
    (toFdCtx s).set_remap1_latch v = toFdCtx { s with remap1_latch := v } := rfl
@[simp] public theorem toFdCtx_set_lnxt0 (s : FdCtxState) (v : BitVec 64) :
    (toFdCtx s).set_lnxt0 v = toFdCtx { s with lnxt0 := v } := rfl
@[simp] public theorem toFdCtx_set_out0 (s : FdCtxState) (v : BitVec 64) :
    (toFdCtx s).set_out0 v = toFdCtx { s with out0 := v } := rfl
@[simp] public theorem toFdCtx_set_lnxt1 (s : FdCtxState) (v : BitVec 64) :
    (toFdCtx s).set_lnxt1 v = toFdCtx { s with lnxt1 := v } := rfl
@[simp] public theorem toFdCtx_set_out1 (s : FdCtxState) (v : BitVec 64) :
    (toFdCtx s).set_out1 v = toFdCtx { s with out1 := v } := rfl
@[simp] public theorem toFdCtx_set_M0 (s : FdCtxState) (v : BitVec 32) :
    (toFdCtx s).set_M0 v = toFdCtx { s with M0 := v } := rfl
@[simp] public theorem toFdCtx_set_I0 (s : FdCtxState) (v : BitVec 32) :
    (toFdCtx s).set_I0 v = toFdCtx { s with I0 := v } := rfl
@[simp] public theorem toFdCtx_set_L0 (s : FdCtxState) (v : BitVec 32) :
    (toFdCtx s).set_L0 v = toFdCtx { s with L0 := v } := rfl
@[simp] public theorem toFdCtx_set_O0 (s : FdCtxState) (v : BitVec 32) :
    (toFdCtx s).set_O0 v = toFdCtx { s with O0 := v } := rfl
@[simp] public theorem toFdCtx_set_A0 (s : FdCtxState) (v : BitVec 32) :
    (toFdCtx s).set_A0 v = toFdCtx { s with A0 := v } := rfl
@[simp] public theorem toFdCtx_set_M1 (s : FdCtxState) (v : BitVec 32) :
    (toFdCtx s).set_M1 v = toFdCtx { s with M1 := v } := rfl
@[simp] public theorem toFdCtx_set_I1 (s : FdCtxState) (v : BitVec 32) :
    (toFdCtx s).set_I1 v = toFdCtx { s with I1 := v } := rfl
@[simp] public theorem toFdCtx_set_L1 (s : FdCtxState) (v : BitVec 32) :
    (toFdCtx s).set_L1 v = toFdCtx { s with L1 := v } := rfl
@[simp] public theorem toFdCtx_set_O1 (s : FdCtxState) (v : BitVec 32) :
    (toFdCtx s).set_O1 v = toFdCtx { s with O1 := v } := rfl
@[simp] public theorem toFdCtx_set_A1 (s : FdCtxState) (v : BitVec 32) :
    (toFdCtx s).set_A1 v = toFdCtx { s with A1 := v } := rfl
@[simp] public theorem toFdCtx_set_n_free (s : FdCtxState) (v : BitVec 32) :
    (toFdCtx s).set_n_free v = toFdCtx { s with n_free := v } := rfl
@[simp] public theorem toFdCtx_set_n_mapped (s : FdCtxState) (v : BitVec 32) :
    (toFdCtx s).set_n_mapped v = toFdCtx { s with n_mapped := v } := rfl
@[simp] public theorem toFdCtx_set_n_pi_const (s : FdCtxState) (v : BitVec 32) :
    (toFdCtx s).set_n_pi_const v = toFdCtx { s with n_pi_const := v } := rfl
@[simp] public theorem toFdCtx_set_n_pi_m (s : FdCtxState) (v : BitVec 32) :
    (toFdCtx s).set_n_pi_m v = toFdCtx { s with n_pi_m := v } := rfl
@[simp] public theorem toFdCtx_set_n_gates_m (s : FdCtxState) (v : BitVec 32) :
    (toFdCtx s).set_n_gates_m v = toFdCtx { s with n_gates_m := v } := rfl
@[simp] public theorem toFdCtx_set_n_out_m (s : FdCtxState) (v : BitVec 32) :
    (toFdCtx s).set_n_out_m v = toFdCtx { s with n_out_m := v } := rfl

/-! ## 3. `@[c0_load]` / `@[c0_store]` Accessors for `FdCtxState` -/

section FdCtxAccessors
variable {cx : BitVec 64} {s : FdCtxState} {R : Mem 64 → Prop} {m : Mem 64}

private theorem load_fd_u64 (i : Nat) (hi : i < 17) (off : BitVec 64)
    (hoff : off = BitVec.ofNat 64 (8 * i)) (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + off) = some (s.u64s[i]'(by rw [fdCtxState_u64s_len]; exact hi)) := by
  unfold fdCtxMem at hm; rw [sep_assoc] at hm
  exact hoff ▸ loadVal_array64 (by rw [fdCtxState_u64s_len]; exact hi) hm

private theorem load_fd_u32 (i : Nat) (hi : i < 16) (off : BitVec 64)
    (hoff : off = BitVec.ofNat 64 (136 + 4 * i)) (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + off) = some (s.u32s[i]'(by rw [fdCtxState_u32s_len]; exact hi)) := by
  have hb4 : i32.bytes = 4 := by decide
  unfold fdCtxMem at hm
  rw [sep_comm (array64 cx s.u64s), sep_assoc] at hm
  have hL := loadVal_array (t := i32) (by decide) (by rw [fdCtxState_u32s_len]; exact hi) hm
  rw [hb4, ptr_add_ofNat_assoc, ← hoff] at hL
  exact hL

private theorem store_fd_u64 (i : Nat) (hi : i < 17) (off : BitVec 64)
    (hoff : off = BitVec.ofNat 64 (8 * i)) (hm : (fdCtxMem cx s ⋆ R) m)
    (v : BitVec 64) (s' : FdCtxState)
    (hs' : s'.u64s = s.u64s.set i v) (hs32 : s'.u32s = s.u32s) :
    storeOk m i64 (cx + off) ∧ (fdCtxMem cx s' ⋆ R) (storeMem m i64 (cx + off) v) := by
  unfold fdCtxMem at hm ⊢; rw [sep_assoc] at hm
  obtain ⟨hok, hm'⟩ := store_array64 v (by rw [fdCtxState_u64s_len]; exact hi) hm
  refine ⟨hoff ▸ hok, ?_⟩
  rw [hs', hs32, sep_assoc]
  exact hoff ▸ hm'

private theorem store_fd_u32 (i : Nat) (hi : i < 16) (off : BitVec 64)
    (hoff : off = BitVec.ofNat 64 (136 + 4 * i)) (hm : (fdCtxMem cx s ⋆ R) m)
    (v : BitVec 32) (s' : FdCtxState)
    (hs64 : s'.u64s = s.u64s) (hs' : s'.u32s = s.u32s.set i v) :
    storeOk m i32 (cx + off) ∧ (fdCtxMem cx s' ⋆ R) (storeMem m i32 (cx + off) v) := by
  have hb4 : i32.bytes = 4 := by decide
  unfold fdCtxMem at hm ⊢
  rw [sep_comm (array64 cx s.u64s), sep_assoc] at hm
  obtain ⟨hok, hm'⟩ :=
    store_array (t := i32) v (by decide) (by rw [fdCtxState_u32s_len]; exact hi) hm
  have hp : cx + 136#64 + BitVec.ofNat 64 (i32.bytes * i) = cx + off := by
    rw [hb4, ptr_add_ofNat_assoc, ← hoff]
  rw [hp] at hok hm'
  refine ⟨hok, ?_⟩
  rw [hs64, hs', sep_comm (array64 cx s.u64s), sep_assoc]
  exact hm'

@[c0_load] public theorem load_fd_aig0_ptr (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i64 cx = some s.aig0_ptr := by
  have h := load_fd_u64 0 (by decide) 0 rfl hm
  rwa [show cx + 0 = cx from BitVec.add_zero cx] at h
@[c0_load] public theorem load_fd_aig0_ptr_off0 (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 0) = some s.aig0_ptr := load_fd_u64 0 (by decide) 0 rfl hm
@[c0_load] public theorem load_fd_aig0_len (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 8) = some s.aig0_len := load_fd_u64 1 (by decide) 8 rfl hm
@[c0_load] public theorem load_fd_pos0 (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 16) = some s.pos0 := load_fd_u64 2 (by decide) 16 rfl hm
@[c0_load] public theorem load_fd_aig1_ptr (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 24) = some s.aig1_ptr := load_fd_u64 3 (by decide) 24 rfl hm
@[c0_load] public theorem load_fd_aig1_len (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 32) = some s.aig1_len := load_fd_u64 4 (by decide) 32 rfl hm
@[c0_load] public theorem load_fd_pos1 (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 40) = some s.pos1 := load_fd_u64 5 (by decide) 40 rfl hm
@[c0_load] public theorem load_fd_rmap_ptr (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 48) = some s.rmap_ptr := load_fd_u64 6 (by decide) 48 rfl hm
@[c0_load] public theorem load_fd_rmap_len (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 56) = some s.rmap_len := load_fd_u64 7 (by decide) 56 rfl hm
@[c0_load] public theorem load_fd_work_ptr (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 64) = some s.work_ptr := load_fd_u64 8 (by decide) 64 rfl hm
@[c0_load] public theorem load_fd_work_cap (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 72) = some s.work_cap := load_fd_u64 9 (by decide) 72 rfl hm
@[c0_load] public theorem load_fd_cec2_len (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 80) = some s.cec2_len := load_fd_u64 10 (by decide) 80 rfl hm
@[c0_load] public theorem load_fd_pi_val (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 88) = some s.pi_val := load_fd_u64 11 (by decide) 88 rfl hm
@[c0_load] public theorem load_fd_remap1_latch (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 96) = some s.remap1_latch := load_fd_u64 12 (by decide) 96 rfl hm
@[c0_load] public theorem load_fd_lnxt0 (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 104) = some s.lnxt0 := load_fd_u64 13 (by decide) 104 rfl hm
@[c0_load] public theorem load_fd_out0 (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 112) = some s.out0 := load_fd_u64 14 (by decide) 112 rfl hm
@[c0_load] public theorem load_fd_lnxt1 (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 120) = some s.lnxt1 := load_fd_u64 15 (by decide) 120 rfl hm
@[c0_load] public theorem load_fd_out1 (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 128) = some s.out1 := load_fd_u64 16 (by decide) 128 rfl hm

@[c0_load] public theorem load_fd_M0 (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 136) = some s.M0 := load_fd_u32 0 (by decide) 136 rfl hm
@[c0_load] public theorem load_fd_I0 (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 140) = some s.I0 := load_fd_u32 1 (by decide) 140 rfl hm
@[c0_load] public theorem load_fd_L0 (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 144) = some s.L0 := load_fd_u32 2 (by decide) 144 rfl hm
@[c0_load] public theorem load_fd_O0 (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 148) = some s.O0 := load_fd_u32 3 (by decide) 148 rfl hm
@[c0_load] public theorem load_fd_A0 (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 152) = some s.A0 := load_fd_u32 4 (by decide) 152 rfl hm
@[c0_load] public theorem load_fd_M1 (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 156) = some s.M1 := load_fd_u32 5 (by decide) 156 rfl hm
@[c0_load] public theorem load_fd_I1 (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 160) = some s.I1 := load_fd_u32 6 (by decide) 160 rfl hm
@[c0_load] public theorem load_fd_L1 (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 164) = some s.L1 := load_fd_u32 7 (by decide) 164 rfl hm
@[c0_load] public theorem load_fd_O1 (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 168) = some s.O1 := load_fd_u32 8 (by decide) 168 rfl hm
@[c0_load] public theorem load_fd_A1 (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 172) = some s.A1 := load_fd_u32 9 (by decide) 172 rfl hm
@[c0_load] public theorem load_fd_n_free (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 176) = some s.n_free := load_fd_u32 10 (by decide) 176 rfl hm
@[c0_load] public theorem load_fd_n_mapped (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 180) = some s.n_mapped := load_fd_u32 11 (by decide) 180 rfl hm
@[c0_load] public theorem load_fd_n_pi_const (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 184) = some s.n_pi_const := load_fd_u32 12 (by decide) 184 rfl hm
@[c0_load] public theorem load_fd_n_pi_m (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 188) = some s.n_pi_m := load_fd_u32 13 (by decide) 188 rfl hm
@[c0_load] public theorem load_fd_n_gates_m (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 192) = some s.n_gates_m := load_fd_u32 14 (by decide) 192 rfl hm
@[c0_load] public theorem load_fd_n_out_m (hm : (fdCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 196) = some s.n_out_m := load_fd_u32 15 (by decide) 196 rfl hm

@[c0_store] public theorem store_fd_aig0_ptr (v : BitVec 64) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i64 cx ∧ (fdCtxMem cx { s with aig0_ptr := v } ⋆ R) (storeMem m i64 cx v) := by
  have h := store_fd_u64 0 (by decide) 0 rfl hm v { s with aig0_ptr := v } rfl rfl
  rwa [show cx + 0 = cx from BitVec.add_zero cx] at h
@[c0_store] public theorem store_fd_aig0_ptr_off0 (v : BitVec 64) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 0) ∧
      (fdCtxMem cx { s with aig0_ptr := v } ⋆ R) (storeMem m i64 (cx + 0) v) :=
  store_fd_u64 0 (by decide) 0 rfl hm v { s with aig0_ptr := v } rfl rfl
@[c0_store] public theorem store_fd_aig0_len (v : BitVec 64) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 8) ∧
      (fdCtxMem cx { s with aig0_len := v } ⋆ R) (storeMem m i64 (cx + 8) v) :=
  store_fd_u64 1 (by decide) 8 rfl hm v { s with aig0_len := v } rfl rfl
@[c0_store] public theorem store_fd_pos0 (v : BitVec 64) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 16) ∧
      (fdCtxMem cx { s with pos0 := v } ⋆ R) (storeMem m i64 (cx + 16) v) :=
  store_fd_u64 2 (by decide) 16 rfl hm v { s with pos0 := v } rfl rfl
@[c0_store] public theorem store_fd_aig1_ptr (v : BitVec 64) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 24) ∧
      (fdCtxMem cx { s with aig1_ptr := v } ⋆ R) (storeMem m i64 (cx + 24) v) :=
  store_fd_u64 3 (by decide) 24 rfl hm v { s with aig1_ptr := v } rfl rfl
@[c0_store] public theorem store_fd_aig1_len (v : BitVec 64) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 32) ∧
      (fdCtxMem cx { s with aig1_len := v } ⋆ R) (storeMem m i64 (cx + 32) v) :=
  store_fd_u64 4 (by decide) 32 rfl hm v { s with aig1_len := v } rfl rfl
@[c0_store] public theorem store_fd_pos1 (v : BitVec 64) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 40) ∧
      (fdCtxMem cx { s with pos1 := v } ⋆ R) (storeMem m i64 (cx + 40) v) :=
  store_fd_u64 5 (by decide) 40 rfl hm v { s with pos1 := v } rfl rfl
@[c0_store] public theorem store_fd_rmap_ptr (v : BitVec 64) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 48) ∧
      (fdCtxMem cx { s with rmap_ptr := v } ⋆ R) (storeMem m i64 (cx + 48) v) :=
  store_fd_u64 6 (by decide) 48 rfl hm v { s with rmap_ptr := v } rfl rfl
@[c0_store] public theorem store_fd_rmap_len (v : BitVec 64) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 56) ∧
      (fdCtxMem cx { s with rmap_len := v } ⋆ R) (storeMem m i64 (cx + 56) v) :=
  store_fd_u64 7 (by decide) 56 rfl hm v { s with rmap_len := v } rfl rfl
@[c0_store] public theorem store_fd_work_ptr (v : BitVec 64) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 64) ∧
      (fdCtxMem cx { s with work_ptr := v } ⋆ R) (storeMem m i64 (cx + 64) v) :=
  store_fd_u64 8 (by decide) 64 rfl hm v { s with work_ptr := v } rfl rfl
@[c0_store] public theorem store_fd_work_cap (v : BitVec 64) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 72) ∧
      (fdCtxMem cx { s with work_cap := v } ⋆ R) (storeMem m i64 (cx + 72) v) :=
  store_fd_u64 9 (by decide) 72 rfl hm v { s with work_cap := v } rfl rfl
@[c0_store] public theorem store_fd_cec2_len (v : BitVec 64) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 80) ∧
      (fdCtxMem cx { s with cec2_len := v } ⋆ R) (storeMem m i64 (cx + 80) v) :=
  store_fd_u64 10 (by decide) 80 rfl hm v { s with cec2_len := v } rfl rfl
@[c0_store] public theorem store_fd_pi_val (v : BitVec 64) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 88) ∧
      (fdCtxMem cx { s with pi_val := v } ⋆ R) (storeMem m i64 (cx + 88) v) :=
  store_fd_u64 11 (by decide) 88 rfl hm v { s with pi_val := v } rfl rfl
@[c0_store] public theorem store_fd_remap1_latch (v : BitVec 64) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 96) ∧
      (fdCtxMem cx { s with remap1_latch := v } ⋆ R) (storeMem m i64 (cx + 96) v) :=
  store_fd_u64 12 (by decide) 96 rfl hm v { s with remap1_latch := v } rfl rfl
@[c0_store] public theorem store_fd_lnxt0 (v : BitVec 64) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 104) ∧
      (fdCtxMem cx { s with lnxt0 := v } ⋆ R) (storeMem m i64 (cx + 104) v) :=
  store_fd_u64 13 (by decide) 104 rfl hm v { s with lnxt0 := v } rfl rfl
@[c0_store] public theorem store_fd_out0 (v : BitVec 64) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 112) ∧
      (fdCtxMem cx { s with out0 := v } ⋆ R) (storeMem m i64 (cx + 112) v) :=
  store_fd_u64 14 (by decide) 112 rfl hm v { s with out0 := v } rfl rfl
@[c0_store] public theorem store_fd_lnxt1 (v : BitVec 64) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 120) ∧
      (fdCtxMem cx { s with lnxt1 := v } ⋆ R) (storeMem m i64 (cx + 120) v) :=
  store_fd_u64 15 (by decide) 120 rfl hm v { s with lnxt1 := v } rfl rfl
@[c0_store] public theorem store_fd_out1 (v : BitVec 64) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 128) ∧
      (fdCtxMem cx { s with out1 := v } ⋆ R) (storeMem m i64 (cx + 128) v) :=
  store_fd_u64 16 (by decide) 128 rfl hm v { s with out1 := v } rfl rfl

@[c0_store] public theorem store_fd_M0 (v : BitVec 32) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 136) ∧ (fdCtxMem cx { s with M0 := v } ⋆ R) (storeMem m i32 (cx + 136) v) :=
  store_fd_u32 0 (by decide) 136 rfl hm v { s with M0 := v } rfl rfl
@[c0_store] public theorem store_fd_I0 (v : BitVec 32) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 140) ∧ (fdCtxMem cx { s with I0 := v } ⋆ R) (storeMem m i32 (cx + 140) v) :=
  store_fd_u32 1 (by decide) 140 rfl hm v { s with I0 := v } rfl rfl
@[c0_store] public theorem store_fd_L0 (v : BitVec 32) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 144) ∧ (fdCtxMem cx { s with L0 := v } ⋆ R) (storeMem m i32 (cx + 144) v) :=
  store_fd_u32 2 (by decide) 144 rfl hm v { s with L0 := v } rfl rfl
@[c0_store] public theorem store_fd_O0 (v : BitVec 32) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 148) ∧ (fdCtxMem cx { s with O0 := v } ⋆ R) (storeMem m i32 (cx + 148) v) :=
  store_fd_u32 3 (by decide) 148 rfl hm v { s with O0 := v } rfl rfl
@[c0_store] public theorem store_fd_A0 (v : BitVec 32) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 152) ∧ (fdCtxMem cx { s with A0 := v } ⋆ R) (storeMem m i32 (cx + 152) v) :=
  store_fd_u32 4 (by decide) 152 rfl hm v { s with A0 := v } rfl rfl
@[c0_store] public theorem store_fd_M1 (v : BitVec 32) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 156) ∧ (fdCtxMem cx { s with M1 := v } ⋆ R) (storeMem m i32 (cx + 156) v) :=
  store_fd_u32 5 (by decide) 156 rfl hm v { s with M1 := v } rfl rfl
@[c0_store] public theorem store_fd_I1 (v : BitVec 32) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 160) ∧ (fdCtxMem cx { s with I1 := v } ⋆ R) (storeMem m i32 (cx + 160) v) :=
  store_fd_u32 6 (by decide) 160 rfl hm v { s with I1 := v } rfl rfl
@[c0_store] public theorem store_fd_L1 (v : BitVec 32) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 164) ∧ (fdCtxMem cx { s with L1 := v } ⋆ R) (storeMem m i32 (cx + 164) v) :=
  store_fd_u32 7 (by decide) 164 rfl hm v { s with L1 := v } rfl rfl
@[c0_store] public theorem store_fd_O1 (v : BitVec 32) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 168) ∧ (fdCtxMem cx { s with O1 := v } ⋆ R) (storeMem m i32 (cx + 168) v) :=
  store_fd_u32 8 (by decide) 168 rfl hm v { s with O1 := v } rfl rfl
@[c0_store] public theorem store_fd_A1 (v : BitVec 32) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 172) ∧ (fdCtxMem cx { s with A1 := v } ⋆ R) (storeMem m i32 (cx + 172) v) :=
  store_fd_u32 9 (by decide) 172 rfl hm v { s with A1 := v } rfl rfl
@[c0_store] public theorem store_fd_n_free (v : BitVec 32) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 176) ∧
      (fdCtxMem cx { s with n_free := v } ⋆ R) (storeMem m i32 (cx + 176) v) :=
  store_fd_u32 10 (by decide) 176 rfl hm v { s with n_free := v } rfl rfl
@[c0_store] public theorem store_fd_n_mapped (v : BitVec 32) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 180) ∧
      (fdCtxMem cx { s with n_mapped := v } ⋆ R) (storeMem m i32 (cx + 180) v) :=
  store_fd_u32 11 (by decide) 180 rfl hm v { s with n_mapped := v } rfl rfl
@[c0_store] public theorem store_fd_n_pi_const (v : BitVec 32) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 184) ∧
      (fdCtxMem cx { s with n_pi_const := v } ⋆ R) (storeMem m i32 (cx + 184) v) :=
  store_fd_u32 12 (by decide) 184 rfl hm v { s with n_pi_const := v } rfl rfl
@[c0_store] public theorem store_fd_n_pi_m (v : BitVec 32) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 188) ∧
      (fdCtxMem cx { s with n_pi_m := v } ⋆ R) (storeMem m i32 (cx + 188) v) :=
  store_fd_u32 13 (by decide) 188 rfl hm v { s with n_pi_m := v } rfl rfl
@[c0_store] public theorem store_fd_n_gates_m (v : BitVec 32) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 192) ∧
      (fdCtxMem cx { s with n_gates_m := v } ⋆ R) (storeMem m i32 (cx + 192) v) :=
  store_fd_u32 14 (by decide) 192 rfl hm v { s with n_gates_m := v } rfl rfl
@[c0_store] public theorem store_fd_n_out_m (v : BitVec 32) (hm : (fdCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 196) ∧
      (fdCtxMem cx { s with n_out_m := v } ⋆ R) (storeMem m i32 (cx + 196) v) :=
  store_fd_u32 15 (by decide) 196 rfl hm v { s with n_out_m := v } rfl rfl

end FdCtxAccessors

/-! ## 4. `fdArenaMem` Collapse & `bytesMem` Split Helpers -/

private theorem join_region_tail {a : BitVec 64} {xs : List UInt8} {n : Nat}
    (hn : n ≤ 2 ^ 64) {m : Mem 64}
    (hm : (bytesMem a xs ⋆ region (a + BitVec.ofNat 64 xs.length) n) m) :
    ∃ ys : List UInt8, ys.length = xs.length + n ∧ ys.take xs.length = xs ∧ bytesMem a ys m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hun12, hd12, hxs, hreg⟩
  obtain ⟨b, hbl, hb⟩ := region_to_bytesMem hn hreg
  refine ⟨xs ++ b, by simp [hbl], by simp, ?_⟩
  rw [bytesMem_append]
  exact sep_iff.mpr ⟨m1, m2, hun12, hd12, hxs, hb⟩

private theorem join_region_bytes {a : BitVec 64} {xs : List UInt8} {n : Nat}
    (hn : n ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((bytesMem a xs ⋆ region (a + BitVec.ofNat 64 xs.length) n) ⋆ R) m) :
    ∃ ys : List UInt8, ys.length = xs.length + n ∧ ys.take xs.length = xs ∧
      (bytesMem a ys ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨mL, mR, hunLR, hdLR, hmL, hR⟩
  obtain ⟨ys, hyl, hyt, hmL'⟩ := join_region_tail hn hmL
  exact ⟨ys, hyl, hyt, sep_iff.mpr ⟨mL, mR, hunLR, hdLR, hmL', hR⟩⟩

private theorem join_array32_bytes {a : BitVec 64} {xs : List UInt8} {ws : List (BitVec 32)}
    (hfit : 4 * ws.length ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((bytesMem a xs ⋆ array (t := i32) (a + BitVec.ofNat 64 xs.length) ws) ⋆ R) m) :
    ∃ ys : List UInt8, ys.length = xs.length + 4 * ws.length ∧ ys.take xs.length = xs ∧
      (bytesMem a ys ⋆ R) m := by
  have hb4 : i32.bytes = 4 := by decide
  rcases sep_iff.mp hm with ⟨mL, mR, hunLR, hdLR, hmL, hR⟩
  rcases sep_iff.mp hmL with ⟨m1, m2, hun12, hd12, hxs, harr⟩
  have hby : bytes (a + BitVec.ofNat 64 xs.length) (bytesOf (t := i32) ws) m2 := by
    rwa [← array32_eq_bytes_fd _ ws hfit]
  have hmL : bytesMem a (xs ++ bytesOf (t := i32) ws) mL := by
    rw [bytesMem_append]
    exact sep_iff.mpr ⟨m1, m2, hun12, hd12, hxs,
      bytes_to_bytesMem (by rw [bytesOf_length, hb4]; exact hfit) hby⟩
  exact ⟨xs ++ bytesOf (t := i32) ws, by simp [bytesOf_length, hb4], by simp,
    sep_iff.mpr ⟨mL, mR, hunLR, hdLR, hmL, hR⟩⟩

private theorem join_fdCtx_bytes {a : BitVec 64} {xs : List UInt8} {s : FdCtxState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((bytesMem a xs ⋆ fdCtxMem (a + BitVec.ofNat 64 xs.length) s) ⋆ R) m) :
    ∃ ys : List UInt8, ys.length = xs.length + fdCtxBytesNat ∧ ys.take xs.length = xs ∧
      (bytesMem a ys ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨mL, mR, hunLR, hdLR, hmL, hR⟩
  rcases sep_iff.mp hmL with ⟨m1, m2, hun12, hd12, hxs, hcx⟩
  rw [fdCtxMem_eq_At] at hcx
  change bytes (a + BitVec.ofNat 64 xs.length) (toFdCtx s).toBytes m2 at hcx
  have hmL : bytesMem a (xs ++ (toFdCtx s).toBytes) mL := by
    rw [bytesMem_append]
    exact sep_iff.mpr ⟨m1, m2, hun12, hd12, hxs,
      bytes_to_bytesMem (by simp [toFdCtx_toBytes_len, fdCtxBytesNat]) hcx⟩
  exact ⟨xs ++ (toFdCtx s).toBytes, by simp [toFdCtx_toBytes_len], by simp,
    sep_iff.mpr ⟨mL, mR, hunLR, hdLR, hmL, hR⟩⟩

private theorem bv64_add_sub_cancel {a b : BitVec 64} (h : a.toNat ≤ b.toNat) :
    b = a + BitVec.ofNat 64 (b.toNat - a.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt; have hb := b.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact (Nat.add_sub_of_le h).symm

private theorem nat_len_add_sub {w k c : Nat} (h : w + k ≤ c) :
    k + (c - (w + k)) = c - w := by omega

private theorem nat_final_len {w c f cap : Nat} (h1 : w ≤ c) (h2 : c + f ≤ w + cap) :
    c - w + f + (w + cap - (c + f)) = cap := by omega

private theorem take_step {a b x : List UInt8}
    (ha : a.take x.length = x) (hb : b.take a.length = a) : b.take x.length = x := by
  have hx : x.length ≤ a.length := by
    have hL := congrArg List.length ha
    simp only [List.length_take] at hL; omega
  calc b.take x.length
      = b.take (min x.length a.length) := by rw [Nat.min_eq_left hx]
    _ = (b.take a.length).take x.length := List.take_take.symm
    _ = a.take x.length := by rw [hb]
    _ = x := ha

/-- Collapse an entire initialized `fdArenaMem` back to a single `bytesMem s.work_ptr workBs'`
preserving `cec2Bs` as `workBs'.take cec2Bs.length`. -/
public theorem fdArenaMem_to_bytesMem {s : FdCtxState} {ctxPtr : BitVec 64}
    {cec2Bs : List UInt8} {piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hCecLen : cec2Bs.length = s.cec2_len.toNat)
    (hPiLen : piVal.length = s.I0.toNat)
    (hR1Len : r1Latch.length = s.L1.toNat)
    (hL0Len : lnxt0.length = s.L0.toNat)
    (hO0Len : out0.length = s.O0.toNat)
    (hL1Len : lnxt1.length = s.L1.toNat)
    (hO1Len : out1.length = s.O1.toNat)
    (hPtrPi : s.pi_val = s.work_ptr + BitVec.ofNat 64 (align8Nat s.cec2_len.toNat))
    (hPtrR1 : s.remap1_latch = s.pi_val + BitVec.ofNat 64 (align8Nat (4 * s.I0.toNat)))
    (hPtrL0 : s.lnxt0 = s.remap1_latch + BitVec.ofNat 64 (align8Nat (4 * s.L1.toNat)))
    (hPtrO0 : s.out0 = s.lnxt0 + BitVec.ofNat 64 (align8Nat (4 * s.L0.toNat)))
    (hPtrL1 : s.lnxt1 = s.out0 + BitVec.ofNat 64 (align8Nat (4 * s.O0.toNat)))
    (hPtrO1 : s.out1 = s.lnxt1 + BitVec.ofNat 64 (align8Nat (4 * s.L1.toNat)))
    (hScrLe : s.work_ptr.toNat + align8Nat s.cec2_len.toNat + align8Nat (4 * s.I0.toNat) +
      align8Nat (4 * s.L1.toNat) + align8Nat (4 * s.L0.toNat) + align8Nat (4 * s.O0.toNat) +
      align8Nat (4 * s.L1.toNat) + align8Nat (4 * s.O0.toNat) ≤ ctxPtr.toNat)
    (hCtxLe : ctxPtr.toNat + fdCtxBytesNat ≤ s.work_ptr.toNat + s.work_cap.toNat)
    (hNoWrap : s.work_ptr.toNat + s.work_cap.toNat < 2 ^ 64)
    (hOEq : s.O0 = s.O1)
    (hm : (fdArenaMem s ctxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m) :
    ∃ workBs' : List UInt8,
      workBs'.length = s.work_cap.toNat ∧
      workBs'.take cec2Bs.length = cec2Bs ∧
      (bytesMem s.work_ptr workBs' ⋆ R) m := by
  unfold fdArenaMem at hm
  dsimp only at hm
  rcases sep_iff.mp hm with ⟨mA, mR, hunAR, hdAR, hm, hR⟩
  have hWle : s.work_ptr.toNat ≤ ctxPtr.toNat := by omega
  have hAlignLe : ∀ k, k ≤ align8Nat k := fun k => by unfold align8Nat; omega
  have h1 : align8Nat s.cec2_len.toNat - cec2Bs.length ≤ 2 ^ 64 := by omega
  have h2 : 4 * piVal.length ≤ 2 ^ 64 := by omega
  have h3 : align8Nat (4 * s.I0.toNat) - 4 * s.I0.toNat ≤ 2 ^ 64 := by omega
  have h4 : 4 * r1Latch.length ≤ 2 ^ 64 := by omega
  have h5 : align8Nat (4 * s.L1.toNat) - 4 * s.L1.toNat ≤ 2 ^ 64 := by omega
  have h6 : 4 * lnxt0.length ≤ 2 ^ 64 := by omega
  have h7 : align8Nat (4 * s.L0.toNat) - 4 * s.L0.toNat ≤ 2 ^ 64 := by omega
  have h8 : 4 * out0.length ≤ 2 ^ 64 := by omega
  have h9 : align8Nat (4 * s.O0.toNat) - 4 * s.O0.toNat ≤ 2 ^ 64 := by omega
  have h10 : 4 * lnxt1.length ≤ 2 ^ 64 := by omega
  have h11 : 4 * out1.length ≤ 2 ^ 64 := by omega
  have h12 : align8Nat (4 * s.O0.toNat) - 4 * s.O1.toNat ≤ 2 ^ 64 := by rw [← hOEq]; omega
  let off := align8Nat s.cec2_len.toNat
  let szPi := align8Nat (4 * s.I0.toNat)
  let szR1 := align8Nat (4 * s.L1.toNat)
  let szL0 := align8Nat (4 * s.L0.toNat)
  let szO0 := align8Nat (4 * s.O0.toNat)
  let scrEnd := s.work_ptr.toNat + off + szPi + szR1 + szL0 + szO0 + szR1 + szO0
  have h13 : ctxPtr.toNat - scrEnd ≤ 2 ^ 64 := by omega
  have h14 : s.work_ptr.toNat + s.work_cap.toNat - (ctxPtr.toNat + fdCtxBytesNat) ≤ 2 ^ 64 := by
    omega
  rw [← sep_assoc] at hm
  obtain ⟨y0, hy0l, hy0t, hm⟩ := join_region_bytes h1 hm
  have hy0Eq : y0.length = off := by rw [hy0l, hCecLen]; exact Nat.add_sub_of_le (hAlignLe _)
  have hp1 : s.pi_val = s.work_ptr + BitVec.ofNat 64 y0.length := by rw [hy0Eq, hPtrPi]
  rw [hp1, ← sep_assoc] at hm
  obtain ⟨y1, hy1l, hy1t, hm⟩ := join_array32_bytes h2 hm
  have hy1Eq : y1.length = off + 4 * s.I0.toNat := by rw [hy1l, hy0Eq, hPiLen]
  have hp2 : s.work_ptr + BitVec.ofNat 64 y0.length + BitVec.ofNat 64 (4 * s.I0.toNat) =
      s.work_ptr + BitVec.ofNat 64 y1.length := by rw [hy1l, hPiLen, ptr_add_ofNat_assoc]
  rw [hp2, ← sep_assoc] at hm
  obtain ⟨y2, hy2l, hy2t, hm⟩ := join_region_bytes h3 hm
  have hy2Eq : y2.length = off + szPi := by
    rw [hy2l, hy1Eq, Nat.add_assoc, Nat.add_sub_of_le (hAlignLe _)]
  have hp3 : s.remap1_latch = s.work_ptr + BitVec.ofNat 64 y2.length := by
    rw [hy2Eq, hPtrR1, hPtrPi, ptr_add_ofNat_assoc]
  rw [hp3, ← sep_assoc] at hm
  obtain ⟨y3, hy3l, hy3t, hm⟩ := join_array32_bytes h4 hm
  have hy3Eq : y3.length = off + szPi + 4 * s.L1.toNat := by rw [hy3l, hy2Eq, hR1Len]
  have hp4 : s.work_ptr + BitVec.ofNat 64 y2.length + BitVec.ofNat 64 (4 * s.L1.toNat) =
      s.work_ptr + BitVec.ofNat 64 y3.length := by rw [hy3l, hR1Len, ptr_add_ofNat_assoc]
  rw [hp4, ← sep_assoc] at hm
  obtain ⟨y4, hy4l, hy4t, hm⟩ := join_region_bytes h5 hm
  have hy4Eq : y4.length = off + szPi + szR1 := by
    rw [hy4l, hy3Eq, Nat.add_assoc, Nat.add_sub_of_le (hAlignLe _)]
  have hp5 : s.lnxt0 = s.work_ptr + BitVec.ofNat 64 y4.length := by
    rw [hy4Eq, hPtrL0, hPtrR1, hPtrPi, ptr_add_ofNat_assoc, ptr_add_ofNat_assoc, Nat.add_assoc]
  rw [hp5, ← sep_assoc] at hm
  obtain ⟨y5, hy5l, hy5t, hm⟩ := join_array32_bytes h6 hm
  have hy5Eq : y5.length = off + szPi + szR1 + 4 * s.L0.toNat := by rw [hy5l, hy4Eq, hL0Len]
  have hp6 : s.work_ptr + BitVec.ofNat 64 y4.length + BitVec.ofNat 64 (4 * s.L0.toNat) =
      s.work_ptr + BitVec.ofNat 64 y5.length := by rw [hy5l, hL0Len, ptr_add_ofNat_assoc]
  rw [hp6, ← sep_assoc] at hm
  obtain ⟨y6, hy6l, hy6t, hm⟩ := join_region_bytes h7 hm
  have hy6Eq : y6.length = off + szPi + szR1 + szL0 := by
    rw [hy6l, hy5Eq, Nat.add_assoc, Nat.add_sub_of_le (hAlignLe _)]
  have hp7 : s.out0 = s.work_ptr + BitVec.ofNat 64 y6.length := by
    rw [hy6Eq, hPtrO0, hPtrL0, hPtrR1, hPtrPi,
      ptr_add_ofNat_assoc, ptr_add_ofNat_assoc, ptr_add_ofNat_assoc, Nat.add_assoc, Nat.add_assoc]
  rw [hp7, ← sep_assoc] at hm
  obtain ⟨y7, hy7l, hy7t, hm⟩ := join_array32_bytes h8 hm
  have hy7Eq : y7.length = off + szPi + szR1 + szL0 + 4 * s.O0.toNat := by
    rw [hy7l, hy6Eq, hO0Len]
  have hp8 : s.work_ptr + BitVec.ofNat 64 y6.length + BitVec.ofNat 64 (4 * s.O0.toNat) =
      s.work_ptr + BitVec.ofNat 64 y7.length := by rw [hy7l, hO0Len, ptr_add_ofNat_assoc]
  rw [hp8, ← sep_assoc] at hm
  obtain ⟨y8, hy8l, hy8t, hm⟩ := join_region_bytes h9 hm
  have hy8Eq : y8.length = off + szPi + szR1 + szL0 + szO0 := by
    rw [hy8l, hy7Eq, Nat.add_assoc, Nat.add_sub_of_le (hAlignLe _)]
  have hp9 : s.lnxt1 = s.work_ptr + BitVec.ofNat 64 y8.length := by
    rw [hy8Eq, hPtrL1, hPtrO0, hPtrL0, hPtrR1, hPtrPi,
      ptr_add_ofNat_assoc, ptr_add_ofNat_assoc, ptr_add_ofNat_assoc, ptr_add_ofNat_assoc,
      Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]
  rw [hp9, ← sep_assoc] at hm
  obtain ⟨y9, hy9l, hy9t, hm⟩ := join_array32_bytes h10 hm
  have hy9Eq : y9.length = off + szPi + szR1 + szL0 + szO0 + 4 * s.L1.toNat := by
    rw [hy9l, hy8Eq, hL1Len]
  have hp10 : s.work_ptr + BitVec.ofNat 64 y8.length + BitVec.ofNat 64 (4 * s.L1.toNat) =
      s.work_ptr + BitVec.ofNat 64 y9.length := by rw [hy9l, hL1Len, ptr_add_ofNat_assoc]
  rw [hp10, ← sep_assoc] at hm
  obtain ⟨y10, hy10l, hy10t, hm⟩ := join_region_bytes h5 hm
  have hy10Eq : y10.length = off + szPi + szR1 + szL0 + szO0 + szR1 := by
    rw [hy10l, hy9Eq, Nat.add_assoc, Nat.add_sub_of_le (hAlignLe _)]
  have hp11 : s.out1 = s.work_ptr + BitVec.ofNat 64 y10.length := by
    rw [hy10Eq, hPtrO1, hPtrL1, hPtrO0, hPtrL0, hPtrR1, hPtrPi,
      ptr_add_ofNat_assoc, ptr_add_ofNat_assoc, ptr_add_ofNat_assoc, ptr_add_ofNat_assoc,
      ptr_add_ofNat_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]
  rw [hp11, ← sep_assoc] at hm
  obtain ⟨y11, hy11l, hy11t, hm⟩ := join_array32_bytes h11 hm
  have hy11Eq : y11.length = off + szPi + szR1 + szL0 + szO0 + szR1 + 4 * s.O0.toNat := by
    rw [hy11l, hy10Eq, hO1Len, hOEq]
  have hp12 : s.work_ptr + BitVec.ofNat 64 y10.length + BitVec.ofNat 64 (4 * s.O1.toNat) =
      s.work_ptr + BitVec.ofNat 64 y11.length := by rw [hy11l, hO1Len, ptr_add_ofNat_assoc]
  rw [hp12, ← sep_assoc] at hm
  obtain ⟨y12, hy12l, hy12t, hm⟩ := join_region_bytes h12 hm
  have hy12Eq : y12.length = off + szPi + szR1 + szL0 + szO0 + szR1 + szO0 := by
    rw [hy12l, hy11Eq, Nat.add_assoc]
    congr 1
    rw [← hOEq]
    exact Nat.add_sub_of_le (hAlignLe _)
  have hScrEndEq : scrEnd = s.work_ptr.toNat + y12.length := by
    dsimp only [scrEnd]; rw [hy12Eq]; ac_rfl
  have hp13 : BitVec.ofNat 64 scrEnd = s.work_ptr + BitVec.ofNat 64 y12.length := by
    rw [hScrEndEq, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hp13, ← sep_assoc] at hm
  obtain ⟨y13, hy13l, hy13t, hm⟩ := join_region_bytes h13 hm
  have hy13Eq : y13.length = ctxPtr.toNat - s.work_ptr.toNat := by
    rw [hy13l, hScrEndEq]
    have hle : s.work_ptr.toNat + y12.length ≤ ctxPtr.toNat := by
      rw [← hScrEndEq]; exact hScrLe
    exact nat_len_add_sub hle
  have hp14 : ctxPtr = s.work_ptr + BitVec.ofNat 64 y13.length := by
    rw [hy13Eq]; exact bv64_add_sub_cancel hWle
  rw [hp14, ← sep_assoc] at hm
  obtain ⟨y14, hy14l, hy14t, hm⟩ := join_fdCtx_bytes hm
  have hp15 : s.work_ptr + BitVec.ofNat 64 y13.length + BitVec.ofNat 64 fdCtxBytesNat =
      s.work_ptr + BitVec.ofNat 64 y14.length := by rw [hy14l, ptr_add_ofNat_assoc]
  rw [hp15] at hm
  have h14' := h14
  rw [hp14] at h14'
  obtain ⟨y15, hy15l, hy15t, hm⟩ := join_region_tail h14' hm
  have hFinalLen : y15.length = s.work_cap.toNat := by
    rw [hy15l, ← hp14, hy14l, hy13Eq]
    exact nat_final_len hWle hCtxLe
  have t1 := take_step hy0t hy1t
  have t2 := take_step t1 hy2t
  have t3 := take_step t2 hy3t
  have t4 := take_step t3 hy4t
  have t5 := take_step t4 hy5t
  have t6 := take_step t5 hy6t
  have t7 := take_step t6 hy7t
  have t8 := take_step t7 hy8t
  have t9 := take_step t8 hy9t
  have t10 := take_step t9 hy10t
  have t11 := take_step t10 hy11t
  have t12 := take_step t11 hy12t
  have t13 := take_step t12 hy13t
  have t14 := take_step t13 hy14t
  have t15 := take_step t14 hy15t
  exact ⟨y15, hFinalLen, t15, sep_iff.mpr ⟨mA, mR, hunAR, hdAR, hm, hR⟩⟩

/-! ## 5. Pure Parser & `encodeCecProbOf` Helper Lemmas -/

/-- `parseDec bs pos` equals `parseDecAux bs pos 0 0`. -/
public theorem parseDec_eq_aux (bs : List UInt8) (pos : Nat) :
    parseDec bs pos = parseDecAux bs pos 0 0 := rfl

/-- Exact match between C0 `fdRd32At` byte assembly and `rd32LE` at offset `0`. -/
public theorem fdRd32At_toBitVec_eq (bs : List UInt8) (h : 4 ≤ bs.length) :
    (fdRd32At bs 0).toBitVec = BitVec.ofInt 32 (Int.ofBytes (bs.take 4)) := by
  have h1 := rd32At_toBitVec_eq_ofInt_ofBytes bs (off := 0) (by omega)
  simp only [List.drop_zero] at h1
  simpa [fdRd32At, LeanQbe.T.Examples.Cec.Spec.rd32At] using h1


public theorem parseAigerHdr_props {bs : List UInt8} {hdr : AigerHdr} {pos : Nat}
    (h : parseAigerHdr bs = some (hdr, pos)) :
    hdr.M ≤ aigerMaxM ∧ hdr.M = hdr.I + hdr.L + hdr.A := by
  simp only [parseAigerHdr, Bind.bind, Option.bind_eq_some_iff] at h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, h⟩
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    cases h
    exact hc
  · cases h


public theorem u32sLE_append (xs ys : List Nat) :
    u32sLE (xs ++ ys) = u32sLE xs ++ u32sLE ys := by
  simp [u32sLE]

public theorem u32LE_len4 (n : Nat) : (u32LE n).length = 4 := by
  simp [u32LE]

public theorem cec2_write_pair_props {curCec2 mid : List UInt8} {baseOff j total : Nat}
    (hj : j < total) (hLen : baseOff + 8 * total ≤ curCec2.length) (hMid : mid.length = 8) :
    let slotOff := baseOff + 8 * j
    let curCec2' := curCec2.take slotOff ++ mid ++ curCec2.drop (slotOff + 8)
    curCec2'.length = curCec2.length ∧
    curCec2'.take baseOff = curCec2.take baseOff ∧
    curCec2'.drop (baseOff + 8 * total) = curCec2.drop (baseOff + 8 * total) ∧
    (curCec2'.drop baseOff).take (8 * (j + 1)) =
      (curCec2.drop baseOff).take (8 * j) ++ mid := by
  intro slotOff curCec2'
  have hTakeSlot : (curCec2.take slotOff).length = slotOff := by
    rw [List.length_take]; omega
  have hDropLen : (curCec2.drop (slotOff + 8)).length = curCec2.length - (slotOff + 8) :=
    List.length_drop
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [curCec2', List.length_append, hTakeSlot, hMid, hDropLen]; omega
  · have h1 : curCec2'.take baseOff = (curCec2.take slotOff).take baseOff := by
      dsimp only [curCec2']
      rw [List.append_assoc, List.take_append_of_le_length (by omega)]
    rw [h1, List.take_take, Nat.min_eq_left (by omega)]
  · have hPrefLen : (curCec2.take slotOff ++ mid).length = slotOff + 8 := by
      simp [hTakeSlot, hMid]
    have hGe : slotOff + 8 ≤ baseOff + 8 * total := by omega
    dsimp only [curCec2']
    rw [List.drop_append]
    have hDropZero : List.drop (baseOff + 8 * total) (List.take slotOff curCec2 ++ mid) = [] := by
      rw [List.drop_eq_nil_iff, hPrefLen]; omega
    rw [hDropZero, List.nil_append, hPrefLen, List.drop_drop]
    congr 1; omega
  · have hTakeDecomp :
        curCec2.take slotOff =
          curCec2.take baseOff ++ (curCec2.drop baseOff).take (8 * j) := by
      have h1 := List.take_add (l := curCec2) (i := baseOff) (j := 8 * j)
      simpa [slotOff] using h1
    dsimp only [curCec2']
    rw [hTakeDecomp, List.append_assoc, List.append_assoc]
    have hLenBase : (curCec2.take baseOff).length = baseOff := by
      rw [List.length_take]; omega
    have hDropNil : List.drop baseOff (curCec2.take baseOff) = [] :=
      List.drop_eq_nil_of_le (Nat.le_of_eq hLenBase)
    rw [List.drop_append, hDropNil, hLenBase, Nat.sub_self, List.drop_zero,
      List.nil_append, ← List.append_assoc]
    have hLHS : ((curCec2.drop baseOff).take (8 * j) ++ mid).length = 8 * (j + 1) := by
      simp [List.length_take, hMid]; omega
    exact (List.take_append_of_le_length (Nat.le_of_eq hLHS.symm)).trans
      (List.take_of_length_le (Nat.le_of_eq hLHS))

public theorem cec2_slice_for_pair {workPtr dst : BitVec 64} {curCec2 : List UInt8}
    {baseOff j total : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hj : j < total) (hLen : baseOff + 8 * total ≤ curCec2.length)
    (hDst : dst = workPtr + BitVec.ofNat 64 (baseOff + 8 * j))
    (hm : (bytesMem workPtr curCec2 ⋆ R) m) :
    let slotOff := baseOff + 8 * j
    let mid0 := ((curCec2.drop slotOff).take 8).take 4
    let mid1 := ((curCec2.drop slotOff).take 8).drop 4
    mid0.length = 4 ∧ mid1.length = 4 ∧
    (bytesMem dst mid0 ⋆ bytesMem (dst + 4#64) mid1 ⋆
      (bytesMem workPtr (curCec2.take slotOff) ⋆
       bytesMem (workPtr + BitVec.ofNat 64 (slotOff + 8)) (curCec2.drop (slotOff + 8)) ⋆ R)) m := by
  intro slotOff mid0 mid1
  have hle : slotOff + 8 ≤ curCec2.length := by omega
  have hMidLen : ((curCec2.drop slotOff).take 8).length = 8 := by
    rw [List.length_take, List.length_drop]; omega
  refine ⟨by simp [mid0, hMidLen], by simp [mid1, hMidLen], ?_⟩
  rw [bytesMem_slice workPtr curCec2 hle,
    bytesMem_split (workPtr + BitVec.ofNat 64 slotOff) ((curCec2.drop slotOff).take 8)
      (off := 4) (by rw [hMidLen]; omega)] at hm
  have hPtr4 : workPtr + BitVec.ofNat 64 slotOff + BitVec.ofNat 64 4 = dst + 4#64 := by
    rw [hDst]
  have hSwap :
      bytesMem (workPtr + BitVec.ofNat 64 slotOff + BitVec.ofNat 64 4)
          (((curCec2.drop slotOff).take 8).drop 4) =
        bytesMem (dst + 4#64) mid1 := by
    rw [hPtr4]
  have hSwap0 :
      bytesMem (workPtr + BitVec.ofNat 64 slotOff) (((curCec2.drop slotOff).take 8).take 4) =
        bytesMem dst mid0 := by
    rw [← hDst]
  rw [hSwap, hSwap0] at hm
  framecalc using hm

public theorem cec2_rejoin_pair {workPtr dst : BitVec 64} {curCec2 : List UInt8}
    {baseOff j : Nat} {m1 m0 : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    (hLen : baseOff + 8 * j + 8 ≤ curCec2.length)
    (hDst : dst = workPtr + BitVec.ofNat 64 (baseOff + 8 * j))
    (hm :
      (bytesMem dst (u32LE m1.toNat) ⋆ bytesMem (dst + 4#64) (u32LE m0.toNat) ⋆
        (bytesMem workPtr (curCec2.take (baseOff + 8 * j)) ⋆
         bytesMem (workPtr + BitVec.ofNat 64 (baseOff + 8 * j + 8))
           (curCec2.drop (baseOff + 8 * j + 8)) ⋆ R)) m) :
    (bytesMem workPtr
      (curCec2.take (baseOff + 8 * j) ++ (u32LE m1.toNat ++ u32LE m0.toNat) ++
        curCec2.drop (baseOff + 8 * j + 8)) ⋆ R) m := by
  have hMid8 : (u32LE m1.toNat ++ u32LE m0.toNat).length = 8 := by
    simp [u32LE_len4]
  have hJoin :
      (bytesMem dst (u32LE m1.toNat) ⋆ bytesMem (dst + 4#64) (u32LE m0.toNat)) =
      bytesMem (workPtr + BitVec.ofNat 64 (baseOff + 8 * j))
        (u32LE m1.toNat ++ u32LE m0.toNat) := by
    symm
    rw [bytesMem_append (workPtr + BitVec.ofNat 64 (baseOff + 8 * j))
      (u32LE m1.toNat) (u32LE m0.toNat), u32LE_len4, ← hDst]
  rw [← bytesMem_replace (a := workPtr) (bs := curCec2)
    (mid := u32LE m1.toNat ++ u32LE m0.toNat) (off := baseOff + 8 * j) (len := 8)
    hMid8 hLen]
  have hFrame :
      (bytesMem (workPtr + BitVec.ofNat 64 (baseOff + 8 * j))
          (u32LE m1.toNat ++ u32LE m0.toNat) ⋆
        (bytesMem workPtr (curCec2.take (baseOff + 8 * j)) ⋆
         bytesMem (workPtr + BitVec.ofNat 64 (baseOff + 8 * j + 8))
           (curCec2.drop (baseOff + 8 * j + 8)) ⋆ R)) m := by
    rw [← hJoin]; exact hm
  framecalc using hFrame


end LeanQbe.T.Examples.Cec.FrontDoor.Proofs
