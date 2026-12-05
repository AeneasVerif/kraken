/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Witness.Spec.Core
public import LeanQbe.T.Examples.Cec.Witness.Spec.HdrRecord
public import LeanQbe.T.Examples.Cec.Witness.Proofs.Model
public import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
public import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.Common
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
# Witness Checker Memory Bridges, Accessors & Arena Lemmas (`Cec/Witness/Proofs/Common.lean`)

Provides:
- `WitDescState` ↔ `Spec.WitDesc` and `WcCtxState` ↔ `Spec.WcCtx` bijections (`witDescMem_eq_At`,
  `wcCtxMem_eq_At`) and `@[c0_load]` / `@[c0_store]` accessors for all fields
- `wcArenaMem` construction from `region` and collapse back to `bytesMem`
- Pure `parseAiger19` assembly helper allowing `C ≥ 0` (`<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Witness.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.FrontDoor.Spec (align8Nat)
open LeanQbe.T.Examples.Cec.Witness.Spec

/-! ## 1. `WitDescState` ↔ `Spec.WitDesc` & Accessors -/

@[expose] public def toWitDesc (d : WitDescState) : Spec.WitDesc :=
  { aig_ptr := d.aig_ptr, aig_len := d.aig_len
  , wit_ptr := d.wit_ptr, wit_len := d.wit_len
  , work_ptr := d.work_ptr, work_cap := d.work_cap }

@[simp] public theorem witDescState_u64s_len (d : WitDescState) : d.u64s.length = 6 := rfl

section WitDescAccessors
variable {dp : BitVec 64} {d : WitDescState} {R : Mem 64 → Prop} {m : Mem 64}

private theorem load_wit_desc_u64 (i : Nat) (hi : i < 6) (off : BitVec 64)
    (hoff : off = BitVec.ofNat 64 (8 * i)) (hm : (witDescMem dp d ⋆ R) m) :
    loadVal m i64 (dp + off) =
      some (d.u64s[i]'(by rw [witDescState_u64s_len]; exact hi)) := by
  unfold witDescMem at hm
  exact hoff ▸ loadVal_array64 (by rw [witDescState_u64s_len]; exact hi) hm

@[c0_load] public theorem load_wit_aig_ptr (hm : (witDescMem dp d ⋆ R) m) :
    loadVal m i64 dp = some d.aig_ptr := by
  have h := load_wit_desc_u64 0 (by decide) 0 rfl hm
  rwa [show dp + 0 = dp from BitVec.add_zero dp] at h
@[c0_load] public theorem load_wit_aig_ptr_off0 (hm : (witDescMem dp d ⋆ R) m) :
    loadVal m i64 (dp + 0) = some d.aig_ptr := load_wit_desc_u64 0 (by decide) 0 rfl hm
@[c0_load] public theorem load_wit_aig_len (hm : (witDescMem dp d ⋆ R) m) :
    loadVal m i64 (dp + 8) = some d.aig_len := load_wit_desc_u64 1 (by decide) 8 rfl hm
@[c0_load] public theorem load_wit_wit_ptr (hm : (witDescMem dp d ⋆ R) m) :
    loadVal m i64 (dp + 16) = some d.wit_ptr := load_wit_desc_u64 2 (by decide) 16 rfl hm
@[c0_load] public theorem load_wit_wit_len (hm : (witDescMem dp d ⋆ R) m) :
    loadVal m i64 (dp + 24) = some d.wit_len := load_wit_desc_u64 3 (by decide) 24 rfl hm
@[c0_load] public theorem load_wit_work_ptr (hm : (witDescMem dp d ⋆ R) m) :
    loadVal m i64 (dp + 32) = some d.work_ptr := load_wit_desc_u64 4 (by decide) 32 rfl hm
@[c0_load] public theorem load_wit_work_cap (hm : (witDescMem dp d ⋆ R) m) :
    loadVal m i64 (dp + 40) = some d.work_cap := load_wit_desc_u64 5 (by decide) 40 rfl hm

end WitDescAccessors

/-! ## 2. `WcCtxState` ↔ `Spec.WcCtx` Bijection & Footprints -/

@[expose] public def toWcCtx (s : WcCtxState) : Spec.WcCtx :=
  { aig_ptr := s.aig_ptr, aig_len := s.aig_len, aig_pos := s.aig_pos
  , wit_ptr := s.wit_ptr, wit_len := s.wit_len, wit_pos := s.wit_pos
  , work_ptr := s.work_ptr, work_cap := s.work_cap
  , lnxt := s.lnxt, lrst := s.lrst, bad := s.bad, cons := s.cons
  , ands := s.ands, val := s.val, state := s.state
  , M := s.M, I := s.I, L := s.L, O := s.O, A := s.A
  , B := s.B, C := s.C, J := s.J, F := s.F
  , n_bad := s.n_bad, prop := s.prop, _pad := s._pad }

@[expose] public def ofWcCtx (r : Spec.WcCtx) : WcCtxState :=
  { aig_ptr := r.aig_ptr, aig_len := r.aig_len, aig_pos := r.aig_pos
  , wit_ptr := r.wit_ptr, wit_len := r.wit_len, wit_pos := r.wit_pos
  , work_ptr := r.work_ptr, work_cap := r.work_cap
  , lnxt := r.lnxt, lrst := r.lrst, bad := r.bad, cons := r.cons
  , ands := r.ands, val := r.val, state := r.state
  , M := r.M, I := r.I, L := r.L, O := r.O, A := r.A
  , B := r.B, C := r.C, J := r.J, F := r.F
  , n_bad := r.n_bad, prop := r.prop, _pad := r._pad }

@[simp] public theorem ofWcCtx_toWcCtx (s : WcCtxState) : ofWcCtx (toWcCtx s) = s := by
  cases s; rfl
@[simp] public theorem toWcCtx_ofWcCtx (r : Spec.WcCtx) : toWcCtx (ofWcCtx r) = r := by
  cases r; rfl
@[simp] public theorem wcCtxState_u64s_len (s : WcCtxState) : s.u64s.length = 15 := rfl
@[simp] public theorem wcCtxState_u32s_len (s : WcCtxState) : s.u32s.length = 12 := rfl
@[simp] public theorem toWcCtx_toBytes_len (s : WcCtxState) :
    (toWcCtx s).toBytes.length = wcCtxBytesNat :=
  Spec.WcCtx.toBytes_length (toWcCtx s)

private theorem array64_eq_bytes_wc (a : BitVec 64) (xs : List (BitVec 64))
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

private theorem array32_eq_bytes_wc (a : BitVec 64) (xs : List (BitVec 32))
    (hfit : 4 * xs.length ≤ 2 ^ 64) :
    array (t := i32) a xs = bytes a (bytesOf (t := i32) xs) := by
  have hb4 : i32.bytes = 4 := by decide
  funext m; apply propext; constructor
  · intro hm; exact (array_eq_bytesOf (t := i32) a xs (hb4 ▸ hfit) hm).symm
  · intro hm; rw [← hm]; exact array_bytes (t := i32) a xs (hb4 ▸ hfit)

private theorem toInt_i64_wc (x : BitVec 64) :
    ((toBits i64 x).setWidth (8 * i64.bytes)).toInt = x.toInt := rfl

private theorem toInt_i32_wc (x : BitVec 32) :
    ((toBits i32 x).setWidth (8 * i32.bytes)).toInt = x.toInt := rfl

private theorem wcCtx_bytesOf_eq_toBytes (s : WcCtxState) :
    bytesOf (t := i64) s.u64s ++ bytesOf (t := i32) s.u32s = (toWcCtx s).toBytes := by
  have hb8 : i64.bytes = 8 := by decide
  have hb4 : i32.bytes = 4 := by decide
  simp only [WcCtxState.u64s, WcCtxState.u32s, bytesOf, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, toInt_i64_wc, toInt_i32_wc, hb8, hb4, Spec.WcCtx.toBytes, toWcCtx,
    List.append_assoc]

public theorem wcCtxMem_eq_At (cx : BitVec 64) (s : WcCtxState) :
    wcCtxMem cx s = Eq ((toWcCtx s).At cx) := by
  have hu64 : 8 * s.u64s.length ≤ 2 ^ 64 := by simp
  have hu32 : 4 * s.u32s.length ≤ 2 ^ 64 := by simp
  have hb8 : i64.bytes = 8 := by decide
  have hb4 : i32.bytes = 4 := by decide
  have hl1 : (bytesOf (t := i64) s.u64s).length = 120 := by
    rw [bytesOf_length, hb8, wcCtxState_u64s_len]
  have hl2 : (bytesOf (t := i32) s.u32s).length = 48 := by
    rw [bytesOf_length, hb4, wcCtxState_u32s_len]
  have h120 : (120#64 : BitVec 64) = BitVec.ofNat 64 (bytesOf (t := i64) s.u64s).length := by
    rw [hl1]
  unfold wcCtxMem
  rw [array64_eq_bytes_wc cx s.u64s hu64, array32_eq_bytes_wc (cx + 120#64) s.u32s hu32]
  rw [← bytesMem_eq_bytes cx _ (by omega), ← bytesMem_eq_bytes (cx + 120#64) _ (by omega)]
  rw [h120, ← bytesMem_append]
  rw [bytesMem_eq_bytes cx _ (by simp [hl1, hl2])]
  rw [wcCtx_bytesOf_eq_toBytes s]
  rfl

public theorem witDescMem_eq_At (dp : BitVec 64) (d : WitDescState) :
    witDescMem dp d = Eq ((toWitDesc d).At dp) := by
  have hb8 : i64.bytes = 8 := by decide
  have hu64 : 8 * d.u64s.length ≤ 2 ^ 64 := by simp
  unfold witDescMem
  rw [array64_eq_bytes_wc dp d.u64s hu64]
  have hby : bytesOf (t := i64) d.u64s = (toWitDesc d).toBytes := by
    simp only [WitDescState.u64s, bytesOf, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, toInt_i64_wc, hb8, Spec.WitDesc.toBytes, toWitDesc, List.append_assoc]
  rw [hby]
  rfl

public theorem region_to_wcCtxMem_frame {cx : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region cx wcCtxBytesNat ⋆ R) m) : ∃ s : WcCtxState, (wcCtxMem cx s ⋆ R) m := by
  obtain ⟨r, hr⟩ := Spec.WcCtx.of_region_frame hm
  refine ⟨ofWcCtx r, ?_⟩
  rwa [wcCtxMem_eq_At, toWcCtx_ofWcCtx]

public theorem wcCtxMem_to_bytesMem_frame {cx : BitVec 64} {s : WcCtxState} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (wcCtxMem cx s ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = wcCtxBytesNat ∧ (bytesMem cx bs ⋆ R) m := by
  refine ⟨(toWcCtx s).toBytes, toWcCtx_toBytes_len s, ?_⟩
  rw [wcCtxMem_eq_At] at hm
  exact sep_mono (fun _ h => bytes_to_bytesMem (by simp [wcCtxBytesNat]) h) hm

/-! ## 3. `@[c0_load]` / `@[c0_store]` Accessors for `WcCtxState` -/

section WcCtxAccessors
variable {cx : BitVec 64} {s : WcCtxState} {R : Mem 64 → Prop} {m : Mem 64}

private theorem load_wc_u64 (i : Nat) (hi : i < 15) (off : BitVec 64)
    (hoff : off = BitVec.ofNat 64 (8 * i)) (hm : (wcCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + off) = some (s.u64s[i]'(by rw [wcCtxState_u64s_len]; exact hi)) := by
  unfold wcCtxMem at hm; rw [sep_assoc] at hm
  exact hoff ▸ loadVal_array64 (by rw [wcCtxState_u64s_len]; exact hi) hm

private theorem load_wc_u32 (i : Nat) (hi : i < 12) (off : BitVec 64)
    (hoff : off = BitVec.ofNat 64 (120 + 4 * i)) (hm : (wcCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + off) = some (s.u32s[i]'(by rw [wcCtxState_u32s_len]; exact hi)) := by
  have hb4 : i32.bytes = 4 := by decide
  unfold wcCtxMem at hm
  rw [sep_comm (array64 cx s.u64s), sep_assoc] at hm
  have hL := loadVal_array (t := i32) (by decide) (by rw [wcCtxState_u32s_len]; exact hi) hm
  rw [hb4, ptr_add_ofNat_assoc, ← hoff] at hL
  exact hL

private theorem store_wc_u64 (i : Nat) (hi : i < 15) (off : BitVec 64)
    (hoff : off = BitVec.ofNat 64 (8 * i)) (hm : (wcCtxMem cx s ⋆ R) m)
    (v : BitVec 64) (s' : WcCtxState)
    (hs' : s'.u64s = s.u64s.set i v) (hs32 : s'.u32s = s.u32s) :
    storeOk m i64 (cx + off) ∧ (wcCtxMem cx s' ⋆ R) (storeMem m i64 (cx + off) v) := by
  unfold wcCtxMem at hm ⊢; rw [sep_assoc] at hm
  obtain ⟨hok, hm'⟩ := store_array64 v (by rw [wcCtxState_u64s_len]; exact hi) hm
  refine ⟨hoff ▸ hok, ?_⟩
  rw [hs', hs32, sep_assoc]
  exact hoff ▸ hm'

private theorem store_wc_u32 (i : Nat) (hi : i < 12) (off : BitVec 64)
    (hoff : off = BitVec.ofNat 64 (120 + 4 * i)) (hm : (wcCtxMem cx s ⋆ R) m)
    (v : BitVec 32) (s' : WcCtxState)
    (hs64 : s'.u64s = s.u64s) (hs' : s'.u32s = s.u32s.set i v) :
    storeOk m i32 (cx + off) ∧ (wcCtxMem cx s' ⋆ R) (storeMem m i32 (cx + off) v) := by
  have hb4 : i32.bytes = 4 := by decide
  unfold wcCtxMem at hm ⊢
  rw [sep_comm (array64 cx s.u64s), sep_assoc] at hm
  obtain ⟨hok, hm'⟩ :=
    store_array (t := i32) v (by decide) (by rw [wcCtxState_u32s_len]; exact hi) hm
  have hp : cx + 120#64 + BitVec.ofNat 64 (i32.bytes * i) = cx + off := by
    rw [hb4, ptr_add_ofNat_assoc, ← hoff]
  rw [hp] at hok hm'
  refine ⟨hok, ?_⟩
  rw [hs64, hs', sep_comm (array64 cx s.u64s), sep_assoc]
  exact hm'

@[c0_load] public theorem load_wc_aig_ptr (hm : (wcCtxMem cx s ⋆ R) m) :
    loadVal m i64 cx = some s.aig_ptr := by
  have h := load_wc_u64 0 (by decide) 0 rfl hm
  rwa [show cx + 0 = cx from BitVec.add_zero cx] at h
@[c0_load] public theorem load_wc_aig_ptr_off0 (hm : (wcCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 0) = some s.aig_ptr := load_wc_u64 0 (by decide) 0 rfl hm
@[c0_load] public theorem load_wc_aig_len (hm : (wcCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 8) = some s.aig_len := load_wc_u64 1 (by decide) 8 rfl hm
@[c0_load] public theorem load_wc_aig_pos (hm : (wcCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 16) = some s.aig_pos := load_wc_u64 2 (by decide) 16 rfl hm
@[c0_load] public theorem load_wc_wit_ptr (hm : (wcCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 24) = some s.wit_ptr := load_wc_u64 3 (by decide) 24 rfl hm
@[c0_load] public theorem load_wc_wit_len (hm : (wcCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 32) = some s.wit_len := load_wc_u64 4 (by decide) 32 rfl hm
@[c0_load] public theorem load_wc_wit_pos (hm : (wcCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 40) = some s.wit_pos := load_wc_u64 5 (by decide) 40 rfl hm
@[c0_load] public theorem load_wc_work_ptr (hm : (wcCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 48) = some s.work_ptr := load_wc_u64 6 (by decide) 48 rfl hm
@[c0_load] public theorem load_wc_work_cap (hm : (wcCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 56) = some s.work_cap := load_wc_u64 7 (by decide) 56 rfl hm
@[c0_load] public theorem load_wc_lnxt (hm : (wcCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 64) = some s.lnxt := load_wc_u64 8 (by decide) 64 rfl hm
@[c0_load] public theorem load_wc_lrst (hm : (wcCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 72) = some s.lrst := load_wc_u64 9 (by decide) 72 rfl hm
@[c0_load] public theorem load_wc_bad (hm : (wcCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 80) = some s.bad := load_wc_u64 10 (by decide) 80 rfl hm
@[c0_load] public theorem load_wc_cons (hm : (wcCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 88) = some s.cons := load_wc_u64 11 (by decide) 88 rfl hm
@[c0_load] public theorem load_wc_ands (hm : (wcCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 96) = some s.ands := load_wc_u64 12 (by decide) 96 rfl hm
@[c0_load] public theorem load_wc_val (hm : (wcCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 104) = some s.val := load_wc_u64 13 (by decide) 104 rfl hm
@[c0_load] public theorem load_wc_state (hm : (wcCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 112) = some s.state := load_wc_u64 14 (by decide) 112 rfl hm
@[c0_load] public theorem load_wc_M (hm : (wcCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 120) = some s.M := load_wc_u32 0 (by decide) 120 rfl hm
@[c0_load] public theorem load_wc_I (hm : (wcCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 124) = some s.I := load_wc_u32 1 (by decide) 124 rfl hm
@[c0_load] public theorem load_wc_L (hm : (wcCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 128) = some s.L := load_wc_u32 2 (by decide) 128 rfl hm
@[c0_load] public theorem load_wc_O (hm : (wcCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 132) = some s.O := load_wc_u32 3 (by decide) 132 rfl hm
@[c0_load] public theorem load_wc_A (hm : (wcCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 136) = some s.A := load_wc_u32 4 (by decide) 136 rfl hm
@[c0_load] public theorem load_wc_B (hm : (wcCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 140) = some s.B := load_wc_u32 5 (by decide) 140 rfl hm
@[c0_load] public theorem load_wc_C (hm : (wcCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 144) = some s.C := load_wc_u32 6 (by decide) 144 rfl hm
@[c0_load] public theorem load_wc_J (hm : (wcCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 148) = some s.J := load_wc_u32 7 (by decide) 148 rfl hm
@[c0_load] public theorem load_wc_F (hm : (wcCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 152) = some s.F := load_wc_u32 8 (by decide) 152 rfl hm
@[c0_load] public theorem load_wc_n_bad (hm : (wcCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 156) = some s.n_bad := load_wc_u32 9 (by decide) 156 rfl hm
@[c0_load] public theorem load_wc_prop (hm : (wcCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 160) = some s.prop := load_wc_u32 10 (by decide) 160 rfl hm

@[c0_store] public theorem store_wc_aig_ptr (v : BitVec 64) (hm : (wcCtxMem cx s ⋆ R) m) :
    storeOk m i64 cx ∧
      (wcCtxMem cx { s with aig_ptr := v } ⋆ R) (storeMem m i64 cx v) := by
  have h := store_wc_u64 0 (by decide) 0 rfl hm v { s with aig_ptr := v } rfl rfl
  rwa [show cx + 0 = cx from BitVec.add_zero cx] at h
@[c0_store] public theorem store_wc_aig_ptr_off0 (v : BitVec 64) (hm : (wcCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 0) ∧
      (wcCtxMem cx { s with aig_ptr := v } ⋆ R) (storeMem m i64 (cx + 0) v) :=
  store_wc_u64 0 (by decide) 0 rfl hm v { s with aig_ptr := v } rfl rfl
@[c0_store] public theorem store_wc_aig_len (v : BitVec 64) (hm : (wcCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 8) ∧
      (wcCtxMem cx { s with aig_len := v } ⋆ R) (storeMem m i64 (cx + 8) v) :=
  store_wc_u64 1 (by decide) 8 rfl hm v { s with aig_len := v } rfl rfl
@[c0_store] public theorem store_wc_aig_pos (v : BitVec 64) (hm : (wcCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 16) ∧
      (wcCtxMem cx { s with aig_pos := v } ⋆ R) (storeMem m i64 (cx + 16) v) :=
  store_wc_u64 2 (by decide) 16 rfl hm v { s with aig_pos := v } rfl rfl
@[c0_store] public theorem store_wc_wit_ptr (v : BitVec 64) (hm : (wcCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 24) ∧
      (wcCtxMem cx { s with wit_ptr := v } ⋆ R) (storeMem m i64 (cx + 24) v) :=
  store_wc_u64 3 (by decide) 24 rfl hm v { s with wit_ptr := v } rfl rfl
@[c0_store] public theorem store_wc_wit_len (v : BitVec 64) (hm : (wcCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 32) ∧
      (wcCtxMem cx { s with wit_len := v } ⋆ R) (storeMem m i64 (cx + 32) v) :=
  store_wc_u64 4 (by decide) 32 rfl hm v { s with wit_len := v } rfl rfl
@[c0_store] public theorem store_wc_wit_pos (v : BitVec 64) (hm : (wcCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 40) ∧
      (wcCtxMem cx { s with wit_pos := v } ⋆ R) (storeMem m i64 (cx + 40) v) :=
  store_wc_u64 5 (by decide) 40 rfl hm v { s with wit_pos := v } rfl rfl
@[c0_store] public theorem store_wc_work_ptr (v : BitVec 64) (hm : (wcCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 48) ∧
      (wcCtxMem cx { s with work_ptr := v } ⋆ R) (storeMem m i64 (cx + 48) v) :=
  store_wc_u64 6 (by decide) 48 rfl hm v { s with work_ptr := v } rfl rfl
@[c0_store] public theorem store_wc_work_cap (v : BitVec 64) (hm : (wcCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 56) ∧
      (wcCtxMem cx { s with work_cap := v } ⋆ R) (storeMem m i64 (cx + 56) v) :=
  store_wc_u64 7 (by decide) 56 rfl hm v { s with work_cap := v } rfl rfl
@[c0_store] public theorem store_wc_lnxt (v : BitVec 64) (hm : (wcCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 64) ∧
      (wcCtxMem cx { s with lnxt := v } ⋆ R) (storeMem m i64 (cx + 64) v) :=
  store_wc_u64 8 (by decide) 64 rfl hm v { s with lnxt := v } rfl rfl
@[c0_store] public theorem store_wc_lrst (v : BitVec 64) (hm : (wcCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 72) ∧
      (wcCtxMem cx { s with lrst := v } ⋆ R) (storeMem m i64 (cx + 72) v) :=
  store_wc_u64 9 (by decide) 72 rfl hm v { s with lrst := v } rfl rfl
@[c0_store] public theorem store_wc_bad (v : BitVec 64) (hm : (wcCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 80) ∧
      (wcCtxMem cx { s with bad := v } ⋆ R) (storeMem m i64 (cx + 80) v) :=
  store_wc_u64 10 (by decide) 80 rfl hm v { s with bad := v } rfl rfl
@[c0_store] public theorem store_wc_cons (v : BitVec 64) (hm : (wcCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 88) ∧
      (wcCtxMem cx { s with cons := v } ⋆ R) (storeMem m i64 (cx + 88) v) :=
  store_wc_u64 11 (by decide) 88 rfl hm v { s with cons := v } rfl rfl
@[c0_store] public theorem store_wc_ands (v : BitVec 64) (hm : (wcCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 96) ∧
      (wcCtxMem cx { s with ands := v } ⋆ R) (storeMem m i64 (cx + 96) v) :=
  store_wc_u64 12 (by decide) 96 rfl hm v { s with ands := v } rfl rfl
@[c0_store] public theorem store_wc_val (v : BitVec 64) (hm : (wcCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 104) ∧
      (wcCtxMem cx { s with val := v } ⋆ R) (storeMem m i64 (cx + 104) v) :=
  store_wc_u64 13 (by decide) 104 rfl hm v { s with val := v } rfl rfl
@[c0_store] public theorem store_wc_state (v : BitVec 64) (hm : (wcCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 112) ∧
      (wcCtxMem cx { s with state := v } ⋆ R) (storeMem m i64 (cx + 112) v) :=
  store_wc_u64 14 (by decide) 112 rfl hm v { s with state := v } rfl rfl
@[c0_store] public theorem store_wc_M (v : BitVec 32) (hm : (wcCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 120) ∧
      (wcCtxMem cx { s with M := v } ⋆ R) (storeMem m i32 (cx + 120) v) :=
  store_wc_u32 0 (by decide) 120 rfl hm v { s with M := v } rfl rfl
@[c0_store] public theorem store_wc_I (v : BitVec 32) (hm : (wcCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 124) ∧
      (wcCtxMem cx { s with I := v } ⋆ R) (storeMem m i32 (cx + 124) v) :=
  store_wc_u32 1 (by decide) 124 rfl hm v { s with I := v } rfl rfl
@[c0_store] public theorem store_wc_L (v : BitVec 32) (hm : (wcCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 128) ∧
      (wcCtxMem cx { s with L := v } ⋆ R) (storeMem m i32 (cx + 128) v) :=
  store_wc_u32 2 (by decide) 128 rfl hm v { s with L := v } rfl rfl
@[c0_store] public theorem store_wc_O (v : BitVec 32) (hm : (wcCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 132) ∧
      (wcCtxMem cx { s with O := v } ⋆ R) (storeMem m i32 (cx + 132) v) :=
  store_wc_u32 3 (by decide) 132 rfl hm v { s with O := v } rfl rfl
@[c0_store] public theorem store_wc_A (v : BitVec 32) (hm : (wcCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 136) ∧
      (wcCtxMem cx { s with A := v } ⋆ R) (storeMem m i32 (cx + 136) v) :=
  store_wc_u32 4 (by decide) 136 rfl hm v { s with A := v } rfl rfl
@[c0_store] public theorem store_wc_B (v : BitVec 32) (hm : (wcCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 140) ∧
      (wcCtxMem cx { s with B := v } ⋆ R) (storeMem m i32 (cx + 140) v) :=
  store_wc_u32 5 (by decide) 140 rfl hm v { s with B := v } rfl rfl
@[c0_store] public theorem store_wc_C (v : BitVec 32) (hm : (wcCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 144) ∧
      (wcCtxMem cx { s with C := v } ⋆ R) (storeMem m i32 (cx + 144) v) :=
  store_wc_u32 6 (by decide) 144 rfl hm v { s with C := v } rfl rfl
@[c0_store] public theorem store_wc_J (v : BitVec 32) (hm : (wcCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 148) ∧
      (wcCtxMem cx { s with J := v } ⋆ R) (storeMem m i32 (cx + 148) v) :=
  store_wc_u32 7 (by decide) 148 rfl hm v { s with J := v } rfl rfl
@[c0_store] public theorem store_wc_F (v : BitVec 32) (hm : (wcCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 152) ∧
      (wcCtxMem cx { s with F := v } ⋆ R) (storeMem m i32 (cx + 152) v) :=
  store_wc_u32 8 (by decide) 152 rfl hm v { s with F := v } rfl rfl
@[c0_store] public theorem store_wc_n_bad (v : BitVec 32) (hm : (wcCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 156) ∧
      (wcCtxMem cx { s with n_bad := v } ⋆ R) (storeMem m i32 (cx + 156) v) :=
  store_wc_u32 9 (by decide) 156 rfl hm v { s with n_bad := v } rfl rfl
@[c0_store] public theorem store_wc_prop (v : BitVec 32) (hm : (wcCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 160) ∧
      (wcCtxMem cx { s with prop := v } ⋆ R) (storeMem m i32 (cx + 160) v) :=
  store_wc_u32 10 (by decide) 160 rfl hm v { s with prop := v } rfl rfl

end WcCtxAccessors

/-! ## 4. `wcArenaMem` Split & Collapse Helpers -/

private theorem join_region_bytes_wc {a : BitVec 64} {xs : List UInt8} {n : Nat}
    (hn : n ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((bytesMem a xs ⋆ region (a + BitVec.ofNat 64 xs.length) n) ⋆ R) m) :
    ∃ ys : List UInt8, ys.length = xs.length + n ∧ (bytesMem a ys ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨mL, mR, hunLR, hdLR, hmL, hR⟩
  rcases sep_iff.mp hmL with ⟨m1, m2, hun12, hd12, hxs, hreg⟩
  obtain ⟨b, hbl, hb⟩ := region_to_bytesMem hn hreg
  refine ⟨xs ++ b, by simp [hbl], sep_iff.mpr ⟨mL, mR, hunLR, hdLR, ?_, hR⟩⟩
  rw [bytesMem_append]
  exact sep_iff.mpr ⟨m1, m2, hun12, hd12, hxs, hb⟩

private theorem join_bytes_bytes_wc {a : BitVec 64} {xs ys : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((bytesMem a xs ⋆ bytesMem (a + BitVec.ofNat 64 xs.length) ys) ⋆ R) m) :
    (bytesMem a (xs ++ ys) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨mL, mR, hunLR, hdLR, hmL, hR⟩
  refine sep_iff.mpr ⟨mL, mR, hunLR, hdLR, ?_, hR⟩
  rwa [bytesMem_append]

private theorem join_array32_bytes_wc {a : BitVec 64} {xs : List UInt8} {ws : List (BitVec 32)}
    (hfit : 4 * ws.length ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((bytesMem a xs ⋆ array (t := i32) (a + BitVec.ofNat 64 xs.length) ws) ⋆ R) m) :
    ∃ ys : List UInt8, ys.length = xs.length + 4 * ws.length ∧ (bytesMem a ys ⋆ R) m := by
  have hb4 : i32.bytes = 4 := by decide
  rcases sep_iff.mp hm with ⟨mL, mR, hunLR, hdLR, hmL, hR⟩
  rcases sep_iff.mp hmL with ⟨m1, m2, hun12, hd12, hxs, harr⟩
  have hby : bytes (a + BitVec.ofNat 64 xs.length) (bytesOf (t := i32) ws) m2 := by
    rwa [← array32_eq_bytes_wc _ ws hfit]
  have hmL' : bytesMem a (xs ++ bytesOf (t := i32) ws) mL := by
    rw [bytesMem_append]
    exact sep_iff.mpr ⟨m1, m2, hun12, hd12, hxs,
      bytes_to_bytesMem (by rw [bytesOf_length, hb4]; exact hfit) hby⟩
  exact ⟨xs ++ bytesOf (t := i32) ws, by simp [bytesOf_length, hb4],
    sep_iff.mpr ⟨mL, mR, hunLR, hdLR, hmL', hR⟩⟩

private theorem split_region_array32 {p : BitVec 64} {cnt sz rem : Nat}
    (hLe : 4 * cnt ≤ sz) (hSz : sz ≤ rem) (hRemFit : rem ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p rem ⋆ R) m) :
    ∃ ws : List (BitVec 32), ws.length = cnt ∧
      (array (t := i32) p ws ⋆
        (region (p + BitVec.ofNat 64 (4 * cnt)) (sz - 4 * cnt) ⋆
          (region (p + BitVec.ofNat 64 sz) (rem - sz) ⋆ R))) m := by
  have hm1 : (region p sz ⋆ (region (p + BitVec.ofNat 64 sz) (rem - sz) ⋆ R)) m := by
    have hsplit : region p rem = region p sz ⋆ region (p + BitVec.ofNat 64 sz) (rem - sz) := by
      have h := region_split (a := p) (n1 := sz) (n2 := rem - sz) (by omega)
      rwa [show sz + (rem - sz) = rem from by omega] at h
    rw [hsplit, sep_assoc] at hm
    exact hm
  have hm2 : (region p (4 * cnt) ⋆
      (region (p + BitVec.ofNat 64 (4 * cnt)) (sz - 4 * cnt) ⋆
        (region (p + BitVec.ofNat 64 sz) (rem - sz) ⋆ R))) m := by
    have hsplit : region p sz =
        region p (4 * cnt) ⋆ region (p + BitVec.ofNat 64 (4 * cnt)) (sz - 4 * cnt) := by
      have h := region_split (a := p) (n1 := 4 * cnt) (n2 := sz - 4 * cnt) (by omega)
      rwa [show 4 * cnt + (sz - 4 * cnt) = sz from by omega] at h
    rw [hsplit, sep_assoc] at hm1
    exact hm1
  rcases sep_iff.mp hm2 with ⟨mArr, mRest, hun, hd, hRegA, hRest⟩
  obtain ⟨ws, hwsLen, hArr⟩ := region_to_array_i32 cnt (by omega) hRegA
  exact ⟨ws, hwsLen, sep_iff.mpr ⟨mArr, mRest, hun, hd, hArr, hRest⟩⟩

private theorem split_region_bytes {p : BitVec 64} {cnt sz rem : Nat}
    (hLe : cnt ≤ sz) (hSz : sz ≤ rem) (hRemFit : rem ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p rem ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = cnt ∧
      (bytesMem p bs ⋆
        (region (p + BitVec.ofNat 64 cnt) (sz - cnt) ⋆
          (region (p + BitVec.ofNat 64 sz) (rem - sz) ⋆ R))) m := by
  have hm1 : (region p sz ⋆ (region (p + BitVec.ofNat 64 sz) (rem - sz) ⋆ R)) m := by
    have hsplit : region p rem = region p sz ⋆ region (p + BitVec.ofNat 64 sz) (rem - sz) := by
      have h := region_split (a := p) (n1 := sz) (n2 := rem - sz) (by omega)
      rwa [show sz + (rem - sz) = rem from by omega] at h
    rw [hsplit, sep_assoc] at hm
    exact hm
  have hm2 : (region p cnt ⋆
      (region (p + BitVec.ofNat 64 cnt) (sz - cnt) ⋆
        (region (p + BitVec.ofNat 64 sz) (rem - sz) ⋆ R))) m := by
    have hsplit : region p sz =
        region p cnt ⋆ region (p + BitVec.ofNat 64 cnt) (sz - cnt) := by
      have h := region_split (a := p) (n1 := cnt) (n2 := sz - cnt) (by omega)
      rwa [show cnt + (sz - cnt) = sz from by omega] at h
    rw [hsplit, sep_assoc] at hm1
    exact hm1
  exact region_to_bytesMem_frame (by omega) hm2

private theorem split_region_array32_nopad {p : BitVec 64} {cnt rem : Nat}
    (hSz : 4 * cnt ≤ rem) (hRemFit : rem ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p rem ⋆ R) m) :
    ∃ ws : List (BitVec 32), ws.length = cnt ∧
      (region (p + BitVec.ofNat 64 (4 * cnt)) (rem - 4 * cnt) ⋆
        (array (t := i32) p ws ⋆ R)) m := by
  have hm1 : (region p (4 * cnt) ⋆
      (region (p + BitVec.ofNat 64 (4 * cnt)) (rem - 4 * cnt) ⋆ R)) m := by
    have hsplit : region p rem =
        region p (4 * cnt) ⋆ region (p + BitVec.ofNat 64 (4 * cnt)) (rem - 4 * cnt) := by
      have h := region_split (a := p) (n1 := 4 * cnt) (n2 := rem - 4 * cnt) (by omega)
      rwa [show 4 * cnt + (rem - 4 * cnt) = rem from by omega] at h
    rw [hsplit, sep_assoc] at hm
    exact hm
  rcases sep_iff.mp hm1 with ⟨mArr, mRest, hun, hd, hRegA, hRest⟩
  obtain ⟨ws, hwsLen, hArr⟩ := region_to_array_i32 cnt (by omega) hRegA
  have hJoin := sep_iff.mpr ⟨mArr, mRest, hun, hd, hArr, hRest⟩
  exact ⟨ws, hwsLen, by framecalc using hJoin⟩

/-- Carve `region (s.work_ptr + 168) (s.work_cap - 168)` into `wcArenaMem`. -/
public theorem wcArenaMem_of_region {s : WcCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hPtrs : WcArenaPtrs s)
    (hm : (wcCtxMem s.work_ptr s ⋆
      region (s.work_ptr + BitVec.ofNat 64 wcCtxBytesNat)
        (s.work_cap.toNat - wcCtxBytesNat) ⋆ R) m) :
    ∃ (lnxt : List (BitVec 32)) (lrst : List UInt8)
      (bad cons ands : List (BitVec 32)) (val st : List UInt8),
      lnxt.length = s.L.toNat ∧ lrst.length = s.L.toNat ∧
      bad.length = s.n_bad.toNat ∧ cons.length = s.C.toNat ∧
      ands.length = 2 * s.A.toNat ∧ val.length = s.M.toNat + 1 ∧
      st.length = s.L.toNat ∧
      (wcArenaMem s lnxt lrst bad cons ands val st ⋆ R) m := by
  rcases hPtrs with ⟨hLnxt, hLrst, hBad, hCons, hAnds, hVal, hSt, hNeed⟩
  have hAl : ∀ k, k ≤ align8Nat k := fun k => by unfold align8Nat; omega
  unfold wcNeedBytes at hNeed
  let szLnxt := align8Nat (4 * s.L.toNat)
  let szLrst := align8Nat s.L.toNat
  let szBad  := align8Nat (4 * s.n_bad.toNat)
  let szCons := align8Nat (4 * s.C.toNat)
  let szAnds := 8 * s.A.toNat
  let szVal  := align8Nat (s.M.toNat + 1)
  let szSt   := align8Nat s.L.toNat
  have h0 : (region s.lnxt (s.work_cap.toNat - wcCtxBytesNat) ⋆
      (wcCtxMem s.work_ptr s ⋆ R)) m := by
    rw [hLnxt]; framecalc using hm
  obtain ⟨lnxt, hLnxtL, h1⟩ := split_region_array32 (cnt := s.L.toNat) (sz := szLnxt)
    (hAl _) (by omega) (by omega) h0
  have h1' : (region s.lrst (s.work_cap.toNat - wcCtxBytesNat - szLnxt) ⋆
      (array (t := i32) s.lnxt lnxt ⋆
        region (s.lnxt + BitVec.ofNat 64 (4 * s.L.toNat)) (szLnxt - 4 * s.L.toNat) ⋆
        wcCtxMem s.work_ptr s ⋆ R)) m := by
    rw [hLrst]; framecalc using h1
  obtain ⟨lrst, hLrstL, h2⟩ := split_region_bytes (cnt := s.L.toNat) (sz := szLrst)
    (hAl _) (by omega) (by omega) h1'
  have h2' : (region s.bad (s.work_cap.toNat - wcCtxBytesNat - szLnxt - szLrst) ⋆
      (bytesMem s.lrst lrst ⋆
        region (s.lrst + BitVec.ofNat 64 s.L.toNat) (szLrst - s.L.toNat) ⋆
        array (t := i32) s.lnxt lnxt ⋆
        region (s.lnxt + BitVec.ofNat 64 (4 * s.L.toNat)) (szLnxt - 4 * s.L.toNat) ⋆
        wcCtxMem s.work_ptr s ⋆ R)) m := by
    rw [hBad]; framecalc using h2
  obtain ⟨bad, hBadL, h3⟩ := split_region_array32 (cnt := s.n_bad.toNat) (sz := szBad)
    (hAl _) (by omega) (by omega) h2'
  have h3' : (region s.cons (s.work_cap.toNat - wcCtxBytesNat - szLnxt - szLrst - szBad) ⋆
      (array (t := i32) s.bad bad ⋆
        region (s.bad + BitVec.ofNat 64 (4 * s.n_bad.toNat)) (szBad - 4 * s.n_bad.toNat) ⋆
        bytesMem s.lrst lrst ⋆
        region (s.lrst + BitVec.ofNat 64 s.L.toNat) (szLrst - s.L.toNat) ⋆
        array (t := i32) s.lnxt lnxt ⋆
        region (s.lnxt + BitVec.ofNat 64 (4 * s.L.toNat)) (szLnxt - 4 * s.L.toNat) ⋆
        wcCtxMem s.work_ptr s ⋆ R)) m := by
    rw [hCons]; framecalc using h3
  obtain ⟨cons, hConsL, h4⟩ := split_region_array32 (cnt := s.C.toNat) (sz := szCons)
    (hAl _) (by omega) (by omega) h3'
  have h4' : (region s.ands
      (s.work_cap.toNat - wcCtxBytesNat - szLnxt - szLrst - szBad - szCons) ⋆
      (array (t := i32) s.cons cons ⋆
        region (s.cons + BitVec.ofNat 64 (4 * s.C.toNat)) (szCons - 4 * s.C.toNat) ⋆
        array (t := i32) s.bad bad ⋆
        region (s.bad + BitVec.ofNat 64 (4 * s.n_bad.toNat)) (szBad - 4 * s.n_bad.toNat) ⋆
        bytesMem s.lrst lrst ⋆
        region (s.lrst + BitVec.ofNat 64 s.L.toNat) (szLrst - s.L.toNat) ⋆
        array (t := i32) s.lnxt lnxt ⋆
        region (s.lnxt + BitVec.ofNat 64 (4 * s.L.toNat)) (szLnxt - 4 * s.L.toNat) ⋆
        wcCtxMem s.work_ptr s ⋆ R)) m := by
    rw [hAnds]; framecalc using h4
  obtain ⟨ands, hAndsL, h5⟩ := split_region_array32_nopad (cnt := 2 * s.A.toNat)
    (by omega) (by omega) h4'
  have hValEq : s.ands + BitVec.ofNat 64 (4 * (2 * s.A.toNat)) = s.val := by
    rw [hVal, show 4 * (2 * s.A.toNat) = 8 * s.A.toNat from by omega]
  have h5' : (region s.val
      (s.work_cap.toNat - wcCtxBytesNat - szLnxt - szLrst - szBad - szCons - szAnds) ⋆
      (array (t := i32) s.ands ands ⋆
        array (t := i32) s.cons cons ⋆
        region (s.cons + BitVec.ofNat 64 (4 * s.C.toNat)) (szCons - 4 * s.C.toNat) ⋆
        array (t := i32) s.bad bad ⋆
        region (s.bad + BitVec.ofNat 64 (4 * s.n_bad.toNat)) (szBad - 4 * s.n_bad.toNat) ⋆
        bytesMem s.lrst lrst ⋆
        region (s.lrst + BitVec.ofNat 64 s.L.toNat) (szLrst - s.L.toNat) ⋆
        array (t := i32) s.lnxt lnxt ⋆
        region (s.lnxt + BitVec.ofNat 64 (4 * s.L.toNat)) (szLnxt - 4 * s.L.toNat) ⋆
        wcCtxMem s.work_ptr s ⋆ R)) m := by
    rw [hValEq, show 4 * (2 * s.A.toNat) = szAnds from by omega] at h5
    framecalc using h5
  obtain ⟨val, hValL, h6⟩ := split_region_bytes (cnt := s.M.toNat + 1) (sz := szVal)
    (hAl _) (by omega) (by omega) h5'
  have h6' : (region s.state
      (s.work_cap.toNat - wcCtxBytesNat - szLnxt - szLrst - szBad - szCons - szAnds - szVal) ⋆
      (bytesMem s.val val ⋆
        region (s.val + BitVec.ofNat 64 (s.M.toNat + 1)) (szVal - (s.M.toNat + 1)) ⋆
        array (t := i32) s.ands ands ⋆
        array (t := i32) s.cons cons ⋆
        region (s.cons + BitVec.ofNat 64 (4 * s.C.toNat)) (szCons - 4 * s.C.toNat) ⋆
        array (t := i32) s.bad bad ⋆
        region (s.bad + BitVec.ofNat 64 (4 * s.n_bad.toNat)) (szBad - 4 * s.n_bad.toNat) ⋆
        bytesMem s.lrst lrst ⋆
        region (s.lrst + BitVec.ofNat 64 s.L.toNat) (szLrst - s.L.toNat) ⋆
        array (t := i32) s.lnxt lnxt ⋆
        region (s.lnxt + BitVec.ofNat 64 (4 * s.L.toNat)) (szLnxt - 4 * s.L.toNat) ⋆
        wcCtxMem s.work_ptr s ⋆ R)) m := by
    rw [hSt]; framecalc using h6
  obtain ⟨st, hStL, h7⟩ := split_region_bytes (cnt := s.L.toNat) (sz := szSt)
    (hAl _) (by omega) (by omega) h6'
  have hTailPtr :
      s.state + BitVec.ofNat 64 szSt = s.work_ptr + BitVec.ofNat 64 (wcNeedBytes s) := by
    rw [hSt, hVal, hAnds, hCons, hBad, hLrst, hLnxt]
    simp only [ptr_add_ofNat_assoc, wcNeedBytes, Nat.add_assoc]
    rfl
  have hTailLen : s.work_cap.toNat - wcCtxBytesNat - szLnxt - szLrst - szBad - szCons - szAnds -
      szVal - szSt = s.work_cap.toNat - wcNeedBytes s := by
    unfold wcNeedBytes; omega
  rw [hTailPtr, hTailLen] at h7
  refine ⟨lnxt, lrst, bad, cons, ands, val, st,
    hLnxtL, hLrstL, hBadL, hConsL, hAndsL, hValL, hStL, ?_⟩
  unfold wcArenaMem
  dsimp only
  framecalc using h7

/-- Collapse `wcArenaMem` back into a single `bytesMem s.work_ptr workBs'` of length `work_cap`. -/
public theorem wcArenaMem_to_bytesMem {s : WcCtxState}
    {lnxt : List (BitVec 32)} {lrst : List UInt8}
    {bad cons ands : List (BitVec 32)} {val st : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hPtrs : WcArenaPtrs s)
    (hLnxtL : lnxt.length = s.L.toNat) (hLrstL : lrst.length = s.L.toNat)
    (hBadL : bad.length = s.n_bad.toNat) (hConsL : cons.length = s.C.toNat)
    (hAndsL : ands.length = 2 * s.A.toNat) (hValL : val.length = s.M.toNat + 1)
    (hStL : st.length = s.L.toNat)
    (hm : (wcArenaMem s lnxt lrst bad cons ands val st ⋆ R) m) :
    ∃ workBs' : List UInt8,
      workBs'.length = s.work_cap.toNat ∧
      (bytesMem s.work_ptr workBs' ⋆ R) m := by
  rcases hPtrs with ⟨hLnxt, hLrst, hBad, hCons, hAnds, hVal, hSt, hNeed⟩
  have hAl : ∀ k, k ≤ align8Nat k := fun k => by unfold align8Nat; omega
  unfold wcArenaMem at hm
  dsimp only at hm
  unfold wcNeedBytes at hNeed
  let szLnxt := align8Nat (4 * s.L.toNat)
  let szLrst := align8Nat s.L.toNat
  let szBad  := align8Nat (4 * s.n_bad.toNat)
  let szCons := align8Nat (4 * s.C.toNat)
  let szAnds := 8 * s.A.toNat
  let szVal  := align8Nat (s.M.toNat + 1)
  let szSt   := align8Nat s.L.toNat
  simp only [sep_assoc] at hm
  obtain ⟨b0, hb0L, hm0⟩ := wcCtxMem_to_bytesMem_frame hm
  rw [← sep_assoc] at hm0
  have hp0 : s.lnxt = s.work_ptr + BitVec.ofNat 64 b0.length := by rw [hLnxt, hb0L]
  rw [hp0] at hm0
  obtain ⟨b1, hb1L, hm1⟩ := join_array32_bytes_wc (by omega) hm0
  rw [← sep_assoc] at hm1
  have hp1 : s.work_ptr + BitVec.ofNat 64 b0.length + BitVec.ofNat 64 (4 * s.L.toNat) =
      s.work_ptr + BitVec.ofNat 64 b1.length := by
    rw [ptr_add_ofNat_assoc, hb1L, hLnxtL]
  rw [hp1] at hm1
  obtain ⟨b2, hb2L, hm2⟩ := join_region_bytes_wc (by omega) hm1
  have hb2Le : b2.length = wcCtxBytesNat + szLnxt := by
    have := hAl (4 * s.L.toNat); omega
  rw [← sep_assoc] at hm2
  have hp2 : s.lrst = s.work_ptr + BitVec.ofNat 64 b2.length := by
    rw [hLrst, hLnxt, ptr_add_ofNat_assoc, hb2Le]
  rw [hp2] at hm2
  have hm3 := join_bytes_bytes_wc hm2
  let b3 := b2 ++ lrst
  have hb3L : b3.length = wcCtxBytesNat + szLnxt + s.L.toNat := by
    simp only [b3, List.length_append, hb2Le, hLrstL]
  rw [← sep_assoc] at hm3
  have hp3 : s.work_ptr + BitVec.ofNat 64 b2.length + BitVec.ofNat 64 s.L.toNat =
      s.work_ptr + BitVec.ofNat 64 b3.length := by
    rw [ptr_add_ofNat_assoc, hb2Le, hb3L]
  rw [hp3] at hm3
  obtain ⟨b4, hb4L, hm4⟩ := join_region_bytes_wc (by omega) hm3
  have hb4Le : b4.length = wcCtxBytesNat + szLnxt + szLrst := by
    have := hAl s.L.toNat; simp only [List.length_append] at hb4L; omega
  rw [← sep_assoc] at hm4
  have hp4 : s.bad = s.work_ptr + BitVec.ofNat 64 b4.length := by
    rw [hBad, hLrst, hLnxt, hb4Le]; simp only [ptr_add_ofNat_assoc, Nat.add_assoc]; rfl
  rw [hp4] at hm4
  obtain ⟨b5, hb5L, hm5⟩ := join_array32_bytes_wc (by omega) hm4
  rw [← sep_assoc] at hm5
  have hp5 : s.work_ptr + BitVec.ofNat 64 b4.length + BitVec.ofNat 64 (4 * s.n_bad.toNat) =
      s.work_ptr + BitVec.ofNat 64 b5.length := by
    rw [ptr_add_ofNat_assoc, hb5L, hBadL]
  rw [hp5] at hm5
  obtain ⟨b6, hb6L, hm6⟩ := join_region_bytes_wc (by omega) hm5
  have hb6Le : b6.length = wcCtxBytesNat + szLnxt + szLrst + szBad := by
    have := hAl (4 * s.n_bad.toNat); omega
  rw [← sep_assoc] at hm6
  have hp6 : s.cons = s.work_ptr + BitVec.ofNat 64 b6.length := by
    rw [hCons, hBad, hLrst, hLnxt, hb6Le]; simp only [ptr_add_ofNat_assoc, Nat.add_assoc]; rfl
  rw [hp6] at hm6
  obtain ⟨b7, hb7L, hm7⟩ := join_array32_bytes_wc (by omega) hm6
  rw [← sep_assoc] at hm7
  have hp7 : s.work_ptr + BitVec.ofNat 64 b6.length + BitVec.ofNat 64 (4 * s.C.toNat) =
      s.work_ptr + BitVec.ofNat 64 b7.length := by
    rw [ptr_add_ofNat_assoc, hb7L, hConsL]
  rw [hp7] at hm7
  obtain ⟨b8, hb8L, hm8⟩ := join_region_bytes_wc (by omega) hm7
  have hb8Le : b8.length = wcCtxBytesNat + szLnxt + szLrst + szBad + szCons := by
    have := hAl (4 * s.C.toNat); omega
  rw [← sep_assoc] at hm8
  have hp8 : s.ands = s.work_ptr + BitVec.ofNat 64 b8.length := by
    rw [hAnds, hCons, hBad, hLrst, hLnxt, hb8Le]
    simp only [ptr_add_ofNat_assoc, Nat.add_assoc]; rfl
  rw [hp8] at hm8
  obtain ⟨b9, hb9L, hm9⟩ := join_array32_bytes_wc (by omega) hm8
  have hb9Le : b9.length = wcCtxBytesNat + szLnxt + szLrst + szBad + szCons + szAnds := by
    omega
  rw [← sep_assoc] at hm9
  have hp9 : s.val = s.work_ptr + BitVec.ofNat 64 b9.length := by
    rw [hVal, hAnds, hCons, hBad, hLrst, hLnxt, hb9Le]
    simp only [ptr_add_ofNat_assoc, Nat.add_assoc]; rfl
  rw [hp9] at hm9
  have hm10 := join_bytes_bytes_wc hm9
  let b10 := b9 ++ val
  have hb10L : b10.length =
      wcCtxBytesNat + szLnxt + szLrst + szBad + szCons + szAnds + (s.M.toNat + 1) := by
    simp only [b10, List.length_append, hb9Le, hValL]
  rw [← sep_assoc] at hm10
  have hp10 : s.work_ptr + BitVec.ofNat 64 b9.length + BitVec.ofNat 64 (s.M.toNat + 1) =
      s.work_ptr + BitVec.ofNat 64 b10.length := by
    rw [ptr_add_ofNat_assoc, hb9Le, hb10L]
  rw [hp10] at hm10
  obtain ⟨b11, hb11L, hm11⟩ := join_region_bytes_wc (by omega) hm10
  have hb11Le : b11.length =
      wcCtxBytesNat + szLnxt + szLrst + szBad + szCons + szAnds + szVal := by
    have := hAl (s.M.toNat + 1); simp only [List.length_append] at hb11L; omega
  rw [← sep_assoc] at hm11
  have hp11 : s.state = s.work_ptr + BitVec.ofNat 64 b11.length := by
    rw [hSt, hVal, hAnds, hCons, hBad, hLrst, hLnxt, hb11Le]
    simp only [ptr_add_ofNat_assoc, Nat.add_assoc]; rfl
  rw [hp11] at hm11
  have hm12 := join_bytes_bytes_wc hm11
  let b12 := b11 ++ st
  have hb12L : b12.length =
      wcCtxBytesNat + szLnxt + szLrst + szBad + szCons + szAnds + szVal + s.L.toNat := by
    simp only [b12, List.length_append, hb11Le, hStL]
  rw [← sep_assoc] at hm12
  have hp12 : s.work_ptr + BitVec.ofNat 64 b11.length + BitVec.ofNat 64 s.L.toNat =
      s.work_ptr + BitVec.ofNat 64 b12.length := by
    rw [ptr_add_ofNat_assoc, hb11Le, hb12L]
  rw [hp12] at hm12
  obtain ⟨b13, hb13L, hm13⟩ := join_region_bytes_wc (by omega) hm12
  have hb13Le : b13.length = wcNeedBytes s := by
    unfold wcNeedBytes; have := hAl s.L.toNat; simp only [List.length_append] at hb13L; omega
  rw [← sep_assoc, ← hb13Le] at hm13
  obtain ⟨b14, hb14L, hm14⟩ := join_region_bytes_wc (by omega) hm13
  exact ⟨b14, by unfold wcNeedBytes at hb13Le; omega, hm14⟩

/-- Collapse `wcCtxMem + trailing region` back into `bytesMem s.work_ptr workBs'`. -/
public theorem wcCtx_region_to_bytesMem {s : WcCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hCap : wcCtxBytesNat ≤ s.work_cap.toNat)
    (hm : (wcCtxMem s.work_ptr s ⋆
      region (s.work_ptr + BitVec.ofNat 64 wcCtxBytesNat)
        (s.work_cap.toNat - wcCtxBytesNat) ⋆ R) m) :
    ∃ workBs' : List UInt8,
      workBs'.length = s.work_cap.toNat ∧
      (bytesMem s.work_ptr workBs' ⋆ R) m := by
  rw [sep_assoc] at hm
  obtain ⟨b0, hb0L, hm0⟩ := wcCtxMem_to_bytesMem_frame hm
  rw [← sep_assoc, ← hb0L] at hm0
  obtain ⟨b1, hb1L, hm1⟩ := join_region_bytes_wc (by omega) hm0
  exact ⟨b1, by omega, hm1⟩

/-! ## 5. General `parseAiger19` Assembly (Allowing `C ≥ 0`) -/

/-- Assemble all parsed binary AIGER 1.9 sections (with arbitrary `C`) into `parseAiger19`. -/
public theorem parseAiger19_of_all_stages {bs : List UInt8} {hdr : AigerHdr19}
    {p1 p2 p3 p4 p5 p6 p7 p8 p9 : Nat}
    {lnxt outs bad cons fair : Array UInt32} {lrst : Array LatchReset}
    {jSizes : Array Nat} {justice : Array (Array UInt32)}
    {ands : Array (UInt32 × UInt32)}
    (hHdr : parseAigerHdr19 bs = some (hdr, p1))
    (hLat : parseLatchesAux bs hdr.I hdr.M hdr.L 0 p1 #[] #[] = some (lnxt, lrst, p2))
    (hOut : parseAigOutsAux bs hdr.M hdr.O p2 #[] = some (outs, p3))
    (hBad : parseLitSecAux bs hdr.M hdr.B p3 #[] = some (bad, p4))
    (hCons : parseLitSecAux bs hdr.M hdr.C p4 #[] = some (cons, p5))
    (hJSz : parseJusticeSizesAux bs hdr.J p5 #[] = some (jSizes, p6))
    (hJLits : parseJusticeLitsAux bs hdr.M jSizes 0 p6 #[] = some (justice, p7))
    (hFair : parseLitSecAux bs hdr.M hdr.F p7 #[] = some (fair, p8))
    (hAnds : parseAigAndsAux bs hdr.I hdr.L hdr.A 0 p8 #[] = some (ands, p9)) :
    parseAiger19 bs = some {
      base := {
        I := hdr.I, L := hdr.L, O := hdr.O, A := hdr.A,
        latchNext := lnxt, latchReset := lrst, outs := outs, ands := ands
      }
      bad := bad, cons := cons, justice := justice, fair := fair, nFields := hdr.nFields
    } := by
  unfold parseAiger19
  simp only [bind, Option.bind]
  rw [hHdr]; dsimp only
  rw [hLat]; dsimp only
  rw [hOut]; dsimp only
  rw [hBad]; dsimp only
  rw [hCons]; dsimp only
  rw [hJSz]; dsimp only
  rw [hJLits]; dsimp only
  rw [hFair]; dsimp only
  rw [hAnds]

private theorem bv64_align8_mask (x : BitVec 64) :
    (x &&& 0xFFFFFFFFFFFFFFF8#64) = (x >>> 3) <<< 3 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  have hmask : ∀ k < 64, (0xFFFFFFFFFFFFFFF8#64 : BitVec 64).getLsbD k = decide (3 ≤ k) := by
    decide
  rw [hmask i hi]
  by_cases h3 : i < 3
  · have hd : decide (3 ≤ i) = false := decide_eq_false (by omega)
    simp [hd, h3]
  · have hge : 3 ≤ i := by omega
    have hd : decide (3 ≤ i) = true := decide_eq_true hge
    have hlt : ¬ i < 3 := by omega
    have hi3 : 3 + (i - 3) = i := by omega
    simp [hd, hlt, hi, hi3]

/-- Extract `align8Nat` equality from the C0 `(x + 7) & ~7` mask formula. -/
public theorem bv64_align8_eq {x : Nat} (hx : x + 7 < 2 ^ 64) :
    ((BitVec.ofNat 64 x + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) =
      BitVec.ofNat 64 (align8Nat x) := by
  rw [bv64_align8_mask]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : x < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 7 < 2 ^ 64),
    Nat.mod_eq_of_lt hx]
  have hDiv : (x + 7) >>> 3 = (x + 7) / 8 := Nat.shiftRight_eq_div_pow _ 3
  have hMul : ((x + 7) / 8) <<< 3 = ((x + 7) / 8) * 8 := by
    rw [Nat.shiftLeft_eq, show (2 ^ 3 : Nat) = 8 by decide]
  rw [hDiv, hMul]
  have hLt : ((x + 7) / 8) * 8 < 2 ^ 64 := by omega
  have hLt2 : align8Nat x < 2 ^ 64 := by unfold align8Nat; omega
  rw [Nat.mod_eq_of_lt hLt, Nat.mod_eq_of_lt hLt2]
  rfl

end LeanQbe.T.Examples.Cec.Witness.Proofs
