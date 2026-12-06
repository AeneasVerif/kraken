/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Core
public import LeanQbe.T.Examples.Cec.Spec.HdrRecord
public import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Cells
import LeanQbe.T.Logic.C0StepAttr
meta import LeanQbe.T.Logic.C0StepAttr
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# CEC v2 `CecCtx` Memory Bridges & Field Accessors (`Cec/Proofs/Common/Ctx.lean`)

Provides:
- `toCecCtx` / `ofCecCtx` round-trip bijection between `CecCtxState` and `Spec.CecCtx`
- `cecCtxMem_eq_At` (`cecCtxMem cx s = Eq ((toCecCtx s).At cx)`) & `bytes`/`bytesMem`/`region`
- `@[simp]` / FrameCalc setter bridges for `(toCecCtx s).set_<field> v`
- `@[c0_load]` / `@[c0_store]` accessors for all `37` `CecCtxState` fields (`23` `u64` + `14` `u32`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.Common

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec

/-! ## `CecCtxState` ↔ `Spec.CecCtx` Bijection -/

/-- Convert logical `CecCtxState` to the C0 byte-record view `Spec.CecCtx`. -/
@[expose] public def toCecCtx (s : CecCtxState) : CecCtx :=
  { work_base := s.work_base, work_end := s.work_end, prob_ptr := s.prob_ptr,
    pos_ptr := s.pos_ptr, prob_end := s.prob_end, hints_ptr := s.hints_ptr,
    hints_pos := s.hints_pos, hints_end := s.hints_end, orig_aig := s.orig_aig,
    new_aig := s.new_aig, subst := s.subst, ht := s.ht, out_pairs := s.out_pairs,
    node_to_local := s.node_to_local, local_to_node := s.local_to_node,
    cone_buf := s.cone_buf, lits_buf := s.lits_buf, dimacs_buf := s.dimacs_buf,
    sub_work := s.sub_work, kissat_hdr := s.kissat_hdr, vm_ctx := s.vm_ctx,
    wasm_fuel := s.wasm_fuel, sat_fuel := s.sat_fuel,
    n_pi := s.n_pi, n_gates := s.n_gates, orig_len := s.orig_len, n_out := s.n_out,
    n_ops := s.n_ops, cur := s.cur, new_len := s.new_len, new_cap := s.new_cap,
    ht_cap := s.ht_cap, dimacs_cap := s.dimacs_cap, kitten_ok := s.kitten_ok,
    kitten_max_v := s.kitten_max_v, out_ok := s.out_ok, cex_found := s.cex_found }

/-- Convert byte-record view `Spec.CecCtx` back to `CecCtxState`. -/
@[expose] public def ofCecCtx (r : CecCtx) : CecCtxState :=
  { work_base := r.work_base, work_end := r.work_end, prob_ptr := r.prob_ptr,
    pos_ptr := r.pos_ptr, prob_end := r.prob_end, hints_ptr := r.hints_ptr,
    hints_pos := r.hints_pos, hints_end := r.hints_end, orig_aig := r.orig_aig,
    new_aig := r.new_aig, subst := r.subst, ht := r.ht, out_pairs := r.out_pairs,
    node_to_local := r.node_to_local, local_to_node := r.local_to_node,
    cone_buf := r.cone_buf, lits_buf := r.lits_buf, dimacs_buf := r.dimacs_buf,
    sub_work := r.sub_work, kissat_hdr := r.kissat_hdr, vm_ctx := r.vm_ctx,
    wasm_fuel := r.wasm_fuel, sat_fuel := r.sat_fuel,
    n_pi := r.n_pi, n_gates := r.n_gates, orig_len := r.orig_len, n_out := r.n_out,
    n_ops := r.n_ops, cur := r.cur, new_len := r.new_len, new_cap := r.new_cap,
    ht_cap := r.ht_cap, dimacs_cap := r.dimacs_cap, kitten_ok := r.kitten_ok,
    kitten_max_v := r.kitten_max_v, out_ok := r.out_ok, cex_found := r.cex_found }

@[simp] public theorem ofCecCtx_toCecCtx (s : CecCtxState) : ofCecCtx (toCecCtx s) = s := by
  cases s; rfl

@[simp] public theorem toCecCtx_ofCecCtx (r : CecCtx) : toCecCtx (ofCecCtx r) = r := by
  cases r; rfl

@[simp] public theorem cecCtxState_u64s_len (s : CecCtxState) : s.u64s.length = 23 := rfl
@[simp] public theorem cecCtxState_u32s_len (s : CecCtxState) : s.u32s.length = 14 := rfl

@[simp] public theorem toCecCtx_toBytes_len (s : CecCtxState) :
    (toCecCtx s).toBytes.length = cecCtxBytesNat :=
  CecCtx.toBytes_length (toCecCtx s)

/-! ## `cecCtxMem` ↔ `CecCtx.At` ↔ `bytes` ↔ `bytesMem` ↔ `region` -/

private theorem array64_eq_bytes (a : BitVec 64) (xs : List (BitVec 64))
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

private theorem array_i32_eq_bytes (a : BitVec 64) (xs : List (BitVec 32))
    (hfit : 4 * xs.length ≤ 2 ^ 64) :
    array (t := i32) a xs = bytes a (bytesOf (t := i32) xs) := by
  have hb4 : i32.bytes = 4 := by decide
  funext m; apply propext; constructor
  · intro hm; exact (array_eq_bytesOf (t := i32) a xs (hb4 ▸ hfit) hm).symm
  · intro hm; rw [← hm]; exact array_bytes (t := i32) a xs (hb4 ▸ hfit)

private theorem toInt_i64_setWidth (x : BitVec 64) :
    ((toBits i64 x).setWidth (8 * i64.bytes)).toInt = x.toInt := by
  rfl

private theorem toInt_i32_setWidth (x : BitVec 32) :
    ((toBits i32 x).setWidth (8 * i32.bytes)).toInt = x.toInt := by
  rfl

private theorem cecCtx_bytesOf_eq_toBytes (s : CecCtxState) :
    bytesOf (t := i64) s.u64s ++ bytesOf (t := i32) s.u32s = (toCecCtx s).toBytes := by
  have hb8 : i64.bytes = 8 := by decide
  have hb4 : i32.bytes = 4 := by decide
  simp only [CecCtxState.u64s, CecCtxState.u32s, bytesOf, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, toInt_i64_setWidth, toInt_i32_setWidth, hb8, hb4, CecCtx.toBytes, toCecCtx,
    List.append_assoc]

public theorem cecCtxMem_eq_At (cx : BitVec 64) (s : CecCtxState) :
    cecCtxMem cx s = Eq ((toCecCtx s).At cx) := by
  have hu64 : 8 * s.u64s.length ≤ 2 ^ 64 := by simp
  have hu32 : 4 * s.u32s.length ≤ 2 ^ 64 := by simp
  have hb8 : i64.bytes = 8 := by decide
  have hb4 : i32.bytes = 4 := by decide
  have hl1 : (bytesOf (t := i64) s.u64s).length = 184 := by
    rw [bytesOf_length, hb8, cecCtxState_u64s_len]
  have hl2 : (bytesOf (t := i32) s.u32s).length = 56 := by
    rw [bytesOf_length, hb4, cecCtxState_u32s_len]
  have h184 : (184#64 : BitVec 64) = BitVec.ofNat 64 (bytesOf (t := i64) s.u64s).length := by
    rw [hl1]
  unfold cecCtxMem
  rw [array64_eq_bytes cx s.u64s hu64, array_i32_eq_bytes (cx + 184#64) s.u32s hu32]
  rw [← bytesMem_eq_bytes cx _ (by omega), ← bytesMem_eq_bytes (cx + 184#64) _ (by omega)]
  rw [h184, ← bytesMem_append]
  rw [bytesMem_eq_bytes cx _ (by simp [hl1, hl2])]
  rw [cecCtx_bytesOf_eq_toBytes s]
  rfl

public theorem cecCtxMem_iff_At (cx : BitVec 64) (s : CecCtxState) (m : Mem 64) :
    cecCtxMem cx s m ↔ (toCecCtx s).At cx = m := by
  rw [cecCtxMem_eq_At]

public theorem cecCtxMem_eq_bytes (cx : BitVec 64) (s : CecCtxState) :
    cecCtxMem cx s = bytes cx (toCecCtx s).toBytes :=
  cecCtxMem_eq_At cx s

public theorem cecCtxMem_to_bytes {cx : BitVec 64} {s : CecCtxState} {m : Mem 64}
    (hm : cecCtxMem cx s m) : bytes cx (toCecCtx s).toBytes m :=
  (congrFun (cecCtxMem_eq_bytes cx s) m).mp hm

public theorem bytes_to_cecCtxMem {cx : BitVec 64} {s : CecCtxState} {m : Mem 64}
    (hm : bytes cx (toCecCtx s).toBytes m) : cecCtxMem cx s m :=
  (congrFun (cecCtxMem_eq_bytes cx s) m).mpr hm

public theorem cecCtxMem_to_bytesMem {cx : BitVec 64} {s : CecCtxState} {m : Mem 64}
    (hm : cecCtxMem cx s m) : bytesMem cx (toCecCtx s).toBytes m :=
  bytes_to_bytesMem (by simp [cecCtxBytesNat]) (cecCtxMem_to_bytes hm)

public theorem bytesMem_to_cecCtxMem_of_toBytes {cx : BitVec 64} {s : CecCtxState} {m : Mem 64}
    (hm : bytesMem cx (toCecCtx s).toBytes m) : cecCtxMem cx s m :=
  bytes_to_cecCtxMem (bytesMem_to_bytes (by simp [cecCtxBytesNat]) hm)

public theorem cecCtxMem_to_region {cx : BitVec 64} {s : CecCtxState} {m : Mem 64}
    (hm : cecCtxMem cx s m) : region cx cecCtxBytesNat m := by
  rw [← toCecCtx_toBytes_len s]
  exact bytes_to_region (cecCtxMem_to_bytes hm)

public theorem region_to_cecCtxMem {cx : BitVec 64} {m : Mem 64} (hm : region cx 240 m) :
    ∃ s : CecCtxState, cecCtxMem cx s m :=
  let ⟨r, hr⟩ := CecCtx.of_region hm
  ⟨ofCecCtx r, by rwa [cecCtxMem_eq_bytes, toCecCtx_ofCecCtx]⟩

public theorem region_to_cecCtxMem_frame {cx : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region cx 240 ⋆ R) m) : ∃ s : CecCtxState, (cecCtxMem cx s ⋆ R) m := by
  obtain ⟨r, hr⟩ := CecCtx.of_region_frame hm
  refine ⟨ofCecCtx r, ?_⟩
  rwa [cecCtxMem_eq_bytes, toCecCtx_ofCecCtx]

public theorem bytesMem_to_cecCtxMem {cx : BitVec 64} {bs : List UInt8}
    (hlen : bs.length = 240) {m : Mem 64} (hm : bytesMem cx bs m) :
    ∃ s : CecCtxState, cecCtxMem cx s m :=
  region_to_cecCtxMem (bytesMem_to_region_len hlen (by omega) hm)

public theorem bytesMem_to_cecCtxMem_frame {cx : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} (hlen : bs.length = 240) {m : Mem 64} (hm : (bytesMem cx bs ⋆ R) m) :
    ∃ s : CecCtxState, (cecCtxMem cx s ⋆ R) m :=
  region_to_cecCtxMem_frame (sep_mono (fun _ => bytesMem_to_region_len hlen (by omega)) hm)

/-! ## `Spec.CecCtx` ↔ `CecCtxState` Field Setter Lemmas -/

@[simp] public theorem toCecCtx_set_work_base (s : CecCtxState) (v : BitVec 64) :
    (toCecCtx s).set_work_base v = toCecCtx { s with work_base := v } := rfl
@[simp] public theorem toCecCtx_set_work_end (s : CecCtxState) (v : BitVec 64) :
    (toCecCtx s).set_work_end v = toCecCtx { s with work_end := v } := rfl
@[simp] public theorem toCecCtx_set_prob_ptr (s : CecCtxState) (v : BitVec 64) :
    (toCecCtx s).set_prob_ptr v = toCecCtx { s with prob_ptr := v } := rfl
@[simp] public theorem toCecCtx_set_pos_ptr (s : CecCtxState) (v : BitVec 64) :
    (toCecCtx s).set_pos_ptr v = toCecCtx { s with pos_ptr := v } := rfl
@[simp] public theorem toCecCtx_set_prob_end (s : CecCtxState) (v : BitVec 64) :
    (toCecCtx s).set_prob_end v = toCecCtx { s with prob_end := v } := rfl
@[simp] public theorem toCecCtx_set_hints_ptr (s : CecCtxState) (v : BitVec 64) :
    (toCecCtx s).set_hints_ptr v = toCecCtx { s with hints_ptr := v } := rfl
@[simp] public theorem toCecCtx_set_hints_pos (s : CecCtxState) (v : BitVec 64) :
    (toCecCtx s).set_hints_pos v = toCecCtx { s with hints_pos := v } := rfl
@[simp] public theorem toCecCtx_set_hints_end (s : CecCtxState) (v : BitVec 64) :
    (toCecCtx s).set_hints_end v = toCecCtx { s with hints_end := v } := rfl
@[simp] public theorem toCecCtx_set_orig_aig (s : CecCtxState) (v : BitVec 64) :
    (toCecCtx s).set_orig_aig v = toCecCtx { s with orig_aig := v } := rfl
@[simp] public theorem toCecCtx_set_new_aig (s : CecCtxState) (v : BitVec 64) :
    (toCecCtx s).set_new_aig v = toCecCtx { s with new_aig := v } := rfl
@[simp] public theorem toCecCtx_set_subst (s : CecCtxState) (v : BitVec 64) :
    (toCecCtx s).set_subst v = toCecCtx { s with subst := v } := rfl
@[simp] public theorem toCecCtx_set_ht (s : CecCtxState) (v : BitVec 64) :
    (toCecCtx s).set_ht v = toCecCtx { s with ht := v } := rfl
@[simp] public theorem toCecCtx_set_out_pairs (s : CecCtxState) (v : BitVec 64) :
    (toCecCtx s).set_out_pairs v = toCecCtx { s with out_pairs := v } := rfl
@[simp] public theorem toCecCtx_set_node_to_local (s : CecCtxState) (v : BitVec 64) :
    (toCecCtx s).set_node_to_local v = toCecCtx { s with node_to_local := v } := rfl
@[simp] public theorem toCecCtx_set_local_to_node (s : CecCtxState) (v : BitVec 64) :
    (toCecCtx s).set_local_to_node v = toCecCtx { s with local_to_node := v } := rfl
@[simp] public theorem toCecCtx_set_cone_buf (s : CecCtxState) (v : BitVec 64) :
    (toCecCtx s).set_cone_buf v = toCecCtx { s with cone_buf := v } := rfl
@[simp] public theorem toCecCtx_set_lits_buf (s : CecCtxState) (v : BitVec 64) :
    (toCecCtx s).set_lits_buf v = toCecCtx { s with lits_buf := v } := rfl
@[simp] public theorem toCecCtx_set_dimacs_buf (s : CecCtxState) (v : BitVec 64) :
    (toCecCtx s).set_dimacs_buf v = toCecCtx { s with dimacs_buf := v } := rfl
@[simp] public theorem toCecCtx_set_sub_work (s : CecCtxState) (v : BitVec 64) :
    (toCecCtx s).set_sub_work v = toCecCtx { s with sub_work := v } := rfl
@[simp] public theorem toCecCtx_set_kissat_hdr (s : CecCtxState) (v : BitVec 64) :
    (toCecCtx s).set_kissat_hdr v = toCecCtx { s with kissat_hdr := v } := rfl
@[simp] public theorem toCecCtx_set_vm_ctx (s : CecCtxState) (v : BitVec 64) :
    (toCecCtx s).set_vm_ctx v = toCecCtx { s with vm_ctx := v } := rfl
@[simp] public theorem toCecCtx_set_wasm_fuel (s : CecCtxState) (v : BitVec 64) :
    (toCecCtx s).set_wasm_fuel v = toCecCtx { s with wasm_fuel := v } := rfl
@[simp] public theorem toCecCtx_set_sat_fuel (s : CecCtxState) (v : BitVec 64) :
    (toCecCtx s).set_sat_fuel v = toCecCtx { s with sat_fuel := v } := rfl
@[simp] public theorem toCecCtx_set_n_pi (s : CecCtxState) (v : BitVec 32) :
    (toCecCtx s).set_n_pi v = toCecCtx { s with n_pi := v } := rfl
@[simp] public theorem toCecCtx_set_n_gates (s : CecCtxState) (v : BitVec 32) :
    (toCecCtx s).set_n_gates v = toCecCtx { s with n_gates := v } := rfl
@[simp] public theorem toCecCtx_set_orig_len (s : CecCtxState) (v : BitVec 32) :
    (toCecCtx s).set_orig_len v = toCecCtx { s with orig_len := v } := rfl
@[simp] public theorem toCecCtx_set_n_out (s : CecCtxState) (v : BitVec 32) :
    (toCecCtx s).set_n_out v = toCecCtx { s with n_out := v } := rfl
@[simp] public theorem toCecCtx_set_n_ops (s : CecCtxState) (v : BitVec 32) :
    (toCecCtx s).set_n_ops v = toCecCtx { s with n_ops := v } := rfl
@[simp] public theorem toCecCtx_set_cur (s : CecCtxState) (v : BitVec 32) :
    (toCecCtx s).set_cur v = toCecCtx { s with cur := v } := rfl
@[simp] public theorem toCecCtx_set_new_len (s : CecCtxState) (v : BitVec 32) :
    (toCecCtx s).set_new_len v = toCecCtx { s with new_len := v } := rfl
@[simp] public theorem toCecCtx_set_new_cap (s : CecCtxState) (v : BitVec 32) :
    (toCecCtx s).set_new_cap v = toCecCtx { s with new_cap := v } := rfl
@[simp] public theorem toCecCtx_set_ht_cap (s : CecCtxState) (v : BitVec 32) :
    (toCecCtx s).set_ht_cap v = toCecCtx { s with ht_cap := v } := rfl
@[simp] public theorem toCecCtx_set_dimacs_cap (s : CecCtxState) (v : BitVec 32) :
    (toCecCtx s).set_dimacs_cap v = toCecCtx { s with dimacs_cap := v } := rfl
@[simp] public theorem toCecCtx_set_kitten_ok (s : CecCtxState) (v : BitVec 32) :
    (toCecCtx s).set_kitten_ok v = toCecCtx { s with kitten_ok := v } := rfl
@[simp] public theorem toCecCtx_set_kitten_max_v (s : CecCtxState) (v : BitVec 32) :
    (toCecCtx s).set_kitten_max_v v = toCecCtx { s with kitten_max_v := v } := rfl
@[simp] public theorem toCecCtx_set_out_ok (s : CecCtxState) (v : BitVec 32) :
    (toCecCtx s).set_out_ok v = toCecCtx { s with out_ok := v } := rfl
@[simp] public theorem toCecCtx_set_cex_found (s : CecCtxState) (v : BitVec 32) :
    (toCecCtx s).set_cex_found v = toCecCtx { s with cex_found := v } := rfl

/-! ## `@[c0_load]` / `@[c0_store]` Accessors for `CecCtxState` -/

section CecCtxAccessors

variable {cx : BitVec 64} {s : CecCtxState} {R : Mem 64 → Prop} {m : Mem 64}

private theorem load_cec_u64 (i : Nat) (hi : i < 23) (off : BitVec 64)
    (hoff : off = BitVec.ofNat 64 (8 * i)) (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + off) = some (s.u64s[i]'(by rw [cecCtxState_u64s_len]; exact hi)) := by
  unfold cecCtxMem at hm
  rw [sep_assoc] at hm
  exact hoff ▸ loadVal_array64 (by rw [cecCtxState_u64s_len]; exact hi) hm

private theorem load_cec_u32 (i : Nat) (hi : i < 14) (off : BitVec 64)
    (hoff : off = BitVec.ofNat 64 (184 + 4 * i)) (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + off) = some (s.u32s[i]'(by rw [cecCtxState_u32s_len]; exact hi)) := by
  have hb4 : i32.bytes = 4 := by decide
  unfold cecCtxMem at hm
  rw [sep_comm (array64 cx s.u64s), sep_assoc] at hm
  have hL := loadVal_array (t := i32) (by decide) (by rw [cecCtxState_u32s_len]; exact hi) hm
  rw [hb4, ptr_add_ofNat_assoc, ← hoff] at hL
  exact hL

private theorem store_cec_u64 (i : Nat) (hi : i < 23) (off : BitVec 64)
    (hoff : off = BitVec.ofNat 64 (8 * i)) (hm : (cecCtxMem cx s ⋆ R) m)
    (v : BitVec 64) (s' : CecCtxState)
    (hs' : s'.u64s = s.u64s.set i v) (hs32 : s'.u32s = s.u32s) :
    storeOk m i64 (cx + off) ∧ (cecCtxMem cx s' ⋆ R) (storeMem m i64 (cx + off) v) := by
  unfold cecCtxMem at hm ⊢
  rw [sep_assoc] at hm
  obtain ⟨hok, hm'⟩ := store_array64 v (by rw [cecCtxState_u64s_len]; exact hi) hm
  refine ⟨hoff ▸ hok, ?_⟩
  rw [hs', hs32, sep_assoc]
  exact hoff ▸ hm'

private theorem store_cec_u32 (i : Nat) (hi : i < 14) (off : BitVec 64)
    (hoff : off = BitVec.ofNat 64 (184 + 4 * i)) (hm : (cecCtxMem cx s ⋆ R) m)
    (v : BitVec 32) (s' : CecCtxState)
    (hs64 : s'.u64s = s.u64s) (hs' : s'.u32s = s.u32s.set i v) :
    storeOk m i32 (cx + off) ∧ (cecCtxMem cx s' ⋆ R) (storeMem m i32 (cx + off) v) := by
  have hb4 : i32.bytes = 4 := by decide
  unfold cecCtxMem at hm ⊢
  rw [sep_comm (array64 cx s.u64s), sep_assoc] at hm
  obtain ⟨hok, hm'⟩ :=
    store_array (t := i32) v (by decide) (by rw [cecCtxState_u32s_len]; exact hi) hm
  have hp : cx + 184#64 + BitVec.ofNat 64 (i32.bytes * i) = cx + off := by
    rw [hb4, ptr_add_ofNat_assoc, ← hoff]
  rw [hp] at hok hm'
  refine ⟨hok, ?_⟩
  rw [hs64, hs', sep_comm (array64 cx s.u64s), sep_assoc]
  exact hm'

@[c0_load] public theorem load_cec_work_base (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i64 cx = some s.work_base := by
  have h := load_cec_u64 0 (by decide) 0 rfl hm
  rwa [show cx + 0 = cx from BitVec.add_zero cx] at h
@[c0_load] public theorem load_cec_work_base_off0 (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 0) = some s.work_base := load_cec_u64 0 (by decide) 0 rfl hm
@[c0_load] public theorem load_cec_work_end (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 8) = some s.work_end := load_cec_u64 1 (by decide) 8 rfl hm
@[c0_load] public theorem load_cec_prob_ptr (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 16) = some s.prob_ptr := load_cec_u64 2 (by decide) 16 rfl hm
@[c0_load] public theorem load_cec_pos_ptr (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 24) = some s.pos_ptr := load_cec_u64 3 (by decide) 24 rfl hm
@[c0_load] public theorem load_cec_prob_end (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 32) = some s.prob_end := load_cec_u64 4 (by decide) 32 rfl hm
@[c0_load] public theorem load_cec_hints_ptr (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 40) = some s.hints_ptr := load_cec_u64 5 (by decide) 40 rfl hm
@[c0_load] public theorem load_cec_hints_pos (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 48) = some s.hints_pos := load_cec_u64 6 (by decide) 48 rfl hm
@[c0_load] public theorem load_cec_hints_end (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 56) = some s.hints_end := load_cec_u64 7 (by decide) 56 rfl hm
@[c0_load] public theorem load_cec_orig_aig (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 64) = some s.orig_aig := load_cec_u64 8 (by decide) 64 rfl hm
@[c0_load] public theorem load_cec_new_aig (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 72) = some s.new_aig := load_cec_u64 9 (by decide) 72 rfl hm
@[c0_load] public theorem load_cec_subst (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 80) = some s.subst := load_cec_u64 10 (by decide) 80 rfl hm
@[c0_load] public theorem load_cec_ht (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 88) = some s.ht := load_cec_u64 11 (by decide) 88 rfl hm
@[c0_load] public theorem load_cec_out_pairs (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 96) = some s.out_pairs := load_cec_u64 12 (by decide) 96 rfl hm
@[c0_load] public theorem load_cec_node_to_local (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 104) = some s.node_to_local := load_cec_u64 13 (by decide) 104 rfl hm
@[c0_load] public theorem load_cec_local_to_node (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 112) = some s.local_to_node := load_cec_u64 14 (by decide) 112 rfl hm
@[c0_load] public theorem load_cec_cone_buf (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 120) = some s.cone_buf := load_cec_u64 15 (by decide) 120 rfl hm
@[c0_load] public theorem load_cec_lits_buf (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 128) = some s.lits_buf := load_cec_u64 16 (by decide) 128 rfl hm
@[c0_load] public theorem load_cec_dimacs_buf (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 136) = some s.dimacs_buf := load_cec_u64 17 (by decide) 136 rfl hm
@[c0_load] public theorem load_cec_sub_work (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 144) = some s.sub_work := load_cec_u64 18 (by decide) 144 rfl hm
@[c0_load] public theorem load_cec_kissat_hdr (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 152) = some s.kissat_hdr := load_cec_u64 19 (by decide) 152 rfl hm
@[c0_load] public theorem load_cec_vm_ctx (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 160) = some s.vm_ctx := load_cec_u64 20 (by decide) 160 rfl hm
@[c0_load] public theorem load_cec_wasm_fuel (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 168) = some s.wasm_fuel := load_cec_u64 21 (by decide) 168 rfl hm
@[c0_load] public theorem load_cec_sat_fuel (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i64 (cx + 176) = some s.sat_fuel := load_cec_u64 22 (by decide) 176 rfl hm
@[c0_load] public theorem load_cec_n_pi (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 184) = some s.n_pi := load_cec_u32 0 (by decide) 184 rfl hm
@[c0_load] public theorem load_cec_n_gates (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 188) = some s.n_gates := load_cec_u32 1 (by decide) 188 rfl hm
@[c0_load] public theorem load_cec_orig_len (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 192) = some s.orig_len := load_cec_u32 2 (by decide) 192 rfl hm
@[c0_load] public theorem load_cec_n_out (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 196) = some s.n_out := load_cec_u32 3 (by decide) 196 rfl hm
@[c0_load] public theorem load_cec_n_ops (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 200) = some s.n_ops := load_cec_u32 4 (by decide) 200 rfl hm
@[c0_load] public theorem load_cec_cur (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 204) = some s.cur := load_cec_u32 5 (by decide) 204 rfl hm
@[c0_load] public theorem load_cec_new_len (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 208) = some s.new_len := load_cec_u32 6 (by decide) 208 rfl hm
@[c0_load] public theorem load_cec_new_cap (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 212) = some s.new_cap := load_cec_u32 7 (by decide) 212 rfl hm
@[c0_load] public theorem load_cec_ht_cap (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 216) = some s.ht_cap := load_cec_u32 8 (by decide) 216 rfl hm
@[c0_load] public theorem load_cec_dimacs_cap (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 220) = some s.dimacs_cap := load_cec_u32 9 (by decide) 220 rfl hm
@[c0_load] public theorem load_cec_kitten_ok (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 224) = some s.kitten_ok := load_cec_u32 10 (by decide) 224 rfl hm
@[c0_load] public theorem load_cec_kitten_max_v (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 228) = some s.kitten_max_v := load_cec_u32 11 (by decide) 228 rfl hm
@[c0_load] public theorem load_cec_out_ok (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 232) = some s.out_ok := load_cec_u32 12 (by decide) 232 rfl hm
@[c0_load] public theorem load_cec_cex_found (hm : (cecCtxMem cx s ⋆ R) m) :
    loadVal m i32 (cx + 236) = some s.cex_found := load_cec_u32 13 (by decide) 236 rfl hm

@[c0_store] public theorem store_cec_work_base (v : BitVec 64) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i64 cx ∧
      (cecCtxMem cx { s with work_base := v } ⋆ R) (storeMem m i64 cx v) := by
  have h := store_cec_u64 0 (by decide) 0 rfl hm v { s with work_base := v } rfl rfl
  rwa [show cx + 0 = cx from BitVec.add_zero cx] at h
@[c0_store] public theorem store_cec_work_base_off0 (v : BitVec 64)
    (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 0) ∧
      (cecCtxMem cx { s with work_base := v } ⋆ R) (storeMem m i64 (cx + 0) v) :=
  store_cec_u64 0 (by decide) 0 rfl hm v { s with work_base := v } rfl rfl
@[c0_store] public theorem store_cec_work_end (v : BitVec 64) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 8) ∧
      (cecCtxMem cx { s with work_end := v } ⋆ R) (storeMem m i64 (cx + 8) v) :=
  store_cec_u64 1 (by decide) 8 rfl hm v { s with work_end := v } rfl rfl
@[c0_store] public theorem store_cec_prob_ptr (v : BitVec 64) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 16) ∧
      (cecCtxMem cx { s with prob_ptr := v } ⋆ R) (storeMem m i64 (cx + 16) v) :=
  store_cec_u64 2 (by decide) 16 rfl hm v { s with prob_ptr := v } rfl rfl
@[c0_store] public theorem store_cec_pos_ptr (v : BitVec 64) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 24) ∧
      (cecCtxMem cx { s with pos_ptr := v } ⋆ R) (storeMem m i64 (cx + 24) v) :=
  store_cec_u64 3 (by decide) 24 rfl hm v { s with pos_ptr := v } rfl rfl
@[c0_store] public theorem store_cec_prob_end (v : BitVec 64) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 32) ∧
      (cecCtxMem cx { s with prob_end := v } ⋆ R) (storeMem m i64 (cx + 32) v) :=
  store_cec_u64 4 (by decide) 32 rfl hm v { s with prob_end := v } rfl rfl
@[c0_store] public theorem store_cec_hints_ptr (v : BitVec 64) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 40) ∧
      (cecCtxMem cx { s with hints_ptr := v } ⋆ R) (storeMem m i64 (cx + 40) v) :=
  store_cec_u64 5 (by decide) 40 rfl hm v { s with hints_ptr := v } rfl rfl
@[c0_store] public theorem store_cec_hints_pos (v : BitVec 64) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 48) ∧
      (cecCtxMem cx { s with hints_pos := v } ⋆ R) (storeMem m i64 (cx + 48) v) :=
  store_cec_u64 6 (by decide) 48 rfl hm v { s with hints_pos := v } rfl rfl
@[c0_store] public theorem store_cec_hints_end (v : BitVec 64) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 56) ∧
      (cecCtxMem cx { s with hints_end := v } ⋆ R) (storeMem m i64 (cx + 56) v) :=
  store_cec_u64 7 (by decide) 56 rfl hm v { s with hints_end := v } rfl rfl
@[c0_store] public theorem store_cec_orig_aig (v : BitVec 64) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 64) ∧
      (cecCtxMem cx { s with orig_aig := v } ⋆ R) (storeMem m i64 (cx + 64) v) :=
  store_cec_u64 8 (by decide) 64 rfl hm v { s with orig_aig := v } rfl rfl
@[c0_store] public theorem store_cec_new_aig (v : BitVec 64) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 72) ∧
      (cecCtxMem cx { s with new_aig := v } ⋆ R) (storeMem m i64 (cx + 72) v) :=
  store_cec_u64 9 (by decide) 72 rfl hm v { s with new_aig := v } rfl rfl
@[c0_store] public theorem store_cec_subst (v : BitVec 64) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 80) ∧
      (cecCtxMem cx { s with subst := v } ⋆ R) (storeMem m i64 (cx + 80) v) :=
  store_cec_u64 10 (by decide) 80 rfl hm v { s with subst := v } rfl rfl
@[c0_store] public theorem store_cec_ht (v : BitVec 64) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 88) ∧
      (cecCtxMem cx { s with ht := v } ⋆ R) (storeMem m i64 (cx + 88) v) :=
  store_cec_u64 11 (by decide) 88 rfl hm v { s with ht := v } rfl rfl
@[c0_store] public theorem store_cec_out_pairs (v : BitVec 64) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 96) ∧
      (cecCtxMem cx { s with out_pairs := v } ⋆ R) (storeMem m i64 (cx + 96) v) :=
  store_cec_u64 12 (by decide) 96 rfl hm v { s with out_pairs := v } rfl rfl
@[c0_store] public theorem store_cec_node_to_local (v : BitVec 64)
    (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 104) ∧
      (cecCtxMem cx { s with node_to_local := v } ⋆ R) (storeMem m i64 (cx + 104) v) :=
  store_cec_u64 13 (by decide) 104 rfl hm v { s with node_to_local := v } rfl rfl
@[c0_store] public theorem store_cec_local_to_node (v : BitVec 64)
    (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 112) ∧
      (cecCtxMem cx { s with local_to_node := v } ⋆ R) (storeMem m i64 (cx + 112) v) :=
  store_cec_u64 14 (by decide) 112 rfl hm v { s with local_to_node := v } rfl rfl
@[c0_store] public theorem store_cec_cone_buf (v : BitVec 64) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 120) ∧
      (cecCtxMem cx { s with cone_buf := v } ⋆ R) (storeMem m i64 (cx + 120) v) :=
  store_cec_u64 15 (by decide) 120 rfl hm v { s with cone_buf := v } rfl rfl
@[c0_store] public theorem store_cec_lits_buf (v : BitVec 64) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 128) ∧
      (cecCtxMem cx { s with lits_buf := v } ⋆ R) (storeMem m i64 (cx + 128) v) :=
  store_cec_u64 16 (by decide) 128 rfl hm v { s with lits_buf := v } rfl rfl
@[c0_store] public theorem store_cec_dimacs_buf (v : BitVec 64) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 136) ∧
      (cecCtxMem cx { s with dimacs_buf := v } ⋆ R) (storeMem m i64 (cx + 136) v) :=
  store_cec_u64 17 (by decide) 136 rfl hm v { s with dimacs_buf := v } rfl rfl
@[c0_store] public theorem store_cec_sub_work (v : BitVec 64) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 144) ∧
      (cecCtxMem cx { s with sub_work := v } ⋆ R) (storeMem m i64 (cx + 144) v) :=
  store_cec_u64 18 (by decide) 144 rfl hm v { s with sub_work := v } rfl rfl
@[c0_store] public theorem store_cec_kissat_hdr (v : BitVec 64) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 152) ∧
      (cecCtxMem cx { s with kissat_hdr := v } ⋆ R) (storeMem m i64 (cx + 152) v) :=
  store_cec_u64 19 (by decide) 152 rfl hm v { s with kissat_hdr := v } rfl rfl
@[c0_store] public theorem store_cec_vm_ctx (v : BitVec 64) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 160) ∧
      (cecCtxMem cx { s with vm_ctx := v } ⋆ R) (storeMem m i64 (cx + 160) v) :=
  store_cec_u64 20 (by decide) 160 rfl hm v { s with vm_ctx := v } rfl rfl
@[c0_store] public theorem store_cec_wasm_fuel (v : BitVec 64) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 168) ∧
      (cecCtxMem cx { s with wasm_fuel := v } ⋆ R) (storeMem m i64 (cx + 168) v) :=
  store_cec_u64 21 (by decide) 168 rfl hm v { s with wasm_fuel := v } rfl rfl
@[c0_store] public theorem store_cec_sat_fuel (v : BitVec 64) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i64 (cx + 176) ∧
      (cecCtxMem cx { s with sat_fuel := v } ⋆ R) (storeMem m i64 (cx + 176) v) :=
  store_cec_u64 22 (by decide) 176 rfl hm v { s with sat_fuel := v } rfl rfl
@[c0_store] public theorem store_cec_n_pi (v : BitVec 32) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 184) ∧
      (cecCtxMem cx { s with n_pi := v } ⋆ R) (storeMem m i32 (cx + 184) v) :=
  store_cec_u32 0 (by decide) 184 rfl hm v { s with n_pi := v } rfl rfl
@[c0_store] public theorem store_cec_n_gates (v : BitVec 32) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 188) ∧
      (cecCtxMem cx { s with n_gates := v } ⋆ R) (storeMem m i32 (cx + 188) v) :=
  store_cec_u32 1 (by decide) 188 rfl hm v { s with n_gates := v } rfl rfl
@[c0_store] public theorem store_cec_orig_len (v : BitVec 32) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 192) ∧
      (cecCtxMem cx { s with orig_len := v } ⋆ R) (storeMem m i32 (cx + 192) v) :=
  store_cec_u32 2 (by decide) 192 rfl hm v { s with orig_len := v } rfl rfl
@[c0_store] public theorem store_cec_n_out (v : BitVec 32) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 196) ∧
      (cecCtxMem cx { s with n_out := v } ⋆ R) (storeMem m i32 (cx + 196) v) :=
  store_cec_u32 3 (by decide) 196 rfl hm v { s with n_out := v } rfl rfl
@[c0_store] public theorem store_cec_n_ops (v : BitVec 32) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 200) ∧
      (cecCtxMem cx { s with n_ops := v } ⋆ R) (storeMem m i32 (cx + 200) v) :=
  store_cec_u32 4 (by decide) 200 rfl hm v { s with n_ops := v } rfl rfl
@[c0_store] public theorem store_cec_cur (v : BitVec 32) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 204) ∧
      (cecCtxMem cx { s with cur := v } ⋆ R) (storeMem m i32 (cx + 204) v) :=
  store_cec_u32 5 (by decide) 204 rfl hm v { s with cur := v } rfl rfl
@[c0_store] public theorem store_cec_new_len (v : BitVec 32) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 208) ∧
      (cecCtxMem cx { s with new_len := v } ⋆ R) (storeMem m i32 (cx + 208) v) :=
  store_cec_u32 6 (by decide) 208 rfl hm v { s with new_len := v } rfl rfl
@[c0_store] public theorem store_cec_new_cap (v : BitVec 32) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 212) ∧
      (cecCtxMem cx { s with new_cap := v } ⋆ R) (storeMem m i32 (cx + 212) v) :=
  store_cec_u32 7 (by decide) 212 rfl hm v { s with new_cap := v } rfl rfl
@[c0_store] public theorem store_cec_ht_cap (v : BitVec 32) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 216) ∧
      (cecCtxMem cx { s with ht_cap := v } ⋆ R) (storeMem m i32 (cx + 216) v) :=
  store_cec_u32 8 (by decide) 216 rfl hm v { s with ht_cap := v } rfl rfl
@[c0_store] public theorem store_cec_dimacs_cap (v : BitVec 32) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 220) ∧
      (cecCtxMem cx { s with dimacs_cap := v } ⋆ R) (storeMem m i32 (cx + 220) v) :=
  store_cec_u32 9 (by decide) 220 rfl hm v { s with dimacs_cap := v } rfl rfl
@[c0_store] public theorem store_cec_kitten_ok (v : BitVec 32) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 224) ∧
      (cecCtxMem cx { s with kitten_ok := v } ⋆ R) (storeMem m i32 (cx + 224) v) :=
  store_cec_u32 10 (by decide) 224 rfl hm v { s with kitten_ok := v } rfl rfl
@[c0_store] public theorem store_cec_kitten_max_v (v : BitVec 32)
    (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 228) ∧
      (cecCtxMem cx { s with kitten_max_v := v } ⋆ R) (storeMem m i32 (cx + 228) v) :=
  store_cec_u32 11 (by decide) 228 rfl hm v { s with kitten_max_v := v } rfl rfl
@[c0_store] public theorem store_cec_out_ok (v : BitVec 32) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 232) ∧
      (cecCtxMem cx { s with out_ok := v } ⋆ R) (storeMem m i32 (cx + 232) v) :=
  store_cec_u32 12 (by decide) 232 rfl hm v { s with out_ok := v } rfl rfl
@[c0_store] public theorem store_cec_cex_found (v : BitVec 32) (hm : (cecCtxMem cx s ⋆ R) m) :
    storeOk m i32 (cx + 236) ∧
      (cecCtxMem cx { s with cex_found := v } ⋆ R) (storeMem m i32 (cx + 236) v) :=
  store_cec_u32 13 (by decide) 236 rfl hm v { s with cex_found := v } rfl rfl

end CecCtxAccessors

public scoped macro "cec_call" h:term : tactic =>
  `(tactic| refine LeanQbe.T.wp_call_of_spec _ _ ($h _ _ _ _ ?_) <;>
    try simp only [
      LeanQbe.T.op1_eq_mk, LeanQbe.T.op2_eq_mk, LeanQbe.T.op3_eq_mk,
      LeanQbe.T.wp_let_copy_eq, LeanQbe.T.wp_let_add_eq, LeanQbe.T.wp_let_sub_eq,
      LeanQbe.T.wp_let_mul_eq, LeanQbe.T.wp_let_neg_eq, LeanQbe.T.wp_let_and_eq,
      LeanQbe.T.wp_let_or_eq, LeanQbe.T.wp_let_xor_eq, LeanQbe.T.wp_let_not_eq,
      LeanQbe.T.wp_let_ternlog_eq, LeanQbe.T.wp_let_shl_eq, LeanQbe.T.wp_let_lshr_eq,
      LeanQbe.T.wp_let_ashr_eq, LeanQbe.T.wp_let_rotl_eq, LeanQbe.T.wp_let_rotr_eq,
      LeanQbe.T.wp_let_fshl_eq, LeanQbe.T.wp_let_fshr_eq, LeanQbe.T.wp_let_bswap_eq,
      LeanQbe.T.wp_let_clz_eq, LeanQbe.T.wp_let_cls_eq, LeanQbe.T.wp_let_rbit_eq,
      LeanQbe.T.wp_let_ctz_eq, LeanQbe.T.wp_let_popcnt_eq, LeanQbe.T.wp_let_cmp_eq,
      LeanQbe.T.wp_let_select_eq, LeanQbe.T.wp_let_blend_eq, LeanQbe.T.wp_let_zext_eq,
      LeanQbe.T.wp_let_sext_eq, LeanQbe.T.wp_let_trunc_eq, LeanQbe.T.wp_let_ofBool_eq,
      LeanQbe.T.wp_let_udiv0_eq, LeanQbe.T.wp_let_sdiv0_eq, LeanQbe.T.wp_let_mkpair_eq,
      LeanQbe.T.wp_let_unpair_eq, LeanQbe.T.wp_let_bitcast_eq,
      LeanQbe.T.wp_let_shufd_eq, LeanQbe.T.wp_let_shufb_eq, LeanQbe.T.wp_let_alignr_eq,
      LeanQbe.T.wp_let_blendw_eq, LeanQbe.T.wp_let_sha256rnds2_eq,
      LeanQbe.T.wp_let_sha256msg1_eq, LeanQbe.T.wp_let_sha256msg2_eq,
      LeanQbe.T.wp_let_prefetch_eq,
      LeanQbe.T.wp_let_fneg_eq, LeanQbe.T.wp_let_fabs_eq, LeanQbe.T.wp_let_fcmp_eq,
      LeanQbe.T.wp_let_uitofp_eq, LeanQbe.T.wp_let_sitofp_eq,
      LeanQbe.T.wp_let_addc_eq, LeanQbe.T.wp_let_subb_eq, LeanQbe.T.wp_let_umulw_eq,
      LeanQbe.T.wp_let_smulw_eq, LeanQbe.T.wp_let_fadd_eq, LeanQbe.T.wp_let_fsub_eq,
      LeanQbe.T.wp_let_fmul_eq, LeanQbe.T.wp_let_fdiv_eq, LeanQbe.T.wp_let_ffma_eq,
      LeanQbe.T.wp_let_fsqrt_eq, LeanQbe.T.wp_let_fptoui_eq, LeanQbe.T.wp_let_fptosi_eq,
      LeanQbe.T.wp_let_fcvt_eq,
      LeanQbe.T.wp_jump, LeanQbe.T.wp_ret, LeanQbe.T.wp_exit,
      LeanQbe.T.OpCode.eq, LeanQbe.T.OpCode.ne, LeanQbe.T.OpCode.ult, LeanQbe.T.OpCode.ule,
      LeanQbe.T.OpCode.ugt, LeanQbe.T.OpCode.uge, LeanQbe.T.OpCode.slt, LeanQbe.T.OpCode.sle,
      LeanQbe.T.OpCode.sgt, LeanQbe.T.OpCode.sge,
      LeanQbe.T.vals_nil, LeanQbe.T.vals_cons, LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm,
      LeanQbe.T.Blocks.get_here, LeanQbe.T.Blocks.get_there,
      LeanQbe.T.Ty.hasFloat_vec, LeanQbe.T.Ty.hasFloat, LeanQbe.T.Ty.isFloatTree,
      LeanQbe.T.Ty.bswapOk_vec, LeanQbe.T.Ty.bswapOk,
      LeanQbe.T.evalBits_eq_beq, LeanQbe.T.evalBits_ne_bne,
      LeanQbe.T.evalBits_ult_eq, LeanQbe.T.evalBits_ule_eq, LeanQbe.T.evalBits_ugt_eq,
      LeanQbe.T.evalBits_uge_eq, LeanQbe.T.evalBits_slt_eq, LeanQbe.T.evalBits_sle_eq,
      LeanQbe.T.evalBits_sgt_eq, LeanQbe.T.evalBits_sge_eq,
      LeanQbe.T.evalBool_eq_beq, LeanQbe.T.evalBool_ne_bne,
      LeanQbe.T.evalBool_ult_eq, LeanQbe.T.evalBool_ule_eq, LeanQbe.T.evalBool_ugt_eq,
      LeanQbe.T.evalBool_uge_eq, LeanQbe.T.evalBool_slt_eq, LeanQbe.T.evalBool_sle_eq,
      LeanQbe.T.evalBool_sgt_eq, LeanQbe.T.evalBool_sge_eq,
      LeanQbe.T.lift1, LeanQbe.T.lift2, LeanQbe.T.lift3, LeanQbe.T.liftCmp, LeanQbe.T.blendV,
      LeanQbe.T.liftFCmp, LeanQbe.T.shl_three,
      cast_eq, ite_self, Bool.false_or, Bool.or_false, Bool.true_and, Bool.and_true,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
      true_and, and_true, false_implies, true_implies, Option.some.injEq, exists_eq_left',
      decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne, ne_eq,
      Bool.not_eq_true, beq_eq_false_iff_ne, bne_eq_false_iff_eq, beq_self_eq_true,
      BitVec.reduceSignExtend, BitVec.reduceSetWidth, BitVec.reduceAdd, BitVec.reduceMul,
      BitVec.reduceToNat, Nat.reduceMod, Nat.reduceDiv, Nat.reduceLeDiff])

end LeanQbe.T.Examples.Cec.Proofs.Common
