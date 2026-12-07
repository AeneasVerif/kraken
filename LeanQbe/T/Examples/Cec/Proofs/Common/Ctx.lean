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
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# CEC v2 `CecCtx` Memory Bridges & Field Setters (`Cec/Proofs/Common/Ctx.lean`)

Provides:
- `toCecCtx` / `ofCecCtx` round-trip bijection between `CecCtxState` and `Spec.CecCtx`
- `cecCtxMem_eq_At` (`cecCtxMem cx s = Eq ((toCecCtx s).At cx)`) & `bytes`/`bytesMem`/`region`
- `@[simp]` / FrameCalc setter bridges for `(toCecCtx s).set_<field> v`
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

private theorem cecCtx_bytesOf_eq_toBytes (s : CecCtxState) :
    bytesOf (t := i64) s.u64s ++ bytesOf (t := i32) s.u32s = (toCecCtx s).toBytes := by
  have hb8 : i64.bytes = 8 := by decide
  have hb4 : i32.bytes = 4 := by decide
  simp only [CecCtxState.u64s, CecCtxState.u32s, bytesOf, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, FC.RegionBytes.toInt_i64_setWidth, FC.RegionBytes.toInt_i32_setWidth,
    hb8, hb4, CecCtx.toBytes, toCecCtx, List.append_assoc]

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
  rw [FC.RegionBytes.array64_eq_bytes cx s.u64s hu64,
    FC.RegionBytes.array_i32_eq_bytes (cx + 184#64) s.u32s hu32]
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

end LeanQbe.T.Examples.Cec.Proofs.Common
