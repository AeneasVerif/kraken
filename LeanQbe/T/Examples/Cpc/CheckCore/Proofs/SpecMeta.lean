/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.HeaderLemmas
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
import LeanQbe.T.Logic.BvBits
import LeanQbe.T.Logic.FrameCalc.Std.Index64

/-!
# CheckCore Specification Meta-Theorems (`Cpc.CheckCore.Proofs.SpecMeta`)

Keeps `Cpc.CheckCore.Spec/*` 100% theorem-free (`[P-Spec]` pure) by housing all raw record
byte-projection lemmas (`probHdrAt_toBytes`..`stepHdrAt_drop`), `*_xfree` proofs, `*_sigs`,
`*_nodup`, and `has_*` environment lookup theorems in `CheckCore/Proofs/`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.BvBits LeanQbe.T.FC LeanQbe.T.FC.BytesU32
open LeanQbe.T.FC.Index64 LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate

public section

/-! ## 1. Record-View Byte Lemmas -/

theorem probHdrAt_toBytes {in0 : List UInt8} (h : 64 ≤ in0.length) :
    (probHdrAt in0).toBytes = in0.take 64 := by
  unfold probHdrAt; exact CpcProbHdr.toBytes_fromBytes (in0.take 64) (List.length_take_of_le h)

theorem certHdrAt_toBytes {cert : List UInt8} (h : 64 ≤ cert.length) :
    (certHdrAt cert).toBytes = cert.take 64 := by
  unfold certHdrAt; exact CpcCertHdr.toBytes_fromBytes (cert.take 64) (List.length_take_of_le h)

private theorem len_take16_drop {bs : List UInt8} {off : Nat} (h : off + 16 ≤ bs.length) :
    ((bs.drop off).take 16).length = 16 :=
  List.length_take_of_le (List.length_drop ▸ Nat.le_sub_of_add_le' h)

theorem sortRecAt_toBytes {bs : List UInt8} {byteOff : Nat} (h : byteOff + 16 ≤ bs.length) :
    (sortRecAt bs byteOff).toBytes = (bs.drop byteOff).take 16 := by
  unfold sortRecAt; exact CpcSortRec.toBytes_fromBytes _ (len_take16_drop h)

theorem symRecAt_toBytes {bs : List UInt8} {byteOff : Nat} (h : byteOff + 16 ≤ bs.length) :
    (symRecAt bs byteOff).toBytes = (bs.drop byteOff).take 16 := by
  unfold symRecAt; exact CpcSymRec.toBytes_fromBytes _ (len_take16_drop h)

theorem nodeRecAt_toBytes {bs : List UInt8} {byteOff : Nat} (h : byteOff + 16 ≤ bs.length) :
    (nodeRecAt bs byteOff).toBytes = (bs.drop byteOff).take 16 := by
  unfold nodeRecAt; exact CpcNodeRec.toBytes_fromBytes _ (len_take16_drop h)

theorem stepHdrAt_toBytes {bs : List UInt8} {byteOff : Nat} (h : byteOff + 16 ≤ bs.length) :
    (stepHdrAt bs byteOff).toBytes = (bs.drop byteOff).take 16 := by
  unfold stepHdrAt; exact CpcStepHdr.toBytes_fromBytes _ (len_take16_drop h)

theorem sortRecAt_drop {bs : List UInt8} (a b : Nat) :
    sortRecAt (bs.drop a) b = sortRecAt bs (a + b) := by
  unfold sortRecAt; rw [List.drop_drop, Nat.add_comm a b]

theorem symRecAt_drop {bs : List UInt8} (a b : Nat) :
    symRecAt (bs.drop a) b = symRecAt bs (a + b) := by
  unfold symRecAt; rw [List.drop_drop, Nat.add_comm a b]

theorem nodeRecAt_drop {bs : List UInt8} (a b : Nat) :
    nodeRecAt (bs.drop a) b = nodeRecAt bs (a + b) := by
  unfold nodeRecAt; rw [List.drop_drop, Nat.add_comm a b]


/-! ## 2. Base 42-Function `Validate` Spec Meta-Theorems -/

public theorem cpc_list_mem_of_getElem? {α : Type _} :
    ∀ {xs : List α} {i : Nat} {x : α}, xs[i]? = some x → x ∈ xs
  | _ :: _, 0, _, h => (Option.some.inj h) ▸ List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (cpc_list_mem_of_getElem? h)

private theorem sat_has_at_spec {Γ : Env} {tbl : List SpecEntry} (h : Γ.Sat tbl) (i : Nat)
    {e : SpecEntry} (hget : tbl[i]? = some e) (hxf : e.spec.XFree) :
    Γ.Has e.name e.spec :=
  h.has (cpc_list_mem_of_getElem? hget) hxf

theorem specs_sigs : specs.map SpecEntry.sig = cpcValidateMod.fns.map Fn.sig := rfl

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem has_cpc_rd_u8 {Γ : Env} (h : Γ.Sat specs) : Γ.Has "cpc_rd_u8" cpcRdU8Spec :=
  sat_has_at_spec h 0 rfl (by xfree)
theorem has_cpc_rd_u32 {Γ : Env} (h : Γ.Sat specs) : Γ.Has "cpc_rd_u32" cpcRdU32Spec :=
  sat_has_at_spec h 1 rfl (by xfree)
theorem has_cpc_rd_u64 {Γ : Env} (h : Γ.Sat specs) : Γ.Has "cpc_rd_u64" cpcRdU64Spec :=
  sat_has_at_spec h 2 rfl (by xfree)
theorem has_cpc_clear_facts {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_clear_facts" cpcClearFactsSpec :=
  sat_has_at_spec h 3 rfl (by xfree)
theorem has_cpc_zero_u32 {Γ : Env} (h : Γ.Sat specs) : Γ.Has "cpc_zero_u32" cpcZeroU32Spec :=
  sat_has_at_spec h 4 rfl (by xfree)
theorem has_cpc_check_zero_bytes {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_zero_bytes" cpcCheckZeroBytesSpec :=
  sat_has_at_spec h 5 rfl (by xfree)
theorem has_cpc_prob_hdr_ok {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_prob_hdr_ok" cpcProbHdrOkSpec :=
  sat_has_at_spec h 6 rfl (by xfree)
theorem has_cpc_check_step_framing {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_step_framing" cpcCheckStepFramingSpec :=
  sat_has_at_spec h 7 rfl (by xfree)
theorem has_cpc_cert_hdr_ok {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_cert_hdr_ok" cpcCertHdrOkSpec :=
  sat_has_at_spec h 8 rfl (by xfree)
theorem has_cpc_check_one_sort {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_one_sort" cpcCheckOneSortSpec :=
  sat_has_at_spec h 9 rfl (by xfree)
theorem has_cpc_check_sort_table {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_sort_table" cpcCheckSortTableSpec :=
  sat_has_at_spec h 10 rfl (by xfree)
theorem has_cpc_sort_pack {Γ : Env} (h : Γ.Sat specs) : Γ.Has "cpc_sort_pack" cpcSortPackSpec :=
  sat_has_at_spec h 11 rfl (by xfree)
theorem has_cpc_check_pool_lt {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_pool_lt" cpcCheckPoolLtSpec :=
  sat_has_at_spec h 12 rfl (by xfree)
theorem has_cpc_check_one_sym {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_one_sym" cpcCheckOneSymSpec :=
  sat_has_at_spec h 13 rfl (by xfree)
theorem has_cpc_check_sym_table {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_sym_table" cpcCheckSymTableSpec :=
  sat_has_at_spec h 14 rfl (by xfree)
theorem has_cpc_node_addr {Γ : Env} (h : Γ.Sat specs) : Γ.Has "cpc_node_addr" cpcNodeAddrSpec :=
  sat_has_at_spec h 15 rfl (by xfree)
theorem has_cpc_node_spack {Γ : Env} (h : Γ.Sat specs) : Γ.Has "cpc_node_spack" cpcNodeSpackSpec :=
  sat_has_at_spec h 16 rfl (by xfree)
theorem has_cpc_node_nat_lit {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_node_nat_lit" cpcNodeNatLitSpec :=
  sat_has_at_spec h 17 rfl (by xfree)
theorem has_cpc_local_pool_base {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_local_pool_base" cpcLocalPoolBaseSpec :=
  sat_has_at_spec h 18 rfl (by xfree)
theorem has_cpc_op_child_at {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_op_child_at" cpcOpChildAtSpec :=
  sat_has_at_spec h 19 rfl (by xfree)
theorem has_cpc_check_node_lit {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_node_lit" cpcCheckNodeLitSpec :=
  sat_has_at_spec h 20 rfl (by xfree)
theorem has_cpc_check_sym_app_args {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_sym_app_args" cpcCheckSymAppArgsSpec :=
  sat_has_at_spec h 21 rfl (by xfree)
theorem has_cpc_check_node_sym {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_node_sym" cpcCheckNodeSymSpec :=
  sat_has_at_spec h 22 rfl (by xfree)
theorem has_cpc_all_children_spack {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_all_children_spack" cpcAllChildrenSpackSpec :=
  sat_has_at_spec h 23 rfl (by xfree)
theorem has_cpc_sum_bv_children {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_sum_bv_children" cpcSumBvChildrenSpec :=
  sat_has_at_spec h 24 rfl (by xfree)
theorem has_cpc_check_op_core {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_op_core" cpcCheckOpCoreSpec :=
  sat_has_at_spec h 25 rfl (by xfree)
theorem has_cpc_check_op_int {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_op_int" cpcCheckOpIntSpec :=
  sat_has_at_spec h 26 rfl (by xfree)
theorem has_cpc_check_op_bv_simple {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_op_bv_simple" cpcCheckOpBvSimpleSpec :=
  sat_has_at_spec h 27 rfl (by xfree)
theorem has_cpc_check_op_bv_idx {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_op_bv_idx" cpcCheckOpBvIdxSpec :=
  sat_has_at_spec h 28 rfl (by xfree)
theorem has_cpc_check_one_node {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_one_node" cpcCheckOneNodeSpec :=
  sat_has_at_spec h 29 rfl (by xfree)
theorem has_cpc_check_node_table {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_node_table" cpcCheckNodeTableSpec :=
  sat_has_at_spec h 30 rfl (by xfree)
theorem has_cpc_check_bool_ids {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_bool_ids" cpcCheckBoolIdsSpec :=
  sat_has_at_spec h 31 rfl (by xfree)
theorem has_cpc_validate_prob {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_validate_prob" cpcValidateProbSpec :=
  sat_has_at_spec h 32 rfl (by xfree)
theorem has_cpc_validate_cert_core {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_validate_cert_core" cpcValidateCertCoreSpec :=
  sat_has_at_spec h 33 rfl (by xfree)
theorem has_cpc_valid_step_opc {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_valid_step_opc" cpcValidStepOpcSpec :=
  sat_has_at_spec h 35 rfl (by xfree)
theorem has_cpc_is_implies_node {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_is_implies_node" cpcIsImpliesNodeSpec :=
  sat_has_at_spec h 36 rfl (by xfree)
theorem has_cpc_check_step_prems {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_step_prems" cpcCheckStepPremsSpec :=
  sat_has_at_spec h 37 rfl (by xfree)
theorem has_cpc_validate_one_step {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_validate_one_step" cpcValidateOneStepSpec :=
  sat_has_at_spec h 38 rfl (by xfree)
theorem has_cpc_carve_work {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_carve_work" cpcCarveWorkSpec :=
  sat_has_at_spec h 39 rfl (by xfree)
theorem has_cpc_validate_steps {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_validate_steps" cpcValidateStepsSpec :=
  sat_has_at_spec h 40 rfl (by xfree)
theorem has_cpc_validate_dag {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_validate_dag" cpcValidateDagSpec :=
  sat_has_at_spec h 41 rfl (by xfree)

/-! ## 2. Shared BitVec, Branch-Guard, List & Option Lemmas -/

public theorem cpc_bv_ult_true {n : Nat} {a b : BitVec n} (h : a.ult b = true) :
    a.toNat < b.toNat := Nat.blt_eq.mp h
public theorem cpc_bv_ult_false {n : Nat} {a b : BitVec n} (h : a.ult b = false) :
    b.toNat ≤ a.toNat :=
  Nat.le_of_not_lt fun hlt => Bool.noConfusion (h.symm.trans (Nat.blt_eq.mpr hlt))
public theorem cpc_bv_ule_true {n : Nat} {a b : BitVec n} (h : a.ule b = true) :
    a.toNat ≤ b.toNat := Nat.ble_eq.mp h
public theorem cpc_bv_ule_false {n : Nat} {a b : BitVec n} (h : b.ule a = false) :
    a.toNat < b.toNat :=
  Nat.lt_of_not_ge fun hle => Bool.noConfusion (h.symm.trans (Nat.ble_eq.mpr hle))
public theorem cpc_arg_bne_false {n : Nat} {a b : BitVec n}
    (h : (Arg.var ((a != b : Val Ty.bool), ()).fst : Arg Val Ty.bool).val = false) : a = b :=
  bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at h; exact h)
public theorem cpc_arg_beq_true {n : Nat} {a b : BitVec n}
    (h : (Arg.var ((a == b : Val Ty.bool), ()).fst : Arg Val Ty.bool).val = true) : a = b :=
  of_decide_eq_true (by dsimp only [Arg.val] at h; exact h)
public theorem cpc_arg_beq_false {n : Nat} {a b : BitVec n}
    (h : (Arg.var ((a == b : Val Ty.bool), ()).fst : Arg Val Ty.bool).val = false) : a ≠ b :=
  of_decide_eq_false (by dsimp only [Arg.val] at h; exact h)
public theorem cpc_arg_ult_true {n : Nat} {a b : BitVec n}
    (h : (Arg.var ((a.ult b : Val Ty.bool), ()).fst : Arg Val Ty.bool).val = true) :
    a.toNat < b.toNat := cpc_bv_ult_true (by dsimp only [Arg.val] at h; exact h)
public theorem cpc_arg_ult_false {n : Nat} {a b : BitVec n}
    (h : (Arg.var ((a.ult b : Val Ty.bool), ()).fst : Arg Val Ty.bool).val = false) :
    b.toNat ≤ a.toNat := cpc_bv_ult_false (by dsimp only [Arg.val] at h; exact h)
public theorem cpc_arg_ule_true {n : Nat} {a b : BitVec n}
    (h : (Arg.var ((a.ule b : Val Ty.bool), ()).fst : Arg Val Ty.bool).val = true) :
    a.toNat ≤ b.toNat := cpc_bv_ule_true (by dsimp only [Arg.val] at h; exact h)
public theorem cpc_arg_ule_false {n : Nat} {a b : BitVec n}
    (h : (Arg.var ((b.ule a : Val Ty.bool), ()).fst : Arg Val Ty.bool).val = false) :
    a.toNat < b.toNat := cpc_bv_ule_false (by dsimp only [Arg.val] at h; exact h)
public theorem cpc_gen_bv64_of_ult_false {x c : BitVec 64} (h : c.ult x = false) :
    ∃ y : BitVec 64, x = y ∧ y.toNat ≤ c.toNat := ⟨x, rfl, cpc_bv_ult_false h⟩
public theorem cpc_gen_bv64_of_ule_false {x c : BitVec 64} (h : c.ule x = false) :
    ∃ y : BitVec 64, x = y ∧ y.toNat < c.toNat := ⟨x, rfl, cpc_bv_ule_false h⟩

public theorem cpc_bv64_succ_toNat {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

public theorem cpc_bv64_add_small {a b : BitVec 64}
    (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add ha hb) (by decide))]

public theorem cpc_bv64_ofNat_lt {x : Nat} (hx : x < 2 ^ 64) :
    (BitVec.ofNat 64 x).toNat = x :=
  bv_toNat_ofNat_lt hx

public theorem cpc_bv64_eq_ofNat_toNat (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

public theorem cpc_bv64_sub_le_of_ult_false {a b c : BitVec 64}
    (hcb : c.toNat ≤ b.toNat) (h : (b - c).ult a = false) :
    a.toNat ≤ b.toNat - c.toNat := by
  have h1 := cpc_bv_ult_false h
  rwa [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hcb)] at h1

public theorem cpc_bv64_sub1_toNat {x : Val i64} (hx : 0 < x.toNat) :
    (x - (1 : Val i64)).toNat = x.toNat - 1 := by
  change (x - 1#64).toNat = x.toNat - 1
  exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr hx)

public theorem cpc_bv32_succ_toNat {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

public theorem cpc_bv32_succ_val_toNat {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + (1 : Val i32)).toNat = x.toNat + 1 :=
  cpc_bv32_succ_toNat h

public theorem cpc_bv64_sw_add_toNat (a b : BitVec 32) :
    (BitVec.setWidth 64 a + BitVec.setWidth 64 b).toNat = a.toNat + b.toNat := by
  rw [bv64_add_toNat (by
      rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]
      exact Nat.lt_trans (Nat.add_lt_add a.isLt b.isLt) (by decide)),
    bv32_setWidth64_toNat, bv32_setWidth64_toNat]

public theorem cpc_bv64_sw_add_c_toNat (a : BitVec 32) {c : Nat} (hc : c < 2 ^ 32) :
    (BitVec.setWidth 64 a + BitVec.ofNat 64 c).toNat = a.toNat + c := by
  rw [BitVec.toNat_add, bv32_setWidth64_toNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans hc (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add a.isLt hc) (by decide))]

public theorem cpc_bv64_sw_add1_toNat (a : BitVec 32) :
    (BitVec.setWidth 64 a + (1 : Val i64)).toNat = a.toNat + 1 :=
  cpc_bv64_sw_add_c_toNat a (c := 1) (by decide)

public theorem cpc_bv64_sw_add1_add_toNat (a b : BitVec 32) :
    ((BitVec.setWidth 64 a + (1 : Val i64)) + BitVec.setWidth 64 b).toNat =
      a.toNat + 1 + b.toNat := by
  rw [bv64_add_toNat (by
      rw [cpc_bv64_sw_add1_toNat, bv32_setWidth64_toNat]
      exact Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right a.isLt 1) b.isLt) (by decide)),
    cpc_bv64_sw_add1_toNat, bv32_setWidth64_toNat]

public theorem cpc_bv32_idx_shl4_eq (idx : BitVec 32) :
    BitVec.setWidth 64 idx <<< (4 : Nat) = BitVec.ofNat 64 (16 * idx.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have h16 : 16 * idx.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left idx.isLt (by decide)) (by decide)
  rw [BitVec.toNat_shiftLeft, bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mul_comm idx.toNat 16, Nat.mod_eq_of_lt h16]

public theorem cpc_bv64_shl1_toNat {s : BitVec 64} (hs : 2 * s.toNat < 2 ^ 64) :
    (s <<< (1 : Val i64)).toNat = 2 * s.toNat := by
  change (s <<< 1#64).toNat = _
  rw [BitVec.shiftLeft_eq', show (1#64 : BitVec 64).toNat = 1 from rfl,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm s.toNat 2, Nat.mod_eq_of_lt hs]

public theorem cpc_bv64_shl2_one_add {v : Val i64} (hv : 4 * (1 + v.toNat) < 2 ^ 64) :
    (((1 : Val i64) + v) <<< (OfNat.ofNat 2 : Nat)).toNat = 4 * (1 + v.toNat) := by
  change ((1#64 + v) <<< (2 : Nat)).toNat = _
  have h1 : 1 + v.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) hv
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt h1, Nat.mul_comm (1 + v.toNat) 4, Nat.mod_eq_of_lt hv]

public theorem cpc_bv64_mul4_eq_ofNat {x : BitVec 64} (hx : 4 * x.toNat < 2 ^ 64) :
    x * (4 : Val i64) = BitVec.ofNat 64 (4 * x.toNat) := by
  change x * 4#64 = _; apply BitVec.eq_of_toNat_eq
  rw [bv64_mul4_toNat_of_lt hx, bv64_ofNat_toNat_of_lt hx]

public theorem cpc_bv64_mul8_eq_ofNat {x : BitVec 64} (hx : 8 * x.toNat < 2 ^ 64) :
    x * (8 : Val i64) = BitVec.ofNat 64 (8 * x.toNat) := by
  change x * 8#64 = _; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
    Nat.mul_comm, Nat.mod_eq_of_lt hx, bv64_ofNat_toNat_of_lt hx]

public theorem cpc_bv64_or_shl32_toNat {a b : BitVec 64}
    (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    (a ||| (b <<< 32)).toNat = a.toNat + 2 ^ 32 * b.toNat := by
  have hand : (a &&& (b <<< 32)) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
    by_cases h32 : i < 32
    · rw [decide_eq_true h32, Bool.not_true, Bool.and_false, Bool.false_and, Bool.and_false]
    · have ha0 : a.getLsbD i = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h32)))
      rw [ha0, Bool.false_and]
  have hbm : 2 ^ 32 * b.toNat < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hb (by decide)) (by decide)
  have hsum : a.toNat + 2 ^ 32 * b.toNat < 2 ^ 64 := by
    have h1 := Nat.add_lt_add_right ha (2 ^ 32 * b.toNat)
    rw [show 2 ^ 32 + 2 ^ 32 * b.toNat = 2 ^ 32 * (b.toNat + 1) from by
      rw [Nat.mul_succ, Nat.add_comm]] at h1
    exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.mul_le_mul_left (2 ^ 32) hb) (by decide))
  rw [(BitVec.add_eq_or_of_and_eq_zero _ _ hand).symm, BitVec.toNat_add,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm b.toNat (2 ^ 32),
    Nat.mod_eq_of_lt hbm, Nat.mod_eq_of_lt hsum]

public theorem cpc_lin_const_unpack {x : BitVec 64} (hx : x.toNat < 0x20000000000000) :
    ((1#64 ||| (x <<< 1#64)) >>> 1#64).toNat = x.toNat := by
  suffices h : ((1#64 ||| (x <<< 1#64)) >>> 1#64) = x from congrArg BitVec.toNat h
  apply BitVec.eq_of_getLsbD_eq; intro i _
  rw [BitVec.ushiftRight_eq', BitVec.shiftLeft_eq']
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    show (1#64 : BitVec 64).toNat = 1 from rfl]
  have h1 : (1#64 : BitVec 64).getLsbD (1 + i) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right 1 i)))
  rw [h1, Bool.false_or]
  by_cases h63 : 1 + i < 64
  · rw [decide_eq_true h63, Bool.true_and,
      decide_eq_false (Nat.not_lt.mpr (Nat.le_add_right 1 i)), Bool.not_false,
      Bool.true_and, Nat.add_sub_cancel_left]
  · have hx63 : x.toNat < 2 ^ 63 := Nat.lt_trans hx (by decide)
    have hge63 : 63 ≤ i := Nat.le_of_not_lt fun hlt => h63 (Nat.add_lt_add_left hlt 1)
    have hx0 : x.getLsbD i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx63 (Nat.pow_le_pow_right (by decide) hge63))
    rw [decide_eq_false h63, Bool.false_and, Bool.false_and, hx0]

public theorem cpc_list_getD_set_self {α : Type _} (xs : List α) {i : Nat} (v d : α)
    (hi : i < xs.length) : (xs.set i v).getD i d = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hi, Option.getD_some]

public theorem cpc_list_getD_set_ne {α : Type _} (xs : List α) {i j : Nat} (v d : α)
    (hne : i ≠ j) : (xs.set i v).getD j d = xs.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

public theorem cpc_getD_set_eq {α : Type _} {xs : List α} {i : Nat} {v d : α}
    (hi : i < xs.length) : (xs.set i v).getD i d = v :=
  cpc_list_getD_set_self xs v d hi

public theorem cpc_getD_set_ne {α : Type _} {xs : List α} {i j : Nat} {v d : α}
    (hne : j ≠ i) : (xs.set i v).getD j d = xs.getD j d :=
  cpc_list_getD_set_ne xs v d (Ne.symm hne)

public theorem cpc_list_getD_map {α β : Type _} (f : α → β) (l : List α) (i : Nat) (d : α) :
    (l.map f).getD i (f d) = f (l.getD i d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[i]? <;> rfl

public theorem cpc_list_map_set {α β : Type _} (f : α → β) (l : List α) (i : Nat) (x : α) :
    (l.set i x).map f = (l.map f).set i (f x) := by
  induction l generalizing i with
  | nil => rfl
  | cons _ _ ih => cases i with | zero => rfl | succ _ => exact congrArg (List.cons _) (ih _)

public theorem cpc_list_take_set_self {α : Type _} (stk : List α) {sp : Nat} (a : α)
    (hsp : sp < stk.length) : (stk.set sp a).take (sp + 1) = stk.take sp ++ [a] := by
  have hlenSp : (stk.take sp).length = sp := List.length_take_of_le (Nat.le_of_lt hsp)
  have hlen1 : ((stk.set sp a).take (sp + 1)).length = sp + 1 :=
    List.length_take_of_le (by rw [List.length_set]; exact hsp)
  apply List.ext_getElem
  · rw [hlen1, List.length_append, hlenSp, List.length_singleton]
  · intro i hi1 _
    rw [hlen1] at hi1; rw [List.getElem_take]
    by_cases hlt : i < sp
    · rw [List.getElem_set_ne (Nat.ne_of_gt hlt),
        List.getElem_append_left (hlenSp.symm ▸ hlt), List.getElem_take]
    · obtain rfl : i = sp := Nat.le_antisymm (Nat.le_of_lt_succ hi1) (Nat.le_of_not_lt hlt)
      rw [List.getElem_set_self, List.getElem_append_right (Nat.le_of_eq hlenSp)]
      simp only [hlenSp, Nat.sub_self, List.getElem_singleton]

public theorem cpc_list_take_set_pair {α : Type _} (stk : List α) {sp : Nat} (a b : α)
    (hsp : sp + 1 < stk.length) :
    ((stk.set sp a).set (sp + 1) b).take (sp + 2) = stk.take sp ++ [a, b] := by
  rw [cpc_list_take_set_self (stk.set sp a) b (by rw [List.length_set]; exact hsp),
    cpc_list_take_set_self stk a (Nat.lt_of_succ_lt hsp), List.append_assoc]; rfl

public theorem cpc_stackVals_pop {α : Type _} (f : BitVec 32 → α) (stk : List (BitVec 32))
    {sp : Nat} (hsp : sp < stk.length) :
    ((stk.take (sp + 1)).map f).reverse = f (stk[sp]'hsp) :: ((stk.take sp).map f).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem hsp, Option.toList_some,
    List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
    List.singleton_append]

public theorem cpc_list_drop_add_left {α : Type _} {a b : List α} {k m : Nat} (ha : a.length = k) :
    (a ++ b).drop (k + m) = b.drop m := by
  rw [← List.drop_drop, List.drop_left' ha]

public theorem cpc_bool_ite_some_inv {α : Type _} {b : Bool} {x y : α}
    (h : (if b then some x else none) = some y) : b = true ∧ x = y := by
  cases b with | false => cases h | true => exact ⟨rfl, Option.some.inj h⟩

public theorem cpc_bool_ite_none_inv {α : Type _} {b : Bool} {x : Option α} {y : α}
    (h : (if b then none else x) = some y) : b = false ∧ x = some y := by
  cases b with | true => cases h | false => exact ⟨rfl, h⟩

public theorem cpc_ite_else_none_inv {P : Prop} [Decidable P] {α : Type _}
    {x : Option α} {y : α} (h : (if P then x else none) = some y) : P ∧ x = some y := by
  by_cases hp : P
  · rw [ite_eq_left hp] at h; exact ⟨hp, h⟩
  · rw [ite_eq_right hp] at h; cases h


end

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs
