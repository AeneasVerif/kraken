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
import Init.Omega

/-!
# CheckCore Specification Meta-Theorems (`Cpc.CheckCore.Proofs.SpecMeta`)

Keeps `Cpc.CheckCore.Spec/*` 100% theorem-free (`[P-Spec]` pure) by housing all raw record
byte-projection lemmas (`probHdrAt_toBytes`..`stepHdrAt_drop`), `*_xfree` proofs, `*_sigs`,
`*_nodup`, and `has_*` environment lookup theorems in `CheckCore/Proofs/`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate

public section

/-! ## 1. Record-View Byte Lemmas -/

theorem probHdrAt_toBytes {in0 : List UInt8} (h : 64 ≤ in0.length) :
    (probHdrAt in0).toBytes = in0.take 64 := by
  unfold probHdrAt
  exact CpcProbHdr.toBytes_fromBytes (in0.take 64) (List.length_take_of_le h)

theorem certHdrAt_toBytes {cert : List UInt8} (h : 64 ≤ cert.length) :
    (certHdrAt cert).toBytes = cert.take 64 := by
  unfold certHdrAt
  exact CpcCertHdr.toBytes_fromBytes (cert.take 64) (List.length_take_of_le h)

theorem sortRecAt_toBytes {bs : List UInt8} {byteOff : Nat} (h : byteOff + 16 ≤ bs.length) :
    (sortRecAt bs byteOff).toBytes = (bs.drop byteOff).take 16 := by
  unfold sortRecAt
  exact CpcSortRec.toBytes_fromBytes _ (List.length_take_of_le (by simp; omega))

theorem symRecAt_toBytes {bs : List UInt8} {byteOff : Nat} (h : byteOff + 16 ≤ bs.length) :
    (symRecAt bs byteOff).toBytes = (bs.drop byteOff).take 16 := by
  unfold symRecAt
  exact CpcSymRec.toBytes_fromBytes _ (List.length_take_of_le (by simp; omega))

theorem nodeRecAt_toBytes {bs : List UInt8} {byteOff : Nat} (h : byteOff + 16 ≤ bs.length) :
    (nodeRecAt bs byteOff).toBytes = (bs.drop byteOff).take 16 := by
  unfold nodeRecAt
  exact CpcNodeRec.toBytes_fromBytes _ (List.length_take_of_le (by simp; omega))

theorem stepHdrAt_toBytes {bs : List UInt8} {byteOff : Nat} (h : byteOff + 16 ≤ bs.length) :
    (stepHdrAt bs byteOff).toBytes = (bs.drop byteOff).take 16 := by
  unfold stepHdrAt
  exact CpcStepHdr.toBytes_fromBytes _ (List.length_take_of_le (by simp; omega))

theorem sortRecAt_drop {bs : List UInt8} (a b : Nat) :
    sortRecAt (bs.drop a) b = sortRecAt bs (a + b) := by
  unfold sortRecAt
  rw [List.drop_drop, Nat.add_comm a b]

theorem symRecAt_drop {bs : List UInt8} (a b : Nat) :
    symRecAt (bs.drop a) b = symRecAt bs (a + b) := by
  unfold symRecAt
  rw [List.drop_drop, Nat.add_comm a b]

theorem nodeRecAt_drop {bs : List UInt8} (a b : Nat) :
    nodeRecAt (bs.drop a) b = nodeRecAt bs (a + b) := by
  unfold nodeRecAt
  rw [List.drop_drop, Nat.add_comm a b]

theorem stepHdrAt_drop {bs : List UInt8} (a b : Nat) :
    stepHdrAt (bs.drop a) b = stepHdrAt bs (a + b) := by
  unfold stepHdrAt
  rw [List.drop_drop, Nat.add_comm a b]


/-! ## 2. Base 42-Function `Validate` Spec Meta-Theorems -/

theorem cpcRdU8Spec_xfree : cpcRdU8Spec.XFree := by xfree
theorem cpcRdU32Spec_xfree : cpcRdU32Spec.XFree := by xfree
theorem cpcRdU64Spec_xfree : cpcRdU64Spec.XFree := by xfree
theorem cpcClearFactsSpec_xfree : cpcClearFactsSpec.XFree := by xfree
theorem cpcZeroU32Spec_xfree : cpcZeroU32Spec.XFree := by xfree
theorem cpcCheckZeroBytesSpec_xfree : cpcCheckZeroBytesSpec.XFree := by xfree
theorem cpcProbHdrOkSpec_xfree : cpcProbHdrOkSpec.XFree := by xfree
theorem cpcCheckStepFramingSpec_xfree : cpcCheckStepFramingSpec.XFree := by xfree
theorem cpcCertHdrOkSpec_xfree : cpcCertHdrOkSpec.XFree := by xfree
theorem cpcCheckOneSortSpec_xfree : cpcCheckOneSortSpec.XFree := by xfree
theorem cpcCheckSortTableSpec_xfree : cpcCheckSortTableSpec.XFree := by xfree
theorem cpcSortPackSpec_xfree : cpcSortPackSpec.XFree := by xfree
theorem cpcCheckPoolLtSpec_xfree : cpcCheckPoolLtSpec.XFree := by xfree
theorem cpcCheckOneSymSpec_xfree : cpcCheckOneSymSpec.XFree := by xfree
theorem cpcCheckSymTableSpec_xfree : cpcCheckSymTableSpec.XFree := by xfree
theorem cpcNodeAddrSpec_xfree : cpcNodeAddrSpec.XFree := by xfree
theorem cpcNodeSpackSpec_xfree : cpcNodeSpackSpec.XFree := by xfree
theorem cpcNodeNatLitSpec_xfree : cpcNodeNatLitSpec.XFree := by xfree
theorem cpcLocalPoolBaseSpec_xfree : cpcLocalPoolBaseSpec.XFree := by xfree
theorem cpcOpChildAtSpec_xfree : cpcOpChildAtSpec.XFree := by xfree
theorem cpcCheckNodeLitSpec_xfree : cpcCheckNodeLitSpec.XFree := by xfree
theorem cpcCheckSymAppArgsSpec_xfree : cpcCheckSymAppArgsSpec.XFree := by xfree
theorem cpcCheckNodeSymSpec_xfree : cpcCheckNodeSymSpec.XFree := by xfree
theorem cpcAllChildrenSpackSpec_xfree : cpcAllChildrenSpackSpec.XFree := by xfree
theorem cpcSumBvChildrenSpec_xfree : cpcSumBvChildrenSpec.XFree := by xfree
theorem cpcCheckOpCoreSpec_xfree : cpcCheckOpCoreSpec.XFree := by xfree
theorem cpcCheckOpIntSpec_xfree : cpcCheckOpIntSpec.XFree := by xfree
theorem cpcCheckOpBvSimpleSpec_xfree : cpcCheckOpBvSimpleSpec.XFree := by xfree
theorem cpcCheckOpBvIdxSpec_xfree : cpcCheckOpBvIdxSpec.XFree := by xfree
theorem cpcCheckOneNodeSpec_xfree : cpcCheckOneNodeSpec.XFree := by xfree
theorem cpcCheckNodeTableSpec_xfree : cpcCheckNodeTableSpec.XFree := by xfree
theorem cpcCheckBoolIdsSpec_xfree : cpcCheckBoolIdsSpec.XFree := by xfree
theorem cpcValidateProbSpec_xfree : cpcValidateProbSpec.XFree := by xfree
theorem cpcValidateCertCoreSpec_xfree : cpcValidateCertCoreSpec.XFree := by xfree
theorem cpcValidateCertSpec_xfree : cpcValidateCertSpec.XFree := by xfree
theorem cpcValidStepOpcSpec_xfree : cpcValidStepOpcSpec.XFree := by xfree
theorem cpcIsImpliesNodeSpec_xfree : cpcIsImpliesNodeSpec.XFree := by xfree
theorem cpcCheckStepPremsSpec_xfree : cpcCheckStepPremsSpec.XFree := by xfree
theorem cpcValidateOneStepSpec_xfree : cpcValidateOneStepSpec.XFree := by xfree
theorem cpcCarveWorkSpec_xfree : cpcCarveWorkSpec.XFree := by xfree
theorem cpcValidateStepsSpec_xfree : cpcValidateStepsSpec.XFree := by xfree
theorem cpcValidateDagSpec_xfree : cpcValidateDagSpec.XFree := by xfree


theorem specs_sigs : specs.map SpecEntry.sig = cpcValidateMod.fns.map Fn.sig := rfl

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem has_cpc_rd_u8 {Γ : Env} (h : Γ.Sat specs) : Γ.Has "cpc_rd_u8" cpcRdU8Spec :=
  h.has (e := ⟨"cpc_rd_u8", [i64, i64], [i32], cpcRdU8Spec, true⟩)
    (by simp [specs]) cpcRdU8Spec_xfree

theorem has_cpc_rd_u32 {Γ : Env} (h : Γ.Sat specs) : Γ.Has "cpc_rd_u32" cpcRdU32Spec :=
  h.has (e := ⟨"cpc_rd_u32", [i64, i64], [i32], cpcRdU32Spec, true⟩)
    (by simp [specs]) cpcRdU32Spec_xfree

theorem has_cpc_rd_u64 {Γ : Env} (h : Γ.Sat specs) : Γ.Has "cpc_rd_u64" cpcRdU64Spec :=
  h.has (e := ⟨"cpc_rd_u64", [i64, i64], [i64], cpcRdU64Spec, true⟩)
    (by simp [specs]) cpcRdU64Spec_xfree

theorem has_cpc_clear_facts {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_clear_facts" cpcClearFactsSpec :=
  h.has (e := ⟨"cpc_clear_facts", [i64, i32, i32], [], cpcClearFactsSpec, true⟩)
    (by simp [specs]) cpcClearFactsSpec_xfree

theorem has_cpc_zero_u32 {Γ : Env} (h : Γ.Sat specs) : Γ.Has "cpc_zero_u32" cpcZeroU32Spec :=
  h.has (e := ⟨"cpc_zero_u32", [i64, i32], [], cpcZeroU32Spec, true⟩)
    (by simp [specs]) cpcZeroU32Spec_xfree

theorem has_cpc_check_zero_bytes {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_zero_bytes" cpcCheckZeroBytesSpec :=
  h.has (e := ⟨"cpc_check_zero_bytes", [i64, i64, i64], [i64], cpcCheckZeroBytesSpec, true⟩)
    (by simp [specs]) cpcCheckZeroBytesSpec_xfree

theorem has_cpc_prob_hdr_ok {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_prob_hdr_ok" cpcProbHdrOkSpec :=
  h.has (e := ⟨"cpc_prob_hdr_ok", [i64, i64], [i64], cpcProbHdrOkSpec, true⟩)
    (by simp [specs]) cpcProbHdrOkSpec_xfree

theorem has_cpc_check_step_framing {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_step_framing" cpcCheckStepFramingSpec :=
  h.has (e := ⟨"cpc_check_step_framing", [i64, i32, i32], [i64], cpcCheckStepFramingSpec, true⟩)
    (by simp [specs]) cpcCheckStepFramingSpec_xfree

theorem has_cpc_cert_hdr_ok {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_cert_hdr_ok" cpcCertHdrOkSpec :=
  h.has (e := ⟨"cpc_cert_hdr_ok", [i64, i64], [i64], cpcCertHdrOkSpec, true⟩)
    (by simp [specs]) cpcCertHdrOkSpec_xfree

theorem has_cpc_check_one_sort {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_one_sort" cpcCheckOneSortSpec :=
  h.has (e := ⟨"cpc_check_one_sort", [i64, i32, i32], [i64], cpcCheckOneSortSpec, true⟩)
    (by simp [specs]) cpcCheckOneSortSpec_xfree

theorem has_cpc_check_sort_table {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_sort_table" cpcCheckSortTableSpec :=
  h.has (e := ⟨"cpc_check_sort_table", [i64, i32, i32], [i64], cpcCheckSortTableSpec, true⟩)
    (by simp [specs]) cpcCheckSortTableSpec_xfree

theorem has_cpc_sort_pack {Γ : Env} (h : Γ.Sat specs) : Γ.Has "cpc_sort_pack" cpcSortPackSpec :=
  h.has (e := ⟨"cpc_sort_pack", [i64, i64, i32, i32], [i64], cpcSortPackSpec, true⟩)
    (by simp [specs]) cpcSortPackSpec_xfree

theorem has_cpc_check_pool_lt {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_pool_lt" cpcCheckPoolLtSpec :=
  h.has (e := ⟨"cpc_check_pool_lt", [i64, i32, i32, i32], [i64], cpcCheckPoolLtSpec, true⟩)
    (by simp [specs]) cpcCheckPoolLtSpec_xfree

theorem has_cpc_check_one_sym {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_one_sym" cpcCheckOneSymSpec :=
  h.has (e := ⟨"cpc_check_one_sym", [i64, i32, i32, i32, i64, i32], [i64],
    cpcCheckOneSymSpec, true⟩) (by simp [specs]) cpcCheckOneSymSpec_xfree

theorem has_cpc_check_sym_table {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_sym_table" cpcCheckSymTableSpec :=
  h.has (e := ⟨"cpc_check_sym_table", [i64, i32, i32, i32, i64, i32], [i64],
    cpcCheckSymTableSpec, true⟩) (by simp [specs]) cpcCheckSymTableSpec_xfree

theorem has_cpc_node_addr {Γ : Env} (h : Γ.Sat specs) : Γ.Has "cpc_node_addr" cpcNodeAddrSpec :=
  h.has (e := ⟨"cpc_node_addr", [i64, i64, i32], [i64], cpcNodeAddrSpec, true⟩)
    (by simp [specs]) cpcNodeAddrSpec_xfree

theorem has_cpc_node_spack {Γ : Env} (h : Γ.Sat specs) : Γ.Has "cpc_node_spack" cpcNodeSpackSpec :=
  h.has (e := ⟨"cpc_node_spack", [i64, i64, i32], [i64], cpcNodeSpackSpec, true⟩)
    (by simp [specs]) cpcNodeSpackSpec_xfree

theorem has_cpc_node_nat_lit {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_node_nat_lit" cpcNodeNatLitSpec :=
  h.has (e := ⟨"cpc_node_nat_lit", [i64, i64, i32], [i64], cpcNodeNatLitSpec, true⟩)
    (by simp [specs]) cpcNodeNatLitSpec_xfree

theorem has_cpc_local_pool_base {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_local_pool_base" cpcLocalPoolBaseSpec :=
  h.has (e := ⟨"cpc_local_pool_base", [i64, i64, i32], [i64], cpcLocalPoolBaseSpec, true⟩)
    (by simp [specs]) cpcLocalPoolBaseSpec_xfree

theorem has_cpc_op_child_at {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_op_child_at" cpcOpChildAtSpec :=
  h.has (e := ⟨"cpc_op_child_at", [i64, i32, i32, i32, i32], [i32], cpcOpChildAtSpec, true⟩)
    (by simp [specs]) cpcOpChildAtSpec_xfree

theorem has_cpc_check_node_lit {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_node_lit" cpcCheckNodeLitSpec :=
  h.has (e := ⟨"cpc_check_node_lit", [i64, i32, i32, i64, i32, i32], [i64],
    cpcCheckNodeLitSpec, true⟩) (by simp [specs]) cpcCheckNodeLitSpec_xfree

theorem has_cpc_check_sym_app_args {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_sym_app_args" cpcCheckSymAppArgsSpec :=
  h.has (e := ⟨"cpc_check_sym_app_args", [i64, i64, i64, i64, i32], [i64],
    cpcCheckSymAppArgsSpec, true⟩) (by simp [specs]) cpcCheckSymAppArgsSpec_xfree

theorem has_cpc_check_node_sym {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_node_sym" cpcCheckNodeSymSpec :=
  h.has (e := ⟨"cpc_check_node_sym", [i64, i64, i32, i32], [i64], cpcCheckNodeSymSpec, true⟩)
    (by simp [specs]) cpcCheckNodeSymSpec_xfree

theorem has_cpc_all_children_spack {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_all_children_spack" cpcAllChildrenSpackSpec :=
  h.has (e := ⟨"cpc_all_children_spack", [i64, i64, i32, i32, i64], [i64],
    cpcAllChildrenSpackSpec, true⟩) (by simp [specs]) cpcAllChildrenSpackSpec_xfree

theorem has_cpc_sum_bv_children {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_sum_bv_children" cpcSumBvChildrenSpec :=
  h.has (e := ⟨"cpc_sum_bv_children", [i64, i64, i32, i32], [i64], cpcSumBvChildrenSpec, true⟩)
    (by simp [specs]) cpcSumBvChildrenSpec_xfree

theorem has_cpc_check_op_core {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_op_core" cpcCheckOpCoreSpec :=
  h.has (e := ⟨"cpc_check_op_core", [i64, i64, i32, i32, i32, i64], [i64],
    cpcCheckOpCoreSpec, true⟩) (by simp [specs]) cpcCheckOpCoreSpec_xfree

theorem has_cpc_check_op_int {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_op_int" cpcCheckOpIntSpec :=
  h.has (e := ⟨"cpc_check_op_int", [i64, i64, i32, i32, i32, i64], [i64],
    cpcCheckOpIntSpec, true⟩) (by simp [specs]) cpcCheckOpIntSpec_xfree

theorem has_cpc_check_op_bv_simple {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_op_bv_simple" cpcCheckOpBvSimpleSpec :=
  h.has (e := ⟨"cpc_check_op_bv_simple", [i64, i64, i32, i32, i32, i64], [i64],
    cpcCheckOpBvSimpleSpec, true⟩) (by simp [specs]) cpcCheckOpBvSimpleSpec_xfree

theorem has_cpc_check_op_bv_idx {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_op_bv_idx" cpcCheckOpBvIdxSpec :=
  h.has (e := ⟨"cpc_check_op_bv_idx", [i64, i64, i32, i32, i32, i64], [i64],
    cpcCheckOpBvIdxSpec, true⟩) (by simp [specs]) cpcCheckOpBvIdxSpec_xfree

theorem has_cpc_check_one_node {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_one_node" cpcCheckOneNodeSpec :=
  h.has (e := ⟨"cpc_check_one_node", [i64, i64, i32, i32], [i64], cpcCheckOneNodeSpec, true⟩)
    (by simp [specs]) cpcCheckOneNodeSpec_xfree

theorem has_cpc_check_node_table {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_node_table" cpcCheckNodeTableSpec :=
  h.has (e := ⟨"cpc_check_node_table", [i64, i64, i32, i32], [i64], cpcCheckNodeTableSpec, true⟩)
    (by simp [specs]) cpcCheckNodeTableSpec_xfree

theorem has_cpc_check_bool_ids {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_bool_ids" cpcCheckBoolIdsSpec :=
  h.has (e := ⟨"cpc_check_bool_ids", [i64, i64, i32, i32], [i64], cpcCheckBoolIdsSpec, true⟩)
    (by simp [specs]) cpcCheckBoolIdsSpec_xfree

theorem has_cpc_validate_prob {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_validate_prob" cpcValidateProbSpec :=
  h.has (e := ⟨"cpc_validate_prob", [i64, i64], [i64], cpcValidateProbSpec, true⟩)
    (by simp [specs]) cpcValidateProbSpec_xfree

theorem has_cpc_validate_cert_core {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_validate_cert_core" cpcValidateCertCoreSpec :=
  h.has (e := ⟨"cpc_validate_cert_core", [i64, i64, i64, i64], [i64],
    cpcValidateCertCoreSpec, true⟩) (by simp [specs]) cpcValidateCertCoreSpec_xfree

theorem has_cpc_validate_cert {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_validate_cert" cpcValidateCertSpec :=
  h.has (e := ⟨"cpc_validate_cert", [i64, i64, i64, i64], [i64], cpcValidateCertSpec, true⟩)
    (by simp [specs]) cpcValidateCertSpec_xfree

theorem has_cpc_valid_step_opc {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_valid_step_opc" cpcValidStepOpcSpec :=
  h.has (e := ⟨"cpc_valid_step_opc", [i32], [i64], cpcValidStepOpcSpec, true⟩)
    (by simp [specs]) cpcValidStepOpcSpec_xfree

theorem has_cpc_is_implies_node {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_is_implies_node" cpcIsImpliesNodeSpec :=
  h.has (e := ⟨"cpc_is_implies_node", [i64, i64, i32, i32, i32], [i64],
    cpcIsImpliesNodeSpec, true⟩) (by simp [specs]) cpcIsImpliesNodeSpec_xfree

theorem has_cpc_check_step_prems {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_check_step_prems" cpcCheckStepPremsSpec :=
  h.has (e := ⟨"cpc_check_step_prems", [i64, i64, i32, i32, i64], [i64],
    cpcCheckStepPremsSpec, true⟩) (by simp [specs]) cpcCheckStepPremsSpec_xfree

theorem has_cpc_validate_one_step {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_validate_one_step" cpcValidateOneStepSpec :=
  h.has (e := ⟨"cpc_validate_one_step", [i64, i64, i64, i32], [i64],
    cpcValidateOneStepSpec, true⟩) (by simp [specs]) cpcValidateOneStepSpec_xfree

theorem has_cpc_carve_work {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_carve_work" cpcCarveWorkSpec :=
  h.has (e := ⟨"cpc_carve_work", [i64, i64, i64, i64, i64, i64], [i64],
    cpcCarveWorkSpec, true⟩) (by simp [specs]) cpcCarveWorkSpec_xfree

theorem has_cpc_validate_steps {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_validate_steps" cpcValidateStepsSpec :=
  h.has (e := ⟨"cpc_validate_steps", [i64], [i64], cpcValidateStepsSpec, true⟩)
    (by simp [specs]) cpcValidateStepsSpec_xfree

theorem has_cpc_validate_dag {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "cpc_validate_dag" cpcValidateDagSpec :=
  h.has (e := ⟨"cpc_validate_dag", [i64, i64, i64, i64, i64, i64], [i64],
    cpcValidateDagSpec, true⟩) (by simp [specs]) cpcValidateDagSpec_xfree


end

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs
