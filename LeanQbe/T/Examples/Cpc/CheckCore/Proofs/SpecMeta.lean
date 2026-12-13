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
import LeanQbe.T.Logic.FrameCalc.Std.Index64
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
open LeanQbe.T.FC.Index64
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

/-! ## 2. Shared BitVec, Branch-Guard, List & Option Lemmas -/

public theorem cpc_bv_ult_true {n : Nat} {a b : BitVec n} (h : a.ult b = true) :
    a.toNat < b.toNat := by
  simpa [BitVec.ult] using h

public theorem cpc_bv_ult_false {n : Nat} {a b : BitVec n} (h : a.ult b = false) :
    b.toNat ≤ a.toNat := by
  have : ¬ a.toNat < b.toNat := by simpa [BitVec.ult] using h
  omega

public theorem cpc_bv_ule_true {n : Nat} {a b : BitVec n} (h : a.ule b = true) :
    a.toNat ≤ b.toNat := by
  simpa [BitVec.ule] using h

public theorem cpc_bv_ule_false {n : Nat} {a b : BitVec n} (h : b.ule a = false) :
    a.toNat < b.toNat := by
  have : ¬ b.toNat ≤ a.toNat := by simpa [BitVec.ule] using h
  omega

public theorem cpc_arg_bne_false {n : Nat} {a b : BitVec n}
    (h : (Arg.var ((a != b : Val Ty.bool), ()).fst : Arg Val Ty.bool).val = false) : a = b :=
  bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at h; exact h)

public theorem cpc_arg_bne_true {n : Nat} {a b : BitVec n}
    (h : (Arg.var ((a != b : Val Ty.bool), ()).fst : Arg Val Ty.bool).val = true) : a ≠ b :=
  bne_iff_ne.mp (by dsimp only [Arg.val] at h; exact h)

public theorem cpc_arg_beq_true {n : Nat} {a b : BitVec n}
    (h : (Arg.var ((a == b : Val Ty.bool), ()).fst : Arg Val Ty.bool).val = true) : a = b :=
  of_decide_eq_true (by dsimp only [Arg.val] at h; exact h)

public theorem cpc_arg_beq_false {n : Nat} {a b : BitVec n}
    (h : (Arg.var ((a == b : Val Ty.bool), ()).fst : Arg Val Ty.bool).val = false) : a ≠ b :=
  of_decide_eq_false (by dsimp only [Arg.val] at h; exact h)

public theorem cpc_arg_ult_true {n : Nat} {a b : BitVec n}
    (h : (Arg.var ((a.ult b : Val Ty.bool), ()).fst : Arg Val Ty.bool).val = true) :
    a.toNat < b.toNat :=
  cpc_bv_ult_true (by dsimp only [Arg.val] at h; exact h)

public theorem cpc_arg_ult_false {n : Nat} {a b : BitVec n}
    (h : (Arg.var ((a.ult b : Val Ty.bool), ()).fst : Arg Val Ty.bool).val = false) :
    b.toNat ≤ a.toNat :=
  cpc_bv_ult_false (by dsimp only [Arg.val] at h; exact h)

public theorem cpc_arg_ule_true {n : Nat} {a b : BitVec n}
    (h : (Arg.var ((a.ule b : Val Ty.bool), ()).fst : Arg Val Ty.bool).val = true) :
    a.toNat ≤ b.toNat :=
  cpc_bv_ule_true (by dsimp only [Arg.val] at h; exact h)

public theorem cpc_arg_ule_false {n : Nat} {a b : BitVec n}
    (h : (Arg.var ((b.ule a : Val Ty.bool), ()).fst : Arg Val Ty.bool).val = false) :
    a.toNat < b.toNat :=
  cpc_bv_ule_false (by dsimp only [Arg.val] at h; exact h)

public theorem cpc_gen_bv64_of_ult_false {x c : BitVec 64} (h : c.ult x = false) :
    ∃ y : BitVec 64, x = y ∧ y.toNat ≤ c.toNat :=
  ⟨x, rfl, cpc_bv_ult_false h⟩

public theorem cpc_gen_bv64_of_ule_false {x c : BitVec 64} (h : c.ule x = false) :
    ∃ y : BitVec 64, x = y ∧ y.toNat < c.toNat :=
  ⟨x, rfl, cpc_bv_ule_false h⟩

public theorem cpc_bv64_succ_toNat {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

public theorem cpc_bv64_add_small {a b : BitVec 64}
    (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]

public theorem cpc_bv64_ofNat_lt {x : Nat} (hx : x < 2 ^ 64) :
    (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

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
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
    rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega))]
  rfl

public theorem cpc_bv32_succ_toNat {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

public theorem cpc_bv32_succ_val_toNat {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + (1 : Val i32)).toNat = x.toNat + 1 :=
  cpc_bv32_succ_toNat h

public theorem cpc_bv64_sw_add_toNat (a b : BitVec 32) :
    (BitVec.setWidth 64 a + BitVec.setWidth 64 b).toNat = a.toNat + b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  rw [bv64_add_toNat (by rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; omega),
    bv32_setWidth64_toNat, bv32_setWidth64_toNat]

public theorem cpc_bv64_sw_add_c_toNat (a : BitVec 32) {c : Nat} (hc : c < 2 ^ 32) :
    (BitVec.setWidth 64 a + BitVec.ofNat 64 c).toNat = a.toNat + c := by
  have ha := a.isLt
  rw [BitVec.toNat_add, bv32_setWidth64_toNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

public theorem cpc_bv64_sw_add1_toNat (a : BitVec 32) :
    (BitVec.setWidth 64 a + (1 : Val i64)).toNat = a.toNat + 1 :=
  cpc_bv64_sw_add_c_toNat a (c := 1) (by decide)

public theorem cpc_bv64_sw_add1_add_toNat (a b : BitVec 32) :
    ((BitVec.setWidth 64 a + (1 : Val i64)) + BitVec.setWidth 64 b).toNat =
      a.toNat + 1 + b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  rw [bv64_add_toNat (by rw [cpc_bv64_sw_add1_toNat, bv32_setWidth64_toNat]; omega),
    cpc_bv64_sw_add1_toNat, bv32_setWidth64_toNat]

public theorem cpc_bv32_idx_shl4_eq (idx : BitVec 32) :
    BitVec.setWidth 64 idx <<< (4 : Nat) = BitVec.ofNat 64 (16 * idx.toNat) := by
  apply BitVec.eq_of_toNat_eq; have hlt := idx.isLt
  rw [BitVec.toNat_shiftLeft, bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

public theorem cpc_bv64_shl1_toNat {s : BitVec 64} (hs : 2 * s.toNat < 2 ^ 64) :
    (s <<< (1 : Val i64)).toNat = 2 * s.toNat := by
  change (s <<< 1#64).toNat = _
  rw [BitVec.shiftLeft_eq', show (1#64 : BitVec 64).toNat = 1 from rfl,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  omega

public theorem cpc_bv64_shl2_one_add {v : Val i64} (hv : 4 * (1 + v.toNat) < 2 ^ 64) :
    (((1 : Val i64) + v) <<< (OfNat.ofNat 2 : Nat)).toNat = 4 * (1 + v.toNat) := by
  change ((1#64 + v) <<< (2 : Nat)).toNat = _
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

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
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hi : i < 32
    · rw [BitVec.getLsbD_shiftLeft]; simp [hi]
    · have haB : a.getLsbD i = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))
      rw [haB, Bool.false_and]
  have hor := (BitVec.add_eq_or_of_and_eq_zero _ _ hand).symm
  have hsh : (b <<< 32).toNat = 2 ^ 32 * b.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  rw [hor, BitVec.toNat_add, hsh, Nat.mod_eq_of_lt (by omega)]

public theorem cpc_lin_const_unpack {x : BitVec 64} (hx : x.toNat < 0x20000000000000) :
    ((1#64 ||| (x <<< 1#64)) >>> 1#64).toNat = x.toNat := by
  change ((1#64 ||| (x <<< (1 : Nat))) >>> (1 : Nat)).toNat = x.toNat
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
  have hor : 1 ||| x.toNat * 2 = x.toNat * 2 + 1 := by
    apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ j =>
      have h1 : (1 : Nat).testBit (j + 1) = false := by
        rw [Nat.testBit_lt_two_pow]; exact Nat.one_lt_two_pow (by omega)
      rw [h1, Bool.false_or, show x.toNat * 2 + 1 = 2 * x.toNat + 1 by omega,
        show x.toNat * 2 = 2 * x.toNat by omega]
      simp [Nat.testBit_succ, show (2 * x.toNat + 1) / 2 = x.toNat by omega]
  change (1 ||| x.toNat * 2) / 2 = x.toNat; rw [hor]; omega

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
  | cons _ _ ih => cases i with | zero => rfl | succ _ => simp [ih]

public theorem cpc_list_take_set_self {α : Type _} (stk : List α) {sp : Nat} (a : α)
    (hsp : sp < stk.length) : (stk.set sp a).take (sp + 1) = stk.take sp ++ [a] := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_set]; omega
  · intro i hi1 _
    simp only [List.length_take, List.length_set] at hi1; rw [List.getElem_take]
    by_cases hlt : i < sp
    · rw [List.getElem_set_ne (by omega),
        List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
    · obtain rfl : i = sp := by omega
      rw [List.getElem_set_self, List.getElem_append_right (by simp [List.length_take]; omega)]
      simp [List.length_take_of_le (Nat.le_of_lt hsp)]

public theorem cpc_list_take_set_pair {α : Type _} (stk : List α) {sp : Nat} (a b : α)
    (hsp : sp + 1 < stk.length) :
    ((stk.set sp a).set (sp + 1) b).take (sp + 2) = stk.take sp ++ [a, b] := by
  rw [cpc_list_take_set_self (stk.set sp a) b (by rw [List.length_set]; exact hsp),
    cpc_list_take_set_self stk a (by omega), List.append_assoc]; rfl

public theorem cpc_stackVals_pop {α : Type _} (f : BitVec 32 → α) (stk : List (BitVec 32))
    {sp : Nat} (hsp : sp < stk.length) :
    ((stk.take (sp + 1)).map f).reverse = f (stk[sp]'hsp) :: ((stk.take sp).map f).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem hsp, Option.toList_some,
    List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
    List.singleton_append]

public theorem cpc_list_mem_of_getElem? {α : Type _} :
    ∀ {xs : List α} {i : Nat} {x : α}, xs[i]? = some x → x ∈ xs
  | _ :: _, 0, _, h => (Option.some.inj h) ▸ List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (cpc_list_mem_of_getElem? h)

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
