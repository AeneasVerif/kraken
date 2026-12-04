/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Hdr
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.Base
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.OpsShiftMulExterns
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_mk_and
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_or
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_ite
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_mark
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_release
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_alloc
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_copy_lits
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_replicate
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_rotl
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_rotr
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_ashrc
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_reverse
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_shift_var
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_shl
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_ushr
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_ashr
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_mul
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_clz
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.SpecsLemmas
public import LeanQbe.T.Examples.Bitblast.Src.OpsShiftMul

/-!
# Closed `20`-Row `OpsShiftMul` Spec Table & Frame Lemma (`Proofs.Lib.OpsShiftMulSpecs`)
-/

set_option autoImplicit false

open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.OpsShiftMul

namespace LeanQbe.T.Examples.Bitblast.Proofs.Lib

/-- Specification rows for the `12` defined functions of `opsShiftMulFns`. -/
@[expose] public def opsShiftMulFnSpecTable : List SpecEntry :=
  [ ⟨"bv_copy_lits", [i64, i32, i32, i32], [], bvCopyLitsSpec, true⟩
  , ⟨"bv_blast_replicate", [i64, i32, i32, i32], [i32], bvBlastReplicateSpec, true⟩
  , ⟨"bv_blast_rotl", [i64, i32, i32, i32], [i32], bvBlastRotlSpec, true⟩
  , ⟨"bv_blast_rotr", [i64, i32, i32, i32], [i32], bvBlastRotrSpec, true⟩
  , ⟨"bv_blast_ashrc", [i64, i32, i32, i32], [i32], bvBlastAshrcSpec, true⟩
  , ⟨"bv_blast_reverse", [i64, i32, i32], [i32], bvBlastReverseSpec, true⟩
  , ⟨"bv_blast_shift_var", [i64, i32, i32, i32, i32, i32], [i32], bvBlastShiftVarSpec, true⟩
  , ⟨"bv_blast_shl", [i64, i32, i32, i32, i32], [i32], bvBlastShlSpec, true⟩
  , ⟨"bv_blast_ushr", [i64, i32, i32, i32, i32], [i32], bvBlastUshrSpec, true⟩
  , ⟨"bv_blast_ashr", [i64, i32, i32, i32, i32], [i32], bvBlastAshrSpec, true⟩
  , ⟨"bv_blast_mul", [i64, i32, i32, i32], [i32], bvBlastMulSpec, true⟩
  , ⟨"bv_blast_clz", [i64, i32, i32], [i32], bvBlastClzSpec, true⟩ ]

/-- Specification rows for the `8` externs of `opsShiftMulExterns`. -/
@[expose] public def opsShiftMulExternSpecTable : List SpecEntry :=
  [ ⟨"bv_mk_and", [i64, i32, i32], [i32], bvMkAndSpec, true⟩
  , ⟨"bv_aig_or", [i64, i32, i32], [i32], bvAigOrSpec, true⟩
  , ⟨"bv_aig_ite", [i64, i32, i32, i32], [i32], bvAigIteSpec, true⟩
  , ⟨"bv_lits_mark", [i64], [i32], bvLitsMarkSpec, true⟩
  , ⟨"bv_lits_release", [i64, i32], [], bvLitsReleaseSpec, true⟩
  , ⟨"bv_lits_alloc", [i64, i32], [i32], bvLitsAllocSpec, true⟩
  , ⟨"bv_slice_ok", [i64, i32, i32], [.bool], smBvSliceOkSpec, true⟩
  , ⟨"bv_blast_add", [i64, i32, i32, i32], [i32], smBvBlastAddSpec, true⟩ ]

/-- Full `20`-row specification table for `opsShiftMulModule`. -/
@[expose] public def opsShiftMulSpecTable : List SpecEntry :=
  opsShiftMulFnSpecTable ++ opsShiftMulExternSpecTable

/-- Closed canonical `Env` for `opsShiftMulModule`. -/
@[expose] public def opsShiftMulEnv : Env := Env.ofTable opsShiftMulSpecTable

end LeanQbe.T.Examples.Bitblast.Proofs.Lib

namespace LeanQbe.T.Examples.Bitblast.Spec

public theorem BVWorkspaceOk.of_opsFrame {pin : Bool} {cfg : BVWorkspaceCfg} {hdr hdr' : BVHdrState}
    {atomBases sliceOffs : List (BitVec 32)} {aigWords aigWords' : List (BitVec 64)}
    {htSlots htSlots' litsPool litsPool' : List (BitVec 32)}
    (hok : BVWorkspaceOkGen pin cfg hdr atomBases sliceOffs aigWords htSlots litsPool)
    (hfr : hdr.OpsFrame hdr')
    (haig' : aigWords'.length = cfg.aig_cap) (hht' : htSlots'.length = cfg.ht_slots)
    (hlits' : litsPool'.length = cfg.lits_cap) :
    BVWorkspaceOkGen pin cfg hdr' atomBases sliceOffs aigWords' htSlots' litsPool' :=
  hok.of_modifies hfr haig' hht' hlits'

end LeanQbe.T.Examples.Bitblast.Spec

namespace LeanQbe.T.Examples.Bitblast.Proofs.Lib

open LeanQbe.T.Examples.Bitblast.Proofs.Lib

public theorem opsShiftMulSpecTable_nodup : (opsShiftMulSpecTable.map SpecEntry.name).Nodup := by
  show ([ "bv_copy_lits", "bv_blast_replicate", "bv_blast_rotl", "bv_blast_rotr"
    , "bv_blast_ashrc", "bv_blast_reverse", "bv_blast_shift_var", "bv_blast_shl"
    , "bv_blast_ushr", "bv_blast_ashr", "bv_blast_mul", "bv_blast_clz"
    , "bv_mk_and", "bv_aig_or", "bv_aig_ite", "bv_lits_mark"
    , "bv_lits_release", "bv_lits_alloc", "bv_slice_ok", "bv_blast_add" ] : List String).Nodup
  decide

public theorem opsShiftMulFnSpecTable_sigs :
    opsShiftMulFnSpecTable.map SpecEntry.sig = opsShiftMulFns.map Fn.sig := by
  rfl

public theorem opsShiftMulSpecTable_noExit : ∀ e ∈ opsShiftMulSpecTable, e.noExit = true := by
  intro e he
  simp only [opsShiftMulSpecTable, opsShiftMulFnSpecTable, opsShiftMulExternSpecTable,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

public theorem opsShiftMulEnv_sat : opsShiftMulEnv.Sat opsShiftMulSpecTable :=
  Env.Sat.ofTable_self opsShiftMulSpecTable_nodup

end LeanQbe.T.Examples.Bitblast.Proofs.Lib
