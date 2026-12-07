/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.LinarithDirect.DirectProc
public import LeanQbe.T.Examples.GrindCheckers.WasmHost.FlatElab
meta import LeanQbe.T.Examples.GrindCheckers.LinarithDirect.DirectProc
meta import LeanQbe.T.Examples.GrindCheckers.WasmHost.FlatElab

/-!
# `GrindCheckers.LinarithDirect.DirectFlat`: Materialized `TFlatFn` `LFK1-Direct` Unit (`<= std3`)

Arch-free materialized `TFlatFn` representation of all 114 functions in `lfkDirectMod` (`96`
compact `max_params <= 4` zero-bulk-memory Wasm guest fns + `17` `lfkModule` fns + `1`
`GrindWasmHost` TOCTOU wrapper), enabling fast staged x86-64 `seg_cert!` compilation in low RAM.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.LinarithDirect

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.LeanLCNF
open LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Examples.GrindCheckers.WasmHost

public section

materialize_flat_mod! lfkDirectFlat
  [ lowerFn simplexWMod simplexWMod_fn_0,
    lowerFn simplexWMod simplexWMod_fn_1,
    lowerFn simplexWMod simplexWMod_fn_2,
    lowerFn simplexWMod simplexWMod_fn_3,
    lowerFn simplexWMod simplexWMod_fn_4,
    lowerFn simplexWMod simplexWMod_fn_5,
    lowerFn simplexWMod simplexWMod_fn_6,
    lowerFn simplexWMod simplexWMod_fn_7,
    lowerFn simplexWMod simplexWMod_fn_8,
    lowerFn simplexWMod simplexWMod_fn_9,
    lowerFn simplexWMod simplexWMod_fn_10,
    lowerFn simplexWMod simplexWMod_fn_11,
    lowerFn simplexWMod simplexWMod_fn_12,
    lowerFn simplexWMod simplexWMod_fn_13,
    lowerFn simplexWMod simplexWMod_fn_14,
    lowerFn simplexWMod simplexWMod_fn_15,
    lowerFn simplexWMod simplexWMod_fn_16,
    lowerFn simplexWMod simplexWMod_fn_17,
    lowerFn simplexWMod simplexWMod_fn_18,
    lowerFn simplexWMod simplexWMod_fn_19,
    lowerFn simplexWMod simplexWMod_fn_20,
    lowerFn simplexWMod simplexWMod_fn_21,
    lowerFn simplexWMod simplexWMod_fn_22,
    lowerFn simplexWMod simplexWMod_fn_23,
    lowerFn simplexWMod simplexWMod_fn_24,
    lowerFn simplexWMod simplexWMod_fn_25,
    lowerFn simplexWMod simplexWMod_fn_26,
    lowerFn simplexWMod simplexWMod_fn_27,
    lowerFn simplexWMod simplexWMod_fn_28,
    lowerFn simplexWMod simplexWMod_fn_29,
    lowerFn simplexWMod simplexWMod_fn_30,
    lowerFn simplexWMod simplexWMod_fn_31,
    lowerFn simplexWMod simplexWMod_fn_32,
    lowerFn simplexWMod simplexWMod_fn_33,
    lowerFn simplexWMod simplexWMod_fn_34,
    lowerFn simplexWMod simplexWMod_fn_35,
    lowerFn simplexWMod simplexWMod_fn_36,
    lowerFn simplexWMod simplexWMod_fn_37,
    lowerFn simplexWMod simplexWMod_fn_38,
    lowerFn simplexWMod simplexWMod_fn_39,
    lowerFn simplexWMod simplexWMod_fn_40,
    lowerFn simplexWMod simplexWMod_fn_41,
    lowerFn simplexWMod simplexWMod_fn_42,
    lowerFn simplexWMod simplexWMod_fn_43,
    lowerFn simplexWMod simplexWMod_fn_44,
    lowerFn simplexWMod simplexWMod_fn_45,
    lowerFn simplexWMod simplexWMod_fn_46,
    lowerFn simplexWMod simplexWMod_fn_47,
    lowerFn simplexWMod simplexWMod_fn_48,
    lowerFn simplexWMod simplexWMod_fn_49,
    lowerFn simplexWMod simplexWMod_fn_50,
    lowerFn simplexWMod simplexWMod_fn_51,
    lowerFn simplexWMod simplexWMod_fn_52,
    lowerFn simplexWMod simplexWMod_fn_53,
    lowerFn simplexWMod simplexWMod_fn_54,
    lowerFn simplexWMod simplexWMod_fn_55,
    lowerFn simplexWMod simplexWMod_fn_56,
    lowerFn simplexWMod simplexWMod_fn_57,
    lowerFn simplexWMod simplexWMod_fn_58,
    lowerFn simplexWMod simplexWMod_fn_59,
    lowerFn simplexWMod simplexWMod_fn_60,
    lowerFn simplexWMod simplexWMod_fn_61,
    lowerFn simplexWMod simplexWMod_fn_62,
    lowerFn simplexWMod simplexWMod_fn_63,
    lowerFn simplexWMod simplexWMod_fn_64,
    lowerFn simplexWMod simplexWMod_fn_65,
    lowerFn simplexWMod simplexWMod_fn_66,
    lowerFn simplexWMod simplexWMod_fn_67,
    lowerFn simplexWMod simplexWMod_fn_68,
    lowerFn simplexWMod simplexWMod_fn_69,
    lowerFn simplexWMod simplexWMod_fn_70,
    lowerFn simplexWMod simplexWMod_fn_71,
    lowerFn simplexWMod simplexWMod_fn_72,
    lowerFn simplexWMod simplexWMod_fn_73,
    lowerFn simplexWMod simplexWMod_fn_74,
    lowerFn simplexWMod simplexWMod_fn_75,
    lowerFn simplexWMod simplexWMod_fn_76,
    lowerFn simplexWMod simplexWMod_fn_77,
    lowerFn simplexWMod simplexWMod_fn_78,
    lowerFn simplexWMod simplexWMod_fn_79,
    lowerFn simplexWMod simplexWMod_fn_80,
    lowerFn simplexWMod simplexWMod_fn_81,
    lowerFn simplexWMod simplexWMod_fn_82,
    lowerFn simplexWMod simplexWMod_fn_83,
    lowerFn simplexWMod simplexWMod_fn_84,
    lowerFn simplexWMod simplexWMod_fn_85,
    lowerFn simplexWMod simplexWMod_fn_86,
    lowerFn simplexWMod simplexWMod_fn_87,
    lowerFn simplexWMod simplexWMod_fn_88,
    lowerFn simplexWMod simplexWMod_fn_89,
    lowerFn simplexWMod simplexWMod_fn_90,
    lowerFn simplexWMod simplexWMod_fn_91,
    lowerFn simplexWMod simplexWMod_fn_92,
    lowerFn simplexWMod simplexWMod_fn_93,
    lowerFn simplexWMod simplexWMod_fn_94,
    lowerFn simplexWMod simplexWMod_fn_95,
    bn_trim, bn_copy, bn_zero, bn_cmp_fixed, bn_cmp, bn_add, bn_mul,
    lfk_add128_pair, lfk_accum_hyp_i128, lfk_check_eq_i128, lfk_accum_i128,
    lfk_bn_add_acc, lfk_accum_hyp_bn, lfk_check_eq_bn, lfk_accum_bn,
    lfk_check_words, lfk_check_bytes,
    mkGrindWasmHostFn "lfk_direct_check_bytes" "simplex_wasm_solve" "lfk_check_bytes" ]

private theorem lfkDirectFlat_fns_eq_orig :
    lfkDirectFlat.mod.fns = lfkDirectUnit.mod.fns.map fnRenormNil := by
  rw [lfkDirectFlat.fns_eq]
  rfl

/-- Verified `ModuleOk` for materialized `lfkDirectFlat.mod` (`<= std3`). -/
public theorem lfkDirectFlatMod_ok :
    ModuleOk lfkDirectUnit.env lfkDirectFlat.mod :=
  moduleOk_of_renormNil_eq lfkDirectUnit.modOk lfkDirectFlat_fns_eq_orig rfl rfl

/-- Verified self-contained materialized `TFlatFn` `QbeUnit` for `LFK1-Direct` (`<= std3`). -/
@[expose] public noncomputable def lfkDirectFlatUnit : QbeUnit :=
  ⟨lfkDirectFlat.mod, lfkDirectUnit.env, lfkDirectFlatMod_ok⟩

/-- Zero-copyback `QbeCallSpec` for `lfkDirectFlatUnit` (transported via `fnRenormNil`). -/
public theorem lfkDirectFlat_callSpec (workLen : Nat) :
    QbeCallSpec lfkDirectFlatUnit "lfk_direct_check_bytes"
      (grindWasmAbi workLen) (grindWasmDom workLen) lfkDirectPost :=
  qbeCallSpec_renormNil lfkDirectFlat_fns_eq_orig rfl rfl
    (grindWasm_callSpec lfkDirectHyps workLen)

/-- Zero-copyback `NativeProc` for `lfkDirectFlatUnit` (`LeanQbeNative` W^X JIT). -/
@[expose] public noncomputable def lfkDirectFlatProc (workLen : Nat) : NativeProc where
  unit := lfkDirectFlatUnit
  fn := "lfk_direct_check_bytes"
  abi := grindWasmAbi workLen
  dom := grindWasmDom workLen
  post := lfkDirectPost
  spec := lfkDirectFlat_callSpec workLen

end

end LeanQbe.T.Examples.GrindCheckers.LinarithDirect
