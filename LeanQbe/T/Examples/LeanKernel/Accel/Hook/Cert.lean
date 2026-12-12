/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Native.CertBridge
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Cert
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Proofs
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvCore
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvExpr
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvLookup
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvVerify
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsDispatch
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Closed Whole-Module Certificate for `lkHookDispatchMod` (`Accel/Hook/Cert`)

Assembles the closed whole-module soundness certificate for ALL `54` acyclic functions of
`lkHookDispatchMod` (`15` `CoreVM` interpreter fns + `14` `Codec` read-only primitives + `21`
`EnvPinned` lookup/equality/verifier fns + `4` `Dispatch` fns; `0` externs, `0` exits,
`XPost := False`, `ModuleNoStackAlloc`, `<= std3`, `0` ISA imports):
- Read-only `lean_object*` header/tag/ctor/Mpz/Nat/Name/Level/Lit/Expr/PHashMap/ConstTrie/
  ImportedTree/Environment inspection (`Eq m_ro` preserved identically on every upstream object).
- Exact `LK_EXPR_NON_GROUND_MASK` cache-invariance proof (`exprDataIsGround_iff`).
- Only `Kernel_0`-reducible `LK_TRIG_RUN_SAFE_LQB0` trigger recognition + full `EnvPinned` checks.
- End-to-end refinement through verified `CoreVM.lqb0_exec` to `InterpSpec.runSafeLqb0`,
  `Det.CallSpec`, and `Det.evalFuelFree`.
- Closed `lkHookUnit : QbeUnit`, dual-arch `Realization sem lkHookUnit` lifting theorems (valid
  for both `Amd64.Native.byteSem` and `Arm64.Native.byteSem`), `LinkedCertScc.sem_of_moduleOk`
  bridge, concrete `Mem 64` non-vacuity witnesses, and `#assert_std3` guards on every export.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.Cert

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Rep
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Proofs
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvCore
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvExpr
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvLookup
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvVerify
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsDispatch

/-! ## 1. Segment Specification Tables (`15 + 14 + 21 + 4 = 54` Fns) -/

public section

@[expose] def lkHookCodecSpecs : List SpecEntry :=
  [ ⟨"lk_ro_is_scalar", [i64], [i32], lkRoIsScalarSpec, false⟩
  , ⟨"lk_ro_is_ptr", [i64], [i32], lkRoIsPtrSpec, false⟩
  , ⟨"lk_ro_obj_tag", [i64], [i32], lkRoObjTagSpec, false⟩
  , ⟨"lk_ro_ctor_num_objs", [i64], [i32], lkRoCtorNumObjsSpec, false⟩
  , ⟨"lk_ro_ctor_get", [i64, i32], [i64], lkRoCtorGetSpec, false⟩
  , ⟨"lk_ro_ctor_get_u8", [i64, i32], [i32], lkRoCtorGetU8Spec, false⟩
  , ⟨"lk_ro_ctor_get_u64", [i64, i32], [i64], lkRoCtorGetU64Spec, false⟩
  , ⟨"lk_ro_mpz_valid", [i64], [i32], lkRoMpzValidSpec, false⟩
  , ⟨"lk_ro_nat_to_u64", [i64, i64], [i32], lkRoNatToU64Spec, false⟩
  , ⟨"lk_ro_nat_eq", [i64, i64], [i32], lkRoNatEqSpec, false⟩
  , ⟨"lk_ro_string_eq", [i64, i64], [i32], lkRoStringEqSpec, false⟩
  , ⟨"lk_ro_top_sentinel_rem", [i64, i64], [i32], lkRoTopSentinelRemSpec, false⟩
  , ⟨"lk_ro_sized_bytes_len", [i64, i64], [i32], lkRoSizedBytesLenSpec, false⟩
  , ⟨"lk_ro_sized_bytes_copy", [i64, i64, i64, i64], [i32], lkRoSizedBytesCopySpec, false⟩ ]

@[expose] def lkHookEnvSpecs : List SpecEntry :=
  [ ⟨"lk_ro_name_hash", [i64], [i64], lkRoNameHashSpec, false⟩
  , ⟨"lk_ro_name_last_part_eq", [i64, i64], [i32], lkRoNameLastPartEqSpec, false⟩
  , ⟨"lk_ro_name_eq", [i64, i64], [i32], lkRoNameEqSpec, false⟩
  , ⟨"lk_ro_list_name_eq", [i64, i64], [i32], lkRoListNameEqSpec, false⟩
  , ⟨"lk_ro_expr_data", [i64], [i64], lkRoExprDataSpec, false⟩
  , ⟨"lk_ro_expr_is_ground", [i64], [i32], lkRoExprIsGroundSpec, false⟩
  , ⟨"lk_ro_level_eq_buf", [i64, i64, i64, i64, i64], [i32], lkRoLevelEqBufSpec, false⟩
  , ⟨"lk_ro_list_level_eq_buf", [i64, i64, i64, i64, i64], [i32], lkRoListLevelEqBufSpec, false⟩
  , ⟨"lk_ro_lit_eq", [i64, i64], [i32], lkRoLitEqSpec, false⟩
  , ⟨"lk_ro_expr_leaf_eq", [i64, i64, i32, i64, i64, i64], [i32], lkRoExprLeafEqSpec, false⟩
  , ⟨"lk_ro_expr_eq", [i64, i64, i64], [i32], lkRoExprEqSpec, false⟩
  , ⟨"lk_ro_phashmap_find", [i64, i64, i64], [i64], lkRoPhashmapFindSpec, false⟩
  , ⟨"lk_ro_trie_elem_key", [i64, i32], [i64], lkRoTrieElemKeySpec, false⟩
  , ⟨"lk_ro_trie_find_child", [i64, i64, i32], [i64], lkRoTrieFindChildSpec, false⟩
  , ⟨"lk_ro_ctrie_find", [i64, i64, i64], [i64], lkRoCtrieFindSpec, false⟩
  , ⟨"lk_ro_itree_find", [i64, i64, i64], [i64], lkRoItreeFindSpec, false⟩
  , ⟨"lk_ro_env_find", [i64, i64, i64, i64], [i64], lkRoEnvFindSpec, false⟩
  , ⟨"lk_ro_check_cval", [i64, i64, i64], [i32], lkRoCheckCvalSpec, false⟩
  , ⟨"lk_ro_check_rec_rules", [i64, i64, i64], [i32], lkRoCheckRecRulesSpec, false⟩
  , ⟨"lk_ro_check_pin_entry", [i64, i64, i32, i64], [i32], lkRoCheckPinEntrySpec, false⟩
  , ⟨"lk_ro_verify_env_pinned", [i64, i64, i64, i64], [i32], lkRoVerifyEnvPinnedSpec, false⟩ ]

@[expose] def lkHookDispatchSpecs : List SpecEntry :=
  [ ⟨"lk_ro_extract_nat_lit", [i64, i64], [i32], lkRoExtractNatLitSpec, false⟩
  , ⟨"lk_ro_recognize_trigger", [i64, i64, i64], [i32], lkRoRecognizeTriggerSpec, false⟩
  , ⟨"lk_hook_prepare_ro", [i64, i64, i64, i64, i64], [i32], lkHookPrepareRoSpec, false⟩
  , ⟨"lk_hook_eval_ro", [i64, i64, i64, i64, i64, i64], [i32], lkHookEvalRoSpec, false⟩ ]

@[expose] def lkHookFullSpecs : List SpecEntry :=
  coreVmSpecs ++ (lkHookCodecSpecs ++ lkHookEnvSpecs) ++ lkHookDispatchSpecs

abbrev lkHookFullEnv : Env :=
  Env.ofTable lkHookFullSpecs

end

/-! ## 2. Segment Certificates & Closed 54-Function `ModuleOk` -/

private theorem has_of_sat_mem {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

private theorem has_core_of_sat_mem {Γ : Env} (hSat : Γ.Sat coreVmSpecs)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, true⟩ ∈ coreVmSpecs)
    (hX : Spec.XFree S) : Γ.Has nm S :=
  Env.Sat.has hSat hmem hX

private theorem allFns_wf_of_ball :
    ∀ {fs : List Fn}, (∀ f ∈ fs, f.Wf) → AllFns Fn.Wf fs
  | [], _ => trivial
  | _ :: _, h =>
    ⟨h _ List.mem_cons_self, allFns_wf_of_ball fun f hf => h f (List.mem_cons_of_mem _ hf)⟩

public section

theorem lkHookDispatchMod_checkAcyclicTrie : lkHookDispatchMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem coreVmSpecs_sigs :
    coreVmSpecs.map SpecEntry.sig = coreVm_module.fns.map Fn.sig := by rfl

theorem lkHookCodecSpecs_sigs :
    lkHookCodecSpecs.map SpecEntry.sig = lkHookCodecMod.fns.map Fn.sig := by rfl

theorem lkHookEnvSpecs_sigs :
    lkHookEnvSpecs.map SpecEntry.sig = lkHookEnv_fns.map Fn.sig := by rfl

theorem lkHookDispatchSpecs_sigs :
    lkHookDispatchSpecs.map SpecEntry.sig = lkHookDispatch_fns.map Fn.sig := by rfl

theorem lkHookFullSpecs_sigs :
    lkHookFullSpecs.map SpecEntry.sig = lkHookDispatchMod.fns.map Fn.sig := by rfl

theorem lkHookFullSpecs_nodup : (lkHookFullSpecs.map SpecEntry.name).Nodup := by
  have hnames : lkHookFullSpecs.map SpecEntry.name = lkHookDispatchMod.fns.map Fn.name :=
    names_eq_of_sigs_eq lkHookFullSpecs_sigs
  exact nodup_of_checkAcyclicTrie lkHookDispatchMod_checkAcyclicTrie hnames

/-- Closed segment certificate for the 15 `CoreVM` interpreter functions under any `Γ`. -/
theorem coreVmSegCert : SegCert [] coreVm_module.fns coreVmSpecs := by
  intro Γ _ hOwn
  have hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec :=
    has_core_of_sat_mem hOwn (by simp [coreVmSpecs]) (fun _ _ _ _ _ h => h)
  have hStore : Γ.Has "lqb0_store_le" lqb0StoreLeSpec :=
    has_core_of_sat_mem hOwn (by simp [coreVmSpecs]) (fun _ _ _ _ _ h => h)
  have hCopyB : Γ.Has "lqb0_copy_bytes" lqb0CopyBytesSpec :=
    has_core_of_sat_mem hOwn (by simp [coreVmSpecs]) (fun _ _ _ _ _ h => h)
  have hZeroB : Γ.Has "lqb0_zero_bytes" lqb0ZeroBytesSpec :=
    has_core_of_sat_mem hOwn (by simp [coreVmSpecs]) (fun _ _ _ _ _ h => h)
  have hCopyU : Γ.Has "lqb0_copy_u64s" lqb0CopyU64sSpec :=
    has_core_of_sat_mem hOwn (by simp [coreVmSpecs]) (fun _ _ _ _ _ h => h)
  have hZeroU : Γ.Has "lqb0_zero_u64s" lqb0ZeroU64sSpec :=
    has_core_of_sat_mem hOwn (by simp [coreVmSpecs]) (fun _ _ _ _ _ h => h)
  have hBinop : Γ.Has "lqb0_eval_binop" lqb0EvalBinopSpec :=
    has_core_of_sat_mem hOwn (by simp [coreVmSpecs]) (fun _ _ _ _ _ h => h)
  have hMemW : Γ.Has "lqb0_mem_width" lqb0MemWidthSpec :=
    has_core_of_sat_mem hOwn (by simp [coreVmSpecs]) (fun _ _ _ _ _ h => h)
  have hValMod : Γ.Has "lqb0_validate_mod" lqb0ValidateModSpec :=
    has_core_of_sat_mem hOwn (by simp [coreVmSpecs]) (fun _ _ _ _ _ h => h)
  have hFind : Γ.Has "lqb0_find_fn" lqb0FindFnSpec :=
    has_core_of_sat_mem hOwn (by simp [coreVmSpecs]) (fun _ _ _ _ _ h => h)
  have hCall : Γ.Has "lqb0_step_call" lqb0StepCallSpec :=
    has_core_of_sat_mem hOwn (by simp [coreVmSpecs]) (fun _ _ _ _ _ h => h)
  have hRet : Γ.Has "lqb0_step_ret" lqb0StepRetSpec :=
    has_core_of_sat_mem hOwn (by simp [coreVmSpecs]) (fun _ _ _ _ _ h => h)
  have hStep : Γ.Has "lqb0_step" lqb0StepSpec :=
    has_core_of_sat_mem hOwn (by simp [coreVmSpecs]) (fun _ _ _ _ _ h => h)
  have hRun : Γ.Has "lqb0_run" lqb0RunSpec :=
    has_core_of_sat_mem hOwn (by simp [coreVmSpecs]) (fun _ _ _ _ _ h => h)
  simp only [TableImpl, coreVm_module, coreVm_fns, coreVmSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, lqb0_load_le_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lqb0_store_le_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lqb0_copy_bytes_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lqb0_zero_bytes_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lqb0_copy_u64s_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lqb0_zero_u64s_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lqb0_eval_binop_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lqb0_mem_width_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lqb0_validate_mod_wp Γ hLoad⟩,
    ⟨⟨rfl, rfl, rfl⟩, lqb0_find_fn_wp Γ hLoad⟩,
    ⟨⟨rfl, rfl, rfl⟩, lqb0_step_call_wp Γ hFind hLoad hCopyU hZeroU⟩,
    ⟨⟨rfl, rfl, rfl⟩, lqb0_step_ret_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lqb0_step_wp Γ hLoad hStore hBinop hMemW hCall hRet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lqb0_run_wp Γ hStep⟩,
    ⟨⟨rfl, rfl, rfl⟩, lqb0_exec_wp Γ hValMod hLoad hStore hCopyB hZeroB hZeroU hRun⟩,
    trivial⟩

/-- Closed segment certificate for the 14 read-only `Hook/Codec` functions. -/
theorem lkHookCodecSegCert : SegCert [] lkHookCodecMod.fns lkHookCodecSpecs := by
  intro Γ _ hOwn
  have hScal : Γ.Has "lk_ro_is_scalar" lkRoIsScalarSpec :=
    has_of_sat_mem hOwn (by simp [lkHookCodecSpecs])
  have hPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec :=
    has_of_sat_mem hOwn (by simp [lkHookCodecSpecs])
  have hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec :=
    has_of_sat_mem hOwn (by simp [lkHookCodecSpecs])
  have hMpz : Γ.Has "lk_ro_mpz_valid" lkRoMpzValidSpec :=
    has_of_sat_mem hOwn (by simp [lkHookCodecSpecs])
  have hTop : Γ.Has "lk_ro_top_sentinel_rem" lkRoTopSentinelRemSpec :=
    has_of_sat_mem hOwn (by simp [lkHookCodecSpecs])
  have hLen : Γ.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSpec :=
    has_of_sat_mem hOwn (by simp [lkHookCodecSpecs])
  simp only [TableImpl, lkHookCodecMod, lkHookCodec_fns, lkHookCodecSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, lk_ro_is_scalar_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_is_ptr_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_obj_tag_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_ctor_num_objs_wp Γ hPtr⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_ctor_get_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_ctor_get_u8_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_ctor_get_u64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_mpz_valid_wp Γ hPtr hTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_nat_to_u64_wp Γ hMpz⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_nat_eq_wp Γ hScal hMpz⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_string_eq_wp Γ hPtr hTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_top_sentinel_rem_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_sized_bytes_len_wp Γ hMpz hTop⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_sized_bytes_copy_wp Γ hLen⟩,
    trivial⟩

/-- Closed segment certificate for the 21 `Hook/EnvPinned` inspection & verification functions. -/
theorem lkHookEnvSegCert : SegCert lkHookCodecSpecs lkHookEnv_fns lkHookEnvSpecs := by
  intro Γ hDeps hOwn
  have hPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec :=
    has_of_sat_mem hDeps (by simp [lkHookCodecSpecs])
  have hScal : Γ.Has "lk_ro_is_scalar" lkRoIsScalarSpec :=
    has_of_sat_mem hDeps (by simp [lkHookCodecSpecs])
  have hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec :=
    has_of_sat_mem hDeps (by simp [lkHookCodecSpecs])
  have hNum : Γ.Has "lk_ro_ctor_num_objs" lkRoCtorNumObjsSpec :=
    has_of_sat_mem hDeps (by simp [lkHookCodecSpecs])
  have hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec :=
    has_of_sat_mem hDeps (by simp [lkHookCodecSpecs])
  have hGet8 : Γ.Has "lk_ro_ctor_get_u8" lkRoCtorGetU8Spec :=
    has_of_sat_mem hDeps (by simp [lkHookCodecSpecs])
  have hGet64 : Γ.Has "lk_ro_ctor_get_u64" lkRoCtorGetU64Spec :=
    has_of_sat_mem hDeps (by simp [lkHookCodecSpecs])
  have hNatEq : Γ.Has "lk_ro_nat_eq" lkRoNatEqSpec :=
    has_of_sat_mem hDeps (by simp [lkHookCodecSpecs])
  have hStrEq : Γ.Has "lk_ro_string_eq" lkRoStringEqSpec :=
    has_of_sat_mem hDeps (by simp [lkHookCodecSpecs])
  have hHash : Γ.Has "lk_ro_name_hash" lkRoNameHashSpec :=
    has_of_sat_mem hOwn (by simp [lkHookEnvSpecs])
  have hLast : Γ.Has "lk_ro_name_last_part_eq" lkRoNameLastPartEqSpec :=
    has_of_sat_mem hOwn (by simp [lkHookEnvSpecs])
  have hNameEq : Γ.Has "lk_ro_name_eq" lkRoNameEqSpec :=
    has_of_sat_mem hOwn (by simp [lkHookEnvSpecs])
  have hListNm : Γ.Has "lk_ro_list_name_eq" lkRoListNameEqSpec :=
    has_of_sat_mem hOwn (by simp [lkHookEnvSpecs])
  have hEData : Γ.Has "lk_ro_expr_data" lkRoExprDataSpec :=
    has_of_sat_mem hOwn (by simp [lkHookEnvSpecs])
  have hLvl : Γ.Has "lk_ro_level_eq_buf" lkRoLevelEqBufSpec :=
    has_of_sat_mem hOwn (by simp [lkHookEnvSpecs])
  have hListLvl : Γ.Has "lk_ro_list_level_eq_buf" lkRoListLevelEqBufSpec :=
    has_of_sat_mem hOwn (by simp [lkHookEnvSpecs])
  have hLit : Γ.Has "lk_ro_lit_eq" lkRoLitEqSpec :=
    has_of_sat_mem hOwn (by simp [lkHookEnvSpecs])
  have hLeaf : Γ.Has "lk_ro_expr_leaf_eq" lkRoExprLeafEqSpec :=
    has_of_sat_mem hOwn (by simp [lkHookEnvSpecs])
  have hExprEq : Γ.Has "lk_ro_expr_eq" lkRoExprEqSpec :=
    has_of_sat_mem hOwn (by simp [lkHookEnvSpecs])
  have hPhm : Γ.Has "lk_ro_phashmap_find" lkRoPhashmapFindSpec :=
    has_of_sat_mem hOwn (by simp [lkHookEnvSpecs])
  have hElemK : Γ.Has "lk_ro_trie_elem_key" lkRoTrieElemKeySpec :=
    has_of_sat_mem hOwn (by simp [lkHookEnvSpecs])
  have hFindCh : Γ.Has "lk_ro_trie_find_child" lkRoTrieFindChildSpec :=
    has_of_sat_mem hOwn (by simp [lkHookEnvSpecs])
  have hCTrie : Γ.Has "lk_ro_ctrie_find" lkRoCtrieFindSpec :=
    has_of_sat_mem hOwn (by simp [lkHookEnvSpecs])
  have hITree : Γ.Has "lk_ro_itree_find" lkRoItreeFindSpec :=
    has_of_sat_mem hOwn (by simp [lkHookEnvSpecs])
  have hEnvF : Γ.Has "lk_ro_env_find" lkRoEnvFindSpec :=
    has_of_sat_mem hOwn (by simp [lkHookEnvSpecs])
  have hCval : Γ.Has "lk_ro_check_cval" lkRoCheckCvalSpec :=
    has_of_sat_mem hOwn (by simp [lkHookEnvSpecs])
  have hRecR : Γ.Has "lk_ro_check_rec_rules" lkRoCheckRecRulesSpec :=
    has_of_sat_mem hOwn (by simp [lkHookEnvSpecs])
  have hPin : Γ.Has "lk_ro_check_pin_entry" lkRoCheckPinEntrySpec :=
    has_of_sat_mem hOwn (by simp [lkHookEnvSpecs])
  simp only [TableImpl, lkHookEnv_fns, lkHookEnvCore_fns, lkHookEnvFind_fns,
    lkHookEnvLookup_fns, lkHookEnvVerify_fns, List.cons_append, List.nil_append, lkHookEnvSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, lk_ro_name_hash_wp Γ hPtr hGet64⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_name_last_part_eq_wp Γ hPtr hTag hGet hNatEq hStrEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_name_eq_wp Γ hPtr hGet hHash hLast⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_list_name_eq_wp Γ hPtr hTag hGet hNameEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_expr_data_wp Γ hNum⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_expr_is_ground_wp Γ hPtr hTag hEData⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_level_eq_buf_wp Γ hPtr hTag hGet hNameEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_list_level_eq_buf_wp Γ hPtr hTag hGet hLvl⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_lit_eq_wp Γ hPtr hTag hGet hNatEq hStrEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_expr_leaf_eq_wp Γ hGet hNatEq hNameEq hLvl hListLvl hLit⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_expr_eq_wp Γ hPtr hTag hGet hGet8 hNatEq hNameEq hEData hLeaf⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_phashmap_find_wp Γ hScal hPtr hTag hGet hNameEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_trie_elem_key_wp Γ hPtr hTag hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_trie_find_child_wp Γ hPtr hTag hHash hLast hElemK⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_ctrie_find_wp Γ hPtr hTag hGet hFindCh⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_itree_find_wp Γ hPtr hTag hGet hFindCh hCTrie⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_env_find_wp Γ hPtr hGet hHash hPhm hITree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_check_cval_wp Γ hPtr hGet hNameEq hListNm hExprEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_check_rec_rules_wp Γ hPtr hTag hGet hNatEq hNameEq hExprEq⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      lk_ro_check_pin_entry_wp Γ hPtr hTag hGet hGet8 hNatEq hNameEq hListNm hExprEq hCval hRecR⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_verify_env_pinned_wp Γ hPtr hEnvF hPin⟩,
    trivial⟩

/-- Closed segment certificate for the 4 `Hook/Dispatch` functions. -/
theorem lkHookDispatchSegCert :
    SegCert (coreVmSpecs ++ (lkHookCodecSpecs ++ lkHookEnvSpecs))
      lkHookDispatch_fns lkHookDispatchSpecs := by
  intro Γ hDeps hOwn
  have hCore := Env.Sat.left hDeps
  have hHookDeps := Env.Sat.right hDeps
  have hCodec := Env.Sat.left hHookDeps
  have hEnv := Env.Sat.right hHookDeps
  have hPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec :=
    has_of_sat_mem hCodec (by simp [lkHookCodecSpecs])
  have hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec :=
    has_of_sat_mem hCodec (by simp [lkHookCodecSpecs])
  have hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec :=
    has_of_sat_mem hCodec (by simp [lkHookCodecSpecs])
  have hNatU64 : Γ.Has "lk_ro_nat_to_u64" lkRoNatToU64Spec :=
    has_of_sat_mem hCodec (by simp [lkHookCodecSpecs])
  have hCopy : Γ.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySpec :=
    has_of_sat_mem hCodec (by simp [lkHookCodecSpecs])
  have hNameEq : Γ.Has "lk_ro_name_eq" lkRoNameEqSpec :=
    has_of_sat_mem hEnv (by simp [lkHookEnvSpecs])
  have hGround : Γ.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec :=
    has_of_sat_mem hEnv (by simp [lkHookEnvSpecs])
  have hVerify : Γ.Has "lk_ro_verify_env_pinned" lkRoVerifyEnvPinnedSpec :=
    has_of_sat_mem hEnv (by simp [lkHookEnvSpecs])
  have hExtNat : Γ.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec :=
    has_of_sat_mem hOwn (by simp [lkHookDispatchSpecs])
  have hRec : Γ.Has "lk_ro_recognize_trigger" lkRoRecognizeTriggerSpec :=
    has_of_sat_mem hOwn (by simp [lkHookDispatchSpecs])
  have hPrep : Γ.Has "lk_hook_prepare_ro" lkHookPrepareRoSpec :=
    has_of_sat_mem hOwn (by simp [lkHookDispatchSpecs])
  have hLoadLe : Γ.Has "lqb0_load_le" lqb0LoadLeSpec :=
    has_core_of_sat_mem hCore (by simp [coreVmSpecs]) (fun _ _ _ _ _ h => h)
  have hValMod : Γ.Has "lqb0_validate_mod" lqb0ValidateModSpec :=
    has_core_of_sat_mem hCore (by simp [coreVmSpecs]) (fun _ _ _ _ _ h => h)
  have hExec : Γ.Has "lqb0_exec" lqb0ExecSpec :=
    has_core_of_sat_mem hCore (by simp [coreVmSpecs]) (fun _ _ _ _ _ h => h)
  simp only [TableImpl, lkHookDispatch_fns, lkHookDispatchTrigger_fns, lkHookDispatchRun_fns,
    List.cons_append, List.nil_append, lkHookDispatchSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, lk_ro_extract_nat_lit_wp Γ hPtr hTag hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      lk_ro_recognize_trigger_wp Γ hPtr hTag hGet hNatU64 hNameEq hGround hExtNat⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_hook_prepare_ro_wp Γ hRec hVerify⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_hook_eval_ro_wp Γ hCopy hPrep hLoadLe hValMod hExec⟩,
    trivial⟩

/-- Closed whole-module segment certificate for ALL `54` functions in `lkHookDispatchMod`. -/
theorem lkHookSegCert : SegCert [] lkHookDispatchMod.fns lkHookFullSpecs := by
  intro Γ _ hOwn
  have hLeft := Env.Sat.left hOwn
  have hDisp := Env.Sat.right hOwn
  have hCore := Env.Sat.left hLeft
  have hMid := Env.Sat.right hLeft
  have hCodec := Env.Sat.left hMid
  have hEnv := Env.Sat.right hMid
  have hMidImpl :=
    TableImpl.append_sigs (lkHookCodecSegCert Γ (Env.Sat.nil Γ) hCodec)
      lkHookCodecSpecs_sigs (lkHookEnvSegCert Γ hCodec hEnv)
  have hLeftImpl :=
    TableImpl.append_sigs (coreVmSegCert Γ (Env.Sat.nil Γ) hCore)
      coreVmSpecs_sigs hMidImpl
  exact TableImpl.append_sigs hLeftImpl
    (by simp only [List.map_append]; rw [coreVmSpecs_sigs, lkHookCodecSpecs_sigs,
      lkHookEnvSpecs_sigs]; rfl)
    (lkHookDispatchSegCert Γ hLeft hDisp)

theorem lkHookFullEnv_sat : lkHookFullEnv.Sat lkHookFullSpecs :=
  Env.Sat.ofTable_self lkHookFullSpecs_nodup

theorem lkHookDispatchMod_allFns_wf : AllFns Fn.Wf lkHookDispatchMod.fns := by
  have hcore : AllFns Fn.Wf coreVm_module.fns :=
    allFns_wf_of_ball fun f hf => by
      obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hf
      exact (coreVmMod_ok.fnsOk pre f post hsplit).1
  have hcodec := allFns_wf_of_ball lkHookCodec_fns_wf
  have henv := allFns_wf_of_ball lkHookEnv_fns_wf
  have hdisp := allFns_wf_of_ball lkHookDispatch_fns_wf
  exact AllFns.append (AllFns.append hcore (AllFns.append hcodec henv)) hdisp

/-- Closed whole-module soundness certificate (`ModuleOk`) for all `54` functions of
`lkHookDispatchMod`! -/
theorem lkHookDispatchMod_moduleOk : LeanQbe.T.ModuleOk lkHookFullEnv lkHookDispatchMod :=
  ModuleOk.ofCanonicalTrie lkHookDispatchMod_checkAcyclicTrie lkHookDispatchMod_allFns_wf
    (names_eq_of_sigs_eq lkHookFullSpecs_sigs)
    (fun Γ hOwn => lkHookSegCert Γ (Env.Sat.nil Γ) hOwn)

theorem lkHookDispatchMod_fn_sound {fn : Fn} (hfn : fn ∈ lkHookDispatchMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : lkHookFullEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp lkHookFullEnv fn.body xs m Q X :=
  Env.ofTable_sound (Module.fns_namesNodup_of_checkAcyclicTrie lkHookDispatchMod_checkAcyclicTrie)
    (lkHookSegCert lkHookFullEnv (Env.Sat.nil lkHookFullEnv) lkHookFullEnv_sat)
    fn hfn xs m Q X hspec

/-- Closed verified `QbeUnit` bundling the entire 54-function `lkHookDispatchMod`. -/
@[expose] def lkHookUnit : QbeUnit :=
  ⟨lkHookDispatchMod, lkHookFullEnv, lkHookDispatchMod_moduleOk⟩

instance lkHookDispatchMod_noStackAlloc : ModuleNoStackAlloc lkHookDispatchMod :=
  ⟨by t_kernel_rfl⟩

/-! ## 3. Closed Entrypoint Corollaries, `CallSpec`/`evalFuelFree` & Dual-Arch Native Lifting -/

private theorem has_full {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : ⟨nm, as, bs, S, false⟩ ∈ lkHookFullSpecs) : lkHookFullEnv.Has nm S :=
  has_of_sat_mem lkHookFullEnv_sat h

private theorem full_mem_is_ptr : lkHookFullEnv.Has "lk_ro_is_ptr" lkRoIsPtrSpec :=
  has_full (by simp [lkHookFullSpecs, lkHookCodecSpecs])

private theorem full_mem_obj_tag : lkHookFullEnv.Has "lk_ro_obj_tag" lkRoObjTagSpec :=
  has_full (by simp [lkHookFullSpecs, lkHookCodecSpecs])

private theorem full_mem_ctor_get : lkHookFullEnv.Has "lk_ro_ctor_get" lkRoCtorGetSpec :=
  has_full (by simp [lkHookFullSpecs, lkHookCodecSpecs])

private theorem full_mem_mpz_valid : lkHookFullEnv.Has "lk_ro_mpz_valid" lkRoMpzValidSpec :=
  has_full (by simp [lkHookFullSpecs, lkHookCodecSpecs])

private theorem full_mem_expr_data : lkHookFullEnv.Has "lk_ro_expr_data" lkRoExprDataSpec :=
  has_full (by simp [lkHookFullSpecs, lkHookEnvSpecs])

private theorem full_mem_expr_is_ground :
    lkHookFullEnv.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec :=
  has_full (by simp [lkHookFullSpecs, lkHookEnvSpecs])

private theorem full_mem_nat_to_u64 : lkHookFullEnv.Has "lk_ro_nat_to_u64" lkRoNatToU64Spec :=
  has_full (by simp [lkHookFullSpecs, lkHookCodecSpecs])

private theorem full_mem_name_eq : lkHookFullEnv.Has "lk_ro_name_eq" lkRoNameEqSpec :=
  has_full (by simp [lkHookFullSpecs, lkHookEnvSpecs])

private theorem full_mem_extract_nat_lit :
    lkHookFullEnv.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec :=
  has_full (by simp [lkHookFullSpecs, lkHookDispatchSpecs])

private theorem full_mem_verify_env_pinned :
    lkHookFullEnv.Has "lk_ro_verify_env_pinned" lkRoVerifyEnvPinnedSpec :=
  has_full (by simp [lkHookFullSpecs, lkHookEnvSpecs])

private theorem full_mem_sized_bytes_copy :
    lkHookFullEnv.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySpec :=
  has_full (by simp [lkHookFullSpecs, lkHookCodecSpecs])

private theorem full_mem_recognize_trigger :
    lkHookFullEnv.Has "lk_ro_recognize_trigger" lkRoRecognizeTriggerSpec :=
  has_full (by simp [lkHookFullSpecs, lkHookDispatchSpecs])

private theorem full_mem_prepare_ro : lkHookFullEnv.Has "lk_hook_prepare_ro" lkHookPrepareRoSpec :=
  has_full (by simp [lkHookFullSpecs, lkHookDispatchSpecs])

private theorem full_mem_lqb0_load_le : lkHookFullEnv.Has "lqb0_load_le" lqb0LoadLeSpec :=
  has_core_of_sat_mem (Env.Sat.left (Env.Sat.left lkHookFullEnv_sat))
    (by simp [coreVmSpecs]) (fun _ _ _ _ _ h => h)

private theorem full_mem_lqb0_validate_mod :
    lkHookFullEnv.Has "lqb0_validate_mod" lqb0ValidateModSpec :=
  has_core_of_sat_mem (Env.Sat.left (Env.Sat.left lkHookFullEnv_sat))
    (by simp [coreVmSpecs]) (fun _ _ _ _ _ h => h)

private theorem full_mem_lqb0_exec : lkHookFullEnv.Has "lqb0_exec" lqb0ExecSpec :=
  has_core_of_sat_mem (Env.Sat.left (Env.Sat.left lkHookFullEnv_sat))
    (by simp [coreVmSpecs]) (fun _ _ _ _ _ h => h)

theorem lk_ro_obj_tag_sound :
    ∀ xs m Q X, lkRoObjTagSpec xs m Q X → Func.wp lkHookFullEnv lk_ro_obj_tag.body xs m Q X :=
  lk_ro_obj_tag_wp lkHookFullEnv

theorem lk_ro_mpz_valid_sound :
    ∀ xs m Q X, lkRoMpzValidSpec xs m Q X → Func.wp lkHookFullEnv lk_ro_mpz_valid.body xs m Q X :=
  lk_ro_mpz_valid_wp lkHookFullEnv full_mem_is_ptr full_mem_obj_tag

theorem lk_ro_nat_to_u64_sound :
    ∀ xs m Q X, lkRoNatToU64Spec xs m Q X → Func.wp lkHookFullEnv lk_ro_nat_to_u64.body xs m Q X :=
  lk_ro_nat_to_u64_wp lkHookFullEnv full_mem_mpz_valid

theorem lk_ro_expr_is_ground_sound :
    ∀ xs m Q X, lkRoExprIsGroundSpec xs m Q X →
      Func.wp lkHookFullEnv lk_ro_expr_is_ground.body xs m Q X :=
  lk_ro_expr_is_ground_wp lkHookFullEnv full_mem_is_ptr full_mem_obj_tag full_mem_expr_data

theorem lk_ro_extract_nat_lit_sound :
    ∀ xs m Q X, lkRoExtractNatLitSpec xs m Q X →
      Func.wp lkHookFullEnv lk_ro_extract_nat_lit.body xs m Q X :=
  lk_ro_extract_nat_lit_wp lkHookFullEnv full_mem_is_ptr full_mem_obj_tag full_mem_ctor_get

theorem lk_ro_recognize_trigger_sound :
    ∀ xs m Q X, lkRoRecognizeTriggerSpec xs m Q X →
      Func.wp lkHookFullEnv lk_ro_recognize_trigger.body xs m Q X :=
  lk_ro_recognize_trigger_wp lkHookFullEnv full_mem_is_ptr full_mem_obj_tag full_mem_ctor_get
    full_mem_nat_to_u64 full_mem_name_eq full_mem_expr_is_ground full_mem_extract_nat_lit

theorem lk_hook_prepare_ro_sound :
    ∀ xs m Q X, lkHookPrepareRoSpec xs m Q X →
      Func.wp lkHookFullEnv lk_hook_prepare_ro.body xs m Q X :=
  lk_hook_prepare_ro_wp lkHookFullEnv full_mem_recognize_trigger full_mem_verify_env_pinned

/-- Closed end-to-end soundness of `lk_hook_eval_ro` under `lkHookFullEnv` (`54` functions,
preserving `Eq m_ro` identically on upstream Lean heap memory). -/
theorem lkHookEvalRo_sound :
    ∀ xs m Q X, lkHookEvalRoSpec xs m Q X → Func.wp lkHookFullEnv lk_hook_eval_ro.body xs m Q X :=
  lk_hook_eval_ro_wp lkHookFullEnv full_mem_sized_bytes_copy full_mem_prepare_ro
    full_mem_lqb0_load_le full_mem_lqb0_validate_mod full_mem_lqb0_exec

/-- Closed `LK-S0` refinement bridge: every `ret = 1#32` outcome admitted by `lkHookEvalRoSpec`
certifies `roVerifyEnvPinnedPure em pins = true`, ground `runSafeLqb0` trigger extraction,
`Det.CallSpec tr.progNat tr.inBufNat tr.scrLen`, and (when `tr.fuel = 2 ^ e` on an accessible
computation) equality with `Det.evalFuelFree`. -/
theorem lkHookEvalRo_implies_callSpec
    {em : RoEnvModel} {ex : RoExprVal} {rslOpt : Option RoNameVal} {pins : List RoPinSpec}
    {workBs' : List UInt8} {outOff' oLen' oRc' : BitVec 64}
    (hHit :
      roVerifyEnvPinnedPure em pins = true ∧
      ∃ tr : RoTrigVal,
        roRecognizeTriggerPure ex rslOpt = some tr ∧
        runSafeLqb0 tr.progNat tr.inBufNat tr.scrLen tr.fuel =
          .ok (oRc'.toNat, encodeBytesU8 ((workBs'.drop outOff'.toNat).take oLen'.toNat))) :
    roVerifyEnvPinnedPure em pins = true ∧
    ∃ tr : RoTrigVal,
      roRecognizeTriggerPure ex rslOpt = some tr ∧
      CallSpec tr.progNat tr.inBufNat tr.scrLen
        (Eq (oRc'.toNat, encodeBytesU8 ((workBs'.drop outOff'.toNat).take oLen'.toNat))) ∧
      (∀ {e : Nat} (hAcc : ∃ e', (runSafeLqb0 tr.progNat tr.inBufNat tr.scrLen (2 ^ e')).isOk),
        tr.fuel = 2 ^ e →
        evalFuelFree tr.progNat tr.inBufNat tr.scrLen hAcc =
          (oRc'.toNat, encodeBytesU8 ((workBs'.drop outOff'.toNat).take oLen'.toNat))) := by
  rcases hHit with ⟨hPin, tr, hTrig, hRun⟩
  refine ⟨hPin, tr, hTrig, runSafeLqb0_complete hRun, ?_⟩
  intro e hAcc hPow
  exact lk_hook_eval_ro_ok_implies_evalFuelFree hPow hAcc hRun

private theorem ofTable_mono_of_sat {Γ : Env} :
    ∀ {a : List SpecEntry}, Γ.Sat a →
      ∀ f as bs xs m Q X, Env.ofTable a f as bs xs m Q X → Γ f as bs xs m Q X
  | [], _, _, _, _, _, _, _, _, h => False.elim h
  | e :: _, hSat, f, as, bs, xs, m, Q, X, h => by
    rcases h with ⟨⟨rfl, rfl, rfl⟩, hce⟩ | ⟨_, htail⟩
    · exact hSat e List.mem_cons_self xs m Q X hce
    · exact ofTable_mono_of_sat (fun e' he' => hSat e' (List.mem_cons_of_mem _ he'))
        f as bs xs m Q X htail

/-- `lqb0_exec` embedded inside `lkHookUnit` inherits the full parameterized `QbeCallSpec`, making
every dual-arch `Realization sem lkHookUnit` (`Amd64.Native.byteSem` & `Arm64.Native.byteSem`)
lift directly to `CoreVM` + `evalFuelFree` soundness! -/
theorem lkHook_lqb0Exec_callSpec (workLen : Nat) :
    QbeCallSpec lkHookUnit "lqb0_exec" (coreVmExecAbi workLen)
      (coreVmExecDom workLen) (coreVmExecPost workLen) := by
  obtain ⟨body, hmem, hscr, hdom, hwp⟩ := coreVmExec_callSpec workLen
  refine ⟨body, List.mem_append_left _ (List.mem_append_left _ hmem), hscr, hdom, ?_⟩
  intro ins hdi inBufs scrBufs hin hscrW hnwi hnws m hm
  have hSub := hwp ins hdi inBufs scrBufs hin hscrW hnwi hnws m hm
  have hCoreSat : lkHookFullEnv.Sat coreVmSpecs := Env.Sat.left (Env.Sat.left lkHookFullEnv_sat)
  exact wp_env_mono (ofTable_mono_of_sat hCoreSat)
    (body Val Cont (nativeArgs inBufs scrBufs (coreVmExecAbi workLen).args.toList)) m hSub

/-- Arch-parametric `Realization sem lkHookUnit` soundness (valid for BOTH x86-64
`Amd64.Native.byteSem` and AArch64 `Arm64.Native.byteSem`) for the embedded `lqb0_exec` core. -/
theorem lkHook_lqb0_realized_sound {sem : NativeSem} (R : Realization sem lkHookUnit)
    (hexp : "lqb0_exec" ∈ R.exports) {progBs inBs : List UInt8}
    {scrLen fuel workLen : Nat} {obs : NativeObs}
    (hscr64 : scrLen < u64Mod) (hfuel64 : fuel < u64Mod) (hwork64 : workLen < u64Mod)
    (hfit : progBs.length + inBs.length + 24 + workLen ≤ maxNativeArenaBytes)
    (hret : R.image.Returns sem "lqb0_exec" (coreVmExecAbi workLen)
      #[progBs, inBs, encodeCoreVmCfg scrLen fuel workLen] obs) :
    obs.outs.size = 1 ∧
    CoreVmExecRel progBs inBs scrLen fuel workLen obs.rc obs.outs[0]! := by
  have hdom := coreVmExecDom_of_cfg (progBs := progBs) (inBs := inBs)
    (scrLen := scrLen) (fuel := fuel) hwork64 hfit
  have hp := CodeImage.post_of_returns (R.lift hexp (lkHook_lqb0Exec_callSpec workLen)) hdom hret
  have h0 : (#[progBs, inBs, encodeCoreVmCfg scrLen fuel workLen] : NativeInputs)[0]! =
      progBs := rfl
  have h1 : (#[progBs, inBs, encodeCoreVmCfg scrLen fuel workLen] : NativeInputs)[1]! =
      inBs := rfl
  have h2 : (#[progBs, inBs, encodeCoreVmCfg scrLen fuel workLen] : NativeInputs)[2]! =
      encodeCoreVmCfg scrLen fuel workLen := rfl
  dsimp only [coreVmExecPost] at hp
  rw [h0, h1, h2, decodeU64LE_cfg_scr hscr64, decodeU64LE_cfg_fuel hfuel64] at hp
  exact hp

/-- Arch-parametric `evalFuelFree` refinement for any `Realization sem lkHookUnit`: whenever
`lqb0_exec` inside `lkHookUnit` returns `status = 0`, `decodeCoreVmOk` produces `evalFuelFree`. -/
theorem lkHook_lqb0_realized_ok_eq_evalFuelFree {sem : NativeSem}
    (R : Realization sem lkHookUnit) (hexp : "lqb0_exec" ∈ R.exports)
    {progBs inBs : List UInt8} {scrLen fuel workLen : Nat} {obs : NativeObs}
    (hscr64 : scrLen < u64Mod) (hfuel64 : fuel < u64Mod) (hwork64 : workLen < u64Mod)
    (hfit : progBs.length + inBs.length + 24 + workLen ≤ maxNativeArenaBytes)
    (hret : R.image.Returns sem "lqb0_exec" (coreVmExecAbi workLen)
      #[progBs, inBs, encodeCoreVmCfg scrLen fuel workLen] obs)
    (hok : obs.rc = lqb0StatusOk)
    (h : ∃ e, (runSafeLqb0 (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen (2 ^ e)).isOk) :
    decodeCoreVmOk inBs.length obs =
      some (evalFuelFree (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen h) := by
  obtain ⟨hsz, hrel⟩ := lkHook_lqb0_realized_sound R hexp hscr64 hfuel64 hwork64 hfit hret
  rw [hok] at hrel
  have heq := coreVmExecRel_ok_eq_evalFuelFree hrel h
  unfold decodeCoreVmOk
  simp only [hok, hsz, beq_self_eq_true, Bool.and_self, ↓reduceIte, heq]

/-- Arch-parametric `LinkedCertScc` lifting (valid for both x86-64 and AArch64):
every acyclic compiled certificate of ALL `54` functions of `lkHookDispatchMod` preserves
`lkHookEvalRoSpec` directly in the machine-target semantics `cert.sem`! -/
theorem lkHook_linkedCertScc_eval_ro_sound {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {nX maxBound : Nat}
    (cert : LinkedCertScc T L lt hcl lkHookDispatchMod [] [] nX maxBound [])
    (hacyc : cert.AllAcyc) :
    ∀ xs m Q X, lkHookEvalRoSpec xs m Q X →
      cert.sem (fun _ _ _ _ _ _ _ => False) "lk_hook_eval_ro"
        [i64, i64, i64, i64, i64, i64] [i32] xs m Q X := by
  intro xs m Q X hspec
  refine cert.sem_of_moduleOk lkHookDispatchMod_moduleOk hacyc _
    (fun _ _ _ hx => nomatch hx) (f := lk_hook_eval_ro) ?_ ?_
  · simp [lkHookDispatchMod, lkHookDispatch_fns, lkHookDispatchRun_fns]
  · exact lkHookFullEnv_sat ⟨"lk_hook_eval_ro", _, _, lkHookEvalRoSpec, false⟩
      (by simp [lkHookFullSpecs, lkHookDispatchSpecs]) xs m Q X hspec

/-! ## 4. Concrete `Mem 64` Non-Vacuity Witnesses (`m_rc == 0` Persistent Safe!) -/

/-- Non-vacuity witness: a persistent (`m_rc == 0`) `Expr.lit` with ground `Expr.Data` (`hash = 42`,
`approxDepth = 1`, all flags `0`, `looseBVarRange = 0`) satisfies `lkRoExprIsGroundSpec` returning
`1#32` with `m' = m` unchanged! -/
theorem nv_lk_ro_persistent_expr_ground :
    let p : BitVec 64 := 0x1000#64
    let hdr := packLkHdr 0#32 24#16 1#8 9#8
    let data : BitVec 64 := 0x000000010000002A#64
    let m0 : Mem 64 :=
      (Int.toBytes 8 hdr.toInt ++ List.replicate 8 (0 : UInt8) ++ Int.toBytes 8 data.toInt).At p
    Func.wp lkHookFullEnv lk_ro_expr_is_ground.body (p, ()) m0
      (fun r m' => r = (1#32, ()) ∧ m' = m0) (fun _ _ _ _ => False) := by
  dsimp only
  let p : BitVec 64 := 0x1000#64
  let hdr := packLkHdr 0#32 24#16 1#8 9#8
  let data : BitVec 64 := 0x000000010000002A#64
  let bHdr := Int.toBytes 8 hdr.toInt
  let bGap := List.replicate 8 (0 : UInt8)
  let bData := Int.toBytes 8 data.toInt
  let m0 : Mem 64 := (bHdr ++ bGap ++ bData).At p
  have hm0 : (cell64 p hdr ⋆ cell64 (p + 16#64) data ⋆ Eq (bGap.At (p + 8#64))) m0 := by
    have hlHdr : bHdr.length = 8 := Int.toBytes_length 8 _
    have hlGap : bGap.length = 8 := List.length_replicate
    have hlData : bData.length = 8 := Int.toBytes_length 8 _
    have h0 : Eq ((bHdr ++ (bGap ++ bData)).At p) m0 := by simp only [m0, List.append_assoc]
    rw [eq_append_At p bHdr _ (by simp only [List.length_append, hlHdr, hlGap, hlData]; omega),
      hlHdr] at h0
    rw [eq_append_At (p + 8#64) bGap _ (by simp only [hlGap, hlData]; omega),
      hlGap, show p + 8#64 + 8#64 = p + 16#64 from rfl] at h0
    have h1 : (cell64 p hdr ⋆ (Eq (bGap.At (p + 8#64)) ⋆ cell64 (p + 16#64) data)) m0 := h0
    sep_ac h1
  apply lk_ro_expr_is_ground_sound
  have hg : exprDataIsGround data = true := by decide
  refine .inr (.inr ⟨hdr, data, Eq (bGap.At (p + 8#64)), by decide, by decide, ?_, by decide,
    ⟨(by rw [hg]; rfl), rfl⟩⟩)
  have haddr : p + 8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64)) = p + 16#64 := by
    decide
  rw [haddr]
  exact hm0

/-- Non-vacuity witness: a persistent (`m_rc == 0`) malformed negative-size `LkHookMpz`
(`mp_size = -1`) satisfies `lkRoMpzValidSpec` returning `0#32` (fail-closed) with `m' = m`! -/
theorem nv_lk_ro_mpz_rejects_negative_size :
    let p : BitVec 64 := 0x2000#64
    let hdr := packLkHdr 0#32 0#16 0#8 250#8
    let m0 : Mem 64 :=
      (Int.toBytes 8 hdr.toInt ++
       Int.toBytes 4 (1#32 : BitVec 32).toInt ++
       Int.toBytes 4 (0xFFFFFFFF#32 : BitVec 32).toInt ++
       Int.toBytes 8 (0x3000#64 : BitVec 64).toInt).At p
    Func.wp lkHookFullEnv lk_ro_mpz_valid.body (p, ()) m0
      (fun r m' => r = (0#32, ()) ∧ m' = m0) (fun _ _ _ _ => False) := by
  dsimp only
  let p : BitVec 64 := 0x2000#64
  let hdr := packLkHdr 0#32 0#16 0#8 250#8
  let b0 := Int.toBytes 8 hdr.toInt
  let b1 := Int.toBytes 4 (1#32 : BitVec 32).toInt
  let b2 := Int.toBytes 4 (0xFFFFFFFF#32 : BitVec 32).toInt
  let b3 := Int.toBytes 8 (0x3000#64 : BitVec 64).toInt
  let m0 : Mem 64 := (b0 ++ b1 ++ b2 ++ b3).At p
  have hm0 : (lkMpzCell p hdr 1#32 0xFFFFFFFF#32 0x3000#64 ⋆ emp) m0 := by
    have hl0 : b0.length = 8 := Int.toBytes_length 8 _
    have hl1 : b1.length = 4 := Int.toBytes_length 4 _
    have hl2 : b2.length = 4 := Int.toBytes_length 4 _
    have hl3 : b3.length = 8 := Int.toBytes_length 8 _
    have h0 : Eq ((b0 ++ (b1 ++ (b2 ++ b3))).At p) m0 := by simp only [m0, List.append_assoc]
    rw [eq_append_At p b0 _ (by simp only [List.length_append, hl0, hl1, hl2, hl3]; omega),
      hl0] at h0
    rw [eq_append_At (p + 8#64) b1 _ (by simp only [List.length_append, hl1, hl2, hl3]; omega),
      hl1, show p + 8#64 + 4#64 = p + 12#64 from rfl] at h0
    rw [eq_append_At (p + 12#64) b2 _ (by simp only [hl2, hl3]; omega),
      hl2, show p + 12#64 + 4#64 = p + 16#64 from rfl] at h0
    have h0' : (cell64 p hdr ⋆ (cell (t := i32) (p + 8#64) 1#32 ⋆
        (cell (t := i32) (p + 12#64) 0xFFFFFFFF#32 ⋆ cell64 (p + 16#64) 0x3000#64))) m0 := h0
    have h1 : (cell64 p hdr ⋆ cell (t := i32) (p + 8#64) 1#32 ⋆
        cell (t := i32) (p + 12#64) 0xFFFFFFFF#32 ⋆ cell64 (p + 16#64) 0x3000#64) m0 := by
      sep_ac h0'
    rw [sep_emp]; exact h1
  apply lk_ro_mpz_valid_sound
  exact .inr (.inr (.inl ⟨hdr, 1#32, 0xFFFFFFFF#32, 0x3000#64, emp, by decide, by decide, hm0,
    by decide, .inl (by decide), ⟨rfl, rfl⟩⟩))

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards -/

#assert_std3 Codec.lkHookCodecMod_checkAcyclic
#assert_std3 Codec.lkHookC0MarshalMod_checkAcyclic
#assert_std3 EnvPinned.lkHookEnvMod_checkAcyclic
#assert_std3 Dispatch.lkHookDispatchMod_checkAcyclic
#assert_std3 Dispatch.lkHookFullMod_checkAcyclic
#assert_std3 Proofs.exprDataIsGround_iff
#assert_std3 Proofs.checkPinEntryPure_fuelAcc_thm_ok
#assert_std3 Proofs.checkPinEntryPure_fuelAcc_stub_ok
#assert_std3 Proofs.checkPinEntryPure_fuelAcc_rejects_unsafe
#assert_std3 Proofs.checkPinEntryPure_fuelAcc_rejects_type_tamper
#assert_std3 Proofs.checkPinEntryPure_defn_rejects_axiom_shadow
#assert_std3 Proofs.checkPinEntryPure_defn_rejects_value_tamper
#assert_std3 Proofs.checkPinEntryPure_defn_rejects_unsafe_or_partial
#assert_std3 Proofs.verifyEnvPinnedPure_rejects_unforced_thunk
#assert_std3 Proofs.verifyEnvPinnedPure_rejects_local_tamper
#assert_std3 lkHookDispatchMod_checkAcyclicTrie
#assert_std3 coreVmSegCert
#assert_std3 lkHookCodecSegCert
#assert_std3 lkHookEnvSegCert
#assert_std3 lkHookDispatchSegCert
#assert_std3 lkHookSegCert
#assert_std3 lkHookFullEnv_sat
#assert_std3 lkHookDispatchMod_moduleOk
#assert_std3 lkHookDispatchMod_fn_sound
#assert_std3 lkHookUnit
#assert_std3 lkHookDispatchMod_noStackAlloc
#assert_std3 lk_ro_obj_tag_sound
#assert_std3 lk_ro_mpz_valid_sound
#assert_std3 lk_ro_nat_to_u64_sound
#assert_std3 lk_ro_expr_is_ground_sound
#assert_std3 lk_ro_extract_nat_lit_sound
#assert_std3 lk_ro_recognize_trigger_sound
#assert_std3 lk_hook_prepare_ro_sound
#assert_std3 lkHookEvalRo_sound
#assert_std3 lkHookEvalRo_implies_callSpec
#assert_std3 lkHook_lqb0Exec_callSpec
#assert_std3 lkHook_lqb0_realized_sound
#assert_std3 lkHook_lqb0_realized_ok_eq_evalFuelFree
#assert_std3 lkHook_linkedCertScc_eval_ro_sound
#assert_std3 nv_lk_ro_persistent_expr_ground
#assert_std3 nv_lk_ro_mpz_rejects_negative_size

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.Cert
