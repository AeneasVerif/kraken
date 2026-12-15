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

/-! ### Concrete `Mem 64` Non-Vacuity Witness (`RoEnv`, `RoHookConfig`, `lkHookEvalRo_sound`) -/

private def nvRoBase : BitVec 64 := 0x10000#64
private def nvWord (i : Nat) : BitVec 64 := nvRoBase + BitVec.ofNat 64 (i * 8)
private def nvU64B (v : BitVec 64) : List UInt8 := Int.toBytes 8 v.toInt

private def nvNm : RoNameVal := .str .anon [0x72] 0x42#64
private def nvTy : RoExprVal := .sort 0#64 .zero
private def nvCv : RoConstVal := ⟨nvNm, [], nvTy⟩
private def nvCi : RoConstInfoVal := .defnInfo nvCv nvTy .opaque_ 1#8 []
private def nvPin : RoPinSpec := ⟨nvNm, nvCi, 1#32⟩
private def nvEnvModel : RoEnvModel :=
  { localMap := fun _ => none
    importedLookup := fun n => if n == nvNm then .found nvCi else .missing }
private def nvTrigExpr : RoExprVal :=
  .app 0#64 (.app 0#64 (.app 0#64 (.app 0#64 (.const 0#64 nvNm [])
    (.lit 0#64 (.natVal 1))) (.lit 0#64 (.natVal 1)))
    (.lit 0#64 (.natVal 0))) (.lit 0#64 (.natVal 1))

private def nvRoWords : List (BitVec 64) :=
  [ -- [0..4] RoString "r" (len 1)
    packLkHdr 0#32 0#16 0#8 249#8, 1#64, 1#64, 1#64, 0x72#64,
    -- [5..8] RoName nvNm
    packLkHdr 0#32 24#16 2#8 1#8, 1#64, nvWord 0, 0x42#64,
    -- [9..11] RoExpr nvTy (.sort 0 .zero)
    packLkHdr 0#32 24#16 1#8 3#8, 1#64, 0#64,
    -- [12..15] RoConstValRep nvCv
    packLkHdr 0#32 32#16 3#8 0#8, nvWord 5, 1#64, nvWord 9,
    -- [16..21] DefinitionVal + [22..23] ConstantInfo (.defnInfo)
    packLkHdr 0#32 48#16 4#8 0#8, nvWord 12, nvWord 9, 1#64, 1#64, 1#64,
    packLkHdr 0#32 16#16 1#8 1#8, nvWord 16,
    -- [24..26] ConstTrie.leaf (nm, ci)
    packLkHdr 0#32 24#16 2#8 0#8, nvWord 5, nvWord 22,
    -- [27..30] Array [leaf]
    packLkHdr 0#32 0#16 0#8 246#8, 1#64, 1#64, nvWord 24,
    -- [31..33] ConstTrie.inner (.anon, [leaf])
    packLkHdr 0#32 24#16 2#8 1#8, 1#64, nvWord 27,
    -- [34..36] ImportedTree.mod (.anon, inner)
    packLkHdr 0#32 24#16 2#8 0#8, 1#64, nvWord 31,
    -- [37..39] ImportedConsts (cache? = none, tree = mod)
    packLkHdr 0#32 24#16 2#8 0#8, 1#64, nvWord 34,
    -- [40..42] ConstMap (map1 = iconsts, map2 = empty scalar 1)
    packLkHdr 0#32 24#16 2#8 0#8, nvWord 37, 1#64,
    -- [43..44] Kernel.Environment (constants = cmap)
    packLkHdr 0#32 16#16 1#8 0#8, nvWord 40,
    -- [45..48] LkPinEntry [nvPin] (32 B)
    nvWord 5, nvWord 22, 1#64, 0#64,
    -- [49..51] LkHookConfig (rsl = nm, pins = [nvPin], num_pins = 1)
    nvWord 5, nvWord 45, 1#64,
    -- [52..55] Literal.natVal 1 (scalar 3), Literal.natVal 0 (scalar 1)
    packLkHdr 0#32 16#16 1#8 0#8, 3#64,
    packLkHdr 0#32 16#16 1#8 0#8, 1#64,
    -- [56..61] Expr.lit 0 (.natVal 1), Expr.lit 0 (.natVal 0)
    packLkHdr 0#32 24#16 1#8 9#8, nvWord 52, 0#64,
    packLkHdr 0#32 24#16 1#8 9#8, nvWord 54, 0#64,
    -- [62..65] Expr.const 0 nm []
    packLkHdr 0#32 32#16 2#8 4#8, nvWord 5, 1#64, 0#64,
    -- [66..81] 4-arg Expr.app spine
    packLkHdr 0#32 32#16 2#8 5#8, nvWord 62, nvWord 56, 0#64,
    packLkHdr 0#32 32#16 2#8 5#8, nvWord 66, nvWord 56, 0#64,
    packLkHdr 0#32 32#16 2#8 5#8, nvWord 70, nvWord 59, 0#64,
    packLkHdr 0#32 32#16 2#8 5#8, nvWord 74, nvWord 56, 0#64 ]

private def nvRoBytes : List UInt8 := nvRoWords.flatMap nvU64B
private def nvRoMem : Mem 64 := nvRoBytes.At nvRoBase

private theorem nv_flatMap_len : ∀ ws : List (BitVec 64), (ws.flatMap nvU64B).length = ws.length * 8
  | [] => rfl
  | w :: ws => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, nv_flatMap_len ws]
    have hl : (nvU64B w).length = 8 := Int.toBytes_length 8 _
    omega

private theorem nvRo_w {i : Nat} {v : BitVec 64} (hi : nvRoWords[i]? = some v) :
    RoCell64 nvRoMem (nvWord i) v := by
  have hilt : i < nvRoWords.length := (List.getElem?_eq_some_iff.mp hi).1
  have hv : nvRoWords[i] = v := (List.getElem?_eq_some_iff.mp hi).2
  have hsp : nvRoWords = nvRoWords.take i ++ (v :: nvRoWords.drop (i + 1)) := by
    have h1 := List.take_append_drop i nvRoWords
    have h2 : nvRoWords.drop i = v :: nvRoWords.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons hilt, hv]
    rw [h2] at h1; exact h1.symm
  have hlenW : nvRoWords.length = 82 := rfl
  have htakeL : (nvRoWords.take i).length = i := List.length_take_of_le (by omega)
  have hflat : nvRoBytes =
      (nvRoWords.take i).flatMap nvU64B ++
        (nvU64B v ++ (nvRoWords.drop (i + 1)).flatMap nvU64B) := by
    calc nvRoBytes = nvRoWords.flatMap nvU64B := rfl
      _ = (nvRoWords.take i ++ (v :: nvRoWords.drop (i + 1))).flatMap nvU64B := by rw [← hsp]
      _ = (nvRoWords.take i).flatMap nvU64B ++
            (nvU64B v ++ (nvRoWords.drop (i + 1)).flatMap nvU64B) := by
          simp only [List.flatMap_append, List.flatMap_cons]
  have h0 : Eq (((nvRoWords.take i).flatMap nvU64B ++
      (nvU64B v ++ (nvRoWords.drop (i + 1)).flatMap nvU64B)).At nvRoBase) nvRoMem := by
    change _ = nvRoBytes.At nvRoBase; rw [← hflat]
  have htot : ((nvRoWords.take i).flatMap nvU64B).length +
      (nvU64B v ++ (nvRoWords.drop (i + 1)).flatMap nvU64B).length ≤ 2 ^ 64 := by
    rw [← List.length_append, ← hflat, nvRoBytes, nv_flatMap_len, hlenW]; decide
  rw [eq_append_At nvRoBase _ _ htot, nv_flatMap_len, htakeL] at h0
  have htot2 : (nvU64B v).length + ((nvRoWords.drop (i + 1)).flatMap nvU64B).length ≤ 2 ^ 64 := by
    have hlv : (nvU64B v).length = 8 := Int.toBytes_length 8 v.toInt
    rw [hlv, nv_flatMap_len, List.length_drop, hlenW]; omega
  rw [eq_append_At (nvRoBase + BitVec.ofNat 64 (i * 8)) (nvU64B v) _ htot2] at h0
  refine ⟨Eq (((nvRoWords.take i).flatMap nvU64B).At nvRoBase) ⋆
    Eq (((nvRoWords.drop (i + 1)).flatMap nvU64B).At
      (nvRoBase + BitVec.ofNat 64 (i * 8) + BitVec.ofNat 64 (nvU64B v).length)), ?_⟩
  change (Eq ((nvU64B v).At (nvRoBase + BitVec.ofNat 64 (i * 8))) ⋆ _) nvRoMem
  sep_ac h0

private theorem nvRo_wa (i : Nat) {p v : BitVec 64} (hi : nvRoWords[i]? = some v)
    (hp : p = nvWord i) : RoCell64 nvRoMem p v := hp ▸ nvRo_w hi

private theorem nvRo_w32a (i : Nat) {p v : BitVec 64} (hi : nvRoWords[i]? = some v)
    (hp : p = nvWord i) (v32 : BitVec 32) (hsuf : List UInt8)
    (hsp : nvU64B v = Int.toBytes 4 v32.toInt ++ hsuf) :
    RoCell32 nvRoMem p v32 := by
  subst hp
  obtain ⟨R, hR⟩ := nvRo_w hi
  have h0 : (Eq ((Int.toBytes 4 v32.toInt ++ hsuf).At (nvWord i)) ⋆ R) nvRoMem := by
    change (Eq ((nvU64B v).At (nvWord i)) ⋆ R) nvRoMem at hR
    rwa [← hsp]
  rw [eq_append_At (nvWord i) (Int.toBytes 4 v32.toInt) hsuf
    (by rw [← List.length_append, ← hsp, nvU64B, Int.toBytes_length]; decide)] at h0
  refine ⟨Eq (hsuf.At (nvWord i + BitVec.ofNat 64 (Int.toBytes 4 v32.toInt).length)) ⋆ R, ?_⟩
  sep_ac h0

private theorem nvRo_w8a (i : Nat) {p v : BitVec 64} (hi : nvRoWords[i]? = some v)
    (hp : p = nvWord i) (v8 : BitVec 8) (hsuf : List UInt8)
    (hsp : nvU64B v = Int.toBytes 1 v8.toInt ++ hsuf) :
    RoCell8 nvRoMem p v8 := by
  subst hp
  obtain ⟨R, hR⟩ := nvRo_w hi
  have h0 : (Eq ((Int.toBytes 1 v8.toInt ++ hsuf).At (nvWord i)) ⋆ R) nvRoMem := by
    change (Eq ((nvU64B v).At (nvWord i)) ⋆ R) nvRoMem at hR
    rwa [← hsp]
  rw [eq_append_At (nvWord i) (Int.toBytes 1 v8.toInt) hsuf
    (by rw [← List.length_append, ← hsp, nvU64B, Int.toBytes_length]; decide)] at h0
  refine ⟨Eq (hsuf.At (nvWord i + BitVec.ofNat 64 (Int.toBytes 1 v8.toInt).length)) ⋆ R, ?_⟩
  sep_ac h0

private theorem nvRo_b1a (i : Nat) {p v : BitVec 64} (hi : nvRoWords[i]? = some v)
    (hp : p = nvWord i) (b : UInt8) (hsuf : List UInt8) (hsp : nvU64B v = [b] ++ hsuf) :
    RoBytes nvRoMem p [b] := by
  subst hp
  obtain ⟨R, hR⟩ := nvRo_w hi
  have h0 : (Eq (([b] ++ hsuf).At (nvWord i)) ⋆ R) nvRoMem := by
    change (Eq ((nvU64B v).At (nvWord i)) ⋆ R) nvRoMem at hR
    rwa [← hsp]
  rw [eq_append_At (nvWord i) [b] hsuf
    (by rw [← List.length_append, ← hsp, nvU64B, Int.toBytes_length]; decide)] at h0
  refine ⟨Eq (hsuf.At (nvWord i + BitVec.ofNat 64 ([b] : List UInt8).length)) ⋆ R, ?_⟩
  sep_ac h0

private theorem nvRo_nm : RoName nvRoMem (nvWord 5) nvNm := by
  have hstr : RoString nvRoMem (nvWord 0) [0x72] :=
    ⟨packLkHdr 0#32 0#16 0#8 249#8, by decide, by decide, by decide, by decide,
      nvRo_w (i := 0) rfl,
      nvRo_wa 1 rfl (by decide),
      nvRo_b1a 4 rfl (by decide) 0x72 (List.replicate 7 0) rfl⟩
  exact ⟨packLkHdr 0#32 24#16 2#8 1#8, 1#64, nvWord 0, by decide, by decide, by decide,
    nvRo_w (i := 5) rfl, nvRo_wa 6 rfl (by decide), nvRo_wa 7 rfl (by decide),
    nvRo_wa 8 rfl (by decide), rfl, hstr⟩

private theorem nvRo_ty : RoExpr nvRoMem (nvWord 9) nvTy :=
  ⟨1#64, ⟨packLkHdr 0#32 24#16 1#8 3#8, by decide, by decide, by decide, by decide,
    nvRo_w (i := 9) rfl, nvRo_wa 11 rfl (by decide)⟩,
    nvRo_wa 10 rfl (by decide), rfl⟩

private theorem nvRo_ci : RoConstInfo nvRoMem (nvWord 22) nvCi := by
  have hcv : RoConstValRep nvRoMem (nvWord 12) nvCv :=
    ⟨nvWord 5, 1#64, nvWord 9, by decide, by decide,
      nvRo_wa 13 rfl (by decide), nvRo_wa 14 rfl (by decide), nvRo_wa 15 rfl (by decide),
      nvRo_nm, rfl, nvRo_ty⟩
  exact ⟨packLkHdr 0#32 16#16 1#8 1#8, nvWord 16, nvWord 12, nvWord 9, 1#64, 1#64,
    by decide, by decide, by decide, by decide, by decide,
    nvRo_w (i := 22) rfl, nvRo_wa 23 rfl (by decide),
    nvRo_wa 17 rfl (by decide), nvRo_wa 18 rfl (by decide),
    nvRo_wa 19 rfl (by decide), nvRo_wa 20 rfl (by decide),
    nvRo_w8a 21 rfl (by decide) 1#8 (List.replicate 7 0) rfl,
    hcv, nvRo_ty, rfl, rfl⟩

private theorem nvRo_env : Spec.RoEnv nvRoMem (nvWord 43) nvEnvModel := by
  have hmp : RoPHashMap nvRoMem 1#64 nvEnvModel.localMap :=
    .inl ⟨.inr rfl, fun _ => rfl⟩
  have harr : RoArray nvRoMem (nvWord 27) [nvWord 24] := by
    refine ⟨packLkHdr 0#32 0#16 0#8 246#8, by decide, by decide, by decide, by decide,
      nvRo_w (i := 27) rfl, nvRo_wa 28 rfl (by decide), ?_⟩
    obtain ⟨R, hR⟩ := nvRo_wa 30 (p := nvWord 27 + 24#64) rfl (by decide)
    exact ⟨R, by simpa [array64, sep_emp] using hR⟩
  have hct : RoCTrie nvRoMem 64 (nvWord 31) .anon
      (fun n => if n == nvNm then some nvCi else none) := by
    refine ⟨packLkHdr 0#32 24#16 2#8 1#8, by decide, by decide, nvRo_w (i := 31) rfl,
      .inr (.inl ⟨by decide, nvWord 27, [nvWord 24],
        nvRo_wa 33 rfl (by decide), harr, ?_⟩)⟩
    intro ch hch
    rcases List.mem_singleton.mp hch with rfl
    refine ⟨nvWord 5, nvNm, rfl,
      ⟨packLkHdr 0#32 24#16 2#8 0#8, by decide, by decide, nvRo_w (i := 24) rfl,
        nvRo_wa 25 rfl (by decide), nvRo_nm⟩,
      ⟨packLkHdr 0#32 24#16 2#8 0#8, by decide, by decide, nvRo_w (i := 24) rfl,
        .inl ⟨by decide, nvWord 22, nvCi,
          nvRo_wa 26 rfl (by decide), nvRo_ci, by simp⟩⟩⟩
  have hit : RoITree nvRoMem 64 (nvWord 34) .anon nvEnvModel.importedLookup :=
    ⟨packLkHdr 0#32 24#16 2#8 0#8, by decide, by decide, nvRo_w (i := 34) rfl,
      .inl ⟨by decide, nvWord 31, fun n => if n == nvNm then some nvCi else none,
        nvRo_wa 36 rfl (by decide), hct,
        fun n c h => by
          by_cases he : n == nvNm
          · simp only [he, ↓reduceIte, Option.some.injEq] at h; subst h
            simp only [nvEnvModel, he, ↓reduceIte]
          · simp [he] at h⟩⟩
  exact ⟨nvWord 40, 1#64, nvWord 37, nvWord 34,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    nvRo_wa 44 rfl (by decide), nvRo_wa 41 rfl (by decide),
    nvRo_wa 42 rfl (by decide), nvRo_wa 39 rfl (by decide), hmp, hit⟩

private theorem nvRo_cfg : RoHookConfig nvRoMem (nvWord 49) (some nvNm) [nvPin] := by
  refine ⟨nvWord 5, nvWord 45, by decide,
    nvRo_w (i := 49) rfl, nvRo_wa 50 rfl (by decide), nvRo_wa 51 rfl (by decide),
    ⟨by decide, nvRo_nm, by decide⟩, fun _ => by decide, by decide, ?_⟩
  intro i hi
  have hi0 : i = 0 := by simp at hi; omega
  subst hi0
  exact ⟨nvWord 5, nvWord 22,
    nvRo_wa 45 rfl (by decide), nvRo_wa 46 rfl (by decide),
    nvRo_w32a 47 rfl (by decide) 1#32 (List.replicate 4 0) rfl,
    nvRo_nm, (by change nvNm.depth ≤ 64; decide), nvRo_ci⟩

private theorem nvRo_trig : RoExpr nvRoMem (nvWord 78) nvTrigExpr := by
  have hl1 : RoExpr nvRoMem (nvWord 56) (.lit 0#64 (.natVal 1)) :=
    ⟨nvWord 52, ⟨packLkHdr 0#32 24#16 1#8 9#8, by decide, by decide, by decide, by decide,
      nvRo_w (i := 56) rfl, nvRo_wa 58 rfl (by decide)⟩,
      nvRo_wa 57 rfl (by decide),
      ⟨packLkHdr 0#32 16#16 1#8 0#8, 3#64, by decide, by decide, by decide,
        nvRo_w (i := 52) rfl, nvRo_wa 53 rfl (by decide), .inl ⟨by decide, by decide⟩⟩⟩
  have hl0 : RoExpr nvRoMem (nvWord 59) (.lit 0#64 (.natVal 0)) :=
    ⟨nvWord 54, ⟨packLkHdr 0#32 24#16 1#8 9#8, by decide, by decide, by decide, by decide,
      nvRo_w (i := 59) rfl, nvRo_wa 61 rfl (by decide)⟩,
      nvRo_wa 60 rfl (by decide),
      ⟨packLkHdr 0#32 16#16 1#8 0#8, 1#64, by decide, by decide, by decide,
        nvRo_w (i := 54) rfl, nvRo_wa 55 rfl (by decide), .inl ⟨by decide, by decide⟩⟩⟩
  have hhd : RoExpr nvRoMem (nvWord 62) (.const 0#64 nvNm []) :=
    ⟨nvWord 5, 1#64, ⟨packLkHdr 0#32 32#16 2#8 4#8, by decide, by decide, by decide, by decide,
      nvRo_w (i := 62) rfl, nvRo_wa 65 rfl (by decide)⟩,
      nvRo_wa 63 rfl (by decide), nvRo_wa 64 rfl (by decide), nvRo_nm, rfl⟩
  have ha1 : RoExpr nvRoMem (nvWord 66)
      (.app 0#64 (.const 0#64 nvNm []) (.lit 0#64 (.natVal 1))) :=
    ⟨nvWord 62, nvWord 56, ⟨packLkHdr 0#32 32#16 2#8 5#8, by decide, by decide, by decide,
      by decide, nvRo_w (i := 66) rfl, nvRo_wa 69 rfl (by decide)⟩,
      nvRo_wa 67 rfl (by decide), nvRo_wa 68 rfl (by decide), hhd, hl1⟩
  have ha2 : RoExpr nvRoMem (nvWord 70)
      (.app 0#64 (.app 0#64 (.const 0#64 nvNm []) (.lit 0#64 (.natVal 1)))
        (.lit 0#64 (.natVal 1))) :=
    ⟨nvWord 66, nvWord 56, ⟨packLkHdr 0#32 32#16 2#8 5#8, by decide, by decide, by decide,
      by decide, nvRo_w (i := 70) rfl, nvRo_wa 73 rfl (by decide)⟩,
      nvRo_wa 71 rfl (by decide), nvRo_wa 72 rfl (by decide), ha1, hl1⟩
  have ha3 : RoExpr nvRoMem (nvWord 74)
      (.app 0#64 (.app 0#64 (.app 0#64 (.const 0#64 nvNm []) (.lit 0#64 (.natVal 1)))
        (.lit 0#64 (.natVal 1))) (.lit 0#64 (.natVal 0))) :=
    ⟨nvWord 70, nvWord 59, ⟨packLkHdr 0#32 32#16 2#8 5#8, by decide, by decide, by decide,
      by decide, nvRo_w (i := 74) rfl, nvRo_wa 77 rfl (by decide)⟩,
      nvRo_wa 75 rfl (by decide), nvRo_wa 76 rfl (by decide), ha2, hl0⟩
  exact ⟨nvWord 74, nvWord 56, ⟨packLkHdr 0#32 32#16 2#8 5#8, by decide, by decide, by decide,
    by decide, nvRo_w (i := 78) rfl, nvRo_wa 81 rfl (by decide)⟩,
    nvRo_wa 79 rfl (by decide), nvRo_wa 80 rfl (by decide), ha3, hl1⟩

private theorem nv_words_array64 (p : BitVec 64) :
    ∀ (ws : List (BitVec 64)), ws.length * 8 < 2 ^ 64 →
      array64 p ws ((ws.flatMap nvU64B).At p)
  | [], _ => by simp only [List.flatMap_nil, array64, emp_iff]; exact list_At_nil_eq_empty p
  | w :: rest, hk => by
    have hl : (nvU64B w).length = 8 := Int.toBytes_length 8 _
    have hrl : (rest.flatMap nvU64B).length = rest.length * 8 := nv_flatMap_len rest
    have hm : Eq ((nvU64B w ++ rest.flatMap nvU64B).At p)
        (((w :: rest).flatMap nvU64B).At p) := rfl
    rw [eq_append_At p (nvU64B w) _ (by simp only [hl, hrl]; simp at hk; omega), hl] at hm
    have ih := nv_words_array64 (p + 8#64) rest (by simp at hk; omega)
    exact sep_mono_r (fun _ h => h ▸ ih) hm

private theorem nv_zero_cell64_to_two32 (p : BitVec 64) :
    cell64 p 0#64 = (cell (t := i32) p 0#32 ⋆ cell (t := i32) (p + 4#64) 0#32) := by
  have hsp : Int.toBytes 8 (0#64 : BitVec 64).toInt =
      Int.toBytes 4 (0#32 : BitVec 32).toInt ++ Int.toBytes 4 (0#32 : BitVec 32).toInt := rfl
  ext m
  have hAt := eq_append_At p (Int.toBytes 4 (0#32 : BitVec 32).toInt)
    (Int.toBytes 4 (0#32 : BitVec 32).toInt) (by decide)
  change (Eq ((Int.toBytes 8 (0#64 : BitVec 64).toInt).At p)) m ↔ _
  rw [hsp, hAt]; rfl

private theorem nv_array64_split (p : BitVec 64) :
    ∀ (a b : List (BitVec 64)),
      array64 p (a ++ b) = (array64 p a ⋆ array64 (p + BitVec.ofNat 64 (a.length * 8)) b)
  | [], b => by ext m; simp [array64, emp_sep]
  | w :: a, b => by
    ext m
    simp only [List.cons_append, List.length_cons, array64]
    have h8 : (8 : BitVec 64) = 8#64 := rfl
    rw [h8, nv_array64_split (p + 8#64) a b,
      show p + 8#64 + BitVec.ofNat 64 (a.length * 8) =
        p + BitVec.ofNat 64 ((a.length + 1) * 8) by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
      ← sep_assoc]

private def nvMutBase : BitVec 64 := nvRoBase + 656#64
private def nvWlPtr : BitVec 64 := nvMutBase
private def nvPairsPtr : BitVec 64 := nvMutBase + 24#64
private def nvScPtr : BitVec 64 := nvMutBase + 40#64
private def nvProgBuf : BitVec 64 := nvMutBase + 184#64
private def nvInBuf : BitVec 64 := nvMutBase + 192#64
private def nvWorkBuf : BitVec 64 := nvMutBase + 200#64
private def nvOutPtr : BitVec 64 := nvMutBase + 208#64

private def nvWlWords : List (BitVec 64) := [nvPairsPtr, 1#64, 100#64]
private def nvPairWords : List (BitVec 64) := [0#64, 0#64]
private def nvScWords : List (BitVec 64) :=
  [ nvProgBuf, 8#64, 0#64, nvInBuf, 8#64, 0#64, nvWorkBuf, 8#64,
    0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64 ]
private def nvBufWords : List (BitVec 64) := [0#64, 0#64, 0#64]
private def nvOutWords : List (BitVec 64) := [0#64, 0#64, 0#64, 0#64]
private def nvMutWords : List (BitVec 64) :=
  nvWlWords ++ nvPairWords ++ nvScWords ++ nvBufWords ++ nvOutWords

/-- Concrete `Mem 64` non-vacuity witness for `RoEnv`, `RoHookConfig` (non-empty `pins = [nvPin]`),
4-arg ground `RoExpr`, `roVerifyEnvPinnedPure = true`, `roRecognizeTriggerPure = some _`, and
end-to-end `lkHookEvalRo_sound` (`<= std3`): instantiates every hypothesis of `lkHookEvalRoSpec`
on an explicit read-only snapshot `nvRoMem` disjoint from caller scratch buffers. -/
theorem nv_lk_hook_eval_ro_sat :
    ∃ (m_ro m0 : Mem 64) (em : RoEnvModel) (ex : RoExprVal) (rslNm : RoNameVal)
      (pins : List RoPinSpec) (envPtr exprPtr cfgPtr wlPtr scPtr outPtr : BitVec 64),
      pins ≠ [] ∧
      Spec.RoEnv m_ro envPtr em ∧
      RoExpr m_ro exprPtr ex ∧
      RoHookConfig m_ro cfgPtr (some rslNm) pins ∧
      roVerifyEnvPinnedPure em pins = true ∧
      (roRecognizeTriggerPure ex (some rslNm)).isSome = true ∧
      Func.wp lkHookFullEnv lk_hook_eval_ro.body
        (envPtr, exprPtr, cfgPtr, wlPtr, scPtr, outPtr, ()) m0
        (fun (ret, ()) m' => (ret = 1#32 ∨ ret = 0#32) ∧ ∃ R, (Eq m_ro ⋆ R) m')
        (fun _ _ _ _ => False) := by
  let mutBytes : List UInt8 := nvMutWords.flatMap nvU64B
  let m0 : Mem 64 := (nvRoBytes ++ mutBytes).At nvRoBase
  refine ⟨nvRoMem, m0, nvEnvModel, nvTrigExpr, nvNm, [nvPin],
    nvWord 43, nvWord 78, nvWord 49, nvWlPtr, nvScPtr, nvOutPtr,
    by decide, nvRo_env, nvRo_trig, nvRo_cfg, by decide, by decide, ?_⟩
  have hsplit0 : (Eq nvRoMem ⋆ Eq (mutBytes.At nvMutBase)) m0 := by
    have h0 : Eq ((nvRoBytes ++ mutBytes).At nvRoBase) m0 := rfl
    have hlen : nvRoBytes.length = 656 := by rw [nvRoBytes, nv_flatMap_len]; rfl
    have hmlen : mutBytes.length = 240 := by rw [nv_flatMap_len]; rfl
    rw [eq_append_At nvRoBase nvRoBytes mutBytes (by omega), hlen] at h0
    exact h0
  have hmutArr : array64 nvMutBase nvMutWords (mutBytes.At nvMutBase) :=
    nv_words_array64 nvMutBase nvMutWords (by decide)
  have hsp1 : array64 nvMutBase nvMutWords =
      (array64 nvWlPtr nvWlWords ⋆ array64 nvPairsPtr nvPairWords ⋆
        array64 nvScPtr nvScWords ⋆ array64 nvProgBuf nvBufWords ⋆
        array64 nvOutPtr nvOutWords) := by
    unfold nvMutWords
    rw [nv_array64_split, nv_array64_split, nv_array64_split, nv_array64_split]
    have e1 : nvMutBase + BitVec.ofNat 64 (nvWlWords.length * 8) = nvPairsPtr := by decide
    have e2 : nvMutBase + BitVec.ofNat 64 ((nvWlWords ++ nvPairWords).length * 8) = nvScPtr := by
      decide
    have e3 : nvMutBase +
        BitVec.ofNat 64 (((nvWlWords ++ nvPairWords) ++ nvScWords).length * 8) = nvProgBuf := by
      decide
    have e4 : nvMutBase +
        BitVec.ofNat 64 ((((nvWlWords ++ nvPairWords) ++ nvScWords) ++ nvBufWords).length * 8) =
          nvOutPtr := by decide
    rw [e1, e2, e3, e4]
    rfl
  have hwlEq : (array64 nvWlPtr nvWlWords ⋆ array64 nvPairsPtr nvPairWords) =
      worklistMem nvWlPtr nvPairsPtr 1#64 100#64 nvPairWords := by
    unfold nvWlWords worklistMem
    simp only [array64, sep_emp]
    have h8 : (8 : BitVec 64) = 8#64 := rfl
    have a1 : nvWlPtr + 8#64 + 8#64 = nvWlPtr + 16#64 := by decide
    rw [h8, a1]
    ext m; constructor <;> intro h <;> sep_ac h
  have hscEq : array64 nvScPtr nvScWords =
      lqb0ScratchHdrMem nvScPtr nvProgBuf 8#64 0#64 nvInBuf 8#64 0#64 nvWorkBuf 8#64
        0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 0#64 0#64 := by
    unfold nvScWords lqb0ScratchHdrMem triggerMem
    simp only [array64, sep_emp]
    have h8 : (8 : BitVec 64) = 8#64 := rfl
    rw [h8, ← nv_zero_cell64_to_two32 (nvScPtr + 96#64)]
    have e : nvScPtr + 8#64 + 8#64 = nvScPtr + 16#64 ∧
        nvScPtr + 16#64 + 8#64 = nvScPtr + 24#64 ∧
        nvScPtr + 24#64 + 8#64 = nvScPtr + 32#64 ∧
        nvScPtr + 32#64 + 8#64 = nvScPtr + 40#64 ∧
        nvScPtr + 40#64 + 8#64 = nvScPtr + 48#64 ∧
        nvScPtr + 48#64 + 8#64 = nvScPtr + 56#64 ∧
        nvScPtr + 56#64 + 8#64 = nvScPtr + 64#64 ∧
        nvScPtr + 64#64 + 8#64 = nvScPtr + 72#64 ∧
        nvScPtr + 72#64 + 8#64 = nvScPtr + 80#64 ∧
        nvScPtr + 80#64 + 8#64 = nvScPtr + 88#64 ∧
        nvScPtr + 88#64 + 8#64 = nvScPtr + 96#64 ∧
        nvScPtr + 96#64 + 8#64 = nvScPtr + 96#64 + 8#64 ∧
        nvScPtr + 96#64 + 8#64 + 8#64 = nvScPtr + 96#64 + 16#64 ∧
        nvScPtr + 96#64 + 16#64 + 8#64 = nvScPtr + 96#64 + 24#64 ∧
        nvScPtr + 96#64 + 24#64 + 8#64 = nvScPtr + 96#64 + 32#64 ∧
        nvScPtr + 96#64 + 32#64 + 8#64 = nvScPtr + 96#64 + 40#64 := by decide
    rcases e with ⟨e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, _, e14, e15, e16, e17⟩
    rw [e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e14, e15, e16, e17]
    ext m; constructor <;> intro h <;> sep_ac h
  have hbufEq : array64 nvProgBuf nvBufWords =
      (Eq ((List.replicate 8 (0 : UInt8)).At nvProgBuf) ⋆
        Eq ((List.replicate 8 (0 : UInt8)).At nvInBuf) ⋆
        Eq ((List.replicate 8 (0 : UInt8)).At nvWorkBuf)) := by
    unfold nvBufWords
    simp only [array64, sep_emp]
    have h8 : (8 : BitVec 64) = 8#64 := rfl
    have b1 : nvProgBuf + 8#64 = nvInBuf := by decide
    have b2 : nvInBuf + 8#64 = nvWorkBuf := by decide
    have z8 : ∀ q : BitVec 64, cell64 q 0#64 = Eq ((List.replicate 8 (0 : UInt8)).At q) :=
      fun _ => rfl
    rw [h8, b1, b2, z8 nvProgBuf, z8 nvInBuf, z8 nvWorkBuf]
    ext m; constructor <;> intro h <;> sep_ac h
  have houtEq : array64 nvOutPtr nvOutWords = hookOutMem nvOutPtr 0#32 0#32 0#64 0#64 0#64 := by
    unfold nvOutWords hookOutMem
    simp only [array64, sep_emp]
    rw [← nv_zero_cell64_to_two32 nvOutPtr]
    have h8 : (8 : BitVec 64) = 8#64 := rfl
    have o2 : nvOutPtr + 8#64 + 8#64 = nvOutPtr + 16#64 := by decide
    have o3 : nvOutPtr + 16#64 + 8#64 = nvOutPtr + 24#64 := by decide
    rw [h8, o2, o3]
    ext m; constructor <;> intro h <;> sep_ac h
  rw [hsp1] at hmutArr
  rw [hwlEq, hscEq, hbufEq, houtEq] at hmutArr
  have hmut : (worklistMem nvWlPtr nvPairsPtr 1#64 100#64 nvPairWords ⋆
      lqb0ScratchHdrMem nvScPtr nvProgBuf 8#64 0#64 nvInBuf 8#64 0#64 nvWorkBuf 8#64
        0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆
      Eq ((List.replicate 8 (0 : UInt8)).At nvProgBuf) ⋆
      Eq ((List.replicate 8 (0 : UInt8)).At nvInBuf) ⋆
      Eq ((List.replicate 8 (0 : UInt8)).At nvWorkBuf) ⋆
      hookOutMem nvOutPtr 0#32 0#32 0#64 0#64 0#64 ⋆ emp) (mutBytes.At nvMutBase) := by
    simp only [sep_emp]
    sep_ac hmutArr
  have hfull0 : (Eq nvRoMem ⋆
      (worklistMem nvWlPtr nvPairsPtr 1#64 100#64 nvPairWords ⋆
        lqb0ScratchHdrMem nvScPtr nvProgBuf 8#64 0#64 nvInBuf 8#64 0#64 nvWorkBuf 8#64
          0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆
        Eq ((List.replicate 8 (0 : UInt8)).At nvProgBuf) ⋆
        Eq ((List.replicate 8 (0 : UInt8)).At nvInBuf) ⋆
        Eq ((List.replicate 8 (0 : UInt8)).At nvWorkBuf) ⋆
        hookOutMem nvOutPtr 0#32 0#32 0#64 0#64 0#64 ⋆ emp)) m0 :=
    sep_mono_r (fun _ h => h ▸ hmut) hsplit0
  have hfull : (Eq nvRoMem ⋆
      worklistMem nvWlPtr nvPairsPtr 1#64 100#64 nvPairWords ⋆
      lqb0ScratchHdrMem nvScPtr nvProgBuf 8#64 0#64 nvInBuf 8#64 0#64 nvWorkBuf 8#64
        0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆
      Eq ((List.replicate 8 (0 : UInt8)).At nvProgBuf) ⋆
      Eq ((List.replicate 8 (0 : UInt8)).At nvInBuf) ⋆
      Eq ((List.replicate 8 (0 : UInt8)).At nvWorkBuf) ⋆
      hookOutMem nvOutPtr 0#32 0#32 0#64 0#64 0#64 ⋆ emp) m0 := by
    sep_ac hfull0
  apply lkHookEvalRo_sound
  exact ⟨nvRoMem, nvEnvModel, nvTrigExpr, some nvNm, [nvPin],
    nvPairsPtr, 1#64, 100#64, nvPairWords,
    nvProgBuf, 8#64, 0#64, nvInBuf, 8#64, 0#64, nvWorkBuf, 8#64,
    0#64, 0#64, 0#64, 0#64, 0#32, 0#32, 0#64, 0#64, 0#64, 0#64, 0#64,
    List.replicate 8 0, List.replicate 8 0, List.replicate 8 0,
    0#32, 0#32, 0#64, 0#64, 0#64, emp,
    nvRo_env, nvRo_trig, nvRo_cfg,
    by decide, by decide, by decide, by decide, by decide, by decide,
    rfl, by decide, by decide, by decide, by decide, by decide,
    hfull,
    fun ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h01 _ _ _ hm' => by
      repeat rw [sep_assoc] at hm'
      exact ⟨h01, _, hm'⟩⟩

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards -/

#assert_std3 Codec.lkHookCodecMod_checkAcyclic
#assert_std3 Codec.lkHookC0MarshalMod_checkAcyclic
#assert_std3 EnvPinned.lkHookEnvMod_checkAcyclic
#assert_std3 Dispatch.lkHookDispatchMod_checkAcyclic
#assert_std3 Dispatch.lkHookFullMod_checkAcyclic
#assert_std3 Proofs.exprDataIsGround_iff
#assert_std3 Proofs.roCheckPinEntryPure_fuelAcc_thm_ok
#assert_std3 Proofs.roCheckPinEntryPure_fuelAcc_stub_ok
#assert_std3 Proofs.roCheckPinEntryPure_fuelAcc_rejects_unsafe
#assert_std3 Proofs.roCheckPinEntryPure_fuelAcc_rejects_type_tamper
#assert_std3 Proofs.roCheckPinEntryPure_defn_rejects_axiom_shadow
#assert_std3 Proofs.roCheckPinEntryPure_defn_rejects_value_tamper
#assert_std3 Proofs.roCheckPinEntryPure_defn_rejects_hints_tamper
#assert_std3 Proofs.roCheckPinEntryPure_defn_rejects_unsafe_or_partial
#assert_std3 Proofs.roCheckPinEntryPure_induct_rejects_unsafe
#assert_std3 Proofs.roCheckPinEntryPure_ctor_rejects_unsafe
#assert_std3 Proofs.roCheckPinEntryPure_rec_rejects_unsafe
#assert_std3 Proofs.roCheckPinEntryPure_quot_accepts
#assert_std3 Proofs.roCheckPinEntryPure_quot_rejects_defn
#assert_std3 Proofs.roCheckPinEntryPure_quot_rejects_kind_mismatch
#assert_std3 Proofs.roVerifyEnvPinnedPure_rejects_empty
#assert_std3 Proofs.roVerifyEnvPinnedPure_rejects_unforced_thunk
#assert_std3 Proofs.roVerifyEnvPinnedPure_rejects_local_tamper
#assert_std3 Proofs.roVerifyEnvPinnedPure_rejects_missing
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
#assert_std3 nv_lk_hook_eval_ro_sat

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.Cert
