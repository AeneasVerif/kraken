/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Level
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
public import LeanQbe.T.Examples.LeanKernel.Core.ExprEq
public import LeanQbe.T.Examples.LeanKernel.Core.Replace
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Closed Whole-Module Certificate for `LK-2b` Core Kernel (`Core/Cert.lean`)

Assembles the closed whole-module soundness certificate for `lkCoreCertMod` (`164` acyclic C0
functions, `0` externs, `0` exits, `XPost := False`, `<= std3`):
- `35` `C0MultiHeap` growable slab+buddy allocator functions (`c0MultiHeapCert`),
- `27` `LeanObj` + `LkMpz` core runtime, RC, ctor, string, and Nat comparison primitives
  (`lkCoreLeanObjSegCert`),
- `28` `Name`, `List`, `Level` (`6/6` ctors), `lk_string_eq`, `lk_int_eq`, and `Substring.Raw`
  primitives (`lkCoreNameLevelSegCert`),
- `32` `Expr.Data`, `Literal` (`2/2` ctors), `List Level` folds, `Expr` constructors (`11/12`
  here, with shared-child & OOM rollback), and `LkReplaceCache` lookup/init functions
  (`lkCoreExprReplaceSegCert`),
- `42` string/literal hashing, `Name.str`, `Expr.lit`, `100%` of `Core/Replace.lean` (all `9/9`
  updaters + `lk_rep_cache_{grow,insert,destroy}`), `lk_lit_eq`/`is_atomic`/`get_app_*`,
  `Name` comparisons/prefix/root (`lk_string_cmp`, `lk_nat_cmp`, `lk_name_{eq,get_root,
  is_prefix_of,quick_cmp,quick_lt}`), and `Level` algorithms (`lk_list_len`, `lk_level_{mk_one,
  is_one,get_offset,get_level_offset,is_explicit,is_already_norm_cheap,lookup_param,is_never_zero,
  is_always_zero,normalizes_to_zero,eq,list_eq,subsumes}`) (`lkCoreStrUpdatersSegCert`).

Exports:
- `lkCoreCert : SegCert [] lkCoreCertMod.fns lkCoreCertSpecs`
- `lkCoreCertEnv`, `lkCoreCertEnv_sat`, `lkCoreCertMod_moduleOk`, `lkCoreCertMod_fn_sound`
- Closed `<fn>_sound` theorems for key `LK-2b` functions + `lk_rep_cache_lookup_twoZone_cert`
- Concrete `Mem 64` non-vacuity witnesses (`nv_lk_expr_and_level_data`,
  `nv_lk_expr_accessors_and_rep_cache`)
- `#assert_std3` axiom hygiene guards on all exported `LK-2b` theorems (including the clamped
  `Level.Data` / `Expr.Data` invariants, all 6 short-circuit soundness theorems, unconditional
  two-zone determinism/monotonicity across full `Int` and `LkSyntax`, `replace_cache` soundness,
  and `expr_eq_fn` DAG memoization soundness).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Core.Cert

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.ExprEq
open LeanQbe.T.Examples.LeanKernel.Core.Replace
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2

/-! ## 1. Certified Function Lists, Specification Tables, & Closed `ModuleOk` -/

public section

@[expose] def lkCoreLeanObj_fns : List Fn :=
  [ lk_rt_init, lk_box, lk_unbox, lk_is_scalar, lk_obj_tag, lk_is_exclusive
  , lk_inc_n, lk_inc
  , lk_del_push, lk_dec_child, lk_drop_children, lk_dec
  , lk_alloc_ctor, lk_ctor_get, lk_ctor_set
  , lk_ctor_get_uint8, lk_ctor_set_uint8
  , lk_ctor_get_uint64, lk_ctor_set_uint64
  , lk_expr_data, lk_string_size, lk_string_byte_at
  , lk_string_len, lk_array_size, lk_alloc_string
  , lk_nat_beq, lk_nat_ble ]

@[expose] def lkCoreNameLevel_fns : List Fn :=
  [ lk_mix_hash, lk_mix_hash32, lk_nat_hash, lk_name_num_hash_part
  , lk_name_anon, lk_name_hash
  , lk_list_nil, lk_list_head, lk_list_tail
  , lk_level_mk_data, lk_level_zero, lk_level_data
  , lk_level_hash, lk_level_depth, lk_level_has_mvar, lk_level_has_param
  , lk_list_cons, lk_name_mk_num, lk_string_eq
  , lk_level_mk_succ, lk_level_mk_max_raw, lk_level_mk_imax_raw
  , lk_level_mk_param, lk_level_mk_mvar, lk_level_ctor_rank
  , lk_int_eq, lk_substring_repair_pos, lk_substring_raw_eq ]

@[expose] def lkCoreExprReplace_fns : List Fn :=
  [ lk_expr_mk_data, lk_expr_mk_app_data
  , lk_expr_hash, lk_expr_approx_depth
  , lk_expr_has_fvar, lk_expr_has_expr_mvar, lk_expr_has_level_mvar, lk_expr_has_level_param
  , lk_expr_has_mvar, lk_expr_loose_bvar_range, lk_expr_has_loose_bvars
  , lk_expr_binder_info, lk_expr_let_nondep
  , lk_expr_mk_bvar, lk_expr_mk_app
  , lk_is_likely_unshared, lk_rep_hash, lk_rep_cache_init, lk_rep_cache_lookup
  , lk_lit_mk_nat, lk_lit_mk_str
  , lk_list_level_hash, lk_list_level_flags
  , lk_expr_mk_fvar, lk_expr_mk_mvar, lk_expr_mk_sort, lk_expr_mk_const
  , lk_expr_mk_mdata, lk_expr_mk_proj, lk_expr_mk_lam, lk_expr_mk_forall, lk_expr_mk_let ]

@[expose] def lkCoreStrUpdaters_fns : List Fn :=
  [ lk_hash_str_bytes, lk_string_hash, lk_name_mk_str, lk_lit_hash, lk_expr_mk_lit
  , lk_expr_update_app, lk_expr_update_lam, lk_expr_update_forall
  , lk_expr_update_let, lk_expr_update_mdata, lk_expr_update_proj
  , lk_expr_update_sort, lk_expr_update_const, lk_expr_update_binding_bi
  , lk_rep_cache_destroy, lk_rep_cache_grow, lk_rep_cache_insert
  , lk_lit_eq, lk_expr_is_atomic, lk_expr_get_app_fn, lk_expr_get_app_num_args
  , lk_string_cmp, lk_nat_cmp, lk_name_eq, lk_name_get_root, lk_name_is_prefix_of
  , lk_name_quick_cmp, lk_name_quick_lt
  , lk_list_len, lk_level_mk_one, lk_level_is_one
  , lk_level_get_offset, lk_level_get_level_offset
  , lk_level_is_explicit, lk_level_is_already_norm_cheap, lk_level_lookup_param
  , lk_level_is_never_zero, lk_level_is_always_zero, lk_level_normalizes_to_zero
  , lk_level_eq, lk_level_list_eq, lk_level_subsumes ]

@[expose] def lkCoreLeanObjSpecs : List SpecEntry :=
  [ ⟨"lk_rt_init", [i64], [], lkRtInitSpec, false⟩
  , ⟨"lk_box", [i64], [i64], lkBoxSpec, false⟩
  , ⟨"lk_unbox", [i64], [i64], lkUnboxSpec, false⟩
  , ⟨"lk_is_scalar", [i64], [i32], lkIsScalarSpec, false⟩
  , ⟨"lk_obj_tag", [i64], [i32], lkObjTagSpec, false⟩
  , ⟨"lk_is_exclusive", [i64], [i32], lkIsExclusiveSpec, false⟩
  , ⟨"lk_inc_n", [i64, i64], [], lkIncNSpec, false⟩
  , ⟨"lk_inc", [i64], [], lkIncSpec, false⟩
  , ⟨"lk_del_push", [i64, i64], [i64], lkDelPushSpec, false⟩
  , ⟨"lk_dec_child", [i64, i64], [i64], lkDecChildFullSpec, false⟩
  , ⟨"lk_drop_children", [i64, i64], [i64], lkDropChildrenFullSpec, false⟩
  , ⟨"lk_dec", [i64, i64], [i32], lkDecCoreSpec, false⟩
  , ⟨"lk_alloc_ctor", [i64, i32, i32, i32], [i64], lkAllocCtorRegionSpec, false⟩
  , ⟨"lk_ctor_get", [i64, i32], [i64], lkCtorGetSpec, false⟩
  , ⟨"lk_ctor_set", [i64, i32, i64], [], lkCtorSetSpec, false⟩
  , ⟨"lk_ctor_get_uint8", [i64, i32], [i32], lkCtorGetU8Spec, false⟩
  , ⟨"lk_ctor_set_uint8", [i64, i32, i32], [], lkCtorSetU8Spec, false⟩
  , ⟨"lk_ctor_get_uint64", [i64, i32], [i64], lkCtorGetU64Spec, false⟩
  , ⟨"lk_ctor_set_uint64", [i64, i32, i64], [], lkCtorSetU64Spec, false⟩
  , ⟨"lk_expr_data", [i64], [i64], lkExprDataSpec, false⟩
  , ⟨"lk_string_size", [i64], [i64], lkStringSizeSpec, false⟩
  , ⟨"lk_string_byte_at", [i64, i64], [i32], lkStringByteAtSpec, false⟩
  , ⟨"lk_string_len", [i64], [i64], lkStringLenSpec, false⟩
  , ⟨"lk_array_size", [i64], [i64], lkArraySizeSpec, false⟩
  , ⟨"lk_alloc_string", [i64, i64, i64, i64], [i64], lkAllocStringSpec, false⟩
  , ⟨"lk_nat_beq", [i64, i64, i64], [i64], lkNatBeqSpec, false⟩
  , ⟨"lk_nat_ble", [i64, i64, i64], [i64], lkNatBleSpec, false⟩ ]

@[expose] def lkCoreNameLevelSpecs : List SpecEntry :=
  [ ⟨"lk_mix_hash", [i64, i64], [i64], lkMixHashSpec, false⟩
  , ⟨"lk_mix_hash32", [i32, i32], [i32], lkMixHash32Spec, false⟩
  , ⟨"lk_nat_hash", [i64], [i64], lkNatHashSpec, false⟩
  , ⟨"lk_name_num_hash_part", [i64], [i64], lkNameNumHashPartSpec, false⟩
  , ⟨"lk_name_anon", [], [i64], lkNameAnonSpec, false⟩
  , ⟨"lk_name_hash", [i64], [i64], lkNameHashSpec, false⟩
  , ⟨"lk_list_nil", [], [i64], lkListNilSpec, false⟩
  , ⟨"lk_list_head", [i64], [i64], lkListHeadSpec, false⟩
  , ⟨"lk_list_tail", [i64], [i64], lkListTailSpec, false⟩
  , ⟨"lk_level_mk_data", [i64, i64, i32, i32], [i64], lkLevelMkDataSpec, false⟩
  , ⟨"lk_level_zero", [], [i64], lkLevelZeroSpec, false⟩
  , ⟨"lk_level_data", [i64], [i64], lkLevelDataSpec, false⟩
  , ⟨"lk_level_hash", [i64], [i64], lkLevelHashSpec, false⟩
  , ⟨"lk_level_depth", [i64], [i64], lkLevelDepthSpec, false⟩
  , ⟨"lk_level_has_mvar", [i64], [i32], lkLevelHasMVarSpec, false⟩
  , ⟨"lk_level_has_param", [i64], [i32], lkLevelHasParamSpec, false⟩
  , ⟨"lk_list_cons", [i64, i64, i64], [i64], lkListConsSpec, false⟩
  , ⟨"lk_name_mk_num", [i64, i64, i64], [i64], lkNameMkNumSpec, false⟩
  , ⟨"lk_string_eq", [i64, i64], [i32], lkStringEqSpec, false⟩
  , ⟨"lk_level_mk_succ", [i64, i64], [i64], lkLevelMkSuccSpec, false⟩
  , ⟨"lk_level_mk_max_raw", [i64, i64, i64], [i64], lkLevelMkMaxRawSpec, false⟩
  , ⟨"lk_level_mk_imax_raw", [i64, i64, i64], [i64], lkLevelMkIMaxRawSpec, false⟩
  , ⟨"lk_level_mk_param", [i64, i64], [i64], lkLevelMkParamSpec, false⟩
  , ⟨"lk_level_mk_mvar", [i64, i64], [i64], lkLevelMkMVarSpec, false⟩
  , ⟨"lk_level_ctor_rank", [i64], [i32], lkLevelCtorRankSpec, false⟩
  , ⟨"lk_int_eq", [i64, i64], [i32], lkIntEqSpec, false⟩
  , ⟨"lk_substring_repair_pos", [i64, i64], [i64], lkSubstringRepairPosSpec, false⟩
  , ⟨"lk_substring_raw_eq", [i64, i64], [i32], lkSubstringRawEqSpec, false⟩ ]

@[expose] def lkCoreExprReplaceSpecs : List SpecEntry :=
  [ ⟨"lk_expr_mk_data", [i32, i64, i32, i32], [i64], lkExprMkDataSpec, false⟩
  , ⟨"lk_expr_mk_app_data", [i64, i64], [i64], lkExprMkAppDataSpec, false⟩
  , ⟨"lk_expr_hash", [i64], [i32], lkExprHashSpec, false⟩
  , ⟨"lk_expr_approx_depth", [i64], [i32], lkExprApproxDepthSpec, false⟩
  , ⟨"lk_expr_has_fvar", [i64], [i32], lkExprHasFVarSpec, false⟩
  , ⟨"lk_expr_has_expr_mvar", [i64], [i32], lkExprHasExprMVarSpec, false⟩
  , ⟨"lk_expr_has_level_mvar", [i64], [i32], lkExprHasLevelMVarSpec, false⟩
  , ⟨"lk_expr_has_level_param", [i64], [i32], lkExprHasLevelParamSpec, false⟩
  , ⟨"lk_expr_has_mvar", [i64], [i32], lkExprHasMVarSpec, false⟩
  , ⟨"lk_expr_loose_bvar_range", [i64], [i64], lkExprLooseBVarRangeSpec, false⟩
  , ⟨"lk_expr_has_loose_bvars", [i64], [i32], lkExprHasLooseBVarsSpec, false⟩
  , ⟨"lk_expr_binder_info", [i64], [i32], lkExprBinderInfoSpec, false⟩
  , ⟨"lk_expr_let_nondep", [i64], [i32], lkExprLetNondepSpec, false⟩
  , ⟨"lk_expr_mk_bvar", [i64, i64], [i64], lkExprMkBVarSpec, false⟩
  , ⟨"lk_expr_mk_app", [i64, i64, i64], [i64], lkExprMkAppSpec, false⟩
  , ⟨"lk_is_likely_unshared", [i64], [i32], lkIsLikelyUnsharedSpec, false⟩
  , ⟨"lk_rep_hash", [i64, i32], [i64], lkRepHashSpec, false⟩
  , ⟨"lk_rep_cache_init", [i64], [], lkRepCacheInitSpec, false⟩
  , ⟨"lk_rep_cache_lookup", [i64, i64, i32], [i64], lkRepCacheLookupSpec, false⟩
  , ⟨"lk_lit_mk_nat", [i64, i64], [i64], lkLitMkSpec 0, false⟩
  , ⟨"lk_lit_mk_str", [i64, i64], [i64], lkLitMkSpec 1, false⟩
  , ⟨"lk_list_level_hash", [i64], [i64], lkListLevelHashSpec, false⟩
  , ⟨"lk_list_level_flags", [i64], [i32], lkListLevelFlagsSpec, false⟩
  , ⟨"lk_expr_mk_fvar", [i64, i64], [i64], lkExprMkFVarSpec, false⟩
  , ⟨"lk_expr_mk_mvar", [i64, i64], [i64], lkExprMkMVarSpec, false⟩
  , ⟨"lk_expr_mk_sort", [i64, i64], [i64], lkExprMkSortSpec, false⟩
  , ⟨"lk_expr_mk_const", [i64, i64, i64], [i64], lkExprMkConstSpec, false⟩
  , ⟨"lk_expr_mk_mdata", [i64, i64, i64], [i64], lkExprMkMDataSpec, false⟩
  , ⟨"lk_expr_mk_proj", [i64, i64, i64, i64], [i64], lkExprMkProjSpec, false⟩
  , ⟨"lk_expr_mk_lam", [i64, i64, i64, i64, i32], [i64], lkExprMkBinderSpec 6 29#32, false⟩
  , ⟨"lk_expr_mk_forall", [i64, i64, i64, i64, i32], [i64], lkExprMkBinderSpec 7 31#32, false⟩
  , ⟨"lk_expr_mk_let", [i64, i64, i64, i64, i64, i32], [i64], lkExprMkLetSpec, false⟩ ]

@[expose] def lkCoreStrUpdatersSpecs : List SpecEntry :=
  [ ⟨"lk_hash_str_bytes", [i64, i64, i64], [i64], lkHashStrBytesSpec, false⟩
  , ⟨"lk_string_hash", [i64], [i64], lkStringHashSpec, false⟩
  , ⟨"lk_name_mk_str", [i64, i64, i64], [i64], lkNameMkStrSpec, false⟩
  , ⟨"lk_lit_hash", [i64], [i64], lkLitHashSpec, false⟩
  , ⟨"lk_expr_mk_lit", [i64, i64], [i64], lkExprMkLitSpec, false⟩
  , ⟨"lk_expr_update_app", [i64, i64, i64, i64], [i64], lkExprUpdateAppSpec, false⟩
  , ⟨"lk_expr_update_lam", [i64, i64, i64, i64], [i64], lkExprUpdateBinderSpec 6 29#32, false⟩
  , ⟨"lk_expr_update_forall", [i64, i64, i64, i64], [i64], lkExprUpdateBinderSpec 7 31#32, false⟩
  , ⟨"lk_expr_update_let", [i64, i64, i64, i64, i64], [i64], lkExprUpdateLetSpec, false⟩
  , ⟨"lk_expr_update_mdata", [i64, i64, i64], [i64], lkExprUpdateMDataSpec, false⟩
  , ⟨"lk_expr_update_proj", [i64, i64, i64], [i64], lkExprUpdateProjSpec, false⟩
  , ⟨"lk_expr_update_sort", [i64, i64, i64], [i64], lkExprUpdateSortSpec, false⟩
  , ⟨"lk_expr_update_const", [i64, i64, i64], [i64], lkExprUpdateConstSpec, false⟩
  , ⟨"lk_expr_update_binding_bi", [i64, i64, i64, i64, i32], [i64],
      lkExprUpdateBindingBiSpec, false⟩
  , ⟨"lk_rep_cache_destroy", [i64, i64], [], lkRepCacheDestroySpec, false⟩
  , ⟨"lk_rep_cache_grow", [i64, i64], [i64], lkRepCacheGrowSpec, false⟩
  , ⟨"lk_rep_cache_insert", [i64, i64, i64, i32, i64], [i64], lkRepCacheInsertSpec, false⟩
  , ⟨"lk_lit_eq", [i64, i64, i64], [i32], lkLitEqSpec, false⟩
  , ⟨"lk_expr_is_atomic", [i64], [i32], lkExprIsAtomicSpec, false⟩
  , ⟨"lk_expr_get_app_fn", [i64], [i64], lkExprGetAppFnSpec, false⟩
  , ⟨"lk_expr_get_app_num_args", [i64], [i64], lkExprGetAppNumArgsSpec, false⟩
  , ⟨"lk_string_cmp", [i64, i64], [i32], lkStringCmpSpec, false⟩
  , ⟨"lk_nat_cmp", [i64, i64, i64], [i32], lkNatCmpSpec, false⟩
  , ⟨"lk_name_eq", [i64, i64, i64], [i32], lkNameEqSpec, false⟩
  , ⟨"lk_name_get_root", [i64], [i64], lkNameGetRootSpec, false⟩
  , ⟨"lk_name_is_prefix_of", [i64, i64, i64], [i32], lkNameIsPrefixOfSpec, false⟩
  , ⟨"lk_name_quick_cmp", [i64, i64, i64], [i32], lkNameQuickCmpSpec, false⟩
  , ⟨"lk_name_quick_lt", [i64, i64, i64], [i32], lkNameQuickLtSpec, false⟩
  , ⟨"lk_list_len", [i64], [i64], lkListLenSpec, false⟩
  , ⟨"lk_level_mk_one", [i64], [i64], lkLevelMkOneSpec, false⟩
  , ⟨"lk_level_is_one", [i64], [i32], lkLevelIsOneSpec, false⟩
  , ⟨"lk_level_get_offset", [i64], [i64], lkLevelGetOffsetSpec, false⟩
  , ⟨"lk_level_get_level_offset", [i64], [i64], lkLevelGetLevelOffsetSpec, false⟩
  , ⟨"lk_level_is_explicit", [i64], [i32], lkLevelIsExplicitSpec, false⟩
  , ⟨"lk_level_is_already_norm_cheap", [i64], [i32], lkLevelIsAlreadyNormCheapSpec, false⟩
  , ⟨"lk_level_lookup_param", [i64, i64, i64, i64], [i64], lkLevelLookupParamSpec, false⟩
  , ⟨"lk_level_is_never_zero", [i64, i64], [i32], lkLevelIsNeverZeroSpec, false⟩
  , ⟨"lk_level_is_always_zero", [i64, i64], [i32], lkLevelIsAlwaysZeroSpec, false⟩
  , ⟨"lk_level_normalizes_to_zero", [i64, i64], [i32], lkLevelNormalizesToZeroSpec, false⟩
  , ⟨"lk_level_eq", [i64, i64, i64, i64], [i32], lkLevelEqSpec, false⟩
  , ⟨"lk_level_list_eq", [i64, i64, i64, i64], [i32], lkLevelListEqSpec, false⟩
  , ⟨"lk_level_subsumes", [i64, i64, i64, i64], [i32], lkLevelSubsumesSpec, false⟩ ]

@[expose] def lkCoreCertSpecs : List SpecEntry :=
  multiHeapSpecs ++ lkCoreLeanObjSpecs ++ lkCoreNameLevelSpecs ++
    lkCoreExprReplaceSpecs ++ lkCoreStrUpdatersSpecs

@[expose] def lkCoreCertMod : LeanQbe.T.Module :=
  { fns := c0MultiHeapMod.fns ++ lkCoreLeanObj_fns ++ lkCoreNameLevel_fns ++
      lkCoreExprReplace_fns ++ lkCoreStrUpdaters_fns
    externs := []
    exits := [] }

abbrev lkCoreCertEnv : Env :=
  Env.ofTable lkCoreCertSpecs

end

private theorem tableImpl_append {Γ : Env} {fs1 fs2 : List Fn} {ss1 ss2 : List SpecEntry}
    (hlen : fs1.length = ss1.length)
    (h1 : TableImpl Γ fs1 ss1) (h2 : TableImpl Γ fs2 ss2) :
    TableImpl Γ (fs1 ++ fs2) (ss1 ++ ss2) := by
  induction fs1 generalizing ss1 with
  | nil =>
    cases ss1 with
    | nil => exact h2
    | cons _ _ => simp at hlen
  | cons _ _ ih =>
    cases ss1 with
    | nil => simp at hlen
    | cons _ _ => exact ⟨h1.1, ih (by simpa using hlen) h1.2⟩

private theorem allFns_append {P : Fn → Prop} {fs1 fs2 : List Fn}
    (h1 : AllFns P fs1) (h2 : AllFns P fs2) : AllFns P (fs1 ++ fs2) := by
  induction fs1 with
  | nil => exact h2
  | cons _ _ ih => exact ⟨h1.1, ih h1.2⟩

private theorem sat_append_split {Γ : Env} {s1 s2 : List SpecEntry}
    (h : Γ.Sat (s1 ++ s2)) : Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e he => h e (List.mem_append_left s2 he),
   fun e he => h e (List.mem_append_right s1 he)⟩

private theorem has_of_sat_mem {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

public section

theorem lkCoreCertMod_checkAcyclicTrie : lkCoreCertMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkCoreCertSpecs_sigs :
    lkCoreCertSpecs.map SpecEntry.sig = lkCoreCertMod.fns.map Fn.sig := by
  simp only [lkCoreCertSpecs, lkCoreCertMod, List.map_append]
  rw [multiHeapSpecs_sigs]
  rfl

theorem lkCoreCertSpecs_nodup : (lkCoreCertSpecs.map SpecEntry.name).Nodup := by
  have hnames : lkCoreCertSpecs.map SpecEntry.name = lkCoreCertMod.fns.map Fn.name := by
    have h := congrArg (List.map Prod.fst) lkCoreCertSpecs_sigs
    simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h
  exact nodup_of_checkAcyclicTrie lkCoreCertMod_checkAcyclicTrie hnames

theorem lkCoreLeanObjSegCert :
    SegCert multiHeapSpecs lkCoreLeanObj_fns lkCoreLeanObjSpecs := by
  intro Γ hMh hOwn
  have hInit := has_c0_mheap_init hMh.right
  have hMalloc := has_c0_mheap_malloc hMh.right
  have hFree := has_c0_mheap_free hMh.right
  have hRealloc := has_c0_mheap_realloc hMh.right
  have hIncN : Γ.Has "lk_inc_n" lkIncNSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hDelPush : Γ.Has "lk_del_push" lkDelPushSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hDecChild : Γ.Has "lk_dec_child" lkDecChildFullSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hDropChildren : Γ.Has "lk_drop_children" lkDropChildrenFullSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  simp only [TableImpl, lkCoreLeanObj_fns, lkCoreLeanObjSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, lk_rt_init_wp Γ hInit⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_box_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_unbox_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_is_scalar_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_obj_tag_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_is_exclusive_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_inc_n_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_inc_wp Γ hIncN⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_del_push_wp Γ hRealloc⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_dec_child_full_wp Γ hDelPush⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_drop_children_full_wp Γ hDecChild hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_dec_core_wp Γ hDropChildren hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_alloc_ctor_region_wp Γ hMalloc⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_get_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_set_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_get_uint8_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_set_uint8_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_get_uint64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_set_uint64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_data_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_string_size_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_string_byte_at_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, Runtime.ProofsLeanObj.lk_string_len_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_array_size_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_alloc_string_wp Γ hMalloc⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_beq_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_ble_wp Γ⟩,
    trivial⟩

theorem lkCoreNameLevelSegCert :
    SegCert lkCoreLeanObjSpecs lkCoreNameLevel_fns lkCoreNameLevelSpecs := by
  intro Γ hObj hOwn
  have hTag : Γ.Has "lk_obj_tag" lkObjTagSpec :=
    has_of_sat_mem hObj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hDec : Γ.Has "lk_dec" lkDecCoreSpec :=
    has_of_sat_mem hObj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec :=
    has_of_sat_mem hObj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec :=
    has_of_sat_mem hObj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec :=
    has_of_sat_mem hObj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hGetU64 : Γ.Has "lk_ctor_get_uint64" lkCtorGetU64Spec :=
    has_of_sat_mem hObj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec :=
    has_of_sat_mem hObj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hED : Γ.Has "lk_expr_data" lkExprDataSpec :=
    has_of_sat_mem hObj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hStrSz : Γ.Has "lk_string_size" lkStringSizeSpec :=
    has_of_sat_mem hObj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hStrAt : Γ.Has "lk_string_byte_at" lkStringByteAtSpec :=
    has_of_sat_mem hObj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hMix : Γ.Has "lk_mix_hash" lkMixHashSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkCoreNameLevelSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hNumH : Γ.Has "lk_name_num_hash_part" lkNameNumHashPartSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkCoreNameLevelSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hNH : Γ.Has "lk_name_hash" lkNameHashSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkCoreNameLevelSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hLMkData : Γ.Has "lk_level_mk_data" lkLevelMkDataSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkCoreNameLevelSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hLD : Γ.Has "lk_level_data" lkLevelDataSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkCoreNameLevelSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hRepPos : Γ.Has "lk_substring_repair_pos" lkSubstringRepairPosSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkCoreNameLevelSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  simp only [TableImpl, lkCoreNameLevel_fns, lkCoreNameLevelSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, lk_mix_hash_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_mix_hash32_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_hash_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_name_num_hash_part_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_name_anon_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_name_hash_wp Γ hGetU64⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_list_nil_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_list_head_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_list_tail_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_mk_data_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_zero_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_data_wp Γ hED⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_hash_wp Γ hLD⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_depth_wp Γ hLD⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_has_mvar_wp Γ hLD⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_has_param_wp Γ hLD⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_list_cons_wp Γ hAlloc hDec hSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_name_mk_num_wp Γ hNH hNumH hMix hAlloc hDec hSet hSetU64⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_string_eq_wp Γ hStrSz hStrAt⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_mk_succ_wp Γ hLD hDec hMix hLMkData hAlloc hSet hSetU64⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_mk_max_raw_wp Γ hLD hDec hMix hLMkData hAlloc hSet hSetU64⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_mk_imax_raw_wp Γ hLD hDec hMix hLMkData hAlloc hSet hSetU64⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_mk_param_wp Γ hNH hMix hLMkData hAlloc hDec hSet hSetU64⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_mk_mvar_wp Γ hNH hMix hLMkData hAlloc hDec hSet hSetU64⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_ctor_rank_wp Γ hTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_int_eq_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_substring_repair_pos_wp Γ hStrSz hStrAt⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_substring_raw_eq_wp Γ hGet hRepPos hStrAt⟩,
    trivial⟩

theorem lkCoreExprReplaceSegCert :
    SegCert (lkCoreLeanObjSpecs ++ lkCoreNameLevelSpecs)
      lkCoreExprReplace_fns lkCoreExprReplaceSpecs := by
  intro Γ hDeps hOwn
  obtain ⟨hObj, hNl⟩ := sat_append_split hDeps
  have hTag : Γ.Has "lk_obj_tag" lkObjTagSpec :=
    has_of_sat_mem hObj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hDec : Γ.Has "lk_dec" lkDecCoreSpec :=
    has_of_sat_mem hObj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec :=
    has_of_sat_mem hObj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec :=
    has_of_sat_mem hObj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec :=
    has_of_sat_mem hObj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec :=
    has_of_sat_mem hObj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec :=
    has_of_sat_mem hObj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec :=
    has_of_sat_mem hObj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hED : Γ.Has "lk_expr_data" lkExprDataSpec :=
    has_of_sat_mem hObj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hMix : Γ.Has "lk_mix_hash" lkMixHashSpec :=
    has_of_sat_mem hNl (by
      dsimp only [lkCoreNameLevelSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hMix32 : Γ.Has "lk_mix_hash32" lkMixHash32Spec :=
    has_of_sat_mem hNl (by
      dsimp only [lkCoreNameLevelSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hNatH : Γ.Has "lk_nat_hash" lkNatHashSpec :=
    has_of_sat_mem hNl (by
      dsimp only [lkCoreNameLevelSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hNH : Γ.Has "lk_name_hash" lkNameHashSpec :=
    has_of_sat_mem hNl (by
      dsimp only [lkCoreNameLevelSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hLH : Γ.Has "lk_level_hash" lkLevelHashSpec :=
    has_of_sat_mem hNl (by
      dsimp only [lkCoreNameLevelSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hHM : Γ.Has "lk_level_has_mvar" lkLevelHasMVarSpec :=
    has_of_sat_mem hNl (by
      dsimp only [lkCoreNameLevelSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hHP : Γ.Has "lk_level_has_param" lkLevelHasParamSpec :=
    has_of_sat_mem hNl (by
      dsimp only [lkCoreNameLevelSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkCoreExprReplaceSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hAppData : Γ.Has "lk_expr_mk_app_data" lkExprMkAppDataSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkCoreExprReplaceSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hRepHash : Γ.Has "lk_rep_hash" lkRepHashSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkCoreExprReplaceSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hLLH : Γ.Has "lk_list_level_hash" lkListLevelHashSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkCoreExprReplaceSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hLLF : Γ.Has "lk_list_level_flags" lkListLevelFlagsSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkCoreExprReplaceSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  simp only [TableImpl, lkCoreExprReplace_fns, lkCoreExprReplaceSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_data_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_app_data_wp Γ hMix32⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_hash_wp Γ hED⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_approx_depth_wp Γ hED⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_has_fvar_wp Γ hED⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_has_expr_mvar_wp Γ hED⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_has_level_mvar_wp Γ hED⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_has_level_param_wp Γ hED⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_has_mvar_wp Γ hED⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_loose_bvar_range_wp Γ hED⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_has_loose_bvars_wp Γ hED⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_binder_info_wp Γ hTag hGetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_let_nondep_wp Γ hTag hGetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_bvar_wp Γ hDec hMix hMkData hAlloc hSet hSetU64⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_app_wp Γ hDec hED hAppData hAlloc hSet hSetU64⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_is_likely_unshared_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rep_hash_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rep_cache_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rep_cache_lookup_wp Γ hRepHash⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_lit_mk_nat_wp Γ hDec hAlloc hSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_lit_mk_str_wp Γ hDec hAlloc hSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_list_level_hash_wp Γ hGet hMix hLH⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_list_level_flags_wp Γ hGet hHM hHP⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_fvar_wp Γ hDec hAlloc hSet hSetU64 hMix hNH hMkData⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_mvar_wp Γ hDec hAlloc hSet hSetU64 hMix hNH hMkData⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_sort_wp Γ hDec hAlloc hSet hSetU64 hMix hLH hHM hHP hMkData⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_const_wp Γ hDec hAlloc hSet hSetU64 hMix hNH hLLH hLLF hMkData⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_mdata_wp Γ hDec hAlloc hSet hSetU64 hED hMix32 hMkData⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_proj_wp Γ hDec hAlloc hSet hSetU64 hED hMix hMix32 hNH hNatH
      hMkData⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_lam_wp Γ hDec hAlloc hSet hSetU8 hSetU64 hED hMix32 hMkData⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_forall_wp Γ hDec hAlloc hSet hSetU8 hSetU64 hED hMix32 hMkData⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_let_wp Γ hDec hAlloc hSet hSetU8 hSetU64 hED hMix32 hMkData⟩,
    trivial⟩

theorem lkCoreStrUpdatersSegCert :
    SegCert (multiHeapSpecs ++ lkCoreLeanObjSpecs ++ lkCoreNameLevelSpecs ++
      lkCoreExprReplaceSpecs) lkCoreStrUpdaters_fns lkCoreStrUpdatersSpecs := by
  intro Γ hDeps hOwn
  obtain ⟨hMhObjNl, hEr⟩ := sat_append_split hDeps
  obtain ⟨hMhObj, hNl⟩ := sat_append_split hMhObjNl
  obtain ⟨hMh, hObj⟩ := sat_append_split hMhObj
  have hMalloc := has_c0_mheap_malloc hMh.right
  have hFree := has_c0_mheap_free hMh.right
  have hRealloc := has_c0_mheap_realloc hMh.right
  have hTag : Γ.Has "lk_obj_tag" lkObjTagSpec :=
    has_of_sat_mem hObj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hInc : Γ.Has "lk_inc" lkIncSpec :=
    has_of_sat_mem hObj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hDec : Γ.Has "lk_dec" lkDecCoreSpec :=
    has_of_sat_mem hObj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec :=
    has_of_sat_mem hObj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec :=
    has_of_sat_mem hObj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec :=
    has_of_sat_mem hObj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec :=
    has_of_sat_mem hObj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hStrSz : Γ.Has "lk_string_size" lkStringSizeSpec :=
    has_of_sat_mem hObj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hStrAt : Γ.Has "lk_string_byte_at" lkStringByteAtSpec :=
    has_of_sat_mem hObj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hNatBeq : Γ.Has "lk_nat_beq" lkNatBeqSpec :=
    has_of_sat_mem hObj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hNatBle : Γ.Has "lk_nat_ble" lkNatBleSpec :=
    has_of_sat_mem hObj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hMix : Γ.Has "lk_mix_hash" lkMixHashSpec :=
    has_of_sat_mem hNl (by
      dsimp only [lkCoreNameLevelSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hNatH : Γ.Has "lk_nat_hash" lkNatHashSpec :=
    has_of_sat_mem hNl (by
      dsimp only [lkCoreNameLevelSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hNH : Γ.Has "lk_name_hash" lkNameHashSpec :=
    has_of_sat_mem hNl (by
      dsimp only [lkCoreNameLevelSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hLD : Γ.Has "lk_level_data" lkLevelDataSpec :=
    has_of_sat_mem hNl (by
      dsimp only [lkCoreNameLevelSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hHM : Γ.Has "lk_level_has_mvar" lkLevelHasMVarSpec :=
    has_of_sat_mem hNl (by
      dsimp only [lkCoreNameLevelSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hHP : Γ.Has "lk_level_has_param" lkLevelHasParamSpec :=
    has_of_sat_mem hNl (by
      dsimp only [lkCoreNameLevelSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hStrEq : Γ.Has "lk_string_eq" lkStringEqSpec :=
    has_of_sat_mem hNl (by
      dsimp only [lkCoreNameLevelSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hMkSucc : Γ.Has "lk_level_mk_succ" lkLevelMkSuccSpec :=
    has_of_sat_mem hNl (by
      dsimp only [lkCoreNameLevelSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec :=
    has_of_sat_mem hEr (by
      dsimp only [lkCoreExprReplaceSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hBI : Γ.Has "lk_expr_binder_info" lkExprBinderInfoSpec :=
    has_of_sat_mem hEr (by
      dsimp only [lkCoreExprReplaceSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hND : Γ.Has "lk_expr_let_nondep" lkExprLetNondepSpec :=
    has_of_sat_mem hEr (by
      dsimp only [lkCoreExprReplaceSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppSpec :=
    has_of_sat_mem hEr (by
      dsimp only [lkCoreExprReplaceSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hRepHash : Γ.Has "lk_rep_hash" lkRepHashSpec :=
    has_of_sat_mem hEr (by
      dsimp only [lkCoreExprReplaceSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hMkSort : Γ.Has "lk_expr_mk_sort" lkExprMkSortSpec :=
    has_of_sat_mem hEr (by
      dsimp only [lkCoreExprReplaceSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hMkConst : Γ.Has "lk_expr_mk_const" lkExprMkConstSpec :=
    has_of_sat_mem hEr (by
      dsimp only [lkCoreExprReplaceSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hMkMData : Γ.Has "lk_expr_mk_mdata" lkExprMkMDataSpec :=
    has_of_sat_mem hEr (by
      dsimp only [lkCoreExprReplaceSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hMkProj : Γ.Has "lk_expr_mk_proj" lkExprMkProjSpec :=
    has_of_sat_mem hEr (by
      dsimp only [lkCoreExprReplaceSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hMkLam : Γ.Has "lk_expr_mk_lam" (lkExprMkBinderSpec 6 29#32) :=
    has_of_sat_mem hEr (by
      dsimp only [lkCoreExprReplaceSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hMkForall : Γ.Has "lk_expr_mk_forall" (lkExprMkBinderSpec 7 31#32) :=
    has_of_sat_mem hEr (by
      dsimp only [lkCoreExprReplaceSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hMkLet : Γ.Has "lk_expr_mk_let" lkExprMkLetSpec :=
    has_of_sat_mem hEr (by
      dsimp only [lkCoreExprReplaceSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hHsb : Γ.Has "lk_hash_str_bytes" lkHashStrBytesSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkCoreStrUpdatersSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hSH : Γ.Has "lk_string_hash" lkStringHashSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkCoreStrUpdatersSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hLitH : Γ.Has "lk_lit_hash" lkLitHashSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkCoreStrUpdatersSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hRepGrow : Γ.Has "lk_rep_cache_grow" lkRepCacheGrowSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkCoreStrUpdatersSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hStrCmp : Γ.Has "lk_string_cmp" lkStringCmpSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkCoreStrUpdatersSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hNatCmp : Γ.Has "lk_nat_cmp" lkNatCmpSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkCoreStrUpdatersSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hNEq : Γ.Has "lk_name_eq" lkNameEqSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkCoreStrUpdatersSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hQCmp : Γ.Has "lk_name_quick_cmp" lkNameQuickCmpSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkCoreStrUpdatersSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hOff : Γ.Has "lk_level_get_offset" lkLevelGetOffsetSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkCoreStrUpdatersSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hExp : Γ.Has "lk_level_is_explicit" lkLevelIsExplicitSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkCoreStrUpdatersSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hAZ : Γ.Has "lk_level_is_always_zero" lkLevelIsAlwaysZeroSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkCoreStrUpdatersSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hLEq : Γ.Has "lk_level_eq" lkLevelEqSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkCoreStrUpdatersSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  simp only [TableImpl, lkCoreStrUpdaters_fns, lkCoreStrUpdatersSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, lk_hash_str_bytes_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_string_hash_wp Γ hStrSz hHsb⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_name_mk_str_wp Γ hDec hAlloc hSet hSetU64 hMix hNH hSH⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_lit_hash_wp Γ hTag hGet hNatH hSH⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_lit_wp Γ hDec hAlloc hSet hSetU64 hMix hLitH hMkData⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_update_app_wp Γ hInc hDec hGet hMkApp⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_update_lam_wp Γ hInc hDec hGet hBI hMkLam⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_update_forall_wp Γ hInc hDec hGet hBI hMkForall⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_update_let_wp Γ hInc hDec hGet hND hMkLet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_update_mdata_wp Γ hInc hDec hGet hMkMData⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_update_proj_wp Γ hInc hDec hGet hMkProj⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_update_sort_wp Γ hInc hDec hGet hMkSort⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_update_const_wp Γ hInc hDec hGet hMkConst⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_update_binding_bi_wp Γ hTag hInc hDec hGet hBI hMkLam hMkForall⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rep_cache_destroy_wp Γ hFree hDec⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rep_cache_grow_wp Γ hMalloc hFree hRepHash⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rep_cache_insert_wp Γ hInc hDec hRepHash hRepGrow⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_lit_eq_wp Γ hTag hGet hStrEq hNatBeq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_is_atomic_wp Γ hTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_get_app_fn_wp Γ hTag hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_get_app_num_args_wp Γ hTag hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_string_cmp_wp Γ hStrSz hStrAt⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_cmp_wp Γ hNatBeq hNatBle⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_name_eq_wp Γ hTag hGet hNH hStrEq hNatBeq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_name_get_root_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_name_is_prefix_of_wp Γ hGet hNEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_name_quick_cmp_wp Γ hTag hGet hNH hStrCmp hNatCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_name_quick_lt_wp Γ hQCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_list_len_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_mk_one_wp Γ hMkSucc⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_is_one_wp Γ hTag hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_get_offset_wp Γ hTag hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_get_level_offset_wp Γ hTag hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_is_explicit_wp Γ hTag hGet hHM hHP⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_is_already_norm_cheap_wp Γ hTag hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_lookup_param_wp Γ hGet hNEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_is_never_zero_wp Γ hMalloc hFree hRealloc hTag hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_is_always_zero_wp Γ hMalloc hFree hRealloc hTag hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_normalizes_to_zero_wp Γ hAZ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_eq_wp Γ hMalloc hFree hRealloc hTag hGet hLD hNEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_list_eq_wp Γ hGet hLEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_subsumes_wp Γ hTag hGet hExp hOff hLEq⟩,
    trivial⟩

/-- Closed whole-module segment certificate for all `164` verified `LK-2b` kernel functions. -/
theorem lkCoreCert : SegCert [] lkCoreCertMod.fns lkCoreCertSpecs := by
  intro Γ _hDeps hOwn
  obtain ⟨hRest0, hSu⟩ := sat_append_split hOwn
  obtain ⟨hRest1, hEr⟩ := sat_append_split hRest0
  obtain ⟨hMhObj, hNl⟩ := sat_append_split hRest1
  obtain ⟨hMh, hObj⟩ := sat_append_split hMhObj
  have hMhImpl := c0MultiHeapCert Γ (Env.Sat.nil Γ) hMh
  have hObjImpl := lkCoreLeanObjSegCert Γ hMh hObj
  have hNlImpl := lkCoreNameLevelSegCert Γ hObj hNl
  have hObjNl : Γ.Sat (lkCoreLeanObjSpecs ++ lkCoreNameLevelSpecs) :=
    Env.Sat.append hObj hNl
  have hErImpl := lkCoreExprReplaceSegCert Γ hObjNl hEr
  have hSuImpl := lkCoreStrUpdatersSegCert Γ hRest0 hSu
  have hLenMh : c0MultiHeapMod.fns.length = multiHeapSpecs.length := by
    have h := congrArg List.length multiHeapSpecs_sigs
    simp only [List.length_map] at h; exact h.symm
  have h1 := tableImpl_append hLenMh hMhImpl hObjImpl
  have h2 := tableImpl_append (by simp only [List.length_append, hLenMh]; rfl) h1 hNlImpl
  have h3 := tableImpl_append (by simp only [List.length_append, hLenMh]; rfl) h2 hErImpl
  exact tableImpl_append (by simp only [List.length_append, hLenMh]; rfl) h3 hSuImpl

theorem lkCoreCertEnv_sat : lkCoreCertEnv.Sat lkCoreCertSpecs :=
  Env.Sat.ofTable_self lkCoreCertSpecs_nodup

theorem lkCoreCertMod_allFns_wf : AllFns Fn.Wf lkCoreCertMod.fns := by
  have hObjWf : AllFns Fn.Wf lkCoreLeanObj_fns := by
    simp only [AllFns, lkCoreLeanObj_fns]
    exact ⟨lk_rt_init_wf, lk_box_wf, lk_unbox_wf, lk_is_scalar_wf, lk_obj_tag_wf,
      lk_is_exclusive_wf, lk_inc_n_wf, lk_inc_wf,
      lk_del_push_wf, lk_dec_child_wf, lk_drop_children_wf, lk_dec_wf,
      lk_alloc_ctor_wf, lk_ctor_get_wf, lk_ctor_set_wf,
      lk_ctor_get_uint8_wf, lk_ctor_set_uint8_wf,
      lk_ctor_get_uint64_wf, lk_ctor_set_uint64_wf, lk_expr_data_wf,
      lk_string_size_wf, lk_string_byte_at_wf, lk_string_len_wf, lk_array_size_wf,
      lk_alloc_string_wf, lk_nat_beq_wf, lk_nat_ble_wf, trivial⟩
  have hNlWf : AllFns Fn.Wf lkCoreNameLevel_fns := by
    simp only [AllFns, lkCoreNameLevel_fns]
    exact ⟨lk_mix_hash_wf, lk_mix_hash32_wf, lk_nat_hash_wf, lk_name_num_hash_part_wf,
      lk_name_anon_wf, lk_name_hash_wf,
      lk_list_nil_wf, lk_list_head_wf, lk_list_tail_wf,
      lk_level_mk_data_wf, lk_level_zero_wf, lk_level_data_wf,
      lk_level_hash_wf, lk_level_depth_wf, lk_level_has_mvar_wf, lk_level_has_param_wf,
      lk_list_cons_wf, lk_name_mk_num_wf, lk_string_eq_wf,
      lk_level_mk_succ_wf, lk_level_mk_max_raw_wf, lk_level_mk_imax_raw_wf,
      lk_level_mk_param_wf, lk_level_mk_mvar_wf, lk_level_ctor_rank_wf,
      lk_int_eq_wf, lk_substring_repair_pos_wf, lk_substring_raw_eq_wf, trivial⟩
  have hErWf : AllFns Fn.Wf lkCoreExprReplace_fns := by
    simp only [AllFns, lkCoreExprReplace_fns]
    exact ⟨lk_expr_mk_data_wf, lk_expr_mk_app_data_wf,
      lk_expr_hash_wf, lk_expr_approx_depth_wf,
      lk_expr_has_fvar_wf, lk_expr_has_expr_mvar_wf, lk_expr_has_level_mvar_wf,
      lk_expr_has_level_param_wf, lk_expr_has_mvar_wf,
      lk_expr_loose_bvar_range_wf, lk_expr_has_loose_bvars_wf,
      lk_expr_binder_info_wf, lk_expr_let_nondep_wf,
      lk_expr_mk_bvar_wf, lk_expr_mk_app_wf,
      lk_is_likely_unshared_wf, lk_rep_hash_wf, lk_rep_cache_init_wf, lk_rep_cache_lookup_wf,
      lk_lit_mk_nat_wf, lk_lit_mk_str_wf,
      lk_list_level_hash_wf, lk_list_level_flags_wf,
      lk_expr_mk_fvar_wf, lk_expr_mk_mvar_wf, lk_expr_mk_sort_wf, lk_expr_mk_const_wf,
      lk_expr_mk_mdata_wf, lk_expr_mk_proj_wf, lk_expr_mk_lam_wf, lk_expr_mk_forall_wf,
      lk_expr_mk_let_wf, trivial⟩
  have hSuWf : AllFns Fn.Wf lkCoreStrUpdaters_fns := by
    simp only [AllFns, lkCoreStrUpdaters_fns]
    exact ⟨lk_hash_str_bytes_wf, lk_string_hash_wf, lk_name_mk_str_wf, lk_lit_hash_wf,
      lk_expr_mk_lit_wf, lk_expr_update_app_wf, lk_expr_update_lam_wf, lk_expr_update_forall_wf,
      lk_expr_update_let_wf, lk_expr_update_mdata_wf, lk_expr_update_proj_wf,
      lk_expr_update_sort_wf, lk_expr_update_const_wf, lk_expr_update_binding_bi_wf,
      lk_rep_cache_destroy_wf, lk_rep_cache_grow_wf, lk_rep_cache_insert_wf,
      lk_lit_eq_wf, lk_expr_is_atomic_wf, lk_expr_get_app_fn_wf, lk_expr_get_app_num_args_wf,
      lk_string_cmp_wf, lk_nat_cmp_wf, lk_name_eq_wf, lk_name_get_root_wf,
      lk_name_is_prefix_of_wf, lk_name_quick_cmp_wf, lk_name_quick_lt_wf,
      lk_list_len_wf, lk_level_mk_one_wf, lk_level_is_one_wf,
      lk_level_get_offset_wf, lk_level_get_level_offset_wf,
      lk_level_is_explicit_wf, lk_level_is_already_norm_cheap_wf, lk_level_lookup_param_wf,
      lk_level_is_never_zero_wf, lk_level_is_always_zero_wf, lk_level_normalizes_to_zero_wf,
      lk_level_eq_wf, lk_level_list_eq_wf, lk_level_subsumes_wf, trivial⟩
  exact allFns_append
    (allFns_append (allFns_append (allFns_append c0MultiHeapMod_allFns_wf hObjWf) hNlWf) hErWf)
    hSuWf

theorem lkCoreCertMod_tableImpl :
    TableImpl lkCoreCertEnv lkCoreCertMod.fns lkCoreCertSpecs :=
  lkCoreCert lkCoreCertEnv (Env.Sat.nil lkCoreCertEnv) lkCoreCertEnv_sat

/-- Closed whole-module soundness proof for `lkCoreCertMod` (`164` acyclic fns). -/
theorem lkCoreCertMod_moduleOk : ModuleOk lkCoreCertEnv lkCoreCertMod :=
  ModuleOk.ofCanonicalTrie lkCoreCertMod_checkAcyclicTrie lkCoreCertMod_allFns_wf
    (by have h := congrArg (List.map Prod.fst) lkCoreCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)
    (fun Γ hOwn => lkCoreCert Γ (Env.Sat.nil Γ) hOwn)

theorem lkCoreCertMod_fn_sound {fn : Fn} (hfn : fn ∈ lkCoreCertMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : lkCoreCertEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp lkCoreCertEnv fn.body xs m Q X :=
  Env.ofTable_sound (Module.fns_namesNodup_of_checkAcyclicTrie lkCoreCertMod_checkAcyclicTrie)
    lkCoreCertMod_tableImpl fn hfn xs m Q X hspec

end

/-! ## 2. Closed Public API Soundness Corollaries under `lkCoreCertEnv` -/

private theorem env_sat_all :
    lkCoreCertEnv.Sat multiHeapSpecs ∧
    lkCoreCertEnv.Sat lkCoreLeanObjSpecs ∧
    lkCoreCertEnv.Sat lkCoreNameLevelSpecs ∧
    lkCoreCertEnv.Sat lkCoreExprReplaceSpecs ∧
    lkCoreCertEnv.Sat lkCoreStrUpdatersSpecs := by
  obtain ⟨h0, hSu⟩ := sat_append_split lkCoreCertEnv_sat
  obtain ⟨h1, hEr⟩ := sat_append_split h0
  obtain ⟨h2, hNl⟩ := sat_append_split h1
  obtain ⟨hMh, hObj⟩ := sat_append_split h2
  exact ⟨hMh, hObj, hNl, hEr, hSu⟩

private theorem has_obj {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : ⟨nm, as, bs, S, false⟩ ∈ lkCoreLeanObjSpecs) : lkCoreCertEnv.Has nm S :=
  has_of_sat_mem env_sat_all.2.1 h

private theorem has_nl {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : ⟨nm, as, bs, S, false⟩ ∈ lkCoreNameLevelSpecs) : lkCoreCertEnv.Has nm S :=
  has_of_sat_mem env_sat_all.2.2.1 h

private theorem has_er {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : ⟨nm, as, bs, S, false⟩ ∈ lkCoreExprReplaceSpecs) : lkCoreCertEnv.Has nm S :=
  has_of_sat_mem env_sat_all.2.2.2.1 h

private theorem has_su {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : ⟨nm, as, bs, S, false⟩ ∈ lkCoreStrUpdatersSpecs) : lkCoreCertEnv.Has nm S :=
  has_of_sat_mem env_sat_all.2.2.2.2 h

public section

theorem lk_mix_hash_sound :
    ∀ xs m Q X, lkMixHashSpec xs m Q X → Func.wp lkCoreCertEnv lk_mix_hash.body xs m Q X :=
  lk_mix_hash_wp lkCoreCertEnv

theorem lk_mix_hash32_sound :
    ∀ xs m Q X, lkMixHash32Spec xs m Q X → Func.wp lkCoreCertEnv lk_mix_hash32.body xs m Q X :=
  lk_mix_hash32_wp lkCoreCertEnv

theorem lk_name_hash_sound :
    ∀ xs m Q X, lkNameHashSpec xs m Q X → Func.wp lkCoreCertEnv lk_name_hash.body xs m Q X :=
  lk_name_hash_wp lkCoreCertEnv (has_obj (by
    dsimp only [lkCoreLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_level_mk_data_sound :
    ∀ xs m Q X, lkLevelMkDataSpec xs m Q X →
      Func.wp lkCoreCertEnv lk_level_mk_data.body xs m Q X :=
  lk_level_mk_data_wp lkCoreCertEnv

theorem lk_level_data_sound :
    ∀ xs m Q X, lkLevelDataSpec xs m Q X → Func.wp lkCoreCertEnv lk_level_data.body xs m Q X :=
  lk_level_data_wp lkCoreCertEnv (has_obj (by
    dsimp only [lkCoreLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_level_hash_sound :
    ∀ xs m Q X, lkLevelHashSpec xs m Q X → Func.wp lkCoreCertEnv lk_level_hash.body xs m Q X :=
  lk_level_hash_wp lkCoreCertEnv (has_nl (by
    dsimp only [lkCoreNameLevelSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_level_depth_sound :
    ∀ xs m Q X, lkLevelDepthSpec xs m Q X → Func.wp lkCoreCertEnv lk_level_depth.body xs m Q X :=
  lk_level_depth_wp lkCoreCertEnv (has_nl (by
    dsimp only [lkCoreNameLevelSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_level_has_mvar_sound :
    ∀ xs m Q X, lkLevelHasMVarSpec xs m Q X →
      Func.wp lkCoreCertEnv lk_level_has_mvar.body xs m Q X :=
  lk_level_has_mvar_wp lkCoreCertEnv (has_nl (by
    dsimp only [lkCoreNameLevelSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_level_has_param_sound :
    ∀ xs m Q X, lkLevelHasParamSpec xs m Q X →
      Func.wp lkCoreCertEnv lk_level_has_param.body xs m Q X :=
  lk_level_has_param_wp lkCoreCertEnv (has_nl (by
    dsimp only [lkCoreNameLevelSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_expr_mk_data_sound :
    ∀ xs m Q X, lkExprMkDataSpec xs m Q X →
      Func.wp lkCoreCertEnv lk_expr_mk_data.body xs m Q X :=
  lk_expr_mk_data_wp lkCoreCertEnv

theorem lk_expr_mk_app_data_sound :
    ∀ xs m Q X, lkExprMkAppDataSpec xs m Q X →
      Func.wp lkCoreCertEnv lk_expr_mk_app_data.body xs m Q X :=
  lk_expr_mk_app_data_wp lkCoreCertEnv (has_nl (by
    dsimp only [lkCoreNameLevelSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_expr_hash_sound :
    ∀ xs m Q X, lkExprHashSpec xs m Q X → Func.wp lkCoreCertEnv lk_expr_hash.body xs m Q X :=
  lk_expr_hash_wp lkCoreCertEnv (has_obj (by
    dsimp only [lkCoreLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_expr_approx_depth_sound :
    ∀ xs m Q X, lkExprApproxDepthSpec xs m Q X →
      Func.wp lkCoreCertEnv lk_expr_approx_depth.body xs m Q X :=
  lk_expr_approx_depth_wp lkCoreCertEnv (has_obj (by
    dsimp only [lkCoreLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_expr_has_fvar_sound :
    ∀ xs m Q X, lkExprHasFVarSpec xs m Q X →
      Func.wp lkCoreCertEnv lk_expr_has_fvar.body xs m Q X :=
  lk_expr_has_fvar_wp lkCoreCertEnv (has_obj (by
    dsimp only [lkCoreLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_expr_has_mvar_sound :
    ∀ xs m Q X, lkExprHasMVarSpec xs m Q X →
      Func.wp lkCoreCertEnv lk_expr_has_mvar.body xs m Q X :=
  lk_expr_has_mvar_wp lkCoreCertEnv (has_obj (by
    dsimp only [lkCoreLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_expr_loose_bvar_range_sound :
    ∀ xs m Q X, lkExprLooseBVarRangeSpec xs m Q X →
      Func.wp lkCoreCertEnv lk_expr_loose_bvar_range.body xs m Q X :=
  lk_expr_loose_bvar_range_wp lkCoreCertEnv (has_obj (by
    dsimp only [lkCoreLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_expr_has_loose_bvars_sound :
    ∀ xs m Q X, lkExprHasLooseBVarsSpec xs m Q X →
      Func.wp lkCoreCertEnv lk_expr_has_loose_bvars.body xs m Q X :=
  lk_expr_has_loose_bvars_wp lkCoreCertEnv (has_obj (by
    dsimp only [lkCoreLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_expr_binder_info_sound :
    ∀ xs m Q X, lkExprBinderInfoSpec xs m Q X →
      Func.wp lkCoreCertEnv lk_expr_binder_info.body xs m Q X :=
  lk_expr_binder_info_wp lkCoreCertEnv
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_expr_let_nondep_sound :
    ∀ xs m Q X, lkExprLetNondepSpec xs m Q X →
      Func.wp lkCoreCertEnv lk_expr_let_nondep.body xs m Q X :=
  lk_expr_let_nondep_wp lkCoreCertEnv
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_expr_mk_bvar_sound :
    ∀ xs m Q X, lkExprMkBVarSpec xs m Q X →
      Func.wp lkCoreCertEnv lk_expr_mk_bvar.body xs m Q X :=
  lk_expr_mk_bvar_wp lkCoreCertEnv
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_nl (by
      dsimp only [lkCoreNameLevelSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_er (by
      dsimp only [lkCoreExprReplaceSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_expr_mk_app_sound :
    ∀ xs m Q X, lkExprMkAppSpec xs m Q X →
      Func.wp lkCoreCertEnv lk_expr_mk_app.body xs m Q X :=
  lk_expr_mk_app_wp lkCoreCertEnv
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_er (by
      dsimp only [lkCoreExprReplaceSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_name_mk_str_sound :
    ∀ xs m Q X, lkNameMkStrSpec xs m Q X →
      Func.wp lkCoreCertEnv lk_name_mk_str.body xs m Q X :=
  lk_name_mk_str_wp lkCoreCertEnv
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_nl (by
      dsimp only [lkCoreNameLevelSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_nl (by
      dsimp only [lkCoreNameLevelSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_su (by
      dsimp only [lkCoreStrUpdatersSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_int_eq_sound :
    ∀ xs m Q X, lkIntEqSpec xs m Q X →
      Func.wp lkCoreCertEnv lk_int_eq.body xs m Q X :=
  lk_int_eq_wp lkCoreCertEnv

theorem lk_substring_raw_eq_sound :
    ∀ xs m Q X, lkSubstringRawEqSpec xs m Q X →
      Func.wp lkCoreCertEnv lk_substring_raw_eq.body xs m Q X :=
  lk_substring_raw_eq_wp lkCoreCertEnv
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_nl (by
      dsimp only [lkCoreNameLevelSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_expr_mk_let_sound :
    ∀ xs m Q X, lkExprMkLetSpec xs m Q X →
      Func.wp lkCoreCertEnv lk_expr_mk_let.body xs m Q X :=
  lk_expr_mk_let_wp lkCoreCertEnv
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_nl (by
      dsimp only [lkCoreNameLevelSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_er (by
      dsimp only [lkCoreExprReplaceSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_expr_mk_lit_sound :
    ∀ xs m Q X, lkExprMkLitSpec xs m Q X →
      Func.wp lkCoreCertEnv lk_expr_mk_lit.body xs m Q X :=
  lk_expr_mk_lit_wp lkCoreCertEnv
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_nl (by
      dsimp only [lkCoreNameLevelSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_su (by
      dsimp only [lkCoreStrUpdatersSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_er (by
      dsimp only [lkCoreExprReplaceSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_expr_update_app_sound :
    ∀ xs m Q X, lkExprUpdateAppSpec xs m Q X →
      Func.wp lkCoreCertEnv lk_expr_update_app.body xs m Q X :=
  lk_expr_update_app_wp lkCoreCertEnv
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_er (by
      dsimp only [lkCoreExprReplaceSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_expr_update_let_sound :
    ∀ xs m Q X, lkExprUpdateLetSpec xs m Q X →
      Func.wp lkCoreCertEnv lk_expr_update_let.body xs m Q X :=
  lk_expr_update_let_wp lkCoreCertEnv
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by
      dsimp only [lkCoreLeanObjSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_er (by
      dsimp only [lkCoreExprReplaceSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_er (by
      dsimp only [lkCoreExprReplaceSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_is_likely_unshared_sound :
    ∀ xs m Q X, lkIsLikelyUnsharedSpec xs m Q X →
      Func.wp lkCoreCertEnv lk_is_likely_unshared.body xs m Q X :=
  lk_is_likely_unshared_wp lkCoreCertEnv

theorem lk_rep_cache_init_sound :
    ∀ xs m Q X, lkRepCacheInitSpec xs m Q X →
      Func.wp lkCoreCertEnv lk_rep_cache_init.body xs m Q X :=
  lk_rep_cache_init_wp lkCoreCertEnv

theorem lk_rep_cache_lookup_sound :
    ∀ xs m Q X, lkRepCacheLookupSpec xs m Q X →
      Func.wp lkCoreCertEnv lk_rep_cache_lookup.body xs m Q X :=
  lk_rep_cache_lookup_wp lkCoreCertEnv (has_er (by
    dsimp only [lkCoreExprReplaceSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_rep_cache_lookup_twoZone_cert
    {rt c key es mask len : BitVec 64} {off : BitVec 32}
    {f : Nat → LkExpr → LkExpr} {H_in H_out : LkHeapMap} {P : LkPersistMap}
    {slots : List LkRepEntryVal} {e : LkExpr} {R : Mem 64 → Prop} {m m_in : Mem 64}
    (htz : LkTwoZoneInv rt H_in P m_in)
    (hinv : ReplaceCacheInv f H_in H_out P slots)
    (hreal : e.Realizes H_in P key)
    (hcap_eq : mask.toNat + 1 = slots.length) (hcap_lt : slots.length < 2 ^ 64)
    (hm : (cell64 (c + 384#64) es ⋆ cell64 (c + 392#64) mask ⋆
           cell64 (c + 400#64) len ⋆ lkRepEntriesMem es slots ⋆ R) m) :
    Func.wp lkCoreCertEnv lk_rep_cache_lookup.body (c, key, off, ()) m
      (fun (r, ()) m' => m' = m ∧ (r ≠ 0#64 → (f off.toNat e).Realizes H_out P r))
      (fun _ _ _ _ => False) :=
  lk_rep_cache_lookup_twoZone_sound lkCoreCertEnv
    (has_er (by
      dsimp only [lkCoreExprReplaceSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    htz hinv hreal hcap_eq hcap_lt hm

/-! ## 3. Concrete `Mem 64` Non-Vacuity Witnesses (`XPost := False`, `<= std3`) -/

/-- Non-vacuity witness (`XPost := False`, `<= std3`):
Runs `lk_level_mk_data`, `lk_expr_mk_data`, and `lk_expr_mk_app_data` on empty `Mem 64`,
verifying exact upstream Lean `4.37.0` 64-bit `Level.Data` & `Expr.Data` bit-packing matching
`(LkExpr.app (LkExpr.bvar 3) (LkExpr.fvar .anonymous)).data`! -/
theorem nv_lk_expr_and_level_data :
    let eB := LkExpr.bvar 3
    let eF := LkExpr.fvar .anonymous
    let eApp := LkExpr.app eB eF
    Func.wp lkCoreCertEnv lk_level_mk_data.body (0x12345678#64, 2#64, 0#32, 1#32, ()) ∅
      (fun (ld, ()) m1 =>
        lkLvlDataHash ld = 0x12345678#64 ∧
        lkLvlDataDepth ld = 2 ∧
        lkLvlDataHasMVar ld = false ∧
        lkLvlDataHasParam ld = true ∧
        Func.wp lkCoreCertEnv lk_expr_mk_data.body
          ((lkMixHash 7#64 3#64).setWidth 32, 4#64, 0#32, 0#32, ()) m1
          (fun (dB, ()) m2 =>
            dB = eB.data ∧
            Func.wp lkCoreCertEnv lk_expr_mk_data.body
              ((lkMixHash 13#64 (lkMixHash 0#64 1723#64)).setWidth 32, 0#64, 0#32, 1#32, ()) m2
              (fun (dF, ()) m3 =>
                dF = eF.data ∧
                Func.wp lkCoreCertEnv lk_expr_mk_app_data.body (dB, dF, ()) m3
                  (fun (dA, ()) _ =>
                    dA = eApp.data ∧
                    lkDataApproxDepth dA = 1 ∧
                    lkDataLooseBVarRange dA = 4 ∧
                    lkDataHasFVar dA = true ∧
                    lkDataHasExprMVar dA = false)
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  dsimp only
  apply lk_level_mk_data_sound
  dsimp only [lkLevelMkDataSpec]
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  apply lk_expr_mk_data_sound
  dsimp only [lkExprMkDataSpec]
  have hdB : lkExprMkDataFlags ((lkMixHash 7#64 3#64).setWidth 32) (4#64).toNat (0#32).toNat 0#32 =
      (LkExpr.bvar 3).data := by decide
  refine ⟨hdB, ?_⟩
  apply lk_expr_mk_data_sound
  dsimp only [lkExprMkDataSpec]
  have hdF : lkExprMkDataFlags ((lkMixHash 13#64 (lkMixHash 0#64 1723#64)).setWidth 32)
      (0#64).toNat (0#32).toNat 1#32 = (LkExpr.fvar .anonymous).data := by decide
  refine ⟨hdF, ?_⟩
  apply lk_expr_mk_app_data_sound
  dsimp only [lkExprMkAppDataSpec]
  rw [hdB, hdF]
  refine ⟨rfl, by decide, by decide, by decide, by decide⟩

/-- Non-vacuity witness (`XPost := False`, `<= std3`):
On a concrete contiguous `456`-byte `Mem 64` containing a `lam` `Expr` header (`tag = 6`,
`other = 3`, `Expr.Data` at `+32`, `BinderInfo = implicit (1)` at `+40`) and a `408`-byte
`LkReplaceCache` slab at `+48`:
1. `lk_expr_binder_info` returns `1#32` (`LK_BI_IMPLICIT`),
2. `lk_expr_loose_bvar_range` and `lk_expr_has_fvar` read the exact cached `Expr.Data` fields,
3. `lk_rep_cache_init` initializes all 16 inline slots,
4. `lk_rep_cache_lookup` probes the initialized cache and returns `0#64` (miss). -/
theorem nv_lk_expr_accessors_and_rep_cache :
    let pE : BitVec 64 := 0x1000#64
    let pC : BitVec 64 := 0x1030#64
    let hdr : LeanObjHdr := lkMkCtorHdr 6 3 9
    let ed : BitVec 64 := (LkExpr.app (LkExpr.bvar 3) (LkExpr.fvar .anonymous)).data
    let m0 : Mem 64 :=
      (Int.toBytes 8 hdr.toWord.toInt ++
       List.replicate 24 (0 : UInt8) ++
       Int.toBytes 8 ed.toInt ++
       Int.toBytes 1 (1#8 : BitVec 8).toInt ++
       List.replicate 7 (0 : UInt8) ++
       List.replicate 408 (0 : UInt8)).At pE
    Func.wp lkCoreCertEnv lk_expr_binder_info.body (pE, ()) m0
      (fun (bi, ()) m1 =>
        bi = 1#32 ∧
        Func.wp lkCoreCertEnv lk_expr_loose_bvar_range.body (pE, ()) m1
          (fun (bvr, ()) m2 =>
            bvr = 4#64 ∧
            Func.wp lkCoreCertEnv lk_expr_has_fvar.body (pE, ()) m2
              (fun (hfv, ()) m3 =>
                hfv = 1#32 ∧
                Func.wp lkCoreCertEnv lk_rep_cache_init.body (pC, ()) m3
                  (fun () m4 =>
                    Func.wp lkCoreCertEnv lk_rep_cache_lookup.body (pC, pE, 0#32, ()) m4
                      (fun (res, ()) _ => res = 0#64)
                      (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  dsimp only
  let pE : BitVec 64 := 0x1000#64
  let pC : BitVec 64 := 0x1030#64
  let hdr : LeanObjHdr := lkMkCtorHdr 6 3 9
  let ed : BitVec 64 := (LkExpr.app (LkExpr.bvar 3) (LkExpr.fvar .anonymous)).data
  let bHdr := Int.toBytes 8 hdr.toWord.toInt
  let bGap1 := List.replicate 24 (0 : UInt8)
  let bEd := Int.toBytes 8 ed.toInt
  let bBi := Int.toBytes 1 (1#8 : BitVec 8).toInt
  let bGap2 := List.replicate 7 (0 : UInt8)
  let bCache := List.replicate 408 (0 : UInt8)
  let m0 : Mem 64 := (bHdr ++ bGap1 ++ bEd ++ bBi ++ bGap2 ++ bCache).At pE
  have hm0 :
      (LeanObjHdr.bytesRep.atPtr pE hdr ⋆ cell64 (pE + 32#64) ed ⋆
       cell (t := i8) (pE + 40#64) 1#8 ⋆ region pC 408 ⋆
       (Eq (bGap1.At (pE + 8#64)) ⋆ Eq (bGap2.At (pE + 41#64)))) m0 := by
    have hlHdr : bHdr.length = 8 := Int.toBytes_length 8 _
    have hlGap1 : bGap1.length = 24 := List.length_replicate
    have hlEd : bEd.length = 8 := Int.toBytes_length 8 _
    have hlBi : bBi.length = 1 := Int.toBytes_length 1 _
    have hlGap2 : bGap2.length = 7 := List.length_replicate
    have hlCache : bCache.length = 408 := List.length_replicate
    have h0 : Eq ((bHdr ++ (bGap1 ++ (bEd ++ (bBi ++ (bGap2 ++ bCache))))).At pE) m0 := by
      simp only [m0, List.append_assoc]
    rw [eq_append_At pE bHdr _
      (by simp only [List.length_append, hlHdr, hlGap1, hlEd, hlBi, hlGap2, hlCache]; omega),
      hlHdr] at h0
    rw [eq_append_At (pE + 8#64) bGap1 _
      (by simp only [List.length_append, hlGap1, hlEd, hlBi, hlGap2, hlCache]; omega),
      hlGap1, show pE + 8#64 + 24#64 = pE + 32#64 from rfl] at h0
    rw [eq_append_At (pE + 32#64) bEd _
      (by simp only [List.length_append, hlEd, hlBi, hlGap2, hlCache]; omega),
      hlEd, show pE + 32#64 + 8#64 = pE + 40#64 from rfl] at h0
    rw [eq_append_At (pE + 40#64) bBi _
      (by simp only [List.length_append, hlBi, hlGap2, hlCache]; omega),
      hlBi, show pE + 40#64 + 1#64 = pE + 41#64 from rfl] at h0
    rw [eq_append_At (pE + 41#64) bGap2 _
      (by simp only [hlGap2, hlCache]; omega),
      hlGap2, show pE + 41#64 + 7#64 = pC from rfl] at h0
    have h1 : (LeanObjHdr.bytesRep.atPtr pE hdr ⋆
        (Eq (bGap1.At (pE + 8#64)) ⋆
         (cell64 (pE + 32#64) ed ⋆
          (cell (t := i8) (pE + 40#64) 1#8 ⋆
           (Eq (bGap2.At (pE + 41#64)) ⋆ Eq (bCache.At pC)))))) m0 := h0
    have h2 : (Eq (bCache.At pC) ⋆
        (LeanObjHdr.bytesRep.atPtr pE hdr ⋆ cell64 (pE + 32#64) ed ⋆
         cell (t := i8) (pE + 40#64) 1#8 ⋆
         (Eq (bGap1.At (pE + 8#64)) ⋆ Eq (bGap2.At (pE + 41#64))))) m0 :=
      sep_cast h1 (by ac_rfl)
    have h3 := sep_mono (P' := region pC 408)
      (fun _ hx => ⟨bCache, hlCache, hx.symm⟩) h2
    sep_ac h3
  let FGap := Eq (bGap1.At (pE + 8#64)) ⋆ Eq (bGap2.At (pE + 41#64))
  apply lk_expr_binder_info_sound
  refine ⟨by decide, hdr, cell64 (pE + 32#64) ed ⋆ region pC 408 ⋆ FGap, ?_⟩
  rw [ite_eq_left (Or.inl (by decide : hdr.tag = 6#8))]
  refine ⟨1#8, by dsimp only [FGap]; sep_ac hm0, rfl, ?_⟩
  apply lk_expr_loose_bvar_range_sound
  dsimp only [lkExprLooseBVarRangeSpec, lkExprDataSpec]
  refine ⟨hdr, ed, cell (t := i8) (pE + 40#64) 1#8 ⋆ region pC 408 ⋆ FGap, ?_, ?_⟩
  · change (LeanObjHdr.bytesRep.atPtr pE hdr ⋆ cell64 (pE + 32#64) ed ⋆ _) _
    dsimp only [FGap]; sep_ac hm0
  · refine ⟨by decide, ?_⟩
    apply lk_expr_has_fvar_sound
    dsimp only [lkExprHasFVarSpec, lkExprDataSpec]
    refine ⟨hdr, ed, cell (t := i8) (pE + 40#64) 1#8 ⋆ region pC 408 ⋆ FGap, ?_, ?_⟩
    · change (LeanObjHdr.bytesRep.atPtr pE hdr ⋆ cell64 (pE + 32#64) ed ⋆ _) _
      dsimp only [FGap]; sep_ac hm0
    · refine ⟨by decide, ?_⟩
      apply lk_rep_cache_init_sound
      refine ⟨LeanObjHdr.bytesRep.atPtr pE hdr ⋆ cell64 (pE + 32#64) ed ⋆
        cell (t := i8) (pE + 40#64) 1#8 ⋆ FGap,
        by dsimp only [FGap]; sep_ac hm0, fun m4 hm4 => ?_⟩
      apply lk_rep_cache_lookup_sound
      dsimp only [lkRepCacheLookupSpec]
      rw [ite_eq_right (by decide : pE ≠ 0#64)]
      obtain ⟨mA, mB, hu, hd, ⟨_, hA⟩, hB⟩ := sep_iff.mp hm4
      refine ⟨pC, 15#64, 0#64, List.replicate 16 ⟨0#64, 0#32, 0#32, 1#64⟩,
        LeanObjHdr.bytesRep.atPtr pE hdr ⋆ cell64 (pE + 32#64) ed ⋆
          cell (t := i8) (pE + 40#64) 1#8 ⋆ FGap,
        by decide, by decide, ?_, by decide⟩
      have hm4' := sep_iff.mpr ⟨mA, mB, hu, hd, hA, hB⟩
      sep_ac hm4'

/-- Closed `ModuleOk`-certified `m_rc = 1` owned-child OOM rollback theorem (`W2-P0-1`):
passing an exclusive (`m_rc = 1`, leaf) owned object `hd` and scalar `1#64` (`List.nil`) to
`lk_list_cons` under `LkTwoZoneInv rt H_heap H_persist` either succeeds with a fresh `LkCtor(1,2,0)`
node OR on OOM calls `lk_dec(rt, hd)` to genuinely free `hd` and restore
`LkTwoZoneInv rt (H_heap.erase hd) H_persist` with ZERO `LkHasDelCap` precondition and 0 leaks. -/
theorem lk_list_cons_oom_owned_child_sound
    {rt hd : BitVec 64} {eo : LkHeapObj} {H_heap : LkHeapMap} {H_persist : LkPersistMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hHd : H_heap hd = some eo) (hRc1 : eo.hdr.rc = 1#32) (hLeaf : eo.pay.children = [])
    (hm : (LkTwoZoneInv rt H_heap H_persist ⋆ F) m) :
    Func.wp lkCoreCertEnv lk_list_cons.body (rt, hd, 1#64, ()) m
      (fun (r, ()) m' =>
        (r = 0#64 ∧ (LkTwoZoneInv rt (H_heap.erase hd) H_persist ⋆ F) m') ∨
        (r ≠ 0#64 ∧ isTaggedScalar r = false ∧
         ∃ (R : Mem 64 → Prop),
           (LeanObjHdr.bytesRep.atPtr r (lkMkCtorHdr 1 2 0) ⋆
            cell64 (r + 8#64) hd ⋆ cell64 (r + 16#64) 1#64 ⋆ R) m'))
      (fun _ _ _ _ => False) := by
  have hm0 := hm
  rcases sep_pure_l.mp hm with ⟨hdisjHP, hm1⟩
  obtain ⟨m1, m2, hu, hd_m, ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, hqnd, hdisjHQ,
    hdomH, hdomQ, hdelLen, hdelLe, hliveObjs, hcap0, hcapPos, hobjWf, hliveDom, hmH⟩, hPF⟩ :=
    sep_iff.mp (sep_cast hm1 (by ac_rfl) :
      (LkHeapZoneInv rt H_heap [] LkHeapMap.empty ⋆ (LkPersistMem H_persist ⋆ F)) m)
  let Rrest : Mem 64 → Prop :=
    (if rm.delCap = 0 then emp
     else array64 rm.delStack ([] ++ dsRest) ⋆
          region (rm.delStack + BitVec.ofNat 64 (rm.delCap * 8)) (dsCapBytes - rm.delCap * 8)) ⋆
    lkHeapObjsMem H_heap addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem H_persist ⋆ F
  have hm_unp : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ Rrest) m := by
    have h1 := sep_iff.mpr ⟨m1, m2, hu, hd_m, hmH, hPF⟩
    dsimp only [Rrest]; sep_ac h1
  apply lk_list_cons_wp lkCoreCertEnv
    (has_obj (by dsimp only [lkCoreLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by dsimp only [lkCoreLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by dsimp only [lkCoreLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
  dsimp only [lkListConsSpec]
  refine ⟨regs, live, rm, Rrest, hm_unp, fun m_oom _ hm_oom => ?_, fun p m' hp => ?_⟩
  · have htz_oom : (LkTwoZoneInv rt H_heap H_persist ⋆ F) m_oom := by
      have hm_z : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
          (if rm.delCap = 0 then emp
           else array64 rm.delStack ([] ++ dsRest) ⋆
                region (rm.delStack + BitVec.ofNat 64 (rm.delCap * 8))
                  (dsCapBytes - rm.delCap * 8)) ⋆
          lkHeapObjsMem H_heap addrs ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆
          (LkPersistMem H_persist ⋆ F)) m_oom := by dsimp only [Rrest] at hm_oom; sep_ac hm_oom
      obtain ⟨ma, mb, hua, hda, hma, hmb⟩ := sep_iff.mp hm_z
      have hHza : LkHeapZoneInv rt H_heap [] LkHeapMap.empty ma :=
        ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, hqnd, hdisjHQ, hdomH, hdomQ, hdelLen,
         hdelLe, hliveObjs, hcap0, hcapPos, hobjWf, hliveDom, hma⟩
      exact sep_pure_l.mpr ⟨hdisjHP,
        sep_cast (sep_iff.mpr ⟨ma, mb, hua, hda, hHza, hmb⟩) (by ac_rfl)⟩
    left; right
    refine ⟨H_heap, H_persist, F, htz_oom, Or.inr (Or.inr ⟨eo, 0, fun H' => H' = H_heap.erase hd,
      hHd, by simp [lkRcIsLastRef, hRc1], ?_, fun H' m2 hHeq hm2 => ?_⟩)⟩
    · unfold LkWorklistDropOomSafe; rw [hLeaf]; exact ⟨rfl, rfl, rfl⟩
    · subst hHeq; right; dsimp only [lkDecNonFreeSpec]
      rw [ite_eq_left (Or.inr (by decide : isTaggedScalar 1#64 = true))]
      exact Or.inl ⟨rfl, hm2⟩
  · rcases hp with ⟨regs', cap, _, hp_ne, _, hp_ns, _, _, _, hm'⟩
    exact Or.inr ⟨hp_ne, hp_ns, MultiHeapInv rt regs' (live.insert p cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      region (p + 24#64) (cap - 24) ⋆ Rrest, sep_cast hm' (by ac_rfl)⟩

theorem lk_rep_cache_grow_sound :
    ∀ xs m Q X, lkRepCacheGrowSpec xs m Q X →
      Func.wp lkCoreCertEnv lk_rep_cache_grow.body xs m Q X :=
  lk_rep_cache_grow_wp lkCoreCertEnv
    (has_c0_mheap_malloc env_sat_all.1.right) (has_c0_mheap_free env_sat_all.1.right)
    (has_er (by dsimp only [lkCoreExprReplaceSpecs]
                repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_rep_cache_insert_sound :
    ∀ xs m Q X, lkRepCacheInsertSpec xs m Q X →
      Func.wp lkCoreCertEnv lk_rep_cache_insert.body xs m Q X :=
  lk_rep_cache_insert_wp lkCoreCertEnv
    (has_obj (by dsimp only [lkCoreLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by dsimp only [lkCoreLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_er (by dsimp only [lkCoreExprReplaceSpecs]
                repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_su (by dsimp only [lkCoreStrUpdatersSpecs]
                repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_rep_cache_destroy_sound :
    ∀ xs m Q X, lkRepCacheDestroySpec xs m Q X →
      Func.wp lkCoreCertEnv lk_rep_cache_destroy.body xs m Q X :=
  lk_rep_cache_destroy_wp lkCoreCertEnv
    (has_c0_mheap_free env_sat_all.1.right)
    (has_obj (by dsimp only [lkCoreLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_expr_update_binding_bi_sound :
    ∀ xs m Q X, lkExprUpdateBindingBiSpec xs m Q X →
      Func.wp lkCoreCertEnv lk_expr_update_binding_bi.body xs m Q X :=
  lk_expr_update_binding_bi_wp lkCoreCertEnv
    (has_obj (by dsimp only [lkCoreLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by dsimp only [lkCoreLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by dsimp only [lkCoreLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by dsimp only [lkCoreLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_er (by dsimp only [lkCoreExprReplaceSpecs]
                repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_er (by dsimp only [lkCoreExprReplaceSpecs]
                repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_er (by dsimp only [lkCoreExprReplaceSpecs]
                repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_string_cmp_sound :
    ∀ xs m Q X, lkStringCmpSpec xs m Q X → Func.wp lkCoreCertEnv lk_string_cmp.body xs m Q X :=
  lk_string_cmp_wp lkCoreCertEnv
    (has_obj (by dsimp only [lkCoreLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by dsimp only [lkCoreLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_name_eq_sound :
    ∀ xs m Q X, lkNameEqSpec xs m Q X → Func.wp lkCoreCertEnv lk_name_eq.body xs m Q X :=
  lk_name_eq_wp lkCoreCertEnv
    (has_obj (by dsimp only [lkCoreLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by dsimp only [lkCoreLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_nl (by dsimp only [lkCoreNameLevelSpecs]
                repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_nl (by dsimp only [lkCoreNameLevelSpecs]
                repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by dsimp only [lkCoreLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_name_quick_cmp_sound :
    ∀ xs m Q X, lkNameQuickCmpSpec xs m Q X →
      Func.wp lkCoreCertEnv lk_name_quick_cmp.body xs m Q X :=
  lk_name_quick_cmp_wp lkCoreCertEnv
    (has_obj (by dsimp only [lkCoreLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by dsimp only [lkCoreLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_nl (by dsimp only [lkCoreNameLevelSpecs]
                repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_su (by dsimp only [lkCoreStrUpdatersSpecs]
                repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_su (by dsimp only [lkCoreStrUpdatersSpecs]
                repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_name_is_prefix_of_sound :
    ∀ xs m Q X, lkNameIsPrefixOfSpec xs m Q X →
      Func.wp lkCoreCertEnv lk_name_is_prefix_of.body xs m Q X :=
  lk_name_is_prefix_of_wp lkCoreCertEnv
    (has_obj (by dsimp only [lkCoreLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_su (by dsimp only [lkCoreStrUpdatersSpecs]
                repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_level_is_never_zero_sound :
    ∀ xs m Q X, lkLevelIsNeverZeroSpec xs m Q X →
      Func.wp lkCoreCertEnv lk_level_is_never_zero.body xs m Q X :=
  lk_level_is_never_zero_wp lkCoreCertEnv
    (has_c0_mheap_malloc env_sat_all.1.right) (has_c0_mheap_free env_sat_all.1.right)
    (has_c0_mheap_realloc env_sat_all.1.right)
    (has_obj (by dsimp only [lkCoreLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by dsimp only [lkCoreLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_level_is_always_zero_sound :
    ∀ xs m Q X, lkLevelIsAlwaysZeroSpec xs m Q X →
      Func.wp lkCoreCertEnv lk_level_is_always_zero.body xs m Q X :=
  lk_level_is_always_zero_wp lkCoreCertEnv
    (has_c0_mheap_malloc env_sat_all.1.right) (has_c0_mheap_free env_sat_all.1.right)
    (has_c0_mheap_realloc env_sat_all.1.right)
    (has_obj (by dsimp only [lkCoreLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by dsimp only [lkCoreLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_level_eq_sound :
    ∀ xs m Q X, lkLevelEqSpec xs m Q X → Func.wp lkCoreCertEnv lk_level_eq.body xs m Q X :=
  lk_level_eq_wp lkCoreCertEnv
    (has_c0_mheap_malloc env_sat_all.1.right) (has_c0_mheap_free env_sat_all.1.right)
    (has_c0_mheap_realloc env_sat_all.1.right)
    (has_obj (by dsimp only [lkCoreLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by dsimp only [lkCoreLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_nl (by dsimp only [lkCoreNameLevelSpecs]
                repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_su (by dsimp only [lkCoreStrUpdatersSpecs]
                repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_level_list_eq_sound :
    ∀ xs m Q X, lkLevelListEqSpec xs m Q X →
      Func.wp lkCoreCertEnv lk_level_list_eq.body xs m Q X :=
  lk_level_list_eq_wp lkCoreCertEnv
    (has_obj (by dsimp only [lkCoreLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_su (by dsimp only [lkCoreStrUpdatersSpecs]
                repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_level_subsumes_sound :
    ∀ xs m Q X, lkLevelSubsumesSpec xs m Q X →
      Func.wp lkCoreCertEnv lk_level_subsumes.body xs m Q X :=
  lk_level_subsumes_wp lkCoreCertEnv
    (has_obj (by dsimp only [lkCoreLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by dsimp only [lkCoreLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_su (by dsimp only [lkCoreStrUpdatersSpecs]
                repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_su (by dsimp only [lkCoreStrUpdatersSpecs]
                repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_su (by dsimp only [lkCoreStrUpdatersSpecs]
                repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

end

/-! ## 4. `<= std3` Axiom Hygiene Guards -/

#assert_std3 lkLevel_data_invariant
#assert_std3 lkLvlDataDepth_mkData_clamp
#assert_std3 lkExpr_data_invariant
#assert_std3 lkDataLooseBVarRange_mkDataFlags_clamp
#assert_std3 lkExprMkAppData_eq_mkData
#assert_std3 liftLooseBVarsPure_data_shortCircuit
#assert_std3 lowerLooseBVarsPure_data_shortCircuit
#assert_std3 instantiatePure_data_shortCircuit
#assert_std3 abstractPure_data_shortCircuit
#assert_std3 lkLevel_substParams_data_shortCircuit
#assert_std3 instantiateLParamsPure_data_shortCircuit
#assert_std3 lkLevel_mkMax_sem
#assert_std3 lkLevel_mkIMax_sem
#assert_std3 lkLevel_geqCore_sem
#assert_std3 twoZoneWf_of_inv
#assert_std3 lkNatTwoZone_det
#assert_std3 lkIntTwoZone_det
#assert_std3 lkSyntax_realizes_det
#assert_std3 lkName_realizes_det
#assert_std3 lkLevel_realizes_det
#assert_std3 lkLiteral_realizes_det
#assert_std3 lkExpr_realizes_det
#assert_std3 lkExpr_realizes_mono
#assert_std3 lkName_realizes_monoOn
#assert_std3 lkLevel_realizes_monoOn
#assert_std3 lkExpr_realizes_monoOn
#assert_std3 replaceCacheInv_monoOn
#assert_std3 lkHeapMonoOn_erase_outside
#assert_std3 lkRepProbeLookup_sound
#assert_std3 replaceCacheInv_empty
#assert_std3 replaceCacheInv_set
#assert_std3 replaceCacheInv_mono
#assert_std3 lkExpr_eqWith_refl
#assert_std3 lkExpr_eqWith_syntax_mdata_diff_sourceInfo
#assert_std3 lkExpr_equal_imp_eqv
#assert_std3 lkExpr_eqWith_hash
#assert_std3 lkExpr_eqWith_ptrEq
#assert_std3 lkExpr_eqWith_psetHit
#assert_std3 ptrPairSetEqInv_cons
#assert_std3 lkCoreLeanObjSegCert
#assert_std3 lkCoreNameLevelSegCert
#assert_std3 lkCoreExprReplaceSegCert
#assert_std3 lkCoreStrUpdatersSegCert
#assert_std3 lkCoreCert
#assert_std3 lkCoreCertMod_checkAcyclicTrie
#assert_std3 lkCoreCertMod_allFns_wf
#assert_std3 lkCoreCertMod_moduleOk
#assert_std3 lk_expr_mk_data_sound
#assert_std3 lk_expr_mk_app_data_sound
#assert_std3 lk_expr_mk_bvar_sound
#assert_std3 lk_expr_mk_app_sound
#assert_std3 lk_name_mk_str_sound
#assert_std3 lk_int_eq_sound
#assert_std3 lk_substring_raw_eq_sound
#assert_std3 lk_expr_mk_let_sound
#assert_std3 lk_expr_mk_lit_sound
#assert_std3 lk_expr_update_app_sound
#assert_std3 lk_expr_update_let_sound
#assert_std3 lk_rep_cache_init_sound
#assert_std3 lk_rep_cache_lookup_sound
#assert_std3 lk_rep_cache_lookup_twoZone_cert
#assert_std3 nv_lk_expr_and_level_data
#assert_std3 nv_lk_expr_accessors_and_rep_cache
#assert_std3 lk_list_cons_oom_owned_child_sound
#assert_std3 lk_rep_cache_grow_sound
#assert_std3 lk_rep_cache_insert_sound
#assert_std3 lk_rep_cache_destroy_sound
#assert_std3 lk_expr_update_binding_bi_sound
#assert_std3 lk_string_cmp_sound
#assert_std3 lk_name_eq_sound
#assert_std3 lk_name_quick_cmp_sound
#assert_std3 lk_name_is_prefix_of_sound
#assert_std3 lk_level_is_never_zero_sound
#assert_std3 lk_level_is_always_zero_sound
#assert_std3 lk_level_eq_sound
#assert_std3 lk_level_list_eq_sound
#assert_std3 lk_level_subsumes_sound

end LeanQbe.T.Examples.LeanKernel.Core.Cert
