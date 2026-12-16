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
public import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers2
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsHashMap
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Level
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
public import LeanQbe.T.Examples.LeanKernel.Core.ExprEq
public import LeanQbe.T.Examples.LeanKernel.Core.Replace
public import LeanQbe.T.Examples.LeanKernel.Core.Instantiate
public import LeanQbe.T.Examples.LeanKernel.Core.Abstract
public import LeanQbe.T.Examples.LeanKernel.Core.ExprMap
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.Cert
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgPset
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName2
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgNameHyg
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgImplicit
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgAbstract
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevelNormLt
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel3
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel4
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel5
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate2
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate2b
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap2
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgWorldWitness
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgWorldWitnessExpr
import LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Logic.FrameCalc
import Kraken.Separation

/-!
# Full Closed Whole-Module Certificate for `Core/` Kernel (`Core/FullCert.lean`)

Extends `lkCoreCertMod` (`164` functions, kept 100% untouched in `Core/Cert.lean` for downstream
`TypeChecker/{Cert,LocalCtxProofs}` compatibility) to **`lkCoreFullCertMod` (`246` acyclic C0
functions, `0` externs, `0` exits, `XPost := False`, `<= std3`, `0` `sorry`)**, certifying
**`177/177 = 100%`** of all C0 functions across `Core/`:
- `164` functions from `lkCoreCert` (`35` `C0MultiHeap` + `27` `LeanObj`/`MpzBridge` + `102` Core),
- `7` `Runtime/HashMap` `PtrPairSet` & hashing primitives (`lkCoreHashMapSegCert`, with
  strengthened `lkPsetInsertStrongSpec`),
- `38` `Name2` (`5`), `NameHyg` (`11`), `ExprHelpers` (`4`), `ExprEq` (`5` + `3`), `Implicit` (`5`),
  `Abstract` (`4`), and `LevelNormLt` (`1`) functions (`lkCoreAlgBaseSegCert`),
- `24` `Level3..6` (`13`) and `Instantiate`/`Instantiate2`/`Instantiate2b`/`Instantiate3` (`11`)
  functions (`lkCoreAlgLevelInstSegCert`),
- `13` `ExprMap` & `ExprPairSet` container functions (`lkCoreAlgExprMapSegCert`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Core.FullCert

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsHashMap
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.ExprEq
open LeanQbe.T.Examples.LeanKernel.Core.Replace
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.ExprMap
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgPset
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgNameHyg
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgImplicit
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgAbstract
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevelNormLt
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel3
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel4
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel5
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate2b
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgWorldWitness
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgWorldWitnessExpr

/-! ## 1. Certified Function Lists & Specification Tables (`246` Acyclic Functions) -/

public section

@[expose] def lkCoreHashMap_fns : List Fn :=
  [ lk_hash_u64, lk_hash_pair, lk_pset_init, lk_pset_destroy
  , lk_pset_rehash, lk_pset_contains, lk_pset_insert ]

@[expose] def lkCoreAlgBase_fns : List Fn :=
  [ lk_name_cmp, lk_name_lt
  , lk_str_is_hyg, lk_str_is_macro_at, lk_name_has_macro_scopes, lk_name_find_macro_at
  , lk_name_erase_macro_scopes, lk_name_append_core, lk_name_reattach_macro_scopes
  , lk_name_finish_hyg, lk_name_append, lk_string_append
  , lk_name_append_after_core, lk_name_append_after, lk_name_replace_prefix
  , lk_name_append_index_after
  , lk_lit_type, lk_expr_mk_arrow, lk_expr_consume_type_annotations, lk_expr_cheap_beta_reduce
  , lk_string_list_eq, lk_preresolved_list_eq, lk_syntax_eq, lk_data_value_eq, lk_mdata_eq
  , lk_expr_eq_core, lk_expr_eqv, lk_expr_equal
  , lk_expr_has_loose_bvar, lk_expr_is_arrow, lk_has_loose_bvars_in_domain
  , lk_expr_infer_implicit_n, lk_expr_infer_implicit
  , lk_expr_abstract, lk_expr_abstract1, lk_expr_abstract_range, lk_expr_abstract_array
  , lk_level_norm_lt ]

@[expose] def lkCoreAlgLevelInst_fns : List Fn :=
  [ lk_level_add_offset, lk_level_mk_max, lk_level_mk_imax, lk_level_mk_imax_aux
  , lk_level_lparams_to_levels, lk_level_get_undef_param, lk_level_is_geq_core
  , lk_level_instantiate, lk_level_list_instantiate
  , lk_level_finish_max
  , lk_level_normalize, lk_level_is_geq, lk_level_is_equivalent
  , lk_expr_shift_loose_bvars_core, lk_expr_lift_loose_bvars, lk_expr_lower_loose_bvars
  , lk_expr_instantiate_from, lk_expr_instantiate_core, lk_expr_instantiate
  , lk_expr_instantiate_rev, lk_expr_instantiate1, lk_expr_apply_beta
  , lk_expr_instantiate_lparams, lk_expr_instantiate_lparams_checked ]

@[expose] def lkCoreAlgExprMap_fns : List Fn :=
  [ lk_expr_map_init, lk_expr_map_clear, lk_expr_map_destroy, lk_expr_map_rehash
  , lk_expr_pset_init, lk_expr_pset_clear, lk_expr_pset_destroy, lk_expr_pset_rehash
  , lk_expr_map_find, lk_expr_map_insert
  , lk_expr_pset_contains_ordered, lk_expr_pset_contains, lk_expr_pset_insert ]

@[expose] def lkCoreHashMapSpecs : List SpecEntry :=
  [ ⟨"lk_hash_u64", [i64], [i64], lkHashU64Spec, false⟩
  , ⟨"lk_hash_pair", [i64, i64], [i64], lkHashPairSpec, false⟩
  , ⟨"lk_pset_init", [i64], [], lkPsetInitSpec, false⟩
  , ⟨"lk_pset_destroy", [i64, i64], [], lkPsetDestroySpec, false⟩
  , ⟨"lk_pset_rehash", [i64, i64, i64], [i64], lkPsetRehashSpec, false⟩
  , ⟨"lk_pset_contains", [i64, i64, i64], [i32], lkPsetContainsSpec, false⟩
  , ⟨"lk_pset_insert", [i64, i64, i64, i64], [i32], lkPsetInsertStrongSpec, false⟩ ]

@[expose] def lkCoreAlgBaseSpecs : List SpecEntry :=
  [ ⟨"lk_name_cmp", [i64, i64, i64, i64], [i32], lkNameCmpSpec, false⟩
  , ⟨"lk_name_lt", [i64, i64, i64, i64], [i32], lkNameLtSpec, false⟩
  , ⟨"lk_str_is_hyg", [i64], [i32], lkStrIsHygSpec, false⟩
  , ⟨"lk_str_is_macro_at", [i64], [i32], lkStrIsMacroAtSpec, false⟩
  , ⟨"lk_name_has_macro_scopes", [i64], [i32], lkNameHasMacroScopesSpec, false⟩
  , ⟨"lk_name_find_macro_at", [i64], [i64], lkNameFindMacroAtSpec, false⟩
  , ⟨"lk_name_erase_macro_scopes", [i64], [i64], lkNameEraseMacroScopesSpec, false⟩
  , ⟨"lk_name_append_core", [i64, i64, i64], [i64], lkNameAppendCoreSpec, false⟩
  , ⟨"lk_name_reattach_macro_scopes", [i64, i64, i64], [i64], lkNameReattachMacroScopesSpec, false⟩
  , ⟨"lk_name_finish_hyg", [i64, i64, i64, i64], [i64], lkNameFinishHygSpec, false⟩
  , ⟨"lk_name_append", [i64, i64, i64], [i64], lkNameAppendSpec, false⟩
  , ⟨"lk_string_append", [i64, i64, i64], [i64], lkStringAppendSpec, false⟩
  , ⟨"lk_name_append_after_core", [i64, i64, i64], [i64], lkNameAppendAfterCoreSpec, false⟩
  , ⟨"lk_name_append_after", [i64, i64, i64], [i64], lkNameAppendAfterSpec, false⟩
  , ⟨"lk_name_replace_prefix", [i64, i64, i64, i64, i64], [i64], lkNameReplacePrefixSpec, false⟩
  , ⟨"lk_name_append_index_after", [i64, i64, i64], [i64], lkNameAppendIndexAfterSpec, false⟩
  , ⟨"lk_lit_type", [i64, i64], [i64], lkLitTypeSpec, false⟩
  , ⟨"lk_expr_mk_arrow", [i64, i64, i64], [i64], lkExprMkArrowSpec, false⟩
  , ⟨"lk_expr_consume_type_annotations", [i64], [i64], lkExprConsumeTypeAnnotationsSpec, false⟩
  , ⟨"lk_expr_cheap_beta_reduce", [i64, i64], [i64], lkExprCheapBetaReduceSpec, false⟩
  , ⟨"lk_string_list_eq", [i64, i64], [i32], lkStringListEqSpec, false⟩
  , ⟨"lk_preresolved_list_eq", [i64, i64, i64], [i32], lkPreresolvedListEqSpec, false⟩
  , ⟨"lk_syntax_eq", [i64, i64, i64, i64], [i32], lkSyntaxEqSpec, false⟩
  , ⟨"lk_data_value_eq", [i64, i64, i64, i64], [i32], lkDataValueEqSpec, false⟩
  , ⟨"lk_mdata_eq", [i64, i64, i64, i64], [i32], lkMDataEqSpec, false⟩
  , ⟨"lk_expr_eq_core", [i64, i64, i64, i64, i32], [i32], lkExprEqCoreSpec, false⟩
  , ⟨"lk_expr_eqv", [i64, i64, i64, i64], [i32], lkExprEqvSpec, false⟩
  , ⟨"lk_expr_equal", [i64, i64, i64, i64], [i32], lkExprEqualSpec, false⟩
  , ⟨"lk_expr_has_loose_bvar", [i64, i64, i64], [i32], lkExprHasLooseBVarSpec, false⟩
  , ⟨"lk_expr_is_arrow", [i64, i64], [i32], lkExprIsArrowSpec, false⟩
  , ⟨"lk_has_loose_bvars_in_domain", [i64, i64, i64, i32], [i32],
      lkHasLooseBVarsInDomainSpec, false⟩
  , ⟨"lk_expr_infer_implicit_n", [i64, i64, i64, i32], [i64], lkExprInferImplicitNSpec, false⟩
  , ⟨"lk_expr_infer_implicit", [i64, i64, i32], [i64], lkExprInferImplicitSpec, false⟩
  , ⟨"lk_expr_abstract", [i64, i64, i64, i64, i64], [i64], lkExprAbstractSpec, false⟩
  , ⟨"lk_expr_abstract1", [i64, i64, i64, i64], [i64], lkExprAbstract1Spec, false⟩
  , ⟨"lk_expr_abstract_range", [i64, i64, i64, i64, i64], [i64], lkExprAbstractRangeSpec, false⟩
  , ⟨"lk_expr_abstract_array", [i64, i64, i64, i64], [i64], lkExprAbstractArraySpec, false⟩
  , ⟨"lk_level_norm_lt", [i64, i64, i64, i64], [i32], lkLevelNormLtSpec, false⟩ ]

@[expose] def lkCoreAlgLevelInstSpecs : List SpecEntry :=
  [ ⟨"lk_level_add_offset", [i64, i64, i64], [i64], lkLevelAddOffsetSpec, false⟩
  , ⟨"lk_level_mk_max", [i64, i64, i64, i64], [i64], lkLevelMkMaxSpec, false⟩
  , ⟨"lk_level_mk_imax", [i64, i64, i64, i64], [i64], lkLevelMkIMaxSpec, false⟩
  , ⟨"lk_level_mk_imax_aux", [i64, i64, i64, i64], [i64], lkLevelMkIMaxAuxSpec, false⟩
  , ⟨"lk_level_lparams_to_levels", [i64, i64], [i64], lkLevelLParamsToLevelsSpec, false⟩
  , ⟨"lk_level_get_undef_param", [i64, i64, i64, i64], [i64], lkLevelGetUndefParamSpec, false⟩
  , ⟨"lk_level_is_geq_core", [i64, i64, i64, i64], [i32], lkLevelIsGeqCoreSpec, false⟩
  , ⟨"lk_level_instantiate", [i64, i64, i64, i64, i64], [i64], lkLevelInstantiateSpec, false⟩
  , ⟨"lk_level_list_instantiate", [i64, i64, i64, i64, i64], [i64],
      lkLevelListInstantiateSpec, false⟩
  , ⟨"lk_level_finish_max", [i64, i64, i64, i64, i64], [i64], lkLevelFinishMaxSpec, false⟩
  , ⟨"lk_level_normalize", [i64, i64, i64], [i64], lkLevelNormalizeSpec, false⟩
  , ⟨"lk_level_is_geq", [i64, i64, i64, i64], [i32], lkLevelIsGeqSpec, false⟩
  , ⟨"lk_level_is_equivalent", [i64, i64, i64, i64], [i32], lkLevelIsEquivalentSpec, false⟩
  , ⟨"lk_expr_shift_loose_bvars_core", [i64, i64, i64, i64, i32], [i64],
      lkExprShiftLooseBVarsCoreSpec, false⟩
  , ⟨"lk_expr_lift_loose_bvars", [i64, i64, i64, i64], [i64], lkExprLiftLooseBVarsSpec, false⟩
  , ⟨"lk_expr_lower_loose_bvars", [i64, i64, i64, i64], [i64], lkExprLowerLooseBVarsSpec, false⟩
  , ⟨"lk_expr_instantiate_from", [i64, i64, i64, i64, i64, i32], [i64],
      lkExprInstantiateFromSpec, false⟩
  , ⟨"lk_expr_instantiate_core", [i64, i64, i64, i64, i32], [i64],
      lkExprInstantiateCoreSpec, false⟩
  , ⟨"lk_expr_instantiate", [i64, i64, i64, i64], [i64], lkExprInstantiateSpec, false⟩
  , ⟨"lk_expr_instantiate_rev", [i64, i64, i64, i64], [i64], lkExprInstantiateRevSpec, false⟩
  , ⟨"lk_expr_instantiate1", [i64, i64, i64], [i64], lkExprInstantiate1Spec, false⟩
  , ⟨"lk_expr_apply_beta", [i64, i64, i64, i64, i32, i32], [i64], lkExprApplyBetaSpec, false⟩
  , ⟨"lk_expr_instantiate_lparams", [i64, i64, i64, i64, i64], [i64],
      lkExprInstantiateLParamsSpec, false⟩
  , ⟨"lk_expr_instantiate_lparams_checked", [i64, i64, i64, i64, i64], [i64],
      lkExprInstantiateLParamsCheckedSpec, false⟩ ]

@[expose] def lkCoreAlgExprMapSpecs : List SpecEntry :=
  [ ⟨"lk_expr_map_init", [i64], [], lkExprMapInitSpec, false⟩
  , ⟨"lk_expr_map_clear", [i64, i64], [], lkExprMapClearSpec, false⟩
  , ⟨"lk_expr_map_destroy", [i64, i64], [], lkExprMapDestroySpec, false⟩
  , ⟨"lk_expr_map_rehash", [i64, i64, i64], [i64], lkExprMapRehashSpec, false⟩
  , ⟨"lk_expr_pset_init", [i64], [], lkExprPsetInitSpec, false⟩
  , ⟨"lk_expr_pset_clear", [i64, i64], [], lkExprPsetClearSpec, false⟩
  , ⟨"lk_expr_pset_destroy", [i64, i64], [], lkExprPsetDestroySpec, false⟩
  , ⟨"lk_expr_pset_rehash", [i64, i64, i64], [i64], lkExprPsetRehashSpec, false⟩
  , ⟨"lk_expr_map_find", [i64, i64, i64, i64], [i64], lkExprMapFindSpec, false⟩
  , ⟨"lk_expr_map_insert", [i64, i64, i64, i64, i64], [i32], lkExprMapInsertSpec, false⟩
  , ⟨"lk_expr_pset_contains_ordered", [i64, i64, i64, i64, i64], [i32],
      lkExprPsetContainsOrderedSpec, false⟩
  , ⟨"lk_expr_pset_contains", [i64, i64, i64, i64, i64], [i32], lkExprPsetContainsSpec, false⟩
  , ⟨"lk_expr_pset_insert", [i64, i64, i64, i64, i64], [i32], lkExprPsetInsertSpec, false⟩ ]

@[expose] def lkCoreFullCertSpecs : List SpecEntry :=
  lkCoreCertSpecs ++ lkCoreHashMapSpecs ++ lkCoreAlgBaseSpecs ++
    lkCoreAlgLevelInstSpecs ++ lkCoreAlgExprMapSpecs

/-- Closed acyclic `246`-function module certifying `177/177 = 100%` of `Core/*.lean`. -/
@[expose] def lkCoreFullCertMod : LeanQbe.T.Module :=
  { fns := lkCoreCertMod.fns ++ lkCoreHashMap_fns ++ lkCoreAlgBase_fns ++
      lkCoreAlgLevelInst_fns ++ lkCoreAlgExprMap_fns
    externs := []
    exits := [] }

abbrev lkCoreFullCertEnv : Env :=
  Env.ofTable lkCoreFullCertSpecs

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

local macro "mem_spec" tbl:ident : tactic =>
  `(tactic|
    dsimp only [$tbl:ident] <;>
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

/-! ## 2. Segment Certificates & Closed Whole-Module `ModuleOk` -/

public section

theorem lkCoreFullCertMod_checkAcyclicTrie : lkCoreFullCertMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkCoreFullCertSpecs_sigs :
    lkCoreFullCertSpecs.map SpecEntry.sig = lkCoreFullCertMod.fns.map Fn.sig := by
  simp only [lkCoreFullCertSpecs, lkCoreFullCertMod, List.map_append]
  rw [lkCoreCertSpecs_sigs]
  rfl

theorem lkCoreFullCertSpecs_nodup : (lkCoreFullCertSpecs.map SpecEntry.name).Nodup := by
  have hnames : lkCoreFullCertSpecs.map SpecEntry.name = lkCoreFullCertMod.fns.map Fn.name := by
    have h := congrArg (List.map Prod.fst) lkCoreFullCertSpecs_sigs
    simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h
  exact nodup_of_checkAcyclicTrie lkCoreFullCertMod_checkAcyclicTrie hnames

theorem lkCoreHashMapSegCert :
    SegCert lkCoreCertSpecs lkCoreHashMap_fns lkCoreHashMapSpecs := by
  intro Γ hCore hOwn
  obtain ⟨h0, _⟩ := sat_append_split hCore
  obtain ⟨h1, _⟩ := sat_append_split h0
  obtain ⟨h2, _⟩ := sat_append_split h1
  obtain ⟨hMh, _⟩ := sat_append_split h2
  have hMalloc := has_c0_mheap_malloc hMh.right
  have hFree := has_c0_mheap_free hMh.right
  have hHash : Γ.Has "lk_hash_u64" lkHashU64Spec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreHashMapSpecs)
  have hPair : Γ.Has "lk_hash_pair" lkHashPairSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreHashMapSpecs)
  have hReh : Γ.Has "lk_pset_rehash" lkPsetRehashSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreHashMapSpecs)
  have hCont : Γ.Has "lk_pset_contains" lkPsetContainsSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreHashMapSpecs)
  simp only [TableImpl, lkCoreHashMap_fns, lkCoreHashMapSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, lk_hash_u64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_hash_pair_wp Γ hHash⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_pset_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_pset_destroy_wp Γ hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_pset_rehash_wp Γ hMalloc hPair hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_pset_contains_wp Γ hPair⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_pset_insert_strong_wp Γ hCont hReh hPair⟩,
    trivial⟩

theorem lkCoreAlgBaseSegCert :
    SegCert (lkCoreCertSpecs ++ lkCoreHashMapSpecs) lkCoreAlgBase_fns lkCoreAlgBaseSpecs := by
  intro Γ hDeps hOwn
  obtain ⟨hCore, hHm⟩ := sat_append_split hDeps
  obtain ⟨h0, hSu⟩ := sat_append_split hCore
  obtain ⟨h1, hEr⟩ := sat_append_split h0
  obtain ⟨h2, hNl⟩ := sat_append_split h1
  obtain ⟨hMh, hObj⟩ := sat_append_split h2
  have hMalloc := has_c0_mheap_malloc hMh.right
  have hFree := has_c0_mheap_free hMh.right
  have hRealloc := has_c0_mheap_realloc hMh.right
  have hBox : Γ.Has "lk_box" lkBoxSpec := has_of_sat_mem hObj (by mem_spec lkCoreLeanObjSpecs)
  have hTag : Γ.Has "lk_obj_tag" lkObjTagSpec :=
    has_of_sat_mem hObj (by mem_spec lkCoreLeanObjSpecs)
  have hExcl : Γ.Has "lk_is_exclusive" lkIsExclusiveSpec :=
    has_of_sat_mem hObj (by mem_spec lkCoreLeanObjSpecs)
  have hInc : Γ.Has "lk_inc" lkIncSpec := has_of_sat_mem hObj (by mem_spec lkCoreLeanObjSpecs)
  have hDec : Γ.Has "lk_dec" lkDecCoreSpec := has_of_sat_mem hObj (by mem_spec lkCoreLeanObjSpecs)
  have hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec :=
    has_of_sat_mem hObj (by mem_spec lkCoreLeanObjSpecs)
  have hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec :=
    has_of_sat_mem hObj (by mem_spec lkCoreLeanObjSpecs)
  have hStrSz : Γ.Has "lk_string_size" lkStringSizeSpec :=
    has_of_sat_mem hObj (by mem_spec lkCoreLeanObjSpecs)
  have hStrAt : Γ.Has "lk_string_byte_at" lkStringByteAtSpec :=
    has_of_sat_mem hObj (by mem_spec lkCoreLeanObjSpecs)
  have hStrLen : Γ.Has "lk_string_len" lkStringLenSpec :=
    has_of_sat_mem hObj (by mem_spec lkCoreLeanObjSpecs)
  have hArrSz : Γ.Has "lk_array_size" lkArraySizeSpec :=
    has_of_sat_mem hObj (by mem_spec lkCoreLeanObjSpecs)
  have hAllocStr : Γ.Has "lk_alloc_string" lkAllocStringSpec :=
    has_of_sat_mem hObj (by mem_spec lkCoreLeanObjSpecs)
  have hNatBeq : Γ.Has "lk_nat_beq" lkNatBeqSpec :=
    has_of_sat_mem hObj (by mem_spec lkCoreLeanObjSpecs)
  have hMkNum : Γ.Has "lk_name_mk_num" lkNameMkNumSpec :=
    has_of_sat_mem hNl (by mem_spec lkCoreNameLevelSpecs)
  have hStrEq : Γ.Has "lk_string_eq" lkStringEqSpec :=
    has_of_sat_mem hNl (by mem_spec lkCoreNameLevelSpecs)
  have hRank : Γ.Has "lk_level_ctor_rank" lkLevelCtorRankSpec :=
    has_of_sat_mem hNl (by mem_spec lkCoreNameLevelSpecs)
  have hIntEq : Γ.Has "lk_int_eq" lkIntEqSpec :=
    has_of_sat_mem hNl (by mem_spec lkCoreNameLevelSpecs)
  have hSubEq : Γ.Has "lk_substring_raw_eq" lkSubstringRawEqSpec :=
    has_of_sat_mem hNl (by mem_spec lkCoreNameLevelSpecs)
  have hEHash : Γ.Has "lk_expr_hash" lkExprHashSpec :=
    has_of_sat_mem hEr (by mem_spec lkCoreExprReplaceSpecs)
  have hHFv : Γ.Has "lk_expr_has_fvar" lkExprHasFVarSpec :=
    has_of_sat_mem hEr (by mem_spec lkCoreExprReplaceSpecs)
  have hHEM : Γ.Has "lk_expr_has_expr_mvar" lkExprHasExprMVarSpec :=
    has_of_sat_mem hEr (by mem_spec lkCoreExprReplaceSpecs)
  have hBvr : Γ.Has "lk_expr_loose_bvar_range" lkExprLooseBVarRangeSpec :=
    has_of_sat_mem hEr (by mem_spec lkCoreExprReplaceSpecs)
  have hHLb : Γ.Has "lk_expr_has_loose_bvars" lkExprHasLooseBVarsSpec :=
    has_of_sat_mem hEr (by mem_spec lkCoreExprReplaceSpecs)
  have hBI : Γ.Has "lk_expr_binder_info" lkExprBinderInfoSpec :=
    has_of_sat_mem hEr (by mem_spec lkCoreExprReplaceSpecs)
  have hND : Γ.Has "lk_expr_let_nondep" lkExprLetNondepSpec :=
    has_of_sat_mem hEr (by mem_spec lkCoreExprReplaceSpecs)
  have hMkBv : Γ.Has "lk_expr_mk_bvar" lkExprMkBVarSpec :=
    has_of_sat_mem hEr (by mem_spec lkCoreExprReplaceSpecs)
  have hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppSpec :=
    has_of_sat_mem hEr (by mem_spec lkCoreExprReplaceSpecs)
  have hUnsh : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec :=
    has_of_sat_mem hEr (by mem_spec lkCoreExprReplaceSpecs)
  have hRInit : Γ.Has "lk_rep_cache_init" lkRepCacheInitSpec :=
    has_of_sat_mem hEr (by mem_spec lkCoreExprReplaceSpecs)
  have hRLook : Γ.Has "lk_rep_cache_lookup" lkRepCacheLookupSpec :=
    has_of_sat_mem hEr (by mem_spec lkCoreExprReplaceSpecs)
  have hMkConst : Γ.Has "lk_expr_mk_const" lkExprMkConstSpec :=
    has_of_sat_mem hEr (by mem_spec lkCoreExprReplaceSpecs)
  have hMkForall : Γ.Has "lk_expr_mk_forall" (lkExprMkBinderSpec 7 31#32) :=
    has_of_sat_mem hEr (by mem_spec lkCoreExprReplaceSpecs)
  have hMkStr : Γ.Has "lk_name_mk_str" lkNameMkStrSpec :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hUApp : Γ.Has "lk_expr_update_app" lkExprUpdateAppSpec :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hULam : Γ.Has "lk_expr_update_lam" (lkExprUpdateBinderSpec 6 29#32) :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hUForall : Γ.Has "lk_expr_update_forall" (lkExprUpdateBinderSpec 7 31#32) :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hULet : Γ.Has "lk_expr_update_let" lkExprUpdateLetSpec :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hUMData : Γ.Has "lk_expr_update_mdata" lkExprUpdateMDataSpec :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hUProj : Γ.Has "lk_expr_update_proj" lkExprUpdateProjSpec :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hUBi : Γ.Has "lk_expr_update_binding_bi" lkExprUpdateBindingBiSpec :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hRDes : Γ.Has "lk_rep_cache_destroy" lkRepCacheDestroySpec :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hRIns : Γ.Has "lk_rep_cache_insert" lkRepCacheInsertSpec :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hLitEq : Γ.Has "lk_lit_eq" lkLitEqSpec :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hStrCmp : Γ.Has "lk_string_cmp" lkStringCmpSpec :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hNatCmp : Γ.Has "lk_nat_cmp" lkNatCmpSpec :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hNEq : Γ.Has "lk_name_eq" lkNameEqSpec :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hLEq : Γ.Has "lk_level_eq" lkLevelEqSpec :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hLLEq : Γ.Has "lk_level_list_eq" lkLevelListEqSpec :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hPInit : Γ.Has "lk_pset_init" lkPsetInitSpec :=
    has_of_sat_mem hHm (by mem_spec lkCoreHashMapSpecs)
  have hPDes : Γ.Has "lk_pset_destroy" lkPsetDestroySpec :=
    has_of_sat_mem hHm (by mem_spec lkCoreHashMapSpecs)
  have hPCont : Γ.Has "lk_pset_contains" lkPsetContainsSpec :=
    has_of_sat_mem hHm (by mem_spec lkCoreHashMapSpecs)
  have hPIns : Γ.Has "lk_pset_insert" lkPsetInsertStrongSpec :=
    has_of_sat_mem hHm (by mem_spec lkCoreHashMapSpecs)
  have hNCmp : Γ.Has "lk_name_cmp" lkNameCmpSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgBaseSpecs)
  have hNLt : Γ.Has "lk_name_lt" lkNameLtSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgBaseSpecs)
  have hIsHyg : Γ.Has "lk_str_is_hyg" lkStrIsHygSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgBaseSpecs)
  have hIsAt : Γ.Has "lk_str_is_macro_at" lkStrIsMacroAtSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgBaseSpecs)
  have hHasM : Γ.Has "lk_name_has_macro_scopes" lkNameHasMacroScopesSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgBaseSpecs)
  have hFindAt : Γ.Has "lk_name_find_macro_at" lkNameFindMacroAtSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgBaseSpecs)
  have hNAppC : Γ.Has "lk_name_append_core" lkNameAppendCoreSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgBaseSpecs)
  have hReatt : Γ.Has "lk_name_reattach_macro_scopes" lkNameReattachMacroScopesSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgBaseSpecs)
  have hFinHyg : Γ.Has "lk_name_finish_hyg" lkNameFinishHygSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgBaseSpecs)
  have hSApp : Γ.Has "lk_string_append" lkStringAppendSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgBaseSpecs)
  have hNAppAC : Γ.Has "lk_name_append_after_core" lkNameAppendAfterCoreSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgBaseSpecs)
  have hNAppA : Γ.Has "lk_name_append_after" lkNameAppendAfterSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgBaseSpecs)
  have hSLEq : Γ.Has "lk_string_list_eq" lkStringListEqSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgBaseSpecs)
  have hPREq : Γ.Has "lk_preresolved_list_eq" lkPreresolvedListEqSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgBaseSpecs)
  have hSynEq : Γ.Has "lk_syntax_eq" lkSyntaxEqSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgBaseSpecs)
  have hDvEq : Γ.Has "lk_data_value_eq" lkDataValueEqSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgBaseSpecs)
  have hMdEq : Γ.Has "lk_mdata_eq" lkMDataEqSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgBaseSpecs)
  have hEqCore : Γ.Has "lk_expr_eq_core" lkExprEqCoreSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgBaseSpecs)
  have hHLBv : Γ.Has "lk_expr_has_loose_bvar" lkExprHasLooseBVarSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgBaseSpecs)
  have hInDom : Γ.Has "lk_has_loose_bvars_in_domain" lkHasLooseBVarsInDomainSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgBaseSpecs)
  have hInfN : Γ.Has "lk_expr_infer_implicit_n" lkExprInferImplicitNSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgBaseSpecs)
  have hAbs : Γ.Has "lk_expr_abstract" lkExprAbstractSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgBaseSpecs)
  simp only [TableImpl, lkCoreAlgBase_fns, lkCoreAlgBaseSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, lk_name_cmp_wp Γ hMalloc hFree hTag hGet hStrCmp hNatCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_name_lt_wp Γ hNCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_str_is_hyg_wp Γ hStrSz hStrAt⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_str_is_macro_at_wp Γ hStrSz hStrAt⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_name_has_macro_scopes_wp Γ hTag hGet hIsHyg⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_name_find_macro_at_wp Γ hTag hGet hIsAt⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_name_erase_macro_scopes_wp Γ hHasM hFindAt hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_name_append_core_wp Γ hMalloc hFree hRealloc hTag hGet hInc hMkStr hMkNum⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_name_reattach_macro_scopes_wp Γ hMalloc hFree hRealloc hTag hGet hIsAt
      hInc hMkStr hMkNum⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_name_finish_hyg_wp Γ hTag hReatt hDec⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_name_append_wp Γ hHasM hFindAt hGet hNAppC hFinHyg⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_string_append_wp Γ hStrSz hStrLen hAllocStr⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_name_append_after_core_wp Γ hTag hGet hSApp hInc hMkStr⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_name_append_after_wp Γ hHasM hFindAt hGet hNAppAC hFinHyg⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_name_replace_prefix_wp Γ hMalloc hFree hRealloc hTag hGet hNEq hInc hMkStr
      hMkNum⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_name_append_index_after_wp Γ hAllocStr hNAppA hDec⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_lit_type_wp Γ hTag hAllocStr hMkStr hMkConst⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_arrow_wp Γ hDec hAllocStr hMkStr hMkForall⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_consume_type_annotations_wp Γ hTag hGet hStrSz hStrAt⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_cheap_beta_reduce_wp Γ hMalloc hFree hTag hGet hHLb hInc hMkApp⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_string_list_eq_wp Γ hGet hStrEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_preresolved_list_eq_wp Γ hTag hGet hNEq hSLEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_syntax_eq_wp Γ hMalloc hFree hRealloc hTag hGet hStrEq hSubEq hNEq hPREq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_data_value_eq_wp Γ hTag hGet hGetU8 hStrEq hNEq hNatBeq hIntEq hSynEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_mdata_eq_wp Γ hGet hNEq hDvEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_eq_core_wp Γ hMalloc hRealloc hFree hTag hExcl hGet hNatBeq hNEq
      hLEq hLLEq hEHash hBI hND hLitEq hMdEq hPInit hPDes hPCont hPIns⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_eqv_wp Γ hEqCore⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_equal_wp Γ hEqCore⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_has_loose_bvar_wp Γ hMalloc hRealloc hFree hTag hGet hBvr hUnsh
      hPInit hPIns hPDes⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_is_arrow_wp Γ hTag hGet hHLb hHLBv⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_has_loose_bvars_in_domain_wp Γ hMalloc hRealloc hFree hTag hGet hBI
      hHLBv hPInit hPIns hPDes⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_infer_implicit_n_wp Γ hMalloc hRealloc hFree hTag hGet hInc hDec
      hBI hInDom hUBi⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_infer_implicit_wp Γ hInfN⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_abstract_wp Γ hMalloc hRealloc hFree hBox hTag hInc hDec hGet hNEq
      hHFv hHEM hMkBv hUnsh hRInit hRLook hRIns hRDes hUApp hULam hUForall hULet hUMData hUProj⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_abstract1_wp Γ hMalloc hFree hInc hHFv hHEM hAbs⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_abstract_range_wp Γ hArrSz hAbs⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_abstract_array_wp Γ hArrSz hAbs⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_norm_lt_wp Γ hTag hGet hLEq hRank hNLt⟩,
    trivial⟩

theorem lkCoreAlgLevelInstSegCert :
    SegCert (lkCoreCertSpecs ++ lkCoreHashMapSpecs ++ lkCoreAlgBaseSpecs)
      lkCoreAlgLevelInst_fns lkCoreAlgLevelInstSpecs := by
  intro Γ hDeps hOwn
  obtain ⟨hCH, hBase⟩ := sat_append_split hDeps
  obtain ⟨hCore, _⟩ := sat_append_split hCH
  obtain ⟨h0, hSu⟩ := sat_append_split hCore
  obtain ⟨h1, hEr⟩ := sat_append_split h0
  obtain ⟨h2, hNl⟩ := sat_append_split h1
  obtain ⟨hMh, hObj⟩ := sat_append_split h2
  have hMalloc := has_c0_mheap_malloc hMh.right
  have hFree := has_c0_mheap_free hMh.right
  have hRealloc := has_c0_mheap_realloc hMh.right
  have hBox : Γ.Has "lk_box" lkBoxSpec := has_of_sat_mem hObj (by mem_spec lkCoreLeanObjSpecs)
  have hTag : Γ.Has "lk_obj_tag" lkObjTagSpec :=
    has_of_sat_mem hObj (by mem_spec lkCoreLeanObjSpecs)
  have hInc : Γ.Has "lk_inc" lkIncSpec := has_of_sat_mem hObj (by mem_spec lkCoreLeanObjSpecs)
  have hDec : Γ.Has "lk_dec" lkDecCoreSpec := has_of_sat_mem hObj (by mem_spec lkCoreLeanObjSpecs)
  have hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec :=
    has_of_sat_mem hObj (by mem_spec lkCoreLeanObjSpecs)
  have hLHP : Γ.Has "lk_level_has_param" lkLevelHasParamSpec :=
    has_of_sat_mem hNl (by mem_spec lkCoreNameLevelSpecs)
  have hLCons : Γ.Has "lk_list_cons" lkListConsSpec :=
    has_of_sat_mem hNl (by mem_spec lkCoreNameLevelSpecs)
  have hMkSucc : Γ.Has "lk_level_mk_succ" lkLevelMkSuccSpec :=
    has_of_sat_mem hNl (by mem_spec lkCoreNameLevelSpecs)
  have hMkMaxR : Γ.Has "lk_level_mk_max_raw" lkLevelMkMaxRawSpec :=
    has_of_sat_mem hNl (by mem_spec lkCoreNameLevelSpecs)
  have hMkIMaxR : Γ.Has "lk_level_mk_imax_raw" lkLevelMkIMaxRawSpec :=
    has_of_sat_mem hNl (by mem_spec lkCoreNameLevelSpecs)
  have hMkPar : Γ.Has "lk_level_mk_param" lkLevelMkParamSpec :=
    has_of_sat_mem hNl (by mem_spec lkCoreNameLevelSpecs)
  have hHLP : Γ.Has "lk_expr_has_level_param" lkExprHasLevelParamSpec :=
    has_of_sat_mem hEr (by mem_spec lkCoreExprReplaceSpecs)
  have hBvr : Γ.Has "lk_expr_loose_bvar_range" lkExprLooseBVarRangeSpec :=
    has_of_sat_mem hEr (by mem_spec lkCoreExprReplaceSpecs)
  have hMkBv : Γ.Has "lk_expr_mk_bvar" lkExprMkBVarSpec :=
    has_of_sat_mem hEr (by mem_spec lkCoreExprReplaceSpecs)
  have hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppSpec :=
    has_of_sat_mem hEr (by mem_spec lkCoreExprReplaceSpecs)
  have hUnsh : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec :=
    has_of_sat_mem hEr (by mem_spec lkCoreExprReplaceSpecs)
  have hRInit : Γ.Has "lk_rep_cache_init" lkRepCacheInitSpec :=
    has_of_sat_mem hEr (by mem_spec lkCoreExprReplaceSpecs)
  have hRLook : Γ.Has "lk_rep_cache_lookup" lkRepCacheLookupSpec :=
    has_of_sat_mem hEr (by mem_spec lkCoreExprReplaceSpecs)
  have hMkSort : Γ.Has "lk_expr_mk_sort" lkExprMkSortSpec :=
    has_of_sat_mem hEr (by mem_spec lkCoreExprReplaceSpecs)
  have hMkConst : Γ.Has "lk_expr_mk_const" lkExprMkConstSpec :=
    has_of_sat_mem hEr (by mem_spec lkCoreExprReplaceSpecs)
  have hUApp : Γ.Has "lk_expr_update_app" lkExprUpdateAppSpec :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hULam : Γ.Has "lk_expr_update_lam" (lkExprUpdateBinderSpec 6 29#32) :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hUForall : Γ.Has "lk_expr_update_forall" (lkExprUpdateBinderSpec 7 31#32) :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hULet : Γ.Has "lk_expr_update_let" lkExprUpdateLetSpec :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hUMData : Γ.Has "lk_expr_update_mdata" lkExprUpdateMDataSpec :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hUProj : Γ.Has "lk_expr_update_proj" lkExprUpdateProjSpec :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hRDes : Γ.Has "lk_rep_cache_destroy" lkRepCacheDestroySpec :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hRIns : Γ.Has "lk_rep_cache_insert" lkRepCacheInsertSpec :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hNEq : Γ.Has "lk_name_eq" lkNameEqSpec :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hLLen : Γ.Has "lk_list_len" lkListLenSpec :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hIsOne : Γ.Has "lk_level_is_one" lkLevelIsOneSpec :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hLOff : Γ.Has "lk_level_get_offset" lkLevelGetOffsetSpec :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hLLOff : Γ.Has "lk_level_get_level_offset" lkLevelGetLevelOffsetSpec :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hANorm : Γ.Has "lk_level_is_already_norm_cheap" lkLevelIsAlreadyNormCheapSpec :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hLkp : Γ.Has "lk_level_lookup_param" lkLevelLookupParamSpec :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hNZ : Γ.Has "lk_level_is_never_zero" lkLevelIsNeverZeroSpec :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hLEq : Γ.Has "lk_level_eq" lkLevelEqSpec :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hLSub : Γ.Has "lk_level_subsumes" lkLevelSubsumesSpec :=
    has_of_sat_mem hSu (by mem_spec lkCoreStrUpdatersSpecs)
  have hNlt : Γ.Has "lk_level_norm_lt" lkLevelNormLtSpec :=
    has_of_sat_mem hBase (by mem_spec lkCoreAlgBaseSpecs)
  have hAddOff : Γ.Has "lk_level_add_offset" lkLevelAddOffsetSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgLevelInstSpecs)
  have hMkMax : Γ.Has "lk_level_mk_max" lkLevelMkMaxSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgLevelInstSpecs)
  have hMkIMax : Γ.Has "lk_level_mk_imax" lkLevelMkIMaxSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgLevelInstSpecs)
  have hMkIMaxA : Γ.Has "lk_level_mk_imax_aux" lkLevelMkIMaxAuxSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgLevelInstSpecs)
  have hGeqC : Γ.Has "lk_level_is_geq_core" lkLevelIsGeqCoreSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgLevelInstSpecs)
  have hLInst : Γ.Has "lk_level_instantiate" lkLevelInstantiateSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgLevelInstSpecs)
  have hLLInst : Γ.Has "lk_level_list_instantiate" lkLevelListInstantiateSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgLevelInstSpecs)
  have hFinMax : Γ.Has "lk_level_finish_max" lkLevelFinishMaxSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgLevelInstSpecs)
  have hNorm : Γ.Has "lk_level_normalize" lkLevelNormalizeSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgLevelInstSpecs)
  have hGeq : Γ.Has "lk_level_is_geq" lkLevelIsGeqSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgLevelInstSpecs)
  have hShiftC : Γ.Has "lk_expr_shift_loose_bvars_core" lkExprShiftLooseBVarsCoreSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgLevelInstSpecs)
  have hLift : Γ.Has "lk_expr_lift_loose_bvars" lkExprLiftLooseBVarsSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgLevelInstSpecs)
  have hInstF : Γ.Has "lk_expr_instantiate_from" lkExprInstantiateFromSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgLevelInstSpecs)
  have hInstC : Γ.Has "lk_expr_instantiate_core" lkExprInstantiateCoreSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgLevelInstSpecs)
  have hInst : Γ.Has "lk_expr_instantiate" lkExprInstantiateSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgLevelInstSpecs)
  have hInst1 : Γ.Has "lk_expr_instantiate1" lkExprInstantiate1Spec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgLevelInstSpecs)
  have hInstLP : Γ.Has "lk_expr_instantiate_lparams" lkExprInstantiateLParamsSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgLevelInstSpecs)
  simp only [TableImpl, lkCoreAlgLevelInst_fns, lkCoreAlgLevelInstSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, lk_level_add_offset_wp Γ hInc hMkSucc⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_mk_max_wp Γ hInc hLEq hLSub hLOff hLLOff hMkMaxR⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_mk_imax_wp Γ hInc hIsOne hNZ hMkMax hLEq hMkIMaxR⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_mk_imax_aux_wp Γ hTag hGet hInc hLEq hMkIMaxR⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_lparams_to_levels_wp Γ hMalloc hFree hInc hDec hGet hMkPar hLCons⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_get_undef_param_wp Γ hMalloc hFree hRealloc hLHP hTag hGet hNEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_is_geq_core_wp Γ hMalloc hFree hRealloc hTag hGet hLOff hLLOff hLEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_instantiate_wp Γ hMalloc hRealloc hFree hTag hGet hInc hDec
      hLHP hLkp hMkSucc hMkMax hMkIMax⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_list_instantiate_wp Γ hMalloc hFree hGet hInc hDec hLCons hLInst⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_finish_max_wp Γ hDec hAddOff hLEq hLLOff hLOff hMkMaxR hNlt⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_normalize_wp Γ hMalloc hRealloc hFree hInc hDec hTag hGet
      hANorm hLOff hLLOff hNZ hAddOff hMkIMaxA hFinMax⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_is_geq_wp Γ hMalloc hFree hRealloc hTag hDec hGet hNEq hLEq hNorm
      hGeqC⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_is_equivalent_wp Γ hLEq hNorm hDec hGeq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_shift_loose_bvars_core_wp Γ hMalloc hRealloc hFree hBox hTag hInc
      hDec hGet hBvr hMkBv hUnsh hRInit hRLook hRIns hRDes hUApp hULam hUForall hULet hUMData
      hUProj⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_lift_loose_bvars_wp Γ hShiftC⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_lower_loose_bvars_wp Γ hShiftC⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_instantiate_from_wp Γ hMalloc hRealloc hFree hBox hTag hInc hDec
      hGet hMkBv hBvr hLift hUnsh hRInit hRLook hRIns hRDes hUApp hULam hUForall hULet hUMData
      hUProj⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_instantiate_core_wp Γ hInstF⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_instantiate_wp Γ hInstC⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_instantiate_rev_wp Γ hInstC⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_instantiate1_wp Γ hMalloc hFree hInc hBvr hInstC⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_apply_beta_wp Γ hTag hInc hDec hGet hMkApp hInst hInst1⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_instantiate_lparams_wp Γ hMalloc hRealloc hFree hTag hInc hDec
      hGet hHLP hMkSort hMkConst hLInst hLLInst hUnsh hRInit hRLook hRIns hRDes hUApp hULam
      hUForall hULet hUMData hUProj⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_instantiate_lparams_checked_wp Γ hLLen hInc hHLP hInstLP⟩,
    trivial⟩

theorem lkCoreAlgExprMapSegCert :
    SegCert (lkCoreCertSpecs ++ lkCoreHashMapSpecs ++ lkCoreAlgBaseSpecs)
      lkCoreAlgExprMap_fns lkCoreAlgExprMapSpecs := by
  intro Γ hDeps hOwn
  obtain ⟨hCH, hBase⟩ := sat_append_split hDeps
  obtain ⟨hCore, hHm⟩ := sat_append_split hCH
  obtain ⟨h0, _⟩ := sat_append_split hCore
  obtain ⟨h1, hEr⟩ := sat_append_split h0
  obtain ⟨h2, _⟩ := sat_append_split h1
  obtain ⟨hMh, hObj⟩ := sat_append_split h2
  have hMalloc := has_c0_mheap_malloc hMh.right
  have hFree := has_c0_mheap_free hMh.right
  have hInc : Γ.Has "lk_inc" lkIncSpec := has_of_sat_mem hObj (by mem_spec lkCoreLeanObjSpecs)
  have hDec : Γ.Has "lk_dec" lkDecCoreSpec := has_of_sat_mem hObj (by mem_spec lkCoreLeanObjSpecs)
  have hEHash : Γ.Has "lk_expr_hash" lkExprHashSpec :=
    has_of_sat_mem hEr (by mem_spec lkCoreExprReplaceSpecs)
  have hHash : Γ.Has "lk_hash_u64" lkHashU64Spec :=
    has_of_sat_mem hHm (by mem_spec lkCoreHashMapSpecs)
  have hPair : Γ.Has "lk_hash_pair" lkHashPairSpec :=
    has_of_sat_mem hHm (by mem_spec lkCoreHashMapSpecs)
  have hEqv : Γ.Has "lk_expr_eqv" lkExprEqvSpec :=
    has_of_sat_mem hBase (by mem_spec lkCoreAlgBaseSpecs)
  have hMClear : Γ.Has "lk_expr_map_clear" lkExprMapClearSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgExprMapSpecs)
  have hMReh : Γ.Has "lk_expr_map_rehash" lkExprMapRehashSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgExprMapSpecs)
  have hPClear : Γ.Has "lk_expr_pset_clear" lkExprPsetClearSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgExprMapSpecs)
  have hPReh : Γ.Has "lk_expr_pset_rehash" lkExprPsetRehashSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgExprMapSpecs)
  have hPContO : Γ.Has "lk_expr_pset_contains_ordered" lkExprPsetContainsOrderedSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgExprMapSpecs)
  have hPCont : Γ.Has "lk_expr_pset_contains" lkExprPsetContainsSpec :=
    has_of_sat_mem hOwn (by mem_spec lkCoreAlgExprMapSpecs)
  simp only [TableImpl, lkCoreAlgExprMap_fns, lkCoreAlgExprMapSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, lk_expr_map_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_map_clear_wp Γ hDec⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_map_destroy_wp Γ hMClear hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_map_rehash_wp Γ hMalloc hHash hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_pset_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_pset_clear_wp Γ hDec⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_pset_destroy_wp Γ hPClear hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_pset_rehash_wp Γ hMalloc hPair hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_map_find_wp Γ hEHash hHash hEqv⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_map_insert_wp Γ hMReh hEHash hHash hEqv hInc hDec⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_pset_contains_ordered_wp Γ hEHash hPair hEqv⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_pset_contains_wp Γ hEHash hPContO⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_pset_insert_wp Γ hPCont hPReh hEHash hPair hInc⟩,
    trivial⟩

/-- Closed whole-module segment certificate for all `246` acyclic functions (`177/177` Core). -/
theorem lkCoreFullCert : SegCert [] lkCoreFullCertMod.fns lkCoreFullCertSpecs := by
  intro Γ _ hOwn
  obtain ⟨hRest0, hEm⟩ := sat_append_split hOwn
  obtain ⟨hRest1, hLi⟩ := sat_append_split hRest0
  obtain ⟨hRest2, hBase⟩ := sat_append_split hRest1
  obtain ⟨hCore, hHm⟩ := sat_append_split hRest2
  have hCoreImpl := lkCoreCert Γ (Env.Sat.nil Γ) hCore
  have hHmImpl := lkCoreHashMapSegCert Γ hCore hHm
  have hBaseImpl := lkCoreAlgBaseSegCert Γ hRest2 hBase
  have hLiImpl := lkCoreAlgLevelInstSegCert Γ hRest1 hLi
  have hEmImpl := lkCoreAlgExprMapSegCert Γ hRest1 hEm
  have hLenCore : lkCoreCertMod.fns.length = lkCoreCertSpecs.length := by
    have h := congrArg List.length lkCoreCertSpecs_sigs
    simp only [List.length_map] at h; exact h.symm
  have hLenHm : lkCoreHashMap_fns.length = lkCoreHashMapSpecs.length := rfl
  have hLenBase : lkCoreAlgBase_fns.length = lkCoreAlgBaseSpecs.length := rfl
  have hLenLi : lkCoreAlgLevelInst_fns.length = lkCoreAlgLevelInstSpecs.length := rfl
  have h1 := tableImpl_append hLenCore hCoreImpl hHmImpl
  have h2 := tableImpl_append (by simp only [List.length_append, hLenCore, hLenHm]) h1 hBaseImpl
  have h3 := tableImpl_append
    (by simp only [List.length_append, hLenCore, hLenHm, hLenBase]) h2 hLiImpl
  exact tableImpl_append
    (by simp only [List.length_append, hLenCore, hLenHm, hLenBase, hLenLi]) h3 hEmImpl

theorem lkCoreFullCertEnv_sat : lkCoreFullCertEnv.Sat lkCoreFullCertSpecs :=
  Env.Sat.ofTable_self lkCoreFullCertSpecs_nodup

theorem lkCoreFullCertMod_allFns_wf : AllFns Fn.Wf lkCoreFullCertMod.fns := by
  have hHmWf : AllFns Fn.Wf lkCoreHashMap_fns := by
    simp only [AllFns, lkCoreHashMap_fns]
    exact ⟨lk_hash_u64_wf, lk_hash_pair_wf, lk_pset_init_wf, lk_pset_destroy_wf,
      lk_pset_rehash_wf, lk_pset_contains_wf, lk_pset_insert_wf, trivial⟩
  have hBaseWf : AllFns Fn.Wf lkCoreAlgBase_fns := by
    simp only [AllFns, lkCoreAlgBase_fns]
    exact ⟨lk_name_cmp_wf, lk_name_lt_wf, lk_str_is_hyg_wf, lk_str_is_macro_at_wf,
      lk_name_has_macro_scopes_wf, lk_name_find_macro_at_wf, lk_name_erase_macro_scopes_wf,
      lk_name_append_core_wf, lk_name_reattach_macro_scopes_wf, lk_name_finish_hyg_wf,
      lk_name_append_wf, lk_string_append_wf, lk_name_append_after_core_wf,
      lk_name_append_after_wf, lk_name_replace_prefix_wf, lk_name_append_index_after_wf,
      lk_lit_type_wf, lk_expr_mk_arrow_wf, lk_expr_consume_type_annotations_wf,
      lk_expr_cheap_beta_reduce_wf,
      lk_string_list_eq_wf, lk_preresolved_list_eq_wf, lk_syntax_eq_wf, lk_data_value_eq_wf,
      lk_mdata_eq_wf, lk_expr_eq_core_wf, lk_expr_eqv_wf, lk_expr_equal_wf,
      lk_expr_has_loose_bvar_wf, lk_expr_is_arrow_wf, lk_has_loose_bvars_in_domain_wf,
      lk_expr_infer_implicit_n_wf, lk_expr_infer_implicit_wf,
      lk_expr_abstract_wf, lk_expr_abstract1_wf, lk_expr_abstract_range_wf,
      lk_expr_abstract_array_wf, lk_level_norm_lt_wf, trivial⟩
  have hLiWf : AllFns Fn.Wf lkCoreAlgLevelInst_fns := by
    simp only [AllFns, lkCoreAlgLevelInst_fns]
    exact ⟨lk_level_add_offset_wf, lk_level_mk_max_wf, lk_level_mk_imax_wf,
      lk_level_mk_imax_aux_wf, lk_level_lparams_to_levels_wf, lk_level_get_undef_param_wf,
      lk_level_is_geq_core_wf, lk_level_instantiate_wf, lk_level_list_instantiate_wf,
      lk_level_finish_max_wf, lk_level_normalize_wf, lk_level_is_geq_wf,
      lk_level_is_equivalent_wf, lk_expr_shift_loose_bvars_core_wf,
      lk_expr_lift_loose_bvars_wf, lk_expr_lower_loose_bvars_wf,
      lk_expr_instantiate_from_wf, lk_expr_instantiate_core_wf, lk_expr_instantiate_wf,
      lk_expr_instantiate_rev_wf, lk_expr_instantiate1_wf, lk_expr_apply_beta_wf,
      lk_expr_instantiate_lparams_wf, lk_expr_instantiate_lparams_checked_wf, trivial⟩
  have hEmWf : AllFns Fn.Wf lkCoreAlgExprMap_fns := by
    simp only [AllFns, lkCoreAlgExprMap_fns]
    exact ⟨lk_expr_map_init_wf, lk_expr_map_clear_wf, lk_expr_map_destroy_wf,
      lk_expr_map_rehash_wf, lk_expr_pset_init_wf, lk_expr_pset_clear_wf,
      lk_expr_pset_destroy_wf, lk_expr_pset_rehash_wf, lk_expr_map_find_wf,
      lk_expr_map_insert_wf, lk_expr_pset_contains_ordered_wf, lk_expr_pset_contains_wf,
      lk_expr_pset_insert_wf, trivial⟩
  exact allFns_append (allFns_append (allFns_append
    (allFns_append lkCoreCertMod_allFns_wf hHmWf) hBaseWf) hLiWf) hEmWf

theorem lkCoreFullCertMod_tableImpl :
    TableImpl lkCoreFullCertEnv lkCoreFullCertMod.fns lkCoreFullCertSpecs :=
  lkCoreFullCert lkCoreFullCertEnv (Env.Sat.nil lkCoreFullCertEnv) lkCoreFullCertEnv_sat

/-- Closed whole-module soundness proof for `lkCoreFullCertMod` (`246` acyclic C0 fns). -/
theorem lkCoreFullCertMod_moduleOk : ModuleOk lkCoreFullCertEnv lkCoreFullCertMod :=
  ModuleOk.ofCanonicalTrie lkCoreFullCertMod_checkAcyclicTrie lkCoreFullCertMod_allFns_wf
    (by have h := congrArg (List.map Prod.fst) lkCoreFullCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)
    (fun Γ hOwn => lkCoreFullCert Γ (Env.Sat.nil Γ) hOwn)

theorem lkCoreFullCertMod_fn_sound {fn : Fn} (hfn : fn ∈ lkCoreFullCertMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : lkCoreFullCertEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp lkCoreFullCertEnv fn.body xs m Q X :=
  Env.ofTable_sound
    (Module.fns_namesNodup_of_checkAcyclicTrie lkCoreFullCertMod_checkAcyclicTrie)
    lkCoreFullCertMod_tableImpl fn hfn xs m Q X hspec

end

/-! ## 3. Closed `*_sound` Corollaries for All `75` Newly Certified `Core/` Functions -/

private theorem full_sat_split :
    lkCoreFullCertEnv.Sat lkCoreHashMapSpecs ∧
    lkCoreFullCertEnv.Sat lkCoreAlgBaseSpecs ∧
    lkCoreFullCertEnv.Sat lkCoreAlgLevelInstSpecs ∧
    lkCoreFullCertEnv.Sat lkCoreAlgExprMapSpecs := by
  obtain ⟨h0, hEm⟩ := sat_append_split lkCoreFullCertEnv_sat
  obtain ⟨h1, hLi⟩ := sat_append_split h0
  obtain ⟨h2, hBase⟩ := sat_append_split h1
  obtain ⟨_, hHm⟩ := sat_append_split h2
  exact ⟨hHm, hBase, hLi, hEm⟩

private theorem sound_hm (fn : Fn) (S : Spec fn.as fn.rs)
    (hfn : fn ∈ lkCoreHashMap_fns) (hs : ⟨fn.name, fn.as, fn.rs, S, false⟩ ∈ lkCoreHashMapSpecs) :
    ∀ xs m Q X, S xs m Q X → Func.wp lkCoreFullCertEnv fn.body xs m Q X :=
  fun xs m Q X h => lkCoreFullCertMod_fn_sound
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hfn))))
    (has_of_sat_mem full_sat_split.1 hs xs m Q X h)

private theorem sound_base (fn : Fn) (S : Spec fn.as fn.rs)
    (hfn : fn ∈ lkCoreAlgBase_fns) (hs : ⟨fn.name, fn.as, fn.rs, S, false⟩ ∈ lkCoreAlgBaseSpecs) :
    ∀ xs m Q X, S xs m Q X → Func.wp lkCoreFullCertEnv fn.body xs m Q X :=
  fun xs m Q X h => lkCoreFullCertMod_fn_sound
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hfn)))
    (has_of_sat_mem full_sat_split.2.1 hs xs m Q X h)

private theorem sound_li (fn : Fn) (S : Spec fn.as fn.rs)
    (hfn : fn ∈ lkCoreAlgLevelInst_fns)
    (hs : ⟨fn.name, fn.as, fn.rs, S, false⟩ ∈ lkCoreAlgLevelInstSpecs) :
    ∀ xs m Q X, S xs m Q X → Func.wp lkCoreFullCertEnv fn.body xs m Q X :=
  fun xs m Q X h => lkCoreFullCertMod_fn_sound
    (List.mem_append_left _ (List.mem_append_right _ hfn))
    (has_of_sat_mem full_sat_split.2.2.1 hs xs m Q X h)

private theorem sound_em (fn : Fn) (S : Spec fn.as fn.rs)
    (hfn : fn ∈ lkCoreAlgExprMap_fns)
    (hs : ⟨fn.name, fn.as, fn.rs, S, false⟩ ∈ lkCoreAlgExprMapSpecs) :
    ∀ xs m Q X, S xs m Q X → Func.wp lkCoreFullCertEnv fn.body xs m Q X :=
  fun xs m Q X h => lkCoreFullCertMod_fn_sound
    (List.mem_append_right _ hfn)
    (has_of_sat_mem full_sat_split.2.2.2 hs xs m Q X h)

local macro "mem_fn" lst:ident : tactic =>
  `(tactic|
    dsimp only [$lst:ident] <;>
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

public section

theorem lk_rt_init_full_sound :
    ∀ xs m Q X, lkRtInitSpec xs m Q X → Func.wp lkCoreFullCertEnv lk_rt_init.body xs m Q X := by
  intro xs m Q X h
  have hfn : lk_rt_init ∈ lkCoreFullCertMod.fns := by
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ ?_)))
    dsimp only [lkCoreCertMod]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ List.mem_cons_self)))
  have hsatCore : lkCoreFullCertEnv.Sat lkCoreCertSpecs := by
    obtain ⟨h0, _⟩ := sat_append_split lkCoreFullCertEnv_sat
    obtain ⟨h1, _⟩ := sat_append_split h0
    obtain ⟨h2, _⟩ := sat_append_split h1
    exact (sat_append_split h2).1
  have hmem : ⟨"lk_rt_init", [i64], [], lkRtInitSpec, false⟩ ∈ lkCoreCertSpecs := by
    dsimp only [lkCoreCertSpecs]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ List.mem_cons_self)))
  exact lkCoreFullCertMod_fn_sound hfn (has_of_sat_mem hsatCore hmem xs m Q X h)

theorem lk_pset_insert_strong_sound :
    ∀ xs m Q X, lkPsetInsertStrongSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_pset_insert.body xs m Q X :=
  sound_hm lk_pset_insert lkPsetInsertStrongSpec
    (by mem_fn lkCoreHashMap_fns) (by mem_spec lkCoreHashMapSpecs)

theorem lk_name_cmp_sound :
    ∀ xs m Q X, lkNameCmpSpec xs m Q X → Func.wp lkCoreFullCertEnv lk_name_cmp.body xs m Q X :=
  sound_base lk_name_cmp lkNameCmpSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_name_lt_sound :
    ∀ xs m Q X, lkNameLtSpec xs m Q X → Func.wp lkCoreFullCertEnv lk_name_lt.body xs m Q X :=
  sound_base lk_name_lt lkNameLtSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_str_is_hyg_sound :
    ∀ xs m Q X, lkStrIsHygSpec xs m Q X → Func.wp lkCoreFullCertEnv lk_str_is_hyg.body xs m Q X :=
  sound_base lk_str_is_hyg lkStrIsHygSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_str_is_macro_at_sound :
    ∀ xs m Q X, lkStrIsMacroAtSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_str_is_macro_at.body xs m Q X :=
  sound_base lk_str_is_macro_at lkStrIsMacroAtSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_name_has_macro_scopes_sound :
    ∀ xs m Q X, lkNameHasMacroScopesSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_name_has_macro_scopes.body xs m Q X :=
  sound_base lk_name_has_macro_scopes lkNameHasMacroScopesSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_name_find_macro_at_sound :
    ∀ xs m Q X, lkNameFindMacroAtSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_name_find_macro_at.body xs m Q X :=
  sound_base lk_name_find_macro_at lkNameFindMacroAtSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_name_erase_macro_scopes_sound :
    ∀ xs m Q X, lkNameEraseMacroScopesSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_name_erase_macro_scopes.body xs m Q X :=
  sound_base lk_name_erase_macro_scopes lkNameEraseMacroScopesSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_name_append_core_sound :
    ∀ xs m Q X, lkNameAppendCoreSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_name_append_core.body xs m Q X :=
  sound_base lk_name_append_core lkNameAppendCoreSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_name_reattach_macro_scopes_sound :
    ∀ xs m Q X, lkNameReattachMacroScopesSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_name_reattach_macro_scopes.body xs m Q X :=
  sound_base lk_name_reattach_macro_scopes lkNameReattachMacroScopesSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_name_finish_hyg_sound :
    ∀ xs m Q X, lkNameFinishHygSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_name_finish_hyg.body xs m Q X :=
  sound_base lk_name_finish_hyg lkNameFinishHygSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_name_append_sound :
    ∀ xs m Q X, lkNameAppendSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_name_append.body xs m Q X :=
  sound_base lk_name_append lkNameAppendSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_string_append_sound :
    ∀ xs m Q X, lkStringAppendSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_string_append.body xs m Q X :=
  sound_base lk_string_append lkStringAppendSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_name_append_after_core_sound :
    ∀ xs m Q X, lkNameAppendAfterCoreSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_name_append_after_core.body xs m Q X :=
  sound_base lk_name_append_after_core lkNameAppendAfterCoreSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_name_append_after_sound :
    ∀ xs m Q X, lkNameAppendAfterSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_name_append_after.body xs m Q X :=
  sound_base lk_name_append_after lkNameAppendAfterSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_name_replace_prefix_sound :
    ∀ xs m Q X, lkNameReplacePrefixSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_name_replace_prefix.body xs m Q X :=
  sound_base lk_name_replace_prefix lkNameReplacePrefixSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_name_append_index_after_sound :
    ∀ xs m Q X, lkNameAppendIndexAfterSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_name_append_index_after.body xs m Q X :=
  sound_base lk_name_append_index_after lkNameAppendIndexAfterSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_lit_type_sound :
    ∀ xs m Q X, lkLitTypeSpec xs m Q X → Func.wp lkCoreFullCertEnv lk_lit_type.body xs m Q X :=
  sound_base lk_lit_type lkLitTypeSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_expr_mk_arrow_sound :
    ∀ xs m Q X, lkExprMkArrowSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_mk_arrow.body xs m Q X :=
  sound_base lk_expr_mk_arrow lkExprMkArrowSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_expr_consume_type_annotations_sound :
    ∀ xs m Q X, lkExprConsumeTypeAnnotationsSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_consume_type_annotations.body xs m Q X :=
  sound_base lk_expr_consume_type_annotations lkExprConsumeTypeAnnotationsSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_expr_cheap_beta_reduce_sound :
    ∀ xs m Q X, lkExprCheapBetaReduceSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_cheap_beta_reduce.body xs m Q X :=
  sound_base lk_expr_cheap_beta_reduce lkExprCheapBetaReduceSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_string_list_eq_sound :
    ∀ xs m Q X, lkStringListEqSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_string_list_eq.body xs m Q X :=
  sound_base lk_string_list_eq lkStringListEqSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_preresolved_list_eq_sound :
    ∀ xs m Q X, lkPreresolvedListEqSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_preresolved_list_eq.body xs m Q X :=
  sound_base lk_preresolved_list_eq lkPreresolvedListEqSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_syntax_eq_sound :
    ∀ xs m Q X, lkSyntaxEqSpec xs m Q X → Func.wp lkCoreFullCertEnv lk_syntax_eq.body xs m Q X :=
  sound_base lk_syntax_eq lkSyntaxEqSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_data_value_eq_sound :
    ∀ xs m Q X, lkDataValueEqSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_data_value_eq.body xs m Q X :=
  sound_base lk_data_value_eq lkDataValueEqSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_mdata_eq_sound :
    ∀ xs m Q X, lkMDataEqSpec xs m Q X → Func.wp lkCoreFullCertEnv lk_mdata_eq.body xs m Q X :=
  sound_base lk_mdata_eq lkMDataEqSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_expr_eq_core_sound :
    ∀ xs m Q X, lkExprEqCoreSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_eq_core.body xs m Q X :=
  sound_base lk_expr_eq_core lkExprEqCoreSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_expr_eqv_sound :
    ∀ xs m Q X, lkExprEqvSpec xs m Q X → Func.wp lkCoreFullCertEnv lk_expr_eqv.body xs m Q X :=
  sound_base lk_expr_eqv lkExprEqvSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_expr_equal_sound :
    ∀ xs m Q X, lkExprEqualSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_equal.body xs m Q X :=
  sound_base lk_expr_equal lkExprEqualSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_expr_has_loose_bvar_sound :
    ∀ xs m Q X, lkExprHasLooseBVarSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_has_loose_bvar.body xs m Q X :=
  sound_base lk_expr_has_loose_bvar lkExprHasLooseBVarSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_expr_is_arrow_sound :
    ∀ xs m Q X, lkExprIsArrowSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_is_arrow.body xs m Q X :=
  sound_base lk_expr_is_arrow lkExprIsArrowSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_has_loose_bvars_in_domain_sound :
    ∀ xs m Q X, lkHasLooseBVarsInDomainSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_has_loose_bvars_in_domain.body xs m Q X :=
  sound_base lk_has_loose_bvars_in_domain lkHasLooseBVarsInDomainSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_expr_infer_implicit_n_sound :
    ∀ xs m Q X, lkExprInferImplicitNSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_infer_implicit_n.body xs m Q X :=
  sound_base lk_expr_infer_implicit_n lkExprInferImplicitNSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_expr_infer_implicit_sound :
    ∀ xs m Q X, lkExprInferImplicitSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_infer_implicit.body xs m Q X :=
  sound_base lk_expr_infer_implicit lkExprInferImplicitSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_expr_abstract_sound :
    ∀ xs m Q X, lkExprAbstractSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_abstract.body xs m Q X :=
  sound_base lk_expr_abstract lkExprAbstractSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_expr_abstract1_sound :
    ∀ xs m Q X, lkExprAbstract1Spec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_abstract1.body xs m Q X :=
  sound_base lk_expr_abstract1 lkExprAbstract1Spec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_expr_abstract_range_sound :
    ∀ xs m Q X, lkExprAbstractRangeSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_abstract_range.body xs m Q X :=
  sound_base lk_expr_abstract_range lkExprAbstractRangeSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_expr_abstract_array_sound :
    ∀ xs m Q X, lkExprAbstractArraySpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_abstract_array.body xs m Q X :=
  sound_base lk_expr_abstract_array lkExprAbstractArraySpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_level_norm_lt_sound :
    ∀ xs m Q X, lkLevelNormLtSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_level_norm_lt.body xs m Q X :=
  sound_base lk_level_norm_lt lkLevelNormLtSpec
    (by mem_fn lkCoreAlgBase_fns) (by mem_spec lkCoreAlgBaseSpecs)

theorem lk_level_add_offset_sound :
    ∀ xs m Q X, lkLevelAddOffsetSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_level_add_offset.body xs m Q X :=
  sound_li lk_level_add_offset lkLevelAddOffsetSpec
    (by mem_fn lkCoreAlgLevelInst_fns) (by mem_spec lkCoreAlgLevelInstSpecs)

theorem lk_level_mk_max_sound :
    ∀ xs m Q X, lkLevelMkMaxSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_level_mk_max.body xs m Q X :=
  sound_li lk_level_mk_max lkLevelMkMaxSpec
    (by mem_fn lkCoreAlgLevelInst_fns) (by mem_spec lkCoreAlgLevelInstSpecs)

theorem lk_level_mk_imax_sound :
    ∀ xs m Q X, lkLevelMkIMaxSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_level_mk_imax.body xs m Q X :=
  sound_li lk_level_mk_imax lkLevelMkIMaxSpec
    (by mem_fn lkCoreAlgLevelInst_fns) (by mem_spec lkCoreAlgLevelInstSpecs)

theorem lk_level_mk_imax_aux_sound :
    ∀ xs m Q X, lkLevelMkIMaxAuxSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_level_mk_imax_aux.body xs m Q X :=
  sound_li lk_level_mk_imax_aux lkLevelMkIMaxAuxSpec
    (by mem_fn lkCoreAlgLevelInst_fns) (by mem_spec lkCoreAlgLevelInstSpecs)

theorem lk_level_lparams_to_levels_sound :
    ∀ xs m Q X, lkLevelLParamsToLevelsSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_level_lparams_to_levels.body xs m Q X :=
  sound_li lk_level_lparams_to_levels lkLevelLParamsToLevelsSpec
    (by mem_fn lkCoreAlgLevelInst_fns) (by mem_spec lkCoreAlgLevelInstSpecs)

theorem lk_level_get_undef_param_sound :
    ∀ xs m Q X, lkLevelGetUndefParamSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_level_get_undef_param.body xs m Q X :=
  sound_li lk_level_get_undef_param lkLevelGetUndefParamSpec
    (by mem_fn lkCoreAlgLevelInst_fns) (by mem_spec lkCoreAlgLevelInstSpecs)

theorem lk_level_is_geq_core_sound :
    ∀ xs m Q X, lkLevelIsGeqCoreSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_level_is_geq_core.body xs m Q X :=
  sound_li lk_level_is_geq_core lkLevelIsGeqCoreSpec
    (by mem_fn lkCoreAlgLevelInst_fns) (by mem_spec lkCoreAlgLevelInstSpecs)

theorem lk_level_instantiate_sound :
    ∀ xs m Q X, lkLevelInstantiateSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_level_instantiate.body xs m Q X :=
  sound_li lk_level_instantiate lkLevelInstantiateSpec
    (by mem_fn lkCoreAlgLevelInst_fns) (by mem_spec lkCoreAlgLevelInstSpecs)

theorem lk_level_list_instantiate_sound :
    ∀ xs m Q X, lkLevelListInstantiateSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_level_list_instantiate.body xs m Q X :=
  sound_li lk_level_list_instantiate lkLevelListInstantiateSpec
    (by mem_fn lkCoreAlgLevelInst_fns) (by mem_spec lkCoreAlgLevelInstSpecs)

theorem lk_level_finish_max_sound :
    ∀ xs m Q X, lkLevelFinishMaxSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_level_finish_max.body xs m Q X :=
  sound_li lk_level_finish_max lkLevelFinishMaxSpec
    (by mem_fn lkCoreAlgLevelInst_fns) (by mem_spec lkCoreAlgLevelInstSpecs)

theorem lk_level_normalize_sound :
    ∀ xs m Q X, lkLevelNormalizeSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_level_normalize.body xs m Q X :=
  sound_li lk_level_normalize lkLevelNormalizeSpec
    (by mem_fn lkCoreAlgLevelInst_fns) (by mem_spec lkCoreAlgLevelInstSpecs)

theorem lk_level_is_geq_sound :
    ∀ xs m Q X, lkLevelIsGeqSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_level_is_geq.body xs m Q X :=
  sound_li lk_level_is_geq lkLevelIsGeqSpec
    (by mem_fn lkCoreAlgLevelInst_fns) (by mem_spec lkCoreAlgLevelInstSpecs)

theorem lk_level_is_equivalent_sound :
    ∀ xs m Q X, lkLevelIsEquivalentSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_level_is_equivalent.body xs m Q X :=
  sound_li lk_level_is_equivalent lkLevelIsEquivalentSpec
    (by mem_fn lkCoreAlgLevelInst_fns) (by mem_spec lkCoreAlgLevelInstSpecs)

theorem lk_expr_shift_loose_bvars_core_sound :
    ∀ xs m Q X, lkExprShiftLooseBVarsCoreSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_shift_loose_bvars_core.body xs m Q X :=
  sound_li lk_expr_shift_loose_bvars_core lkExprShiftLooseBVarsCoreSpec
    (by mem_fn lkCoreAlgLevelInst_fns) (by mem_spec lkCoreAlgLevelInstSpecs)

theorem lk_expr_lift_loose_bvars_sound :
    ∀ xs m Q X, lkExprLiftLooseBVarsSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_lift_loose_bvars.body xs m Q X :=
  sound_li lk_expr_lift_loose_bvars lkExprLiftLooseBVarsSpec
    (by mem_fn lkCoreAlgLevelInst_fns) (by mem_spec lkCoreAlgLevelInstSpecs)

theorem lk_expr_lower_loose_bvars_sound :
    ∀ xs m Q X, lkExprLowerLooseBVarsSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_lower_loose_bvars.body xs m Q X :=
  sound_li lk_expr_lower_loose_bvars lkExprLowerLooseBVarsSpec
    (by mem_fn lkCoreAlgLevelInst_fns) (by mem_spec lkCoreAlgLevelInstSpecs)

theorem lk_expr_instantiate_from_sound :
    ∀ xs m Q X, lkExprInstantiateFromSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_instantiate_from.body xs m Q X :=
  sound_li lk_expr_instantiate_from lkExprInstantiateFromSpec
    (by mem_fn lkCoreAlgLevelInst_fns) (by mem_spec lkCoreAlgLevelInstSpecs)

theorem lk_expr_instantiate_core_sound :
    ∀ xs m Q X, lkExprInstantiateCoreSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_instantiate_core.body xs m Q X :=
  sound_li lk_expr_instantiate_core lkExprInstantiateCoreSpec
    (by mem_fn lkCoreAlgLevelInst_fns) (by mem_spec lkCoreAlgLevelInstSpecs)

theorem lk_expr_instantiate_sound :
    ∀ xs m Q X, lkExprInstantiateSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_instantiate.body xs m Q X :=
  sound_li lk_expr_instantiate lkExprInstantiateSpec
    (by mem_fn lkCoreAlgLevelInst_fns) (by mem_spec lkCoreAlgLevelInstSpecs)

theorem lk_expr_instantiate_rev_sound :
    ∀ xs m Q X, lkExprInstantiateRevSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_instantiate_rev.body xs m Q X :=
  sound_li lk_expr_instantiate_rev lkExprInstantiateRevSpec
    (by mem_fn lkCoreAlgLevelInst_fns) (by mem_spec lkCoreAlgLevelInstSpecs)

theorem lk_expr_instantiate1_sound :
    ∀ xs m Q X, lkExprInstantiate1Spec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_instantiate1.body xs m Q X :=
  sound_li lk_expr_instantiate1 lkExprInstantiate1Spec
    (by mem_fn lkCoreAlgLevelInst_fns) (by mem_spec lkCoreAlgLevelInstSpecs)

theorem lk_expr_apply_beta_sound :
    ∀ xs m Q X, lkExprApplyBetaSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_apply_beta.body xs m Q X :=
  sound_li lk_expr_apply_beta lkExprApplyBetaSpec
    (by mem_fn lkCoreAlgLevelInst_fns) (by mem_spec lkCoreAlgLevelInstSpecs)

theorem lk_expr_instantiate_lparams_sound :
    ∀ xs m Q X, lkExprInstantiateLParamsSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_instantiate_lparams.body xs m Q X :=
  sound_li lk_expr_instantiate_lparams lkExprInstantiateLParamsSpec
    (by mem_fn lkCoreAlgLevelInst_fns) (by mem_spec lkCoreAlgLevelInstSpecs)

theorem lk_expr_instantiate_lparams_checked_sound :
    ∀ xs m Q X, lkExprInstantiateLParamsCheckedSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_instantiate_lparams_checked.body xs m Q X :=
  sound_li lk_expr_instantiate_lparams_checked lkExprInstantiateLParamsCheckedSpec
    (by mem_fn lkCoreAlgLevelInst_fns) (by mem_spec lkCoreAlgLevelInstSpecs)

theorem lk_expr_map_init_sound :
    ∀ xs m Q X, lkExprMapInitSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_map_init.body xs m Q X :=
  sound_em lk_expr_map_init lkExprMapInitSpec
    (by mem_fn lkCoreAlgExprMap_fns) (by mem_spec lkCoreAlgExprMapSpecs)

theorem lk_expr_map_clear_sound :
    ∀ xs m Q X, lkExprMapClearSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_map_clear.body xs m Q X :=
  sound_em lk_expr_map_clear lkExprMapClearSpec
    (by mem_fn lkCoreAlgExprMap_fns) (by mem_spec lkCoreAlgExprMapSpecs)

theorem lk_expr_map_destroy_sound :
    ∀ xs m Q X, lkExprMapDestroySpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_map_destroy.body xs m Q X :=
  sound_em lk_expr_map_destroy lkExprMapDestroySpec
    (by mem_fn lkCoreAlgExprMap_fns) (by mem_spec lkCoreAlgExprMapSpecs)

theorem lk_expr_map_rehash_sound :
    ∀ xs m Q X, lkExprMapRehashSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_map_rehash.body xs m Q X :=
  sound_em lk_expr_map_rehash lkExprMapRehashSpec
    (by mem_fn lkCoreAlgExprMap_fns) (by mem_spec lkCoreAlgExprMapSpecs)

theorem lk_expr_pset_init_sound :
    ∀ xs m Q X, lkExprPsetInitSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_pset_init.body xs m Q X :=
  sound_em lk_expr_pset_init lkExprPsetInitSpec
    (by mem_fn lkCoreAlgExprMap_fns) (by mem_spec lkCoreAlgExprMapSpecs)

theorem lk_expr_pset_clear_sound :
    ∀ xs m Q X, lkExprPsetClearSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_pset_clear.body xs m Q X :=
  sound_em lk_expr_pset_clear lkExprPsetClearSpec
    (by mem_fn lkCoreAlgExprMap_fns) (by mem_spec lkCoreAlgExprMapSpecs)

theorem lk_expr_pset_destroy_sound :
    ∀ xs m Q X, lkExprPsetDestroySpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_pset_destroy.body xs m Q X :=
  sound_em lk_expr_pset_destroy lkExprPsetDestroySpec
    (by mem_fn lkCoreAlgExprMap_fns) (by mem_spec lkCoreAlgExprMapSpecs)

theorem lk_expr_pset_rehash_sound :
    ∀ xs m Q X, lkExprPsetRehashSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_pset_rehash.body xs m Q X :=
  sound_em lk_expr_pset_rehash lkExprPsetRehashSpec
    (by mem_fn lkCoreAlgExprMap_fns) (by mem_spec lkCoreAlgExprMapSpecs)

theorem lk_expr_map_find_sound :
    ∀ xs m Q X, lkExprMapFindSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_map_find.body xs m Q X :=
  sound_em lk_expr_map_find lkExprMapFindSpec
    (by mem_fn lkCoreAlgExprMap_fns) (by mem_spec lkCoreAlgExprMapSpecs)

theorem lk_expr_map_insert_sound :
    ∀ xs m Q X, lkExprMapInsertSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_map_insert.body xs m Q X :=
  sound_em lk_expr_map_insert lkExprMapInsertSpec
    (by mem_fn lkCoreAlgExprMap_fns) (by mem_spec lkCoreAlgExprMapSpecs)

theorem lk_expr_pset_contains_ordered_sound :
    ∀ xs m Q X, lkExprPsetContainsOrderedSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_pset_contains_ordered.body xs m Q X :=
  sound_em lk_expr_pset_contains_ordered lkExprPsetContainsOrderedSpec
    (by mem_fn lkCoreAlgExprMap_fns) (by mem_spec lkCoreAlgExprMapSpecs)

theorem lk_expr_pset_contains_sound :
    ∀ xs m Q X, lkExprPsetContainsSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_pset_contains.body xs m Q X :=
  sound_em lk_expr_pset_contains lkExprPsetContainsSpec
    (by mem_fn lkCoreAlgExprMap_fns) (by mem_spec lkCoreAlgExprMapSpecs)

theorem lk_expr_pset_insert_sound :
    ∀ xs m Q X, lkExprPsetInsertSpec xs m Q X →
      Func.wp lkCoreFullCertEnv lk_expr_pset_insert.body xs m Q X :=
  sound_em lk_expr_pset_insert lkExprPsetInsertSpec
    (by mem_fn lkCoreAlgExprMap_fns) (by mem_spec lkCoreAlgExprMapSpecs)

/-! ## 4. Concrete `Mem 64` Non-Vacuity Witness (`XPost := False`, `<= std3`) -/

/-- Non-vacuity witness (`XPost := False`, `<= std3`) on a concrete contiguous `72`-byte `Mem 64`:
initializes an `LkExprMap` (24B at `0x2000`) and `LkExprPairSet` (24B at `0x2018`), checks
`lk_string_list_eq` & `lk_preresolved_list_eq` on `List.nil`, and runs
`lk_expr_consume_type_annotations` on a concrete `Expr.bvar 0` node at `0x2030`. -/
theorem nv_lk_core_full_cert :
    let pM : BitVec 64 := 0x2000#64
    let pS : BitVec 64 := 0x2018#64
    let pE : BitVec 64 := 0x2030#64
    let hdr : LeanObjHdr := lkMkCtorHdr 0 1 8
    let ed : BitVec 64 := (LkExpr.bvar 0).data
    let z8 := Int.toBytes 8 (0#64 : BitVec 64).toInt
    let m0 : Mem 64 :=
      (z8 ++ z8 ++ z8 ++
       z8 ++ z8 ++ z8 ++
       Int.toBytes 8 hdr.toWord.toInt ++
       Int.toBytes 8 (1#64 : BitVec 64).toInt ++
       Int.toBytes 8 ed.toInt).At pM
    Func.wp lkCoreFullCertEnv lk_expr_map_init.body (pM, ()) m0
      (fun () m1 =>
        Func.wp lkCoreFullCertEnv lk_expr_pset_init.body (pS, ()) m1
          (fun () m2 =>
            Func.wp lkCoreFullCertEnv lk_string_list_eq.body (1#64, 1#64, ()) m2
              (fun (r1, ()) m3 =>
                r1 = 1#32 ∧
                Func.wp lkCoreFullCertEnv lk_preresolved_list_eq.body (0#64, 1#64, 1#64, ()) m3
                  (fun (r2, ()) m4 =>
                    r2 = 1#32 ∧
                    Func.wp lkCoreFullCertEnv lk_expr_consume_type_annotations.body (pE, ()) m4
                      (fun (r3, ()) _ => isTaggedScalar r3 = false)
                      (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  dsimp only
  let pM : BitVec 64 := 0x2000#64
  let pS : BitVec 64 := 0x2018#64
  let pE : BitVec 64 := 0x2030#64
  let hdr : LeanObjHdr := lkMkCtorHdr 0 1 8
  let ed : BitVec 64 := (LkExpr.bvar 0).data
  let z8 := Int.toBytes 8 (0#64 : BitVec 64).toInt
  let bH := Int.toBytes 8 hdr.toWord.toInt
  let bI := Int.toBytes 8 (1#64 : BitVec 64).toInt
  let bD := Int.toBytes 8 ed.toInt
  let m0 : Mem 64 := (z8 ++ z8 ++ z8 ++ z8 ++ z8 ++ z8 ++ bH ++ bI ++ bD).At pM
  have hm0 :
      (lkExprMapHdrMem pM 0#64 0#64 0#64 ⋆ lkExprPsetHdrMem pS 0#64 0#64 0#64 ⋆
       LeanObjHdr.bytesRep.atPtr pE hdr ⋆ cell64 (pE + 8#64) 1#64 ⋆
       cell64 (pE + 16#64) ed) m0 := by
    have hlZ : z8.length = 8 := Int.toBytes_length 8 _
    have hlH : bH.length = 8 := Int.toBytes_length 8 _
    have hlI : bI.length = 8 := Int.toBytes_length 8 _
    have hlD : bD.length = 8 := Int.toBytes_length 8 _
    have h0 : Eq ((z8 ++ (z8 ++ (z8 ++ (z8 ++ (z8 ++ (z8 ++ (bH ++ (bI ++ bD)))))))).At pM)
        m0 := by
      simp only [m0, List.append_assoc]
    rw [eq_append_At pM z8 _ (by simp only [List.length_append, hlZ, hlH, hlI, hlD]; omega),
      hlZ] at h0
    rw [eq_append_At (pM + 8#64) z8 _
      (by simp only [List.length_append, hlZ, hlH, hlI, hlD]; omega),
      hlZ, show pM + 8#64 + 8#64 = pM + 16#64 from rfl] at h0
    rw [eq_append_At (pM + 16#64) z8 _
      (by simp only [List.length_append, hlZ, hlH, hlI, hlD]; omega),
      hlZ, show pM + 16#64 + 8#64 = pS from rfl] at h0
    rw [eq_append_At pS z8 _ (by simp only [List.length_append, hlZ, hlH, hlI, hlD]; omega),
      hlZ] at h0
    rw [eq_append_At (pS + 8#64) z8 _
      (by simp only [List.length_append, hlZ, hlH, hlI, hlD]; omega),
      hlZ, show pS + 8#64 + 8#64 = pS + 16#64 from rfl] at h0
    rw [eq_append_At (pS + 16#64) z8 _
      (by simp only [List.length_append, hlZ, hlH, hlI, hlD]; omega),
      hlZ, show pS + 16#64 + 8#64 = pE from rfl] at h0
    rw [eq_append_At pE bH _ (by simp only [List.length_append, hlH, hlI, hlD]; omega),
      hlH] at h0
    rw [eq_append_At (pE + 8#64) bI _ (by simp only [hlI, hlD]; omega),
      hlI, show pE + 8#64 + 8#64 = pE + 16#64 from rfl] at h0
    have h1 : (cell64 pM 0#64 ⋆ (cell64 (pM + 8#64) 0#64 ⋆ (cell64 (pM + 16#64) 0#64 ⋆
        (cell64 pS 0#64 ⋆ (cell64 (pS + 8#64) 0#64 ⋆ (cell64 (pS + 16#64) 0#64 ⋆
        (LeanObjHdr.bytesRep.atPtr pE hdr ⋆ (cell64 (pE + 8#64) 1#64 ⋆
         cell64 (pE + 16#64) ed)))))))) m0 := h0
    unfold lkExprMapHdrMem lkExprPsetHdrMem
    fperm h1
  apply lk_expr_map_init_sound
  refine ⟨0#64, 0#64, 0#64, lkExprPsetHdrMem pS 0#64 0#64 0#64 ⋆
      LeanObjHdr.bytesRep.atPtr pE hdr ⋆ cell64 (pE + 8#64) 1#64 ⋆
      cell64 (pE + 16#64) ed, by fperm hm0, fun m1 hm1 => ?_⟩
  apply lk_expr_pset_init_sound
  refine ⟨0#64, 0#64, 0#64, lkExprMapHdrMem pM 0#64 0#64 0#64 ⋆
      LeanObjHdr.bytesRep.atPtr pE hdr ⋆ cell64 (pE + 8#64) 1#64 ⋆
      cell64 (pE + 16#64) ed, by fperm hm1, fun m2 hm2 => ?_⟩
  apply lk_string_list_eq_sound
  refine ⟨[], [], rfl, rfl, rfl, ?_⟩
  apply lk_preresolved_list_eq_sound
  refine ⟨fun _ _ => False, [], [],
    ⟨fun _ _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩, rfl, rfl, rfl, ?_⟩
  apply lk_expr_consume_type_annotations_sound
  refine ⟨fun q n => q = 1#64 ∧ n = 0, fun _ _ => False, .bvar 0, ?_, fun res hres => ?_⟩
  · refine ⟨by decide, by decide, hdr, 1#64,
      lkExprPsetHdrMem pS 0#64 0#64 0#64 ⋆ lkExprMapHdrMem pM 0#64 0#64 0#64,
      rfl, rfl, by fperm hm2, ⟨rfl, rfl⟩, by decide, by decide⟩
  · dsimp only [lkExprConsumeTypeAnnotations] at hres
    exact hres.1

/-- Concrete finite-`Mem 64` non-vacuity witness (`XPost := False`, `<= std3`) for `LkBaseWorld`
and all world capability bundles (`LkNameWorldOps`, `LkLevelWorldOps`, `LkLevelNormLtOk`,
`LkExprWorldOps`): on a concrete `1,680`-byte `Mem 64` (`1,600` zero bytes for `LkRuntime` +
`80` persistent bytes for `LkName.num .anonymous 0`, `LkLevel.succ .zero`, and
`LkExpr.sort (.succ .zero)`), executes `lk_rt_init` followed by `lk_name_append`,
`lk_level_normalize`, `lk_expr_abstract`, and `lk_expr_instantiate1` under `lkCoreFullCertEnv`. -/
theorem nv_lk_core_full_cert_world :
    let pRt : BitVec 64 := 0x10000#64
    let pN : BitVec 64 := 0x10640#64
    let pL : BitVec 64 := 0x10660#64
    let pE : BitVec 64 := 0x10678#64
    let nm0 : LkName := .num .anonymous 0
    let lv1 : LkLevel := .succ .zero
    let e1 : LkExpr := .sort lv1
    let hN : LeanObjHdr := { rc := 0#32, csSz := 0#16, other := 2#8, tag := 2#8 }
    let hL : LeanObjHdr := { rc := 0#32, csSz := 0#16, other := 1#8, tag := 1#8 }
    let hE : LeanObjHdr := { rc := 0#32, csSz := 0#16, other := 1#8, tag := 3#8 }
    let bsP : List UInt8 :=
      Int.toBytes 8 hN.toWord.toInt ++
      Int.toBytes 8 (1#64 : BitVec 64).toInt ++
      Int.toBytes 8 (1#64 : BitVec 64).toInt ++
      Int.toBytes 8 nm0.hash.toInt ++
      Int.toBytes 8 hL.toWord.toInt ++
      Int.toBytes 8 (1#64 : BitVec 64).toInt ++
      Int.toBytes 8 lv1.data.toInt ++
      Int.toBytes 8 hE.toWord.toInt ++
      Int.toBytes 8 pL.toInt ++
      Int.toBytes 8 e1.data.toInt
    let m0 : Mem 64 := (bytes64 (List.replicate 200 0#64) ++ bsP).At pRt
    Func.wp lkCoreFullCertEnv lk_rt_init.body (pRt, ()) m0
      (fun () m1 =>
        Func.wp lkCoreFullCertEnv lk_name_append.body (pRt, pN, 1#64, ()) m1
          (fun (_, ()) m2 =>
            Func.wp lkCoreFullCertEnv lk_level_normalize.body (pRt, 0#64, pL, ()) m2
              (fun (_, ()) m3 =>
                Func.wp lkCoreFullCertEnv lk_expr_abstract.body (pRt, 0#64, pE, 0#64, 0#64, ()) m3
                  (fun (_, ()) m4 =>
                    Func.wp lkCoreFullCertEnv lk_expr_instantiate1.body (pRt, pE, pE, ()) m4
                      (fun (_, ()) _ => True)
                      (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  dsimp only
  let pRt : BitVec 64 := 0x10000#64
  let pN : BitVec 64 := 0x10640#64
  let pL : BitVec 64 := 0x10660#64
  let pE : BitVec 64 := 0x10678#64
  let nm0 : LkName := .num .anonymous 0
  let lv1 : LkLevel := .succ .zero
  let e1 : LkExpr := .sort lv1
  let hN : LeanObjHdr := { rc := 0#32, csSz := 0#16, other := 2#8, tag := 2#8 }
  let hL : LeanObjHdr := { rc := 0#32, csSz := 0#16, other := 1#8, tag := 1#8 }
  let hE : LeanObjHdr := { rc := 0#32, csSz := 0#16, other := 1#8, tag := 3#8 }
  let bHN := Int.toBytes 8 hN.toWord.toInt
  let b1 := Int.toBytes 8 (1#64 : BitVec 64).toInt
  let bNH := Int.toBytes 8 nm0.hash.toInt
  let bHL := Int.toBytes 8 hL.toWord.toInt
  let bLD := Int.toBytes 8 lv1.data.toInt
  let bHE := Int.toBytes 8 hE.toWord.toInt
  let bPL := Int.toBytes 8 pL.toInt
  let bED := Int.toBytes 8 e1.data.toInt
  let bsP : List UInt8 := bHN ++ b1 ++ b1 ++ bNH ++ bHL ++ b1 ++ bLD ++ bHE ++ bPL ++ bED
  let mP : Mem 64 := bsP.At pN
  let bsRt := bytes64 (List.replicate 200 0#64)
  let m0 : Mem 64 := (bsRt ++ bsP).At pRt
  have hlRt : bsRt.length = 1600 := by
    dsimp only [bsRt]; rw [bytes64_length, List.length_replicate]
  have hlP : bsP.length = 80 := by
    simp only [bsP, List.length_append, bHN, b1, bNH, bHL, bLD, bHE, bPL, bED, Int.toBytes_length]
  have hm0 : (lkRtSlot pRt ⋆ Eq mP) m0 := by
    have h0 : Eq ((bsRt ++ bsP).At pRt) m0 := rfl
    rw [eq_append_At pRt bsRt bsP (by rw [hlRt, hlP]; decide), hlRt,
      show pRt + BitVec.ofNat 64 1600 = pN from rfl] at h0
    exact sep_mono (P := Eq (bsRt.At pRt)) (P' := lkRtSlot pRt)
      (fun _ hx => hx ▸ lkRtSlot_of_zero200 pRt) h0
  have hmP_split :
      (LeanObjHdr.bytesRep.atPtr pN hN ⋆ cell64 (pN + 8#64) 1#64 ⋆
       cell64 (pN + 16#64) 1#64 ⋆ cell64 (pN + 24#64) nm0.hash ⋆
       LeanObjHdr.bytesRep.atPtr pL hL ⋆ cell64 (pL + 8#64) 1#64 ⋆
       cell64 (pL + 16#64) lv1.data ⋆
       LeanObjHdr.bytesRep.atPtr pE hE ⋆ cell64 (pE + 8#64) pL ⋆
       cell64 (pE + 16#64) e1.data) mP := by
    have hL8 : ∀ x : Int, (Int.toBytes 8 x).length = 8 := fun x => Int.toBytes_length 8 x
    have hstep : ∀ (a : BitVec 64) (x : Int) (rest : List UInt8),
        rest.length ≤ 80 →
        Eq ((Int.toBytes 8 x ++ rest).At a) =
          (Eq ((Int.toBytes 8 x).At a) ⋆ Eq (rest.At (a + 8#64))) := by
      intro a x rest hle
      rw [eq_append_At a (Int.toBytes 8 x) rest (by rw [hL8]; omega), hL8]
    have h0 : Eq ((bHN ++ (b1 ++ (b1 ++ (bNH ++ (bHL ++ (b1 ++ (bLD ++
        (bHE ++ (bPL ++ bED))))))))).At pN) mP := by
      simp only [mP, bsP, List.append_assoc]
    have hl9 : (b1 ++ (b1 ++ (bNH ++ (bHL ++ (b1 ++ (bLD ++ (bHE ++ (bPL ++ bED)))))))).length ≤
        80 := by simp only [List.length_append, b1, bNH, bHL, bLD, bHE, bPL, bED, hL8]; decide
    have hl8 : (b1 ++ (bNH ++ (bHL ++ (b1 ++ (bLD ++ (bHE ++ (bPL ++ bED))))))).length ≤ 80 := by
      simp only [List.length_append, b1, bNH, bHL, bLD, bHE, bPL, bED, hL8]; decide
    have hl7 : (bNH ++ (bHL ++ (b1 ++ (bLD ++ (bHE ++ (bPL ++ bED)))))).length ≤ 80 := by
      simp only [List.length_append, bNH, bHL, b1, bLD, bHE, bPL, bED, hL8]; decide
    have hl6 : (bHL ++ (b1 ++ (bLD ++ (bHE ++ (bPL ++ bED))))).length ≤ 80 := by
      simp only [List.length_append, bHL, b1, bLD, bHE, bPL, bED, hL8]; decide
    have hl5 : (b1 ++ (bLD ++ (bHE ++ (bPL ++ bED)))).length ≤ 80 := by
      simp only [List.length_append, b1, bLD, bHE, bPL, bED, hL8]; decide
    have hl4 : (bLD ++ (bHE ++ (bPL ++ bED))).length ≤ 80 := by
      simp only [List.length_append, bLD, bHE, bPL, bED, hL8]; decide
    have hl3 : (bHE ++ (bPL ++ bED)).length ≤ 80 := by
      simp only [List.length_append, bHE, bPL, bED, hL8]; decide
    have hl2 : (bPL ++ bED).length ≤ 80 := by
      simp only [List.length_append, bPL, bED, hL8]; decide
    have hl1 : bED.length ≤ 80 := by simp only [bED, hL8]; decide
    rw [hstep pN _ _ hl9, hstep (pN + 8#64) _ _ hl8,
      show pN + 8#64 + 8#64 = pN + 16#64 from rfl, hstep (pN + 16#64) _ _ hl7,
      show pN + 16#64 + 8#64 = pN + 24#64 from rfl, hstep (pN + 24#64) _ _ hl6,
      show pN + 24#64 + 8#64 = pL from rfl, hstep pL _ _ hl5,
      hstep (pL + 8#64) _ _ hl4, show pL + 8#64 + 8#64 = pL + 16#64 from rfl,
      hstep (pL + 16#64) _ _ hl3, show pL + 16#64 + 8#64 = pE from rfl,
      hstep pE _ _ hl2, hstep (pE + 8#64) _ _ hl1,
      show pE + 8#64 + 8#64 = pE + 16#64 from rfl] at h0
    have h1 : (LeanObjHdr.bytesRep.atPtr pN hN ⋆ (cell64 (pN + 8#64) 1#64 ⋆
        (cell64 (pN + 16#64) 1#64 ⋆ (cell64 (pN + 24#64) nm0.hash ⋆
        (LeanObjHdr.bytesRep.atPtr pL hL ⋆ (cell64 (pL + 8#64) 1#64 ⋆
        (cell64 (pL + 16#64) lv1.data ⋆ (LeanObjHdr.bytesRep.atPtr pE hE ⋆
        (cell64 (pE + 8#64) pL ⋆ cell64 (pE + 16#64) e1.data))))))))) mP := h0
    fperm h1
  let NatAt : BitVec 64 → Nat → Prop := fun q k => q = 1#64 ∧ k = 0
  let IntAt : BitVec 64 → Int → Prop := fun _ _ => False
  have hNatCompat : LkNatPairCompat NatAt mP := by
    refine ⟨fun p1 p2 k1 k2 h1 h2 => ?_, fun _ _ _ h1 h2 => h1.2.trans h2.2.symm⟩
    rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
    have hPair : ∀ m, emp m → LkNatPairMem 1#64 1#64 0 0 m := fun m hm =>
      Or.inl ⟨rfl, rfl, by unfold LkNatMem; rw [ite_eq_left (by decide)]; exact ⟨by decide, hm⟩⟩
    exact ⟨Eq mP, sep_mono hPair (by rw [sep_comm, sep_emp])⟩
  have hNot10 : UInt8.ofNat (10#8 : BitVec 8).toNat ∉ bsP := by decide
  have hExprDet : LkExprMemDet NatAt IntAt mP :=
    lkExprMemDet_of_no_mdata hNatCompat.2
      (lkHdrNoTag_of_not_mem (base := pN) (by rw [hlP]; decide) hNot10)
  have hLvDet : LkLevelMemDet NatAt mP :=
    ProofsCoreAlgExprEq2Base.lkLevelMemDet_of_nat_det hNatCompat.2
  let W := lkPersistBaseWorld pRt 0#64 NatAt IntAt mP hExprDet
  let hNmOps := lkPersistNameWorldOps pRt 0#64 NatAt IntAt mP hExprDet
  have hNmHyg := lkPersistNameHygOps pRt 0#64 NatAt IntAt mP hNatCompat hExprDet
  have hLvOps := lkPersistLevelWorldOps pRt 0#64 NatAt IntAt mP hNatCompat hLvDet hExprDet
  have hNormLt : LkLevelNormLtOk W :=
    fun hu hv hm hQ => lkPersist_level_norm_lt_ok hNatCompat hExprDet hu hv hm hQ
  have hExOps := lkPersistExprWorldOps pRt 0#64 NatAt IntAt mP hNatCompat hExprDet
  have hRealN : W.RealN () nm0 pN := by
    refine ⟨by decide, by decide, hN, 1#64, 1#64, 0#64,
      LeanObjHdr.bytesRep.atPtr pL hL ⋆ cell64 (pL + 8#64) 1#64 ⋆
      cell64 (pL + 16#64) lv1.data ⋆ LeanObjHdr.bytesRep.atPtr pE hE ⋆
      cell64 (pE + 8#64) pL ⋆ cell64 (pE + 16#64) e1.data,
      rfl, rfl, by fperm hmP_split, rfl, ⟨rfl, rfl⟩, ?_, Or.inr (Or.inl (by decide))⟩
    unfold lkNameNumHashPartAt; rw [ite_eq_left (by decide)]; decide
  have hRealL : W.RealL () lv1 pL :=
    ⟨by decide, by unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide,
      hL, 1#64, LeanObjHdr.bytesRep.atPtr pN hN ⋆ cell64 (pN + 8#64) 1#64 ⋆
      cell64 (pN + 16#64) 1#64 ⋆ cell64 (pN + 24#64) nm0.hash ⋆
      LeanObjHdr.bytesRep.atPtr pE hE ⋆ cell64 (pE + 8#64) pL ⋆ cell64 (pE + 16#64) e1.data,
      rfl, rfl, rfl, by fperm hmP_split, rfl⟩
  have hRealE : W.RealE () e1 pE :=
    ⟨by decide, by decide, hE, pL,
      LeanObjHdr.bytesRep.atPtr pN hN ⋆ cell64 (pN + 8#64) 1#64 ⋆
      cell64 (pN + 16#64) 1#64 ⋆ cell64 (pN + 24#64) nm0.hash ⋆
      LeanObjHdr.bytesRep.atPtr pL hL ⋆ cell64 (pL + 8#64) 1#64 ⋆ cell64 (pL + 16#64) lv1.data,
      rfl, rfl, rfl, by fperm hmP_split, hRealL⟩
  have hBvrE : e1.BVarRangeBounded := by
    unfold LkExpr.BVarRangeBounded LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide
  apply lk_rt_init_full_sound
  refine ⟨Eq mP, hm0, fun m1 hm1 => ?_⟩
  have hInv1 : (W.Inv () AllocMap.empty ⋆ emp) m1 := inv_repack_eq (by rw [sep_emp]; exact hm1)
  apply lk_name_append_sound
  refine ⟨0#64, Unit, W, hNmOps, hNmHyg, (), AllocMap.empty, nm0, .anonymous, emp, hRealN, rfl,
    hInv1, fun _ _ m2 _ hInv2 _ => ?_⟩
  apply lk_level_normalize_sound
  refine ⟨Unit, W, hLvOps, hNormLt, (), AllocMap.empty, lv1, emp, by decide, hInv2, hRealL,
    fun _ _ m3 _ hInv3 _ => ?_⟩
  apply lk_expr_abstract_sound
  refine ⟨Unit, W, hExOps, (), AllocMap.empty, e1, [], [], emp, hRealE, trivial, rfl,
    by rw [array64, sep_emp]; exact hInv3, fun _ _ m4 _ hInv4 _ => ?_⟩
  apply lk_expr_instantiate1_sound
  exact ⟨0#64, Unit, W, hExOps, (), AllocMap.empty, e1, e1, emp, hRealE, hBvrE, hRealE, hBvrE,
    by rw [array64, sep_emp] at hInv4; exact hInv4, fun _ _ _ _ _ _ => trivial⟩

end

/-! ## 5. `<= std3` Axiom Hygiene Guard on All Exported FullCert Theorems -/

private theorem lkCoreFullCert_std3_bundle : True := by
  let _ := @lkCoreFullCertSpecs_sigs
  let _ := @lkCoreFullCertSpecs_nodup
  let _ := @lkCoreFullCertEnv_sat
  let _ := @lkCoreFullCertMod_tableImpl
  let _ := @lkPersistBaseWorld
  let _ := @lkPersistLevelWorldOps
  let _ := @lkPersist_level_norm_lt_ok
  let _ := @lkPersistNameWorldOps
  let _ := @lkPersistNameHygOps
  let _ := @lkPersistExprWorldOps
  let _ := @lkExprMemDet_of_no_mdata
  let _ := @lk_rt_init_full_sound
  let _ := @lkCoreHashMapSegCert
  let _ := @lkCoreAlgBaseSegCert
  let _ := @lkCoreAlgLevelInstSegCert
  let _ := @lkCoreAlgExprMapSegCert
  let _ := @lkCoreFullCert
  let _ := @lkCoreFullCertMod_checkAcyclicTrie
  let _ := @lkCoreFullCertMod_allFns_wf
  let _ := @lkCoreFullCertMod_moduleOk
  let _ := @lkCoreFullCertMod_fn_sound
  let _ := @lk_pset_insert_strong_sound
  let _ := @lk_name_cmp_sound
  let _ := @lk_name_lt_sound
  let _ := @lk_str_is_hyg_sound
  let _ := @lk_str_is_macro_at_sound
  let _ := @lk_name_has_macro_scopes_sound
  let _ := @lk_name_find_macro_at_sound
  let _ := @lk_name_erase_macro_scopes_sound
  let _ := @lk_name_append_core_sound
  let _ := @lk_name_reattach_macro_scopes_sound
  let _ := @lk_name_finish_hyg_sound
  let _ := @lk_name_append_sound
  let _ := @lk_string_append_sound
  let _ := @lk_name_append_after_core_sound
  let _ := @lk_name_append_after_sound
  let _ := @lk_name_replace_prefix_sound
  let _ := @lk_name_append_index_after_sound
  let _ := @lk_lit_type_sound
  let _ := @lk_expr_mk_arrow_sound
  let _ := @lk_expr_consume_type_annotations_sound
  let _ := @lk_expr_cheap_beta_reduce_sound
  let _ := @lk_string_list_eq_sound
  let _ := @lk_preresolved_list_eq_sound
  let _ := @lk_syntax_eq_sound
  let _ := @lk_data_value_eq_sound
  let _ := @lk_mdata_eq_sound
  let _ := @lk_expr_eq_core_sound
  let _ := @lk_expr_eqv_sound
  let _ := @lk_expr_equal_sound
  let _ := @lk_expr_has_loose_bvar_sound
  let _ := @lk_expr_is_arrow_sound
  let _ := @lk_has_loose_bvars_in_domain_sound
  let _ := @lk_expr_infer_implicit_n_sound
  let _ := @lk_expr_infer_implicit_sound
  let _ := @lk_expr_abstract_sound
  let _ := @lk_expr_abstract1_sound
  let _ := @lk_expr_abstract_range_sound
  let _ := @lk_expr_abstract_array_sound
  let _ := @lk_level_norm_lt_sound
  let _ := @lk_level_add_offset_sound
  let _ := @lk_level_mk_max_sound
  let _ := @lk_level_mk_imax_sound
  let _ := @lk_level_mk_imax_aux_sound
  let _ := @lk_level_lparams_to_levels_sound
  let _ := @lk_level_get_undef_param_sound
  let _ := @lk_level_is_geq_core_sound
  let _ := @lk_level_instantiate_sound
  let _ := @lk_level_list_instantiate_sound
  let _ := @lk_level_finish_max_sound
  let _ := @lk_level_normalize_sound
  let _ := @lk_level_is_geq_sound
  let _ := @lk_level_is_equivalent_sound
  let _ := @lk_expr_shift_loose_bvars_core_sound
  let _ := @lk_expr_lift_loose_bvars_sound
  let _ := @lk_expr_lower_loose_bvars_sound
  let _ := @lk_expr_instantiate_from_sound
  let _ := @lk_expr_instantiate_core_sound
  let _ := @lk_expr_instantiate_sound
  let _ := @lk_expr_instantiate_rev_sound
  let _ := @lk_expr_instantiate1_sound
  let _ := @lk_expr_apply_beta_sound
  let _ := @lk_expr_instantiate_lparams_sound
  let _ := @lk_expr_instantiate_lparams_checked_sound
  let _ := @lk_expr_map_init_sound
  let _ := @lk_expr_map_clear_sound
  let _ := @lk_expr_map_destroy_sound
  let _ := @lk_expr_map_rehash_sound
  let _ := @lk_expr_pset_init_sound
  let _ := @lk_expr_pset_clear_sound
  let _ := @lk_expr_pset_destroy_sound
  let _ := @lk_expr_pset_rehash_sound
  let _ := @lk_expr_map_find_sound
  let _ := @lk_expr_map_insert_sound
  let _ := @lk_expr_pset_contains_ordered_sound
  let _ := @lk_expr_pset_contains_sound
  let _ := @lk_expr_pset_insert_sound
  let _ := @nv_lk_core_full_cert
  let _ := @nv_lk_core_full_cert_world
  trivial

#assert_std3 lkCoreFullCert_std3_bundle

end LeanQbe.T.Examples.LeanKernel.Core.FullCert
