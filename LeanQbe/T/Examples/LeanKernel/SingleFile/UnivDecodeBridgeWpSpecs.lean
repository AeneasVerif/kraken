/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpPin
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp9
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCanonAxiomsWp
public import LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGate
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_trim
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_copy
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
import LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
import LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
import LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
import LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Proofs
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvCore
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateCoreProofs
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Mock Closed Compiled Module & All 43 `DecodeBaseSpecs` + Mode-V (`UnivDecodeBridgeWpSpecs`)

Architecture-free (`0` ISA imports, `XPost := False`, `0` `sorry`, `0` `axiom`, `0` `unsafe`,
`0` `maxHeartbeats`, `<= std3`, `#assert_std3` on 100% of public declarations) Wave-C Track-1
(`SF-C1`) closed module assembly (`lkDecodeBridgeMod`, `lkDecodeBridgeSpecs`, `lkDecodeBridgeEnv`):
- Bundles `c0MultiHeapMod` (`35` allocator fns via `c0MultiHeapCert`), `bn_trim`/`bn_copy`,
  all needed `Runtime`, `Core`, `Env`, `Accel/Hook` RO, `UnivCanonAxiomsWp` (`15` canon-axiom
  checkers), and ALL `22/22` `SingleFile/Decode` decoder fns (`lk_sf_decode_file` +
  `lk_sf_decode_mode_v_blob`) into ONE closed, acyclic, zero-extern, zero-exit `LeanQbe.T.Module`!
- Discharges:
  1. **`lkDecodeBaseSpecs : DecodeBaseSpecs lkDecodeModel lkDecodeBridgeEnv`** (all `43/43` specs!),
  2. **`lkDecodeModeVLiveSpecs : DecodeModeVLiveSpecs lkDecodeBridgeEnv`** (all `10/10` real
     compiled Mode-V specs including linear `lk_induct_val_{mk,finish}` &
     `lk_ctor_val_{mk,set_unsafe}`!),
  3. **`lkDecodeBridgeMod_tableImpl`** & **`lkDecodeBridgeMod_moduleOk : ModuleOk lkDecodeBridgeEnv
     lkDecodeBridgeMod`**!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpSpecs

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGate
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateSpec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Proofs
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvCore
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateCoreProofs
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp4
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp5
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp6
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp7
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp8
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp9
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCanonAxiomsWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpDec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpDec2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpPin

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivDecodeBridgeWpSpecs leaked arch imports: {arch.toList}"

public section

/-! ## 1. Closed Acyclic Compiled Module & Spec Table (`lkDecodeBridgeMod` / `lkDecodeBridgeEnv`) -/

/-- All non-allocator compiled C0 functions needed by `lk_sf_decode_file`,
`lk_sf_decode_mode_v_blob`, and `lk_sf_check_canon_std3_axiom` (`139` functions). -/
@[expose] def lkDecodeBridgeExtraFns : List Fn :=
  [ -- BigNum (`2`)
    bn_trim, bn_copy
  , -- Runtime (`21`)
    lk_obj_tag, lk_inc_n, lk_inc, lk_del_push, lk_dec_child, lk_drop_children, lk_dec
  , lk_alloc_ctor, lk_ctor_get, lk_ctor_set, lk_ctor_get_uint8, lk_ctor_set_uint8
  , lk_ctor_set_uint32, lk_ctor_get_uint64, lk_ctor_set_uint64, lk_expr_data
  , lk_string_size, lk_string_byte_at, lk_alloc_string, lk_alloc_mpz_u64, lk_nat_from_u64
  , lk_alloc_mpz_limbs
  , -- Core helpers (`22`)
    lk_mix_hash, lk_mix_hash32, lk_nat_hash, lk_name_num_hash_part, lk_name_anon, lk_name_hash
  , lk_list_nil, lk_list_head, lk_list_tail, lk_level_mk_data, lk_level_zero, lk_level_data
  , lk_level_hash, lk_level_has_mvar, lk_level_has_param, lk_list_level_hash, lk_list_level_flags
  , lk_expr_mk_data, lk_expr_mk_app_data, lk_hash_str_bytes, lk_string_hash, lk_lit_hash
  , -- Core constructors (`19`)
    lk_list_cons, lk_name_mk_str, lk_name_mk_num
  , lk_level_mk_succ, lk_level_mk_max_raw, lk_level_mk_imax_raw, lk_level_mk_param
  , lk_lit_mk_nat, lk_lit_mk_str
  , lk_expr_mk_bvar, lk_expr_mk_sort, lk_expr_mk_const, lk_expr_mk_app, lk_expr_mk_lam
  , lk_expr_mk_forall, lk_expr_mk_let, lk_expr_mk_lit, lk_expr_mk_mdata, lk_expr_mk_proj
  , -- Env helpers & constructors (`26`)
    lk_rh_opaque, lk_rh_abbrev, lk_rh_mk_regular, lk_decl_quot
  , lk_cval_mk, lk_ax_val_mk, lk_defn_val_mk, lk_thm_val_mk, lk_ctor_decl_mk, lk_indtype_mk
  , lk_decl_mk_wrap, lk_decl_mk_ax, lk_decl_mk_defn, lk_decl_mk_thm, lk_decl_mk_induct
  , lk_quot_val_mk, lk_induct_val_mk, lk_induct_val_finish, lk_ctor_val_mk, lk_ctor_val_set_unsafe
  , lk_cinfo_mk_tag, lk_cinfo_mk_defn, lk_cinfo_mk_thm, lk_cinfo_mk_quot, lk_cinfo_mk_induct
  , lk_cinfo_mk_ctor
  , -- Read-only inspectors & canon-axiom checkers (`13 + 15 = 28`)
    lk_ro_is_scalar, lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_ro_ctor_get_u8
  , lk_ro_ctor_get_u64, lk_ro_mpz_valid, lk_ro_nat_eq, lk_ro_string_eq, lk_ro_name_hash
  , lk_ro_name_last_part_eq, lk_ro_name_eq, lk_ro_str_eq_packed
  , lk_sf_name_is_str1, lk_sf_name_is_str2, lk_sf_lvl_is_one, lk_sf_lvl_is_param
  , lk_sf_lvl_is_max_one_param, lk_sf_expr_is_bvar, lk_sf_expr_is_sort_zero
  , lk_sf_expr_is_sort_param, lk_sf_expr_is_const0, lk_sf_expr_is_const1_lvl
  , lk_sf_expr_is_quot_mk_app, lk_sf_check_propext_type, lk_sf_check_choice_type
  , lk_sf_check_quot_sound_type, lk_sf_check_canon_std3_axiom
  , -- SingleFile/Decode (`22/22`)
    lk_sf_cur_u8, lk_sf_cur_u32, lk_sf_cur_u64
  , lk_sf_free_obj_array, lk_sf_alloc_zero_u64s, lk_sf_opt_table_get
  , lk_sf_dec_string, lk_sf_dec_idx_list, lk_sf_dec_names, lk_sf_dec_levels
  , lk_sf_dec_nat_limbs_expr, lk_sf_dec_expr_one, lk_sf_dec_exprs, lk_sf_dec_hints
  , lk_sf_dec_cval, lk_sf_dec_indtype, lk_sf_dec_decl_one, lk_sf_decode_file
  , lk_sf_free_mode_v_spec, lk_sf_dec_pin_one, lk_sf_dec_mode_v_spec, lk_sf_decode_mode_v_blob ]

/-- Complete closed, acyclic, zero-extern, zero-exit compiled C0 module (`175` functions). -/
@[expose] def lkDecodeBridgeMod : LeanQbe.T.Module :=
  { fns := c0MultiHeapMod.fns ++ lkDecodeBridgeExtraFns, externs := [], exits := [] }

/-- Exact zero-mock specification table for `lkDecodeBridgeExtraFns` (`140` entries). -/
@[expose] def lkDecodeBridgeExtraSpecs : List SpecEntry :=
  [ -- BigNum (`2`)
    ⟨"bn_trim", [i64, i64], [i64], bnTrimSpec, false⟩
  , ⟨"bn_copy", [i64, i64, i64], [], bnCopySpec, false⟩
  , -- Runtime (`22`)
    ⟨"lk_obj_tag", [i64], [i32], lkObjTagSpec, false⟩
  , ⟨"lk_inc_n", [i64, i64], [], lkIncNSpec, false⟩
  , ⟨"lk_inc", [i64], [], lkIncSpec, false⟩
  , ⟨"lk_del_push", [i64, i64], [i64], lkDelPushFreshSpec, false⟩
  , ⟨"lk_dec_child", [i64, i64], [i64], lkDecChildDisjSpec, false⟩
  , ⟨"lk_drop_children", [i64, i64], [i64], lkDropChildrenDisjSpec, false⟩
  , ⟨"lk_dec", [i64, i64], [i32], lkDecObjSpec lkDecodeModel, false⟩
  , ⟨"lk_alloc_ctor", [i64, i32, i32, i32], [i64], lkAllocCtorRegionSpec, false⟩
  , ⟨"lk_ctor_get", [i64, i32], [i64], lkCtorGetSpec, false⟩
  , ⟨"lk_ctor_set", [i64, i32, i64], [], lkCtorSetSpec, false⟩
  , ⟨"lk_ctor_get_uint8", [i64, i32], [i32], lkCtorGetU8Spec, false⟩
  , ⟨"lk_ctor_set_uint8", [i64, i32, i32], [], lkCtorSetU8Spec, false⟩
  , ⟨"lk_ctor_set_uint32", [i64, i32, i32], [], lkCtorSetU32Spec, false⟩
  , ⟨"lk_ctor_get_uint64", [i64, i32], [i64], lkCtorGetU64Spec, false⟩
  , ⟨"lk_ctor_set_uint64", [i64, i32, i64], [], lkCtorSetU64Spec, false⟩
  , ⟨"lk_expr_data", [i64], [i64], lkExprDataSpec, false⟩
  , ⟨"lk_string_size", [i64], [i64], lkStringSizeSpec, false⟩
  , ⟨"lk_string_byte_at", [i64, i64], [i32], lkStringByteAtSpec, false⟩
  , ⟨"lk_alloc_string", [i64, i64, i64, i64], [i64], lkAllocStringSpec, false⟩
  , ⟨"lk_alloc_mpz_u64", [i64, i64], [i64], lkAllocMpzU64Spec, false⟩
  , ⟨"lk_nat_from_u64", [i64, i64], [i64], lkNatFromU64Spec, false⟩
  , ⟨"lk_alloc_mpz_limbs", [i64, i64, i64], [i64], lkAllocMpzLimbsSpec, false⟩
  , -- Core helpers (`22`)
    ⟨"lk_mix_hash", [i64, i64], [i64], lkMixHashSpec, false⟩
  , ⟨"lk_mix_hash32", [i32, i32], [i32], lkMixHash32Spec, false⟩
  , ⟨"lk_nat_hash", [i64], [i64], lkNatHashSpec, false⟩
  , ⟨"lk_name_num_hash_part", [i64], [i64], lkNameNumHashPartSpec, false⟩
  , ⟨"lk_name_anon", [], [i64], lkConstScalarSpec 1#64, false⟩
  , ⟨"lk_name_hash", [i64], [i64], lkNameHashSpec, false⟩
  , ⟨"lk_list_nil", [], [i64], lkConstScalarSpec 1#64, false⟩
  , ⟨"lk_list_head", [i64], [i64], lkListHeadSpec, false⟩
  , ⟨"lk_list_tail", [i64], [i64], lkListTailSpec, false⟩
  , ⟨"lk_level_mk_data", [i64, i64, i32, i32], [i64], lkLevelMkDataSpec, false⟩
  , ⟨"lk_level_zero", [], [i64], lkConstScalarSpec 1#64, false⟩
  , ⟨"lk_level_data", [i64], [i64], lkLevelDataSpec, false⟩
  , ⟨"lk_level_hash", [i64], [i64], lkLevelHashSpec, false⟩
  , ⟨"lk_level_has_mvar", [i64], [i32], lkLevelHasMVarSpec, false⟩
  , ⟨"lk_level_has_param", [i64], [i32], lkLevelHasParamSpec, false⟩
  , ⟨"lk_list_level_hash", [i64], [i64], lkListLevelHashSpec, false⟩
  , ⟨"lk_list_level_flags", [i64], [i32], lkListLevelFlagsSpec, false⟩
  , ⟨"lk_expr_mk_data", [i32, i64, i32, i32], [i64], lkExprMkDataSpec, false⟩
  , ⟨"lk_expr_mk_app_data", [i64, i64], [i64], lkExprMkAppDataSpec, false⟩
  , ⟨"lk_hash_str_bytes", [i64, i64, i64], [i64], lkHashStrBytesSpec, false⟩
  , ⟨"lk_string_hash", [i64], [i64], lkStringHashSpec, false⟩
  , ⟨"lk_lit_hash", [i64], [i64], lkLitHashSpec, false⟩
  , -- Core constructors (`19`)
    ⟨"lk_list_cons", [i64, i64, i64], [i64], lkCtor2ObjSpec lkDecodeModel LkDecListConsStep, false⟩
  , ⟨"lk_name_mk_str", [i64, i64, i64], [i64], lkCtor2ObjSpec lkDecodeModel
      (fun a b c => ∃ pre s, a = .name pre ∧ b = .str s ∧ c = .name (.str pre s)), false⟩
  , ⟨"lk_name_mk_num", [i64, i64, i64], [i64], lkCtor2ObjSpec lkDecodeModel
      (fun a b c => ∃ pre n, a = .name pre ∧ b = .nat n ∧ c = .name (.num pre n)), false⟩
  , ⟨"lk_level_mk_succ", [i64, i64], [i64], lkCtor1ObjSpec lkDecodeModel
      (fun a b => ∃ u, a = .level u ∧ b = .level (.succ u)), false⟩
  , ⟨"lk_level_mk_max_raw", [i64, i64, i64], [i64], lkCtor2ObjSpec lkDecodeModel
      (fun a b c => ∃ u v, a = .level u ∧ b = .level v ∧ c = .level (.max u v)), false⟩
  , ⟨"lk_level_mk_imax_raw", [i64, i64, i64], [i64], lkCtor2ObjSpec lkDecodeModel
      (fun a b c => ∃ u v, a = .level u ∧ b = .level v ∧ c = .level (.imax u v)), false⟩
  , ⟨"lk_level_mk_param", [i64, i64], [i64], lkCtor1ObjSpec lkDecodeModel
      (fun a b => ∃ nm, a = .name nm ∧ b = .level (.param nm)), false⟩
  , ⟨"lk_lit_mk_nat", [i64, i64], [i64], lkCtor1ObjSpec lkDecodeModel
      (fun a b => ∃ n, a = .nat n ∧ b = .lit (.natVal n)), false⟩
  , ⟨"lk_lit_mk_str", [i64, i64], [i64], lkCtor1ObjSpec lkDecodeModel
      (fun a b => ∃ s, a = .str s ∧ b = .lit (.strVal s)), false⟩
  , ⟨"lk_expr_mk_bvar", [i64, i64], [i64], lkCtor1ObjSpec lkDecodeModel
      (fun a b => ∃ n, a = .nat n ∧ b = .expr (.bvar n)), false⟩
  , ⟨"lk_expr_mk_sort", [i64, i64], [i64], lkCtor1ObjSpec lkDecodeModel
      (fun a b => ∃ u, a = .level u ∧ b = .expr (.sort u)), false⟩
  , ⟨"lk_expr_mk_const", [i64, i64, i64], [i64], lkCtor2ObjSpec lkDecodeModel
      (fun a b c => ∃ nm us, a = .name nm ∧ b = .levelList us ∧ c = .expr (.const nm us)), false⟩
  , ⟨"lk_expr_mk_app", [i64, i64, i64], [i64], lkCtor2ObjSpec lkDecodeModel
      (fun a b c => ∃ f x, a = .expr f ∧ b = .expr x ∧ c = .expr (.app f x)), false⟩
  , ⟨"lk_expr_mk_lam", [i64, i64, i64, i64, i32], [i64], lkCtor3U32ObjSpec lkDecodeModel
      (fun a b c bi out => ∃ nm ty bd, a = .name nm ∧ b = .expr ty ∧ c = .expr bd ∧
        out = .expr (.lam nm ty bd (univDecBinderInfo (bi.toNat % 4)))), false⟩
  , ⟨"lk_expr_mk_forall", [i64, i64, i64, i64, i32], [i64], lkCtor3U32ObjSpec lkDecodeModel
      (fun a b c bi out => ∃ nm ty bd, a = .name nm ∧ b = .expr ty ∧ c = .expr bd ∧
        out = .expr (.forallE nm ty bd (univDecBinderInfo (bi.toNat % 4)))), false⟩
  , ⟨"lk_expr_mk_let", [i64, i64, i64, i64, i64, i32], [i64], lkCtor4U32ObjSpec lkDecodeModel
      (fun a b c d nd out => ∃ nm ty val bd, a = .name nm ∧ b = .expr ty ∧ c = .expr val ∧
        d = .expr bd ∧ out = .expr (.letE nm ty val bd (nd ≠ 0#32))), false⟩
  , ⟨"lk_expr_mk_lit", [i64, i64], [i64], lkCtor1ObjSpec lkDecodeModel
      (fun a b => ∃ l, a = .lit l ∧ b = .expr (.lit l)), false⟩
  , ⟨"lk_expr_mk_mdata", [i64, i64, i64], [i64], lkCtor2ObjSpec lkDecodeModel
      (fun a b c => ∃ e, a = .mdataNil ∧ b = .expr e ∧ c = .expr (.mdata [] e)), false⟩
  , ⟨"lk_expr_mk_proj", [i64, i64, i64, i64], [i64], lkCtor3ObjSpec lkDecodeModel
      (fun a b c out => ∃ sn idx e, a = .name sn ∧ b = .nat idx ∧ c = .expr e ∧
        out = .expr (.proj sn idx e)), false⟩
  , -- Env helpers & constructors (`26`)
    ⟨"lk_rh_opaque", [], [i64], lkConstScalarSpec 1#64, false⟩
  , ⟨"lk_rh_abbrev", [], [i64], lkConstScalarSpec 3#64, false⟩
  , ⟨"lk_rh_mk_regular", [i64, i32], [i64], lkRhMkRegularSpec, false⟩
  , ⟨"lk_decl_quot", [], [i64], lkConstScalarSpec 9#64, false⟩
  , ⟨"lk_cval_mk", [i64, i64, i64, i64], [i64], lkCtor3ObjSpec lkDecodeModel
      (fun a b c out => ∃ nm lps ty, a = .name nm ∧ b = .nameList lps ∧ c = .expr ty ∧
        out = .cval ⟨nm, lps, ty⟩), false⟩
  , ⟨"lk_ax_val_mk", [i64, i64, i32], [i64], lkCtor1U32ObjSpec lkDecodeModel
      (fun a iu out => ∃ cv, a = .cval cv ∧ out = .axVal ⟨cv, iu ≠ 0#32⟩), false⟩
  , ⟨"lk_defn_val_mk", [i64, i64, i64, i64, i32, i64], [i64], lkDefnValMkObjSpec lkDecodeModel,
      false⟩
  , ⟨"lk_thm_val_mk", [i64, i64, i64, i64], [i64], lkCtor3ObjSpec lkDecodeModel
      (fun a b c out => ∃ cv val all, a = .cval cv ∧ b = .expr val ∧ c = .nameList all ∧
        out = .thmVal ⟨cv, val, all⟩), false⟩
  , ⟨"lk_ctor_decl_mk", [i64, i64, i64], [i64], lkCtor2ObjSpec lkDecodeModel
      (fun a b out => ∃ nm ty, a = .name nm ∧ b = .expr ty ∧ out = .ctorDecl ⟨nm, ty⟩), false⟩
  , ⟨"lk_indtype_mk", [i64, i64, i64, i64], [i64], lkCtor3ObjSpec lkDecodeModel
      (fun a b c out => ∃ nm ty cs, a = .name nm ∧ b = .expr ty ∧ c = .ctorList cs ∧
        out = .indType { name := nm, type := ty, ctors := cs }), false⟩
  , ⟨"lk_decl_mk_wrap", [i64, i32, i64], [i64], lkDeclMkWrapObjSpec, false⟩
  , ⟨"lk_decl_mk_ax", [i64, i64], [i64], lkCtor1ObjSpec lkDecodeModel
      (fun a out => ∃ v, a = .axVal v ∧ out = .decl (.axDecl v)), false⟩
  , ⟨"lk_decl_mk_defn", [i64, i64], [i64], lkCtor1ObjSpec lkDecodeModel
      (fun a out => ∃ v, a = .defnVal v ∧ out = .decl (.defnDecl v)), false⟩
  , ⟨"lk_decl_mk_thm", [i64, i64], [i64], lkCtor1ObjSpec lkDecodeModel
      (fun a out => ∃ v, a = .thmVal v ∧ out = .decl (.thmDecl v)), false⟩
  , ⟨"lk_decl_mk_induct", [i64, i64, i64, i64, i32], [i64], lkCtor3U32ObjSpec lkDecodeModel
      (fun a b c iu out => ∃ lps np tys, a = .nameList lps ∧ b = .nat np ∧
        c = .indTypeList tys ∧ out = .decl (.inductDecl lps np tys (iu ≠ 0#32))), false⟩
  , ⟨"lk_quot_val_mk", [i64, i64, i32], [i64], lkCtor1U32ObjSpec lkDecodeModel
      (fun a qk out => ∃ cv, a = .cval cv ∧ out = .quotVal ⟨cv, univDecQuotKindClamp qk.toNat⟩),
      false⟩
  , ⟨"lk_induct_val_mk", [i64, i64, i64, i64, i64, i64], [i64], lkInductValMkLiveSpec, false⟩
  , ⟨"lk_induct_val_finish", [i64, i64, i64, i32], [i64], lkInductValFinishLiveSpec, false⟩
  , ⟨"lk_ctor_val_mk", [i64, i64, i64, i64, i64, i64], [i64], lkCtorValMkLiveSpec, false⟩
  , ⟨"lk_ctor_val_set_unsafe", [i64, i32], [i64], lkCtorValSetUnsafeLiveSpec, false⟩
  , ⟨"lk_cinfo_mk_tag", [i64, i32, i64], [i64], lkCinfoMkTagObjSpec, false⟩
  , ⟨"lk_cinfo_mk_defn", [i64, i64], [i64], lkCtor1ObjSpec lkDecodeModel
      (fun a out => ∃ v, a = .defnVal v ∧ out = .cinfo (.defnInfo v)), false⟩
  , ⟨"lk_cinfo_mk_thm", [i64, i64], [i64], lkCtor1ObjSpec lkDecodeModel
      (fun a out => ∃ v, a = .thmVal v ∧ out = .cinfo (.thmInfo v)), false⟩
  , ⟨"lk_cinfo_mk_quot", [i64, i64], [i64], lkCtor1ObjSpec lkDecodeModel
      (fun a out => ∃ v, a = .quotVal v ∧ out = .cinfo (.quotInfo v)), false⟩
  , ⟨"lk_cinfo_mk_induct", [i64, i64], [i64], lkCtor1ObjSpec lkDecodeModel
      (fun a out => ∃ v, a = .inductVal v ∧ out = .cinfo (.inductInfo v)), false⟩
  , ⟨"lk_cinfo_mk_ctor", [i64, i64], [i64], lkCtor1ObjSpec lkDecodeModel
      (fun a out => ∃ v, a = .ctorVal v ∧ out = .cinfo (.ctorInfo v)), false⟩
  , -- Read-only inspectors & canon-axiom checkers (`28`)
    ⟨"lk_ro_is_scalar", [i64], [i32], lkRoIsScalarSpec, false⟩
  , ⟨"lk_ro_is_ptr", [i64], [i32], lkRoIsPtrSpec, false⟩
  , ⟨"lk_ro_obj_tag", [i64], [i32], lkRoObjTagSpec, false⟩
  , ⟨"lk_ro_ctor_get", [i64, i32], [i64], lkRoCtorGetSpec, false⟩
  , ⟨"lk_ro_ctor_get_u8", [i64, i32], [i32], lkRoCtorGetU8Spec, false⟩
  , ⟨"lk_ro_ctor_get_u64", [i64, i32], [i64], lkRoCtorGetU64Spec, false⟩
  , ⟨"lk_ro_mpz_valid", [i64], [i32], lkRoMpzValidSpec, false⟩
  , ⟨"lk_ro_nat_eq", [i64, i64], [i32], lkRoNatEqSpec, false⟩
  , ⟨"lk_ro_string_eq", [i64, i64], [i32], lkRoStringEqSpec, false⟩
  , ⟨"lk_ro_name_hash", [i64], [i64], lkRoNameHashSpec, false⟩
  , ⟨"lk_ro_name_last_part_eq", [i64, i64], [i32], lkRoNameLastPartEqSpec, false⟩
  , ⟨"lk_ro_name_eq", [i64, i64], [i32], lkRoNameEqSpec, false⟩
  , ⟨"lk_ro_str_eq_packed", [i64, i64, i64, i64], [i32], lkRoStrEqPackedSpec, false⟩
  , ⟨"lk_sf_name_is_str1", [i64, i64, i64, i64], [i32], lkSfNameIsStr1Spec, false⟩
  , ⟨"lk_sf_name_is_str2", [i64, i64, i64, i64, i64, i64], [i32], lkSfNameIsStr2Spec, false⟩
  , ⟨"lk_sf_lvl_is_one", [i64], [i32], lkSfLvlIsOneSpec, false⟩
  , ⟨"lk_sf_lvl_is_param", [i64, i64], [i32], lkSfLvlIsParamSpec, false⟩
  , ⟨"lk_sf_lvl_is_max_one_param", [i64, i64], [i32], lkSfLvlIsMaxOneParamSpec, false⟩
  , ⟨"lk_sf_expr_is_bvar", [i64, i64], [i32], lkSfExprIsBvarSpec, false⟩
  , ⟨"lk_sf_expr_is_sort_zero", [i64], [i32], lkSfExprIsSortZeroSpec, false⟩
  , ⟨"lk_sf_expr_is_sort_param", [i64, i64], [i32], lkSfExprIsSortParamSpec, false⟩
  , ⟨"lk_sf_expr_is_const0", [i64, i64, i64], [i32], lkSfExprIsConst0Spec, false⟩
  , ⟨"lk_sf_expr_is_const1_lvl", [i64, i64, i64, i32, i64], [i32], lkSfExprIsConst1LvlSpec, false⟩
  , ⟨"lk_sf_expr_is_quot_mk_app", [i64, i64, i64], [i32], lkSfExprIsQuotMkAppSpec, false⟩
  , ⟨"lk_sf_check_propext_type", [i64], [i32], lkSfCheckPropextTypeSpec, false⟩
  , ⟨"lk_sf_check_choice_type", [i64, i64], [i32], lkSfCheckChoiceTypeSpec, false⟩
  , ⟨"lk_sf_check_quot_sound_type", [i64, i64], [i32], lkSfCheckQuotSoundTypeSpec, false⟩
  , ⟨"lk_sf_check_canon_std3_axiom", [i64], [i32], lkSfCheckCanonStd3AxiomRoSpec, false⟩
  , -- SingleFile/Decode (`22/22`)
    ⟨"lk_sf_cur_u8", [i64], [i32], univCurU8Spec, false⟩
  , ⟨"lk_sf_cur_u32", [i64], [i32], univCurU32Spec, false⟩
  , ⟨"lk_sf_cur_u64", [i64], [i64], univCurU64Spec, false⟩
  , ⟨"lk_sf_free_obj_array", [i64, i64, i64], [], univFreeObjArraySpec lkDecodeModel, false⟩
  , ⟨"lk_sf_alloc_zero_u64s", [i64, i64], [i64], univAllocZeroU64sSpec lkDecodeModel, false⟩
  , ⟨"lk_sf_opt_table_get", [i64, i64, i32, i64], [i64], univOptTableGetSpec lkDecodeModel, false⟩
  , ⟨"lk_sf_dec_string", [i64, i64], [i64], univDecStringSpec lkDecodeModel, false⟩
  , ⟨"lk_sf_dec_idx_list", [i64, i64, i64, i64], [i64], univDecIdxListSpec lkDecodeModel, false⟩
  , ⟨"lk_sf_dec_names", [i64, i64, i64, i64], [i32], univDecNamesSpec lkDecodeModel, false⟩
  , ⟨"lk_sf_dec_levels", [i64, i64, i64], [i32], univDecLevelsSpec lkDecodeModel, false⟩
  , ⟨"lk_sf_dec_nat_limbs_expr", [i64, i64], [i64], univDecNatLimbsExprSpec lkDecodeModel, false⟩
  , ⟨"lk_sf_dec_expr_one", [i64, i64, i64, i64], [i64], univDecExprOneSpec lkDecodeModel, false⟩
  , ⟨"lk_sf_dec_exprs", [i64, i64, i64], [i32], univDecExprsSpec lkDecodeModel, false⟩
  , ⟨"lk_sf_dec_hints", [i64, i64], [i64], univDecHintsSpec lkDecodeModel, false⟩
  , ⟨"lk_sf_dec_cval", [i64, i64, i64], [i64], univDecCvalSpec lkDecodeModel, false⟩
  , ⟨"lk_sf_dec_indtype", [i64, i64, i64], [i64], univDecIndtypeSpec lkDecodeModel, false⟩
  , ⟨"lk_sf_dec_decl_one", [i64, i64, i64], [i64], univDecDeclOneSpec lkDecodeModel, false⟩
  , ⟨"lk_sf_decode_file", [i64, i64, i64, i64, i64], [i32], univDecodeFileSpec lkDecodeModel, false⟩
  , ⟨"lk_sf_free_mode_v_spec", [i64, i64], [], univFreeModeVSpecSpec lkDecodeModel, false⟩
  , ⟨"lk_sf_dec_pin_one", [i64, i64, i64, i64], [i32], univDecPinOneSpec lkDecodeModel, false⟩
  , ⟨"lk_sf_dec_mode_v_spec", [i64, i64, i64, i64, i64], [i32],
      univDecModeVSpecSpec lkDecodeModel, false⟩
  , ⟨"lk_sf_decode_mode_v_blob", [i64, i64, i64], [i32],
      univDecodeModeVBlobSpec lkDecodeModel, false⟩ ]

@[expose] def lkDecodeBridgeSpecs : List SpecEntry :=
  multiHeapSpecs ++ lkDecodeBridgeExtraSpecs

/-- Closed zero-mock compiled C0 environment (`Env.ofTable lkDecodeBridgeSpecs`, 175 functions). -/
abbrev lkDecodeBridgeEnv : Env := Env.ofTable lkDecodeBridgeSpecs

/-! ## 2. Acyclicity, No-Duplicate Names, Signatures, & Well-Formedness -/

theorem lkDecodeBridgeSpecs_sigs :
    lkDecodeBridgeSpecs.map SpecEntry.sig = lkDecodeBridgeMod.fns.map Fn.sig := by
  rw [lkDecodeBridgeSpecs, lkDecodeBridgeMod, List.map_append, List.map_append]
  have hex : lkDecodeBridgeExtraSpecs.map SpecEntry.sig =
      lkDecodeBridgeExtraFns.map Fn.sig := by t_kernel_rfl
  rw [multiHeapSpecs_sigs, hex]

theorem lkDecodeBridgeMod_checkAcyclicTrie : lkDecodeBridgeMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkDecodeBridgeSpecs_nodup : (lkDecodeBridgeSpecs.map SpecEntry.name).Nodup := by
  have hnames : lkDecodeBridgeSpecs.map SpecEntry.name = lkDecodeBridgeMod.fns.map Fn.name := by
    have h := congrArg (List.map Prod.fst) lkDecodeBridgeSpecs_sigs
    simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h
  rw [hnames]
  exact Module.fns_namesNodup_of_checkAcyclicTrie lkDecodeBridgeMod_checkAcyclicTrie

theorem lkDecodeBridgeMod_allFns_wf : AllFns Fn.Wf lkDecodeBridgeMod.fns := by
  rw [lkDecodeBridgeMod]
  refine AllFns.append c0MultiHeapMod_allFns_wf ?_
  dsimp only [lkDecodeBridgeExtraFns, AllFns]
  exact ⟨bn_trim_wf, bn_copy_wf,
    lk_obj_tag_wf, lk_inc_n_wf, lk_inc_wf, lk_del_push_wf, lk_dec_child_wf, lk_drop_children_wf,
    lk_dec_wf, lk_alloc_ctor_wf, lk_ctor_get_wf, lk_ctor_set_wf, lk_ctor_get_uint8_wf,
    lk_ctor_set_uint8_wf, lk_ctor_set_uint32_wf, lk_ctor_get_uint64_wf, lk_ctor_set_uint64_wf,
    lk_expr_data_wf, lk_string_size_wf, lk_string_byte_at_wf, lk_alloc_string_wf,
    lk_alloc_mpz_u64_wf, lk_nat_from_u64_wf, lk_alloc_mpz_limbs_wf,
    lk_mix_hash_wf, lk_mix_hash32_wf, lk_nat_hash_wf, lk_name_num_hash_part_wf, lk_name_anon_wf,
    lk_name_hash_wf, lk_list_nil_wf, lk_list_head_wf, lk_list_tail_wf, lk_level_mk_data_wf,
    lk_level_zero_wf, lk_level_data_wf, lk_level_hash_wf, lk_level_has_mvar_wf,
    lk_level_has_param_wf, lk_list_level_hash_wf, lk_list_level_flags_wf, lk_expr_mk_data_wf,
    lk_expr_mk_app_data_wf, lk_hash_str_bytes_wf, lk_string_hash_wf, lk_lit_hash_wf,
    lk_list_cons_wf, lk_name_mk_str_wf, lk_name_mk_num_wf, lk_level_mk_succ_wf,
    lk_level_mk_max_raw_wf, lk_level_mk_imax_raw_wf, lk_level_mk_param_wf, lk_lit_mk_nat_wf,
    lk_lit_mk_str_wf, lk_expr_mk_bvar_wf, lk_expr_mk_sort_wf, lk_expr_mk_const_wf,
    lk_expr_mk_app_wf, lk_expr_mk_lam_wf, lk_expr_mk_forall_wf, lk_expr_mk_let_wf,
    lk_expr_mk_lit_wf, lk_expr_mk_mdata_wf, lk_expr_mk_proj_wf,
    lk_rh_opaque_wf, lk_rh_abbrev_wf, lk_rh_mk_regular_wf, lk_decl_quot_wf,
    lk_cval_mk_wf, lk_ax_val_mk_wf, lk_defn_val_mk_wf, lk_thm_val_mk_wf, lk_ctor_decl_mk_wf,
    lk_indtype_mk_wf, lk_decl_mk_wrap_wf, lk_decl_mk_ax_wf, lk_decl_mk_defn_wf, lk_decl_mk_thm_wf,
    lk_decl_mk_induct_wf, lk_quot_val_mk_wf, lk_induct_val_mk_wf, lk_induct_val_finish_wf,
    lk_ctor_val_mk_wf, lk_ctor_val_set_unsafe_wf, lk_cinfo_mk_tag_wf, lk_cinfo_mk_defn_wf,
    lk_cinfo_mk_thm_wf, lk_cinfo_mk_quot_wf, lk_cinfo_mk_induct_wf, lk_cinfo_mk_ctor_wf,
    lk_ro_is_scalar_wf, lk_ro_is_ptr_wf, lk_ro_obj_tag_wf, lk_ro_ctor_get_wf, lk_ro_ctor_get_u8_wf,
    lk_ro_ctor_get_u64_wf, lk_ro_mpz_valid_wf, lk_ro_nat_eq_wf, lk_ro_string_eq_wf,
    lk_ro_name_hash_wf, lk_ro_name_last_part_eq_wf, lk_ro_name_eq_wf, lk_ro_str_eq_packed_wf,
    lk_sf_name_is_str1_wf, lk_sf_name_is_str2_wf, lk_sf_lvl_is_one_wf, lk_sf_lvl_is_param_wf,
    lk_sf_lvl_is_max_one_param_wf, lk_sf_expr_is_bvar_wf, lk_sf_expr_is_sort_zero_wf,
    lk_sf_expr_is_sort_param_wf, lk_sf_expr_is_const0_wf, lk_sf_expr_is_const1_lvl_wf,
    lk_sf_expr_is_quot_mk_app_wf, lk_sf_check_propext_type_wf, lk_sf_check_choice_type_wf,
    lk_sf_check_quot_sound_type_wf, lk_sf_check_canon_std3_axiom_wf,
    lk_sf_cur_u8_wf, lk_sf_cur_u32_wf, lk_sf_cur_u64_wf, lk_sf_free_obj_array_wf,
    lk_sf_alloc_zero_u64s_wf, lk_sf_opt_table_get_wf, lk_sf_dec_string_wf, lk_sf_dec_idx_list_wf,
    lk_sf_dec_names_wf, lk_sf_dec_levels_wf, lk_sf_dec_nat_limbs_expr_wf, lk_sf_dec_expr_one_wf,
    lk_sf_dec_exprs_wf, lk_sf_dec_hints_wf, lk_sf_dec_cval_wf, lk_sf_dec_indtype_wf,
    lk_sf_dec_decl_one_wf, lk_sf_decode_file_wf, lk_sf_free_mode_v_spec_wf, lk_sf_dec_pin_one_wf,
    lk_sf_dec_mode_v_spec_wf, lk_sf_decode_mode_v_blob_wf, trivial⟩

/-! ## 3. Zero-Mock `DecodeBaseSpecs` (43/43), `DecodeModeVLiveSpecs` (10/10), & `ModuleOk` -/

private theorem sat_split {Γ : Env} {s1 s2 : List SpecEntry} (h : Γ.Sat (s1 ++ s2)) :
    Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e he => h e (List.mem_append_left s2 he), fun e he => h e (List.mem_append_right s1 he)⟩

private theorem has_of_mem {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs} (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) :
    Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

local macro "mem_br" tbl:ident : tactic =>
  `(tactic|
    dsimp only [$tbl:ident] <;>
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

theorem lkDecodeBridgeEnv_sat : lkDecodeBridgeEnv.Sat lkDecodeBridgeSpecs :=
  Env.Sat.ofTable_self lkDecodeBridgeSpecs_nodup

private theorem lkDecodeBaseSpecs_of_sat {Γ : Env} (hSat : Γ.Sat lkDecodeBridgeSpecs) :
    DecodeBaseSpecs lkDecodeModel Γ := by
  have ⟨hsatMh, hsatEx⟩ := sat_split hSat
  have ⟨_, hsatMhFns⟩ := sat_split hsatMh
  have hMalRaw : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec :=
    has_of_mem hsatMhFns (by mem_br mheapSpecs)
  have hFreeRaw : Γ.Has "c0_mheap_free" c0MheapFreeSpec :=
    has_of_mem hsatMhFns (by mem_br mheapSpecs)
  have hIncRaw : Γ.Has "lk_inc" lkIncSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hStrRaw : Γ.Has "lk_alloc_string" lkAllocStringSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hNatRaw : Γ.Has "lk_nat_from_u64" lkNatFromU64Spec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hMpzRaw : Γ.Has "lk_alloc_mpz_limbs" lkAllocMpzLimbsSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hRhRaw : Γ.Has "lk_rh_mk_regular" lkRhMkRegularSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  exact
    { hMal := fun _ _ _ _ h => hMalRaw _ _ _ _ (lkDecodeInv_mheap_malloc h)
      hFree := fun _ _ _ _ h => hFreeRaw _ _ _ _ (lkDecodeInv_mheap_free h)
      hInc := fun _ _ _ _ h => hIncRaw _ _ _ _ (lkDecodeInv_inc h)
      hDec := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hAllocStr := fun _ _ _ _ h => hStrRaw _ _ _ _ (lkDecodeInv_alloc_string h)
      hNatU64 := fun _ _ _ _ h => hNatRaw _ _ _ _ (lkDecodeInv_nat_from_u64 h)
      hMpzLimbs := fun _ _ _ _ h => hMpzRaw _ _ _ _ (lkDecodeInv_alloc_mpz_limbs h)
      hListNil := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hListCons := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hNameAnon := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hNameStr := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hNameNum := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hLvlZero := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hLvlSucc := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hLvlMax := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hLvlImax := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hLvlParam := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hLitNat := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hLitStr := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hExprBvar := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hExprSort := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hExprConst := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hExprApp := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hExprLam := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hExprForall := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hExprLet := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hExprLit := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hExprMdata := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hExprProj := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hRhOpaque := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hRhAbbrev := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hRhRegular := fun _ _ _ _ h => hRhRaw _ _ _ _ (lkDecodeInv_rh_regular h)
      hCvalMk := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hAxValMk := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hDefnValMk := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hThmValMk := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hCtorDeclMk := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hIndtypeMk := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hDeclAx := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hDeclDefn := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hDeclThm := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hDeclQuot := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hDeclInduct := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs) }

/-- **Zero-Mock 43/43 `DecodeBaseSpecs lkDecodeModel lkDecodeBridgeEnv` Discharge!**
Every one of the `43` specifications required by `SF-1b` (`UnivDecodeHelpersWp{,2..6}`) is
satisfied by the real compiled C0 environment `lkDecodeBridgeEnv`! -/
theorem lkDecodeBaseSpecs : DecodeBaseSpecs lkDecodeModel lkDecodeBridgeEnv :=
  lkDecodeBaseSpecs_of_sat lkDecodeBridgeEnv_sat

private theorem lkDecodeModeVLiveSpecs_of_sat {Γ : Env} (hSat : Γ.Sat lkDecodeBridgeSpecs) :
    DecodeModeVLiveSpecs Γ := by
  have ⟨_, hsatEx⟩ := sat_split hSat
  exact
    { toDecodeBaseSpecs := lkDecodeBaseSpecs_of_sat hSat
      hQuotValMk := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hInductValMk := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hInductValFinish := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hCtorValMk := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hCtorValSetUnsafe := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hCinfoDefn := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hCinfoThm := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hCinfoQuot := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hCinfoInduct := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
      hCinfoCtor := has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs) }

/-- **Zero-Mock 10/10 Linear Mode-V `DecodeModeVLiveSpecs lkDecodeBridgeEnv` Discharge!** -/
theorem lkDecodeModeVLiveSpecs : DecodeModeVLiveSpecs lkDecodeBridgeEnv :=
  lkDecodeModeVLiveSpecs_of_sat lkDecodeBridgeEnv_sat

private theorem lkDecodeBridgeMod_tableImpl_of_sat (Γ : Env) (hSat : Γ.Sat lkDecodeBridgeSpecs) :
    TableImpl Γ lkDecodeBridgeMod.fns lkDecodeBridgeSpecs := by
  have ⟨hsatMh, hsatEx⟩ := sat_split hSat
  have ⟨_, hsatMhFns⟩ := sat_split hsatMh
  have hB := lkDecodeBaseSpecs_of_sat hSat
  have hMV := lkDecodeModeVLiveSpecs_of_sat hSat
  have hMh := c0MultiHeapCert Γ (Env.Sat.nil _) hsatMh
  have hMal : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec :=
    has_of_mem hsatMhFns (by mem_br mheapSpecs)
  have hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec :=
    has_of_mem hsatMhFns (by mem_br mheapSpecs)
  have hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec :=
    has_of_mem hsatMhFns (by mem_br mheapSpecs)
  have hTrim : Γ.Has "bn_trim" bnTrimSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hCopy : Γ.Has "bn_copy" bnCopySpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hTag : Γ.Has "lk_obj_tag" lkObjTagSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hIncN : Γ.Has "lk_inc_n" lkIncNSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hDelPush : Γ.Has "lk_del_push" lkDelPushFreshSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hDecChild : Γ.Has "lk_dec_child" lkDecChildDisjSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hDropCh : Γ.Has "lk_drop_children" lkDropChildrenDisjSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hAllocC : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hSetU32 : Γ.Has "lk_ctor_set_uint32" lkCtorSetU32Spec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hGetU64 : Γ.Has "lk_ctor_get_uint64" lkCtorGetU64Spec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hED : Γ.Has "lk_expr_data" lkExprDataSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hStrSz : Γ.Has "lk_string_size" lkStringSizeSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hMpzU64 : Γ.Has "lk_alloc_mpz_u64" lkAllocMpzU64Spec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hMix : Γ.Has "lk_mix_hash" lkMixHashSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hMix32 : Γ.Has "lk_mix_hash32" lkMixHash32Spec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hNatH : Γ.Has "lk_nat_hash" lkNatHashSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hNumH : Γ.Has "lk_name_num_hash_part" lkNameNumHashPartSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hNmH : Γ.Has "lk_name_hash" lkNameHashSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hLvMkD : Γ.Has "lk_level_mk_data" lkLevelMkDataSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hLvD : Γ.Has "lk_level_data" lkLevelDataSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hLvH : Γ.Has "lk_level_hash" lkLevelHashSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hLvM : Γ.Has "lk_level_has_mvar" lkLevelHasMVarSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hLvP : Γ.Has "lk_level_has_param" lkLevelHasParamSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hLLH : Γ.Has "lk_list_level_hash" lkListLevelHashSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hLLF : Γ.Has "lk_list_level_flags" lkListLevelFlagsSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hEMkD : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hEAppD : Γ.Has "lk_expr_mk_app_data" lkExprMkAppDataSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hHsb : Γ.Has "lk_hash_str_bytes" lkHashStrBytesSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hSH : Γ.Has "lk_string_hash" lkStringHashSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hLitH : Γ.Has "lk_lit_hash" lkLitHashSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hDeclW : Γ.Has "lk_decl_mk_wrap" lkDeclMkWrapObjSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hCiTag : Γ.Has "lk_cinfo_mk_tag" lkCinfoMkTagObjSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hRoSc : Γ.Has "lk_ro_is_scalar" lkRoIsScalarSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hRoPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hRoTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hRoGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hRoU8 : Γ.Has "lk_ro_ctor_get_u8" lkRoCtorGetU8Spec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hRoU64 : Γ.Has "lk_ro_ctor_get_u64" lkRoCtorGetU64Spec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hRoMpz : Γ.Has "lk_ro_mpz_valid" lkRoMpzValidSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hRoNatEq : Γ.Has "lk_ro_nat_eq" lkRoNatEqSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hRoStrEq : Γ.Has "lk_ro_string_eq" lkRoStringEqSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hRoNmH : Γ.Has "lk_ro_name_hash" lkRoNameHashSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hRoLast : Γ.Has "lk_ro_name_last_part_eq" lkRoNameLastPartEqSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hRoNmEq : Γ.Has "lk_ro_name_eq" lkRoNameEqSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hRoStrP : Γ.Has "lk_ro_str_eq_packed" lkRoStrEqPackedSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hSfS1 : Γ.Has "lk_sf_name_is_str1" lkSfNameIsStr1Spec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hSfS2 : Γ.Has "lk_sf_name_is_str2" lkSfNameIsStr2Spec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hSfL1 : Γ.Has "lk_sf_lvl_is_one" lkSfLvlIsOneSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hSfLP : Γ.Has "lk_sf_lvl_is_param" lkSfLvlIsParamSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hSfLM : Γ.Has "lk_sf_lvl_is_max_one_param" lkSfLvlIsMaxOneParamSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hSfEB : Γ.Has "lk_sf_expr_is_bvar" lkSfExprIsBvarSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hSfES0 : Γ.Has "lk_sf_expr_is_sort_zero" lkSfExprIsSortZeroSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hSfESP : Γ.Has "lk_sf_expr_is_sort_param" lkSfExprIsSortParamSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hSfEC0 : Γ.Has "lk_sf_expr_is_const0" lkSfExprIsConst0Spec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hSfEC1 : Γ.Has "lk_sf_expr_is_const1_lvl" lkSfExprIsConst1LvlSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hSfEQM : Γ.Has "lk_sf_expr_is_quot_mk_app" lkSfExprIsQuotMkAppSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hSfPr : Γ.Has "lk_sf_check_propext_type" lkSfCheckPropextTypeSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hSfCh : Γ.Has "lk_sf_check_choice_type" lkSfCheckChoiceTypeSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hSfQs : Γ.Has "lk_sf_check_quot_sound_type" lkSfCheckQuotSoundTypeSpec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hU64 : Γ.Has "lk_sf_cur_u64" univCurU64Spec :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hFreeArr : Γ.Has "lk_sf_free_obj_array" (univFreeObjArraySpec lkDecodeModel) :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hAllocZ : Γ.Has "lk_sf_alloc_zero_u64s" (univAllocZeroU64sSpec lkDecodeModel) :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hOpt : Γ.Has "lk_sf_opt_table_get" (univOptTableGetSpec lkDecodeModel) :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hDecStr : Γ.Has "lk_sf_dec_string" (univDecStringSpec lkDecodeModel) :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hIdx : Γ.Has "lk_sf_dec_idx_list" (univDecIdxListSpec lkDecodeModel) :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hDecNames : Γ.Has "lk_sf_dec_names" (univDecNamesSpec lkDecodeModel) :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hDecLevels : Γ.Has "lk_sf_dec_levels" (univDecLevelsSpec lkDecodeModel) :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hNatLimbs : Γ.Has "lk_sf_dec_nat_limbs_expr"
      (univDecNatLimbsExprSpec lkDecodeModel) :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hExprOne : Γ.Has "lk_sf_dec_expr_one" (univDecExprOneSpec lkDecodeModel) :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hDecExprs : Γ.Has "lk_sf_dec_exprs" (univDecExprsSpec lkDecodeModel) :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hHints : Γ.Has "lk_sf_dec_hints" (univDecHintsSpec lkDecodeModel) :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hCval : Γ.Has "lk_sf_dec_cval" (univDecCvalSpec lkDecodeModel) :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hIndtype : Γ.Has "lk_sf_dec_indtype" (univDecIndtypeSpec lkDecodeModel) :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hDeclOne : Γ.Has "lk_sf_dec_decl_one" (univDecDeclOneSpec lkDecodeModel) :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hFreeMv : Γ.Has "lk_sf_free_mode_v_spec"
      (univFreeModeVSpecSpec lkDecodeModel) :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hPinOne : Γ.Has "lk_sf_dec_pin_one" (univDecPinOneSpec lkDecodeModel) :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hDecMv : Γ.Has "lk_sf_dec_mode_v_spec" (univDecModeVSpecSpec lkDecodeModel) :=
    has_of_mem hsatEx (by mem_br lkDecodeBridgeExtraSpecs)
  have hEx : TableImpl Γ lkDecodeBridgeExtraFns lkDecodeBridgeExtraSpecs := by
    dsimp only [TableImpl, lkDecodeBridgeExtraFns, lkDecodeBridgeExtraSpecs]
    refine ⟨
      ⟨⟨rfl, rfl, rfl⟩, bn_trim_wp _⟩,
      ⟨⟨rfl, rfl, rfl⟩, bn_copy_wp _⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_obj_tag_wp _⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_inc_n_wp _⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_inc_wp _ hIncN⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_del_push_fresh_wp _ hRealloc⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_dec_child_disj_wp _ hDelPush⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_drop_children_disj_wp _ hDecChild hFree⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_dec_obj_wp _ hDropCh hFree⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_alloc_ctor_region_wp _ hMal⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ctor_get_wp _⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ctor_set_wp _⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ctor_get_uint8_wp _⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ctor_set_uint8_wp _⟩,
      ⟨⟨rfl, rfl, rfl⟩, env_lk_ctor_set_uint32_wp _⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ctor_get_uint64_wp _⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ctor_set_uint64_wp _⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_expr_data_wp _⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_string_size_wp _⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_string_byte_at_wp _⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_alloc_string_wp _ hMal⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_alloc_mpz_u64_wp _ hMal hFree⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_nat_from_u64_wp _ hMpzU64⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_alloc_mpz_limbs_wp _ hTrim hMal hFree hCopy⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_mix_hash_wp _⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_mix_hash32_wp _⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_nat_hash_wp _⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_name_num_hash_part_wp _⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => lk_name_anon_wp _ xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_name_hash_wp _ hGetU64⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => lk_list_nil_wp _ xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_list_head_wp _ hGet⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_list_tail_wp _ hGet⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_level_mk_data_wp _⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => lk_level_zero_wp _ xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_level_data_wp _ hED⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_level_hash_wp _ hLvD⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_level_has_mvar_wp _ hLvD⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_level_has_param_wp _ hLvD⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_list_level_hash_wp _ hGet hMix hLvH⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_list_level_flags_wp _ hGet hLvM hLvP⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_data_wp _⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_app_data_wp _ hMix32⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_hash_str_bytes_wp _⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_string_hash_wp _ hStrSz hHsb⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_lit_hash_wp _ hTag hGet hNatH hSH⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_list_cons_obj_wp _ hAllocC hB.hDec hSet⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_name_mk_str_obj_wp _ hNmH hSH hMix hAllocC hB.hDec hSet hSetU64⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_name_mk_num_obj_wp _ hNmH hNumH hMix hAllocC hB.hDec hSet hSetU64⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_level_mk_succ_obj_wp _ hLvD hB.hDec hMix hLvMkD hAllocC hSet hSetU64⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_level_mk_max_raw_obj_wp _ hLvD hB.hDec hMix hLvMkD hAllocC hSet hSetU64⟩,
      ⟨⟨rfl, rfl, rfl⟩,
        lk_level_mk_imax_raw_obj_wp _ hLvD hB.hDec hMix hLvMkD hAllocC hSet hSetU64⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_level_mk_param_obj_wp _ hNmH hMix hLvMkD hAllocC hB.hDec hSet hSetU64⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_lit_mk_nat_obj_wp _ hAllocC hB.hDec hSet⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_lit_mk_str_obj_wp _ hAllocC hB.hDec hSet⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_bvar_obj_wp _ hB.hDec hMix hEMkD hAllocC hSet hSetU64⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_sort_obj_wp _ hLvH hLvM hLvP hMix hEMkD hAllocC hB.hDec hSet
        hSetU64⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_const_obj_wp _ hNmH hLLH hLLF hMix hEMkD hAllocC hB.hDec hSet
        hSetU64⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_app_obj_wp _ hED hEAppD hAllocC hB.hDec hSet hSetU64⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_lam_obj_wp _ hB.hDec hAllocC hSet hSetU8 hSetU64 hED hMix32
        hEMkD⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_forall_obj_wp _ hB.hDec hAllocC hSet hSetU8 hSetU64 hED hMix32
        hEMkD⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_let_obj_wp _ hB.hDec hAllocC hSet hSetU8 hSetU64 hED hMix32
        hEMkD⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_lit_obj_wp _ hLitH hMix hEMkD hAllocC hB.hDec hSet hSetU64⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_mdata_obj_wp _ hED hMix32 hEMkD hAllocC hB.hDec hSet hSetU64⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_proj_obj_wp _ hB.hDec hAllocC hSet hSetU64 hED hMix hMix32 hNmH
        hEMkD⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => lk_rh_opaque_wp _ xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => lk_rh_abbrev_wp _ xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_rh_mk_regular_wp _ hAllocC hSetU32⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => lk_decl_quot_wp _ xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_cval_mk_obj_wp _ hB.hDec hAllocC hSet⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ax_val_mk_obj_wp _ hB.hDec hAllocC hSet hSetU8⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_defn_val_mk_obj_wp _ hB.hDec hAllocC hSet hSetU8⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_thm_val_mk_obj_wp _ hB.hDec hAllocC hSet⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ctor_decl_mk_obj_wp _ hB.hDec hAllocC hSet⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_indtype_mk_obj_wp _ hB.hDec hAllocC hSet hSetU8⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_decl_mk_wrap_obj_wp _ hB.hDec hAllocC hSet⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_decl_mk_ax_obj_wp _ hDeclW⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_decl_mk_defn_obj_wp _ hDeclW⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_decl_mk_thm_obj_wp _ hDeclW⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_decl_mk_induct_obj_wp _ hB.hDec hAllocC hSet hSetU8⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_quot_val_mk_obj_wp _ hB.hDec hAllocC hSet hSetU8⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_induct_val_mk_live_wp _ hB.hDec hAllocC hSet hSetU8⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_induct_val_finish_live_wp _ hB.hDec hSet hSetU8⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ctor_val_mk_live_wp _ hB.hDec hAllocC hSet hSetU8⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ctor_val_set_unsafe_live_wp _ hSetU8⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_mk_tag_obj_wp _ hB.hDec hAllocC hSet⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_mk_defn_obj_wp _ hCiTag⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_mk_thm_obj_wp _ hCiTag⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_mk_quot_obj_wp _ hCiTag⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_mk_induct_obj_wp _ hCiTag⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_mk_ctor_obj_wp _ hCiTag⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ro_is_scalar_wp _⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ro_is_ptr_wp _⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ro_obj_tag_wp _⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ro_ctor_get_wp _⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ro_ctor_get_u8_wp _⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ro_ctor_get_u64_wp _⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ro_mpz_valid_wp _ hRoPtr hRoTag⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ro_nat_eq_wp _ hRoSc hRoMpz⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ro_string_eq_wp _ hRoPtr hRoTag⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ro_name_hash_wp _ hRoPtr hRoU64⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ro_name_last_part_eq_wp _ hRoPtr hRoTag hRoGet hRoNatEq hRoStrEq⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ro_name_eq_wp _ hRoPtr hRoGet hRoNmH hRoLast⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ro_str_eq_packed_wp _ hRoPtr hRoTag⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_name_is_str1_wp _ hRoPtr hRoTag hRoGet hRoStrP⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_name_is_str2_wp _ hRoPtr hRoTag hRoGet hSfS1 hRoStrP⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_lvl_is_one_wp _ hRoPtr hRoTag hRoGet⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_lvl_is_param_wp _ hRoPtr hRoTag hRoGet hRoNmEq⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_lvl_is_max_one_param_wp _ hRoPtr hRoTag hRoGet hSfL1 hSfLP⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_expr_is_bvar_wp _ hRoPtr hRoTag hRoGet⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_expr_is_sort_zero_wp _ hRoPtr hRoTag hRoGet⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_expr_is_sort_param_wp _ hRoPtr hRoTag hRoGet hSfLP⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_expr_is_const0_wp _ hRoPtr hRoTag hRoGet hSfS1⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_expr_is_const1_lvl_wp _ hRoPtr hRoTag hRoGet hSfS1 hSfL1 hSfLP hSfLM⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_expr_is_quot_mk_app_wp _ hRoPtr hRoTag hRoGet hSfEB hSfS2 hSfLP⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_check_propext_type_wp _ hRoPtr hRoTag hRoGet hSfEB hSfES0 hSfEC0
        hSfEC1⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_check_choice_type_wp _ hRoPtr hRoTag hRoGet hSfEB hSfESP hSfEC1⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_check_quot_sound_type_wp _ hRoPtr hRoTag hRoGet hSfEB hSfES0 hSfESP
        hSfEC1 hSfEQM⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_check_canon_std3_axiom_ro_wp _ hRoPtr hRoTag hRoGet hRoU8 hSfS1 hSfS2
        hSfPr hSfQs hSfCh⟩,
      ⟨⟨rfl, rfl, rfl⟩, univ_cur_u8_wp _⟩,
      ⟨⟨rfl, rfl, rfl⟩, univ_cur_u32_wp _⟩,
      ⟨⟨rfl, rfl, rfl⟩, univ_cur_u64_wp _⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_free_obj_array_univ_wp lkDecodeModel _ hB.hDec hB.hFree⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_alloc_zero_u64s_univ_wp lkDecodeModel _ hB.hMal⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_opt_table_get_univ_wp lkDecodeModel _ hB.hInc⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_dec_string_univ_wp lkDecodeModel _ hU32 hB.hAllocStr⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_dec_idx_list_univ_wp lkDecodeModel _ hU32 hB.hListNil hB.hInc hB.hDec
        hB.hListCons⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_dec_names_univ_wp lkDecodeModel _ hU8 hU32 hU64 hDecStr hB⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_dec_levels_univ_wp lkDecodeModel _ hU8 hU32 hB⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_dec_nat_limbs_expr_univ_wp lkDecodeModel _ hU32 hU64 hB⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_dec_expr_one_univ_wp lkDecodeModel _ hU8 hU32 hU64 hDecStr hIdx
        hNatLimbs hB⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_dec_exprs_univ_wp lkDecodeModel _ hExprOne⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_dec_hints_univ_wp lkDecodeModel _ hU8 hU32 hB⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_dec_cval_univ_wp lkDecodeModel _ hU32 hIdx hB⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_dec_indtype_univ_wp lkDecodeModel _ hU32 hAllocZ hFreeArr hB⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_dec_decl_one_univ_wp lkDecodeModel _ hU8 hU32 hU64 hAllocZ hFreeArr
        hIdx hHints hCval hIndtype hB⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_decode_file_univ_wp lkDecodeModel _ hU32 hAllocZ hFreeArr hDecNames
        hDecLevels hDecExprs hDeclOne hB⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_free_mode_v_spec_univ_wp lkDecodeModel _ hB.hDec hB.hFree⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_dec_pin_one_live_wp _ hU8 hU32 hU64 hIdx hHints hMV⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_dec_mode_v_spec_univ_wp lkDecodeModel _ hB.hMal hU32 hOpt hFreeMv
        hPinOne⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_sf_decode_mode_v_blob_univ_wp lkDecodeModel _ hB.hMal hB.hFree hU32
        hU64 hAllocZ hFreeArr hFreeMv hDecNames hDecLevels hDecExprs hDecMv⟩,
      trivial⟩
  exact TableImpl.append_sigs hMh multiHeapSpecs_sigs hEx

/-- Every single one of the `175` compiled C0 functions in `lkDecodeBridgeMod` satisfies its exact
specification in `lkDecodeBridgeEnv` (`TableImpl`, ZERO mocks!). -/
theorem lkDecodeBridgeMod_tableImpl :
    TableImpl lkDecodeBridgeEnv lkDecodeBridgeMod.fns lkDecodeBridgeSpecs :=
  lkDecodeBridgeMod_tableImpl_of_sat lkDecodeBridgeEnv lkDecodeBridgeEnv_sat

/-- **Closed Whole-Module Soundness (`ModuleOk lkDecodeBridgeEnv lkDecodeBridgeMod`):**
all `175` real compiled C0 functions (allocator + runtime + core + env + RO inspectors +
canon-axiom checkers + all `22/22` binary file & Mode-V decoders) form a closed, acyclic,
zero-extern, zero-exit `ModuleOk`! -/
theorem lkDecodeBridgeMod_moduleOk : ModuleOk lkDecodeBridgeEnv lkDecodeBridgeMod :=
  ModuleOk.ofCanonicalTrie lkDecodeBridgeMod_checkAcyclicTrie lkDecodeBridgeMod_allFns_wf
    (by
      have h := congrArg (List.map Prod.fst) lkDecodeBridgeSpecs_sigs
      simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)
    lkDecodeBridgeMod_tableImpl_of_sat

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkDecodeBridgeExtraFns
#assert_std3 lkDecodeBridgeMod
#assert_std3 lkDecodeBridgeExtraSpecs
#assert_std3 lkDecodeBridgeSpecs
#assert_std3 lkDecodeBridgeEnv
#assert_std3 lkDecodeBridgeSpecs_nodup
#assert_std3 lkDecodeBridgeSpecs_sigs
#assert_std3 lkDecodeBridgeMod_checkAcyclicTrie
#assert_std3 lkDecodeBridgeMod_allFns_wf
#assert_std3 lkDecodeBridgeEnv_sat
#assert_std3 lkDecodeBaseSpecs
#assert_std3 lkDecodeModeVLiveSpecs
#assert_std3 lkDecodeBridgeMod_tableImpl
#assert_std3 lkDecodeBridgeMod_moduleOk

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpSpecs
