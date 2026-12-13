/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
public import LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
public import LeanQbe.T.Examples.LeanKernel.Runtime.Buffer
public import LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
public import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridgeGcdPow
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge3
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers2
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsHashMap
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsObjPset
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsRbMap
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Arena
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_trim
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_copy
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_zero
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_sub
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_divmod
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_bitwise
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_shl
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_shr
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
import LeanQbe.T.Std.Alloc.Growable.Src.Header
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Std.Alloc.Growable.Src.Header
meta import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
meta import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
meta import LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
meta import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
import Kraken.Separation

/-!
# Closed Whole-Module Certificate for `LK-2a` `LeanObj` Runtime & Containers (`Runtime/Cert.lean`)

Closed whole-module soundness certificate for `lkRuntimeCertMod` (`174` acyclic C0/C++0 fns,
`0` externs, `0` exits, `XPost := False`, `<= std3`, `0` ISA imports, `0` `BiPool`/`LeanNat`):
- `35` `C0MultiHeap` growable slab+buddy allocator fns (`c0MultiHeapCert`),
- `9` reused zero-exit raw-limb `bn_*` BigNum primitives (`LcnfC0BigNum` + `bn_mul_full_wp`),
- `51` kernel-reachable `LeanObj` core runtime fns: 5-band sequential `lean.h` v4.37.0 RC
  semantics, two-zone `H_heap ∪ H_persist` + `LkTwoZoneExtInv` iterative `del_stack` drop,
  `lk_rt_reserve_del_stack`, `lk_alloc_ctor`, all `lk_ctor_*` accessors & release, `lk_expr_data`,
  `lk_alloc_array` + `lk_array_*`, `lk_utf8_strlen`, `lk_alloc_string`, `lk_mk_string_from_bytes`,
  and `lk_string_*`,
- `27` direct raw-limb `LkMpz` (`24B`, `m_tag = 250`, `LK_MAX_SMALL_NAT = 2^63 - 1`) fns (100% of
  `MpzBridge.lean`, including `lk_nat_size_in_bytes`, `lk_nat_lt`, `lk_nat_to_u64_mod`,
  `lk_nat_{sub,mul,divmod,div,mod,gcd,pow,bitwise_slow,land,lor,lxor,shl,shr}`),
- `52` container & RAII fns (`ObjectRef`, `LkU64Buf`, full `RbMap` incl. `make_black`/`balance`/
  `insert`/`check_inv`, full `HashMap`/`ObjHashMap`, `PtrPairSet`, inline-16 RC-owned symmetric
  `LkObjPtrPairSet`, and `LkReplaceCache16`), plus shared arch-free native `QbeUnit`s
  (`lk2aRcUnit`, `lk2aBridgeUnit`) and exhaustive `<= std3` axiom hygiene guards.
-/

set_option autoImplicit false
set_option Elab.async false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.Runtime.Cert

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
open LeanQbe.T.LeanLCNF LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef LeanQbe.T.Examples.LeanKernel.Runtime.Buffer
open LeanQbe.T.Examples.LeanKernel.Runtime.RbMap LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridgeGcdPow
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge3
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsHashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsObjPset
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsRbMap
open scoped LeanQbe.T.FC

export LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers2 (
  lkRbMkNodeSpec lk_rb_mk_node_wp lkRbMkNodeSpec_xfree
  lkPsetClearSpec lk_pset_clear_wp lkPsetClearSpec_xfree
  lkPsetProbeAux lkPsetContainsSpec lk_pset_contains_wp lkPsetContainsSpec_xfree
  lkRcache16InsertSpec lk_rcache16_insert_wp lkRcache16InsertSpec_xfree
  LkRcacheClearRel lkRcache16ClearSpec lk_rcache16_clear_wp lkRcache16ClearSpec_xfree
)

/-! ## 1. Certified Function Lists, Specification Tables, & Closed `ModuleOk` -/

public section

/-- Combined `lk_drop_children` contract supporting `LkTwoZoneInv`, unconditional OOM sticky-freeze,
and `LkTwoZoneExtInv` (`extLive`). -/
@[expose] def lkDropChildrenCertSpec : Spec [i64, i64] [i64] :=
  fun xs m Q X => lkDropChildrenFullSpec xs m Q X ∨ lkDropChildrenExtSpec xs m Q X

/-- Combined `lk_dec` contract supporting `LkTwoZoneInv`, unconditional OOM sticky-freeze, and
`LkTwoZoneExtInv` (`extLive`). -/
@[expose] def lkDecCertSpec : Spec [i64, i64] [i32] :=
  fun xs m Q X => lkDecFullSpec xs m Q X ∨ lkDecExtSpec xs m Q X

/-- Combined `lk_rb_mk_node` contract supporting both `LkTwoZoneInv` and `LkTwoZoneExtInv`. -/
@[expose] def lkRbMkNodeCertSpec : Spec [i64, i32, i64, i64, i64, i64] [i64] :=
  fun xs m Q X => lkRbMkNodeSpec xs m Q X ∨ lkRbMkNodeExtSpec xs m Q X

@[expose] def lkBnCert_fns : List Fn :=
  [ bn_trim, bn_copy, bn_zero, bn_sub, bn_mul, bn_divmod, bn_bitwise, bn_shl, bn_shr ]

@[expose] def lkLeanObjCert_fns : List Fn :=
  [ lk_rt_init, lk_rt_add_region, lk_rt_reserve_del_stack, lk_rt_destroy
  , lk_box, lk_unbox, lk_is_scalar, lk_obj_tag
  , lk_is_persistent, lk_is_exclusive, lk_is_exclusive_obj
  , lk_is_shared, lk_is_mt_or_sticky, lk_set_non_heap_header
  , lk_inc_n, lk_inc, lk_dec_ref_inline
  , lk_del_push, lk_dec_child, lk_drop_children, lk_dec
  , lk_alloc_ctor, lk_ctor_num_objs, lk_ctor_set_tag, lk_ctor_get, lk_ctor_set, lk_ctor_release
  , lk_ctor_get_uint8, lk_ctor_set_uint8, lk_ctor_get_uint16, lk_ctor_set_uint16
  , lk_ctor_get_uint32, lk_ctor_set_uint32, lk_ctor_get_uint64, lk_ctor_set_uint64
  , lk_ctor_get_usize, lk_ctor_set_usize, lk_expr_data
  , lk_alloc_array, lk_array_size, lk_array_capacity, lk_array_get, lk_array_set
  , lk_sarray_elem_size
  , lk_utf8_strlen, lk_alloc_string, lk_mk_string_from_bytes
  , lk_string_size, lk_string_capacity, lk_string_len, lk_string_byte_at ]

@[expose] def lkMpzCert_fns : List Fn :=
  [ lk_finish_mpz_limbs, lk_alloc_mpz_limbs, lk_alloc_mpz_u64
  , lk_nat_from_u64, lk_nat_to_u64_sat, lk_nat_to_u64_mod, lk_nat_size_in_bytes
  , lk_nat_beq, lk_nat_ble, lk_nat_lt
  , lk_mpz_add_u64, lk_mpz_add_mpz, lk_nat_succ, lk_nat_add
  , lk_nat_sub, lk_nat_mul, lk_nat_divmod, lk_nat_div, lk_nat_mod, lk_nat_gcd, lk_nat_pow
  , lk_nat_bitwise_slow, lk_nat_land, lk_nat_lor, lk_nat_lxor, lk_nat_shl, lk_nat_shr ]

@[expose] def lkContainersCert_fns : List Fn :=
  [ lean__borrow_ref_const, lean__take_ref_by_val, lean__make_shared_ref
  , lk_objref_copy_roundtrip, lk_objref_nrvo_make, lk_scoped_objref_outlive
  , lk_buf8_init, lk_buf8_push, lk_buf8_get, lk_buf8_pop, lk_buf8_destroy
  , lk_rb_empty, lk_rb_is_empty, lk_rb_is_red, lk_rb_mk_node
  , lk_rb_find_or, lk_rb_contains, lk_rb_find
  , lk_rb_make_black, lk_rb_balance, lk_rb_insert, lk_rb_check_inv
  , lk_hash_u64, lk_hash_pair, lk_hmap_init, lk_hmap_destroy, lk_hmap_rehash
  , lk_hmap_find, lk_hmap_get_or, lk_hmap_insert, lk_hmap_erase
  , lk_obj_hmap_insert, lk_obj_hmap_erase, lk_obj_hmap_destroy
  , lk_pset_init, lk_pset_destroy, lk_pset_clear, lk_pset_rehash, lk_pset_contains, lk_pset_insert
  , lk_rcache16_init, lk_rcache16_slot, lk_rcache16_lookup
  , lk_rcache16_insert, lk_rcache16_clear
  , lk_obj_pset_init, lk_obj_pset_rehash, lk_obj_pset_contains, lk_obj_pset_contains_sym
  , lk_obj_pset_clear, lk_obj_pset_destroy, lk_obj_pset_insert_sym ]

@[expose] def lkBnCertSpecs : List SpecEntry :=
  [ ⟨"bn_trim", [i64, i64], [i64], bnTrimSpec, false⟩
  , ⟨"bn_copy", [i64, i64, i64], [], bnCopySpec, false⟩
  , ⟨"bn_zero", [i64, i64], [], bnZeroSpec, false⟩
  , ⟨"bn_sub", [i64, i64, i64, i64, i64], [i64], bnSubSpec, false⟩
  , ⟨"bn_mul", [i64, i64, i64, i64, i64], [i64], bnMulFullSpec, false⟩
  , ⟨"bn_divmod", [i64, i64, i64, i64, i64, i64], [], bnDivModSpec, false⟩
  , ⟨"bn_bitwise", [i64, i64, i64, i64, i64, i64], [i64], bnBitwiseSpec, false⟩
  , ⟨"bn_shl", [i64, i64, i64, i64, i64], [i64], bnShlSpec, false⟩
  , ⟨"bn_shr", [i64, i64, i64, i64, i64], [i64], bnShrSpec, false⟩ ]

@[expose] def lkLeanObjCertSpecs : List SpecEntry :=
  [ ⟨"lk_rt_init", [i64], [], lkRtInitSpec, false⟩
  , ⟨"lk_rt_add_region", [i64, i64, i64], [i64], lkRtAddRegionSpec, false⟩
  , ⟨"lk_rt_reserve_del_stack", [i64, i64], [i64], lkRtReserveDelStackSpec, false⟩
  , ⟨"lk_rt_destroy", [i64], [], lkRtDestroySpec, false⟩
  , ⟨"lk_box", [i64], [i64], lkBoxSpec, false⟩
  , ⟨"lk_unbox", [i64], [i64], lkUnboxSpec, false⟩
  , ⟨"lk_is_scalar", [i64], [i32], lkIsScalarSpec, false⟩
  , ⟨"lk_obj_tag", [i64], [i32], lkObjTagSpec, false⟩
  , ⟨"lk_is_persistent", [i64], [i32], lkIsPersistentSpec, false⟩
  , ⟨"lk_is_exclusive", [i64], [i32], lkIsExclusiveSpec, false⟩
  , ⟨"lk_is_exclusive_obj", [i64], [i32], lkIsExclusiveObjSpec, false⟩
  , ⟨"lk_is_shared", [i64], [i32], lkIsSharedSpec, false⟩
  , ⟨"lk_is_mt_or_sticky", [i64], [i32], lkIsMtOrStickySpec, false⟩
  , ⟨"lk_set_non_heap_header", [i64, i32, i32, i32], [], lkSetNonHeapHeaderSpec, false⟩
  , ⟨"lk_inc_n", [i64, i64], [], lkIncNSpec, false⟩
  , ⟨"lk_inc", [i64], [], lkIncSpec, false⟩
  , ⟨"lk_dec_ref_inline", [i64], [], lkDecRefInlineSpec, false⟩
  , ⟨"lk_del_push", [i64, i64], [i64], lkDelPushSpec, false⟩
  , ⟨"lk_dec_child", [i64, i64], [i64], lkDecChildFullSpec, false⟩
  , ⟨"lk_drop_children", [i64, i64], [i64], lkDropChildrenCertSpec, false⟩
  , ⟨"lk_dec", [i64, i64], [i32], lkDecCertSpec, false⟩
  , ⟨"lk_alloc_ctor", [i64, i32, i32, i32], [i64], lkAllocCtorSpec, false⟩
  , ⟨"lk_ctor_num_objs", [i64], [i32], lkCtorNumObjsSpec, false⟩
  , ⟨"lk_ctor_set_tag", [i64, i32], [], lkCtorSetTagSpec, false⟩
  , ⟨"lk_ctor_get", [i64, i32], [i64], lkCtorGetSpec, false⟩
  , ⟨"lk_ctor_set", [i64, i32, i64], [], lkCtorSetSpec, false⟩
  , ⟨"lk_ctor_release", [i64, i64, i32], [], lkCtorReleaseSpec, false⟩
  , ⟨"lk_ctor_get_uint8", [i64, i32], [i32], lkCtorGetU8Spec, false⟩
  , ⟨"lk_ctor_set_uint8", [i64, i32, i32], [], lkCtorSetU8Spec, false⟩
  , ⟨"lk_ctor_get_uint16", [i64, i32], [i32], lkCtorGetU16Spec, false⟩
  , ⟨"lk_ctor_set_uint16", [i64, i32, i32], [], lkCtorSetU16Spec, false⟩
  , ⟨"lk_ctor_get_uint32", [i64, i32], [i32], lkCtorGetU32RtSpec, false⟩
  , ⟨"lk_ctor_set_uint32", [i64, i32, i32], [], lkCtorSetU32RtSpec, false⟩
  , ⟨"lk_ctor_get_uint64", [i64, i32], [i64], lkCtorGetU64Spec, false⟩
  , ⟨"lk_ctor_set_uint64", [i64, i32, i64], [], lkCtorSetU64Spec, false⟩
  , ⟨"lk_ctor_get_usize", [i64, i32], [i64], lkCtorGetUsizeSpec, false⟩
  , ⟨"lk_ctor_set_usize", [i64, i32, i64], [], lkCtorSetUsizeSpec, false⟩
  , ⟨"lk_expr_data", [i64], [i64], lkExprDataRtSpec, false⟩
  , ⟨"lk_alloc_array", [i64, i64, i64], [i64], lkAllocArraySpec, false⟩
  , ⟨"lk_array_size", [i64], [i64], lkArraySizeSpec, false⟩
  , ⟨"lk_array_capacity", [i64], [i64], lkArrayCapacitySpec, false⟩
  , ⟨"lk_array_get", [i64, i64], [i64], lkArrayGetSpec, false⟩
  , ⟨"lk_array_set", [i64, i64, i64], [], lkArraySetSpec, false⟩
  , ⟨"lk_sarray_elem_size", [i64], [i32], lkSArrayElemSizeSpec, false⟩
  , ⟨"lk_utf8_strlen", [i64, i64], [i64], lkUtf8StrlenSpec, false⟩
  , ⟨"lk_alloc_string", [i64, i64, i64, i64], [i64], lkAllocStringSpec, false⟩
  , ⟨"lk_mk_string_from_bytes", [i64, i64, i64], [i64], lkMkStringFromBytesSpec, false⟩
  , ⟨"lk_string_size", [i64], [i64], lkStringSizeSpec, false⟩
  , ⟨"lk_string_capacity", [i64], [i64], lkStringCapacitySpec, false⟩
  , ⟨"lk_string_len", [i64], [i64], lkStringLenSpec, false⟩
  , ⟨"lk_string_byte_at", [i64, i64], [i32], lkStringByteAtSpec, false⟩ ]

@[expose] def lkMpzCertSpecs : List SpecEntry :=
  [ ⟨"lk_finish_mpz_limbs", [i64, i64, i64], [i64], lkFinishMpzLimbsSpec, false⟩
  , ⟨"lk_alloc_mpz_limbs", [i64, i64, i64], [i64], lkAllocMpzLimbsSpec, false⟩
  , ⟨"lk_alloc_mpz_u64", [i64, i64], [i64], lkAllocMpzU64Spec, false⟩
  , ⟨"lk_nat_from_u64", [i64, i64], [i64], lkNatFromU64Spec, false⟩
  , ⟨"lk_nat_to_u64_sat", [i64], [i64], lkNatToU64SatSpec, false⟩
  , ⟨"lk_nat_to_u64_mod", [i64], [i64], lkNatToU64ModSpec, false⟩
  , ⟨"lk_nat_size_in_bytes", [i64], [i64], lkNatSizeInBytesSpec, false⟩
  , ⟨"lk_nat_beq", [i64, i64, i64], [i64], lkNatBeqSpec, false⟩
  , ⟨"lk_nat_ble", [i64, i64, i64], [i64], lkNatBleSpec, false⟩
  , ⟨"lk_nat_lt", [i64, i64, i64], [i64], lkNatLtSpec, false⟩
  , ⟨"lk_mpz_add_u64", [i64, i64, i64], [i64], lkMpzAddU64Spec, false⟩
  , ⟨"lk_mpz_add_mpz", [i64, i64, i64], [i64], lkMpzAddMpzSpec, false⟩
  , ⟨"lk_nat_succ", [i64, i64, i64], [i64], lkNatSuccSpec, false⟩
  , ⟨"lk_nat_add", [i64, i64, i64, i64], [i64], lkNatAddSpec, false⟩
  , ⟨"lk_nat_sub", [i64, i64, i64, i64], [i64], lkNatSubSpec, false⟩
  , ⟨"lk_nat_mul", [i64, i64, i64, i64], [i64], lkNatMulSpec, false⟩
  , ⟨"lk_nat_divmod", [i64, i64, i64, i64], [i64], lkNatDivModSpec, false⟩
  , ⟨"lk_nat_div", [i64, i64, i64, i64], [i64], lkNatDivSpec, false⟩
  , ⟨"lk_nat_mod", [i64, i64, i64, i64], [i64], lkNatModSpec, false⟩
  , ⟨"lk_nat_gcd", [i64, i64, i64, i64], [i64], lkNatGcdSpec, false⟩
  , ⟨"lk_nat_pow", [i64, i64, i64, i64], [i64], lkNatPowSpec, false⟩
  , ⟨"lk_nat_bitwise_slow", [i64, i64, i64, i64], [i64], lkNatBitwiseSlowSpec, false⟩
  , ⟨"lk_nat_land", [i64, i64, i64, i64], [i64], lkNatLandSpec, false⟩
  , ⟨"lk_nat_lor", [i64, i64, i64, i64], [i64], lkNatLorSpec, false⟩
  , ⟨"lk_nat_lxor", [i64, i64, i64, i64], [i64], lkNatLxorSpec, false⟩
  , ⟨"lk_nat_shl", [i64, i64, i64, i64], [i64], lkNatShlSpec, false⟩
  , ⟨"lk_nat_shr", [i64, i64, i64, i64], [i64], lkNatShrSpec, false⟩ ]

@[expose] def lkContainersCertSpecs : List SpecEntry :=
  [ ⟨"lean__borrow_ref_const", [i64], [i64], lkBorrowRefConstSpec, false⟩
  , ⟨"lean__take_ref_by_val", [i64], [i64], lkTakeRefByValSpec, false⟩
  , ⟨"lean__make_shared_ref", [i64], [i64], lkMakeSharedRefSpec, false⟩
  , ⟨"lk_objref_copy_roundtrip", [i64], [i64], lkObjrefCopyRoundtripSpec, false⟩
  , ⟨"lk_objref_nrvo_make", [i64], [i64], lkObjrefNrvoMakeSpec, false⟩
  , ⟨"lk_scoped_objref_outlive", [i64, i64], [i64], lkScopedObjrefOutliveSpec, false⟩
  , ⟨"lk_buf8_init", [i64], [], lkBuf8InitSpec, false⟩
  , ⟨"lk_buf8_push", [i64, i64, i64], [i64], lkBuf8PushSpec, false⟩
  , ⟨"lk_buf8_get", [i64, i64], [i64], lkBuf8GetSpec, false⟩
  , ⟨"lk_buf8_pop", [i64], [i64], lkBuf8PopSpec, false⟩
  , ⟨"lk_buf8_destroy", [i64, i64], [], lkBuf8DestroySpec, false⟩
  , ⟨"lk_rb_empty", [], [i64], lkRbEmptySpec, false⟩
  , ⟨"lk_rb_is_empty", [i64], [i32], lkRbIsEmptySpec, false⟩
  , ⟨"lk_rb_is_red", [i64], [i32], lkRbIsRedSpec, false⟩
  , ⟨"lk_rb_mk_node", [i64, i32, i64, i64, i64, i64], [i64], lkRbMkNodeCertSpec, false⟩
  , ⟨"lk_rb_find_or", [i64, i64, i64], [i64], lkRbFindOrSpec, false⟩
  , ⟨"lk_rb_contains", [i64, i64], [i32], lkRbContainsSpec, false⟩
  , ⟨"lk_rb_find", [i64, i64, i64], [i32], lkRbFindSpec, false⟩
  , ⟨"lk_rb_make_black", [i64, i64], [i64], lkRbMakeBlackSpec, false⟩
  , ⟨"lk_rb_balance", [i64, i32, i64, i64, i64, i64], [i64], lkRbBalanceSpec, false⟩
  , ⟨"lk_rb_insert", [i64, i64, i64, i64], [i64], lkRbInsertSpec, false⟩
  , ⟨"lk_rb_check_inv", [i64, i64], [i32], lkRbCheckInvSpec, false⟩
  , ⟨"lk_hash_u64", [i64], [i64], lkHashU64Spec, false⟩
  , ⟨"lk_hash_pair", [i64, i64], [i64], lkHashPairSpec, false⟩
  , ⟨"lk_hmap_init", [i64], [], lkHmapInitSpec, false⟩
  , ⟨"lk_hmap_destroy", [i64, i64], [], lkHmapDestroySpec, false⟩
  , ⟨"lk_hmap_rehash", [i64, i64, i64], [i64], lkHmapRehashSpec, false⟩
  , ⟨"lk_hmap_find", [i64, i64, i64], [i32], lkHmapFindSpec, false⟩
  , ⟨"lk_hmap_get_or", [i64, i64, i64], [i64], lkHmapGetOrSpec, false⟩
  , ⟨"lk_hmap_insert", [i64, i64, i64, i64], [i64], lkHmapInsertSpec, false⟩
  , ⟨"lk_hmap_erase", [i64, i64], [i32], lkHmapEraseSpec, false⟩
  , ⟨"lk_obj_hmap_insert", [i64, i64, i64, i64], [i64], lkObjHmapInsertSpec, false⟩
  , ⟨"lk_obj_hmap_erase", [i64, i64, i64], [i32], lkObjHmapEraseSpec, false⟩
  , ⟨"lk_obj_hmap_destroy", [i64, i64], [], lkObjHmapDestroySpec, false⟩
  , ⟨"lk_pset_init", [i64], [], lkPsetInitSpec, false⟩
  , ⟨"lk_pset_destroy", [i64, i64], [], lkPsetDestroySpec, false⟩
  , ⟨"lk_pset_clear", [i64], [], lkPsetClearSpec, false⟩
  , ⟨"lk_pset_rehash", [i64, i64, i64], [i64], lkPsetRehashSpec, false⟩
  , ⟨"lk_pset_contains", [i64, i64, i64], [i32], lkPsetContainsSpec, false⟩
  , ⟨"lk_pset_insert", [i64, i64, i64, i64], [i32], lkPsetInsertSpec, false⟩
  , ⟨"lk_rcache16_init", [i64], [], lkRcache16InitSpec, false⟩
  , ⟨"lk_rcache16_slot", [i64], [i64], lkRcache16SlotSpec, false⟩
  , ⟨"lk_rcache16_lookup", [i64, i64], [i64], lkRcache16LookupSpec, false⟩
  , ⟨"lk_rcache16_insert", [i64, i64, i64, i64], [], lkRcache16InsertSpec, false⟩
  , ⟨"lk_rcache16_clear", [i64, i64], [], lkRcache16ClearSpec, false⟩
  , ⟨"lk_obj_pset_init", [i64], [], lkObjPsetInitSpec, false⟩
  , ⟨"lk_obj_pset_rehash", [i64, i64, i64], [i64], lkObjPsetRehashSpec, false⟩
  , ⟨"lk_obj_pset_contains", [i64, i64, i64], [i32], lkObjPsetContainsSpec, false⟩
  , ⟨"lk_obj_pset_contains_sym", [i64, i64, i64], [i32], lkObjPsetContainsSymSpec, false⟩
  , ⟨"lk_obj_pset_clear", [i64, i64], [], lkObjPsetClearSpec, false⟩
  , ⟨"lk_obj_pset_destroy", [i64, i64], [], lkObjPsetDestroySpec, false⟩
  , ⟨"lk_obj_pset_insert_sym", [i64, i64, i64, i64], [i32], lkObjPsetInsertSymSpec, false⟩ ]

@[expose] def lkRuntimeCertSpecs : List SpecEntry :=
  multiHeapSpecs ++ lkBnCertSpecs ++ lkLeanObjCertSpecs ++ lkMpzCertSpecs ++ lkContainersCertSpecs

@[expose] def lkRuntimeCertMod : LeanQbe.T.Module :=
  { fns := c0MultiHeapMod.fns ++ lkBnCert_fns ++
      lkLeanObjCert_fns ++ lkMpzCert_fns ++ lkContainersCert_fns
    externs := []
    exits := [] }

abbrev lkRuntimeCertEnv : Env :=
  Env.ofTable lkRuntimeCertSpecs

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

theorem lkRuntimeCertMod_checkAcyclicTrie : lkRuntimeCertMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkRuntimeCertSpecs_sigs :
    lkRuntimeCertSpecs.map SpecEntry.sig = lkRuntimeCertMod.fns.map Fn.sig := by
  simp only [lkRuntimeCertSpecs, lkRuntimeCertMod, List.map_append]
  rw [multiHeapSpecs_sigs]
  rfl

theorem lkRuntimeCertSpecs_nodup : (lkRuntimeCertSpecs.map SpecEntry.name).Nodup := by
  have hnames : lkRuntimeCertSpecs.map SpecEntry.name = lkRuntimeCertMod.fns.map Fn.name := by
    have h := congrArg (List.map Prod.fst) lkRuntimeCertSpecs_sigs
    simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h
  exact nodup_of_checkAcyclicTrie lkRuntimeCertMod_checkAcyclicTrie hnames

local macro "mem_spec" : tactic =>
  `(tactic| (dsimp only [lkBnCertSpecs, lkLeanObjCertSpecs, lkMpzCertSpecs, lkContainersCertSpecs]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lkBnSegCert : SegCert [] lkBnCert_fns lkBnCertSpecs := by
  intro Γ _hDeps hOwn
  have hTrim : Γ.Has "bn_trim" bnTrimSpec := has_of_sat_mem hOwn (by mem_spec)
  have hCopy : Γ.Has "bn_copy" bnCopySpec := has_of_sat_mem hOwn (by mem_spec)
  have hZero : Γ.Has "bn_zero" bnZeroSpec := has_of_sat_mem hOwn (by mem_spec)
  simp only [TableImpl, lkBnCert_fns, lkBnCertSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, bn_trim_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bn_copy_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bn_zero_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bn_sub_wp Γ hTrim⟩,
    ⟨⟨rfl, rfl, rfl⟩, bn_mul_full_wp Γ hZero hTrim⟩,
    ⟨⟨rfl, rfl, rfl⟩, bn_divmod_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bn_bitwise_wp Γ hTrim⟩,
    ⟨⟨rfl, rfl, rfl⟩, bn_shl_wp Γ hZero hCopy hTrim⟩,
    ⟨⟨rfl, rfl, rfl⟩, bn_shr_wp Γ hCopy hTrim⟩, trivial⟩

theorem lkLeanObjSegCert : SegCert multiHeapSpecs lkLeanObjCert_fns lkLeanObjCertSpecs := by
  intro Γ hMh hOwn
  have hInit := has_c0_mheap_init hMh.right
  have hAdd := has_c0_mheap_add_region hMh.right
  have hMalloc := has_c0_mheap_malloc hMh.right
  have hFree := has_c0_mheap_free hMh.right
  have hRealloc := has_c0_mheap_realloc hMh.right
  have hIncN : Γ.Has "lk_inc_n" lkIncNSpec := has_of_sat_mem hOwn (by mem_spec)
  have hDelPush : Γ.Has "lk_del_push" lkDelPushSpec := has_of_sat_mem hOwn (by mem_spec)
  have hDecChild : Γ.Has "lk_dec_child" lkDecChildFullSpec := has_of_sat_mem hOwn (by mem_spec)
  have hDecChildPlain : Γ.Has "lk_dec_child" lkDecChildSpec :=
    fun xs m Q X h => hDecChild xs m Q X (Or.inl h)
  have hDropChildrenCert : Γ.Has "lk_drop_children" lkDropChildrenCertSpec :=
    has_of_sat_mem hOwn (by mem_spec)
  have hDropChildrenFull : Γ.Has "lk_drop_children" lkDropChildrenFullSpec :=
    fun xs m Q X h => hDropChildrenCert xs m Q X (Or.inl h)
  have hDropChildrenExt : Γ.Has "lk_drop_children" lkDropChildrenExtSpec :=
    fun xs m Q X h => hDropChildrenCert xs m Q X (Or.inr h)
  have hDecCert : Γ.Has "lk_dec" lkDecCertSpec := has_of_sat_mem hOwn (by mem_spec)
  have hDecPlain : Γ.Has "lk_dec" lkDecSpec :=
    fun xs m Q X h => hDecCert xs m Q X (Or.inl (Or.inl h))
  have hUtf8 : Γ.Has "lk_utf8_strlen" lkUtf8StrlenSpec := has_of_sat_mem hOwn (by mem_spec)
  have hAllocStr : Γ.Has "lk_alloc_string" lkAllocStringSpec := has_of_sat_mem hOwn (by mem_spec)
  simp only [TableImpl, lkLeanObjCert_fns, lkLeanObjCertSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, lk_rt_init_wp Γ hInit⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rt_add_region_wp Γ hAdd⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rt_reserve_del_stack_wp Γ hRealloc⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rt_destroy_wp Γ hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_box_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_unbox_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_is_scalar_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_obj_tag_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_is_persistent_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_is_exclusive_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_is_exclusive_obj_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_is_shared_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_is_mt_or_sticky_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_set_non_heap_header_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_inc_n_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_inc_wp Γ hIncN⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_dec_ref_inline_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_del_push_wp Γ hRealloc⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_dec_child_full_wp Γ hDelPush⟩,
    ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => h.elim
      (lk_drop_children_full_wp Γ hDecChild hFree xs m Q X)
      (lk_drop_children_ext_wp Γ hDecChildPlain hFree xs m Q X)⟩,
    ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => h.elim
      (lk_dec_full_wp Γ hDropChildrenFull hFree xs m Q X)
      (lk_dec_ext_wp Γ hDropChildrenExt hFree xs m Q X)⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_alloc_ctor_wp Γ hMalloc⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_num_objs_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_set_tag_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_get_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_ctor_set_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_release_wp Γ hDecPlain⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_get_uint8_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_ctor_set_uint8_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_get_uint16_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_ctor_set_uint16_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_get_uint32_rt_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_ctor_set_uint32_rt_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_get_uint64_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_ctor_set_uint64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_get_usize_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_ctor_set_usize_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_data_rt_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_alloc_array_wp Γ hMalloc⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_array_size_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_array_capacity_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_array_get_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_array_set_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_sarray_elem_size_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_utf8_strlen_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_alloc_string_wp Γ hMalloc⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_mk_string_from_bytes_wp Γ hUtf8 hAllocStr⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_string_size_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_string_capacity_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_string_len_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_string_byte_at_wp Γ⟩, trivial⟩

theorem lkMpzSegCert :
    SegCert (multiHeapSpecs ++ lkBnCertSpecs ++ lkLeanObjCertSpecs)
      lkMpzCert_fns lkMpzCertSpecs := by
  intro Γ hDeps hOwn
  obtain ⟨hMhBn, hObj⟩ := sat_append_split hDeps
  obtain ⟨hMh, hBn⟩ := sat_append_split hMhBn
  have hMalloc := has_c0_mheap_malloc hMh.right
  have hFree := has_c0_mheap_free hMh.right
  have hTrim : Γ.Has "bn_trim" bnTrimSpec := has_of_sat_mem hBn (by mem_spec)
  have hCopy : Γ.Has "bn_copy" bnCopySpec := has_of_sat_mem hBn (by mem_spec)
  have hZero : Γ.Has "bn_zero" bnZeroSpec := has_of_sat_mem hBn (by mem_spec)
  have hSub : Γ.Has "bn_sub" bnSubSpec := has_of_sat_mem hBn (by mem_spec)
  have hMulFull : Γ.Has "bn_mul" bnMulFullSpec := has_of_sat_mem hBn (by mem_spec)
  have hMul : Γ.Has "bn_mul" bnMulSpec := fun xs m Q X h => hMulFull xs m Q X (Or.inl h)
  have hMulSqr : Γ.Has "bn_mul" bnMulSqrSpec := fun xs m Q X h => hMulFull xs m Q X (Or.inr h)
  have hDivMod : Γ.Has "bn_divmod" bnDivModSpec := has_of_sat_mem hBn (by mem_spec)
  have hBw : Γ.Has "bn_bitwise" bnBitwiseSpec := has_of_sat_mem hBn (by mem_spec)
  have hShl : Γ.Has "bn_shl" bnShlSpec := has_of_sat_mem hBn (by mem_spec)
  have hShr : Γ.Has "bn_shr" bnShrSpec := has_of_sat_mem hBn (by mem_spec)
  have hDecCert : Γ.Has "lk_dec" lkDecCertSpec := has_of_sat_mem hObj (by mem_spec)
  have hDec : Γ.Has "lk_dec" lkDecSpec := fun xs m Q X h => hDecCert xs m Q X (Or.inl (Or.inl h))
  have hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec :=
    has_of_sat_mem hOwn (by mem_spec)
  have hAllocLimbs : Γ.Has "lk_alloc_mpz_limbs" lkAllocMpzLimbsSpec :=
    has_of_sat_mem hOwn (by mem_spec)
  have hAllocU64 : Γ.Has "lk_alloc_mpz_u64" lkAllocMpzU64Spec := has_of_sat_mem hOwn (by mem_spec)
  have hBeq : Γ.Has "lk_nat_beq" lkNatBeqSpec := has_of_sat_mem hOwn (by mem_spec)
  have hBle : Γ.Has "lk_nat_ble" lkNatBleSpec := has_of_sat_mem hOwn (by mem_spec)
  have hAddU64 : Γ.Has "lk_mpz_add_u64" lkMpzAddU64Spec := has_of_sat_mem hOwn (by mem_spec)
  have hAddMpz : Γ.Has "lk_mpz_add_mpz" lkMpzAddMpzSpec := has_of_sat_mem hOwn (by mem_spec)
  have hNatMul : Γ.Has "lk_nat_mul" lkNatMulSpec := has_of_sat_mem hOwn (by mem_spec)
  have hNatDivMod : Γ.Has "lk_nat_divmod" lkNatDivModSpec := has_of_sat_mem hOwn (by mem_spec)
  have hBwSlow : Γ.Has "lk_nat_bitwise_slow" lkNatBitwiseSlowSpec :=
    has_of_sat_mem hOwn (by mem_spec)
  simp only [TableImpl, lkMpzCert_fns, lkMpzCertSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, lk_finish_mpz_limbs_wp Γ hMalloc hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_alloc_mpz_limbs_wp Γ hTrim hMalloc hFree hCopy⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_alloc_mpz_u64_wp Γ hMalloc hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_from_u64_wp Γ hAllocU64⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_to_u64_sat_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_to_u64_mod_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_size_in_bytes_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_beq_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_nat_ble_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_lt_wp Γ hBle⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_mpz_add_u64_wp Γ hMalloc hFinish⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_mpz_add_mpz_wp Γ hMalloc hFinish⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_succ_wp Γ hAllocU64 hAddU64⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_add_wp Γ hAllocU64 hAddU64 hAddMpz⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_sub_wp Γ hBle hMalloc hSub hFinish⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_mul_wp Γ hAllocU64 hMalloc hMul hMulSqr hFinish⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_divmod_wp Γ hAllocLimbs hBeq hBle hMalloc hFree hDivMod hFinish⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_div_wp Γ hNatDivMod⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_mod_wp Γ hNatDivMod⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_gcd_wp Γ hAllocLimbs hBeq hMalloc hFree hCopy hDivMod hTrim hFinish⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_pow_wp Γ hAllocLimbs hNatMul hDec⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_bitwise_slow_wp Γ hMalloc hBw hFinish⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_land_wp Γ hBwSlow⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_lor_wp Γ hBwSlow⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_lxor_wp Γ hBwSlow⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_shl_wp Γ hMalloc hZero hShl hFinish⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_shr_wp Γ hMalloc hShr hFinish⟩, trivial⟩

theorem lkContainersSegCert :
    SegCert (multiHeapSpecs ++ lkLeanObjCertSpecs) lkContainersCert_fns lkContainersCertSpecs := by
  intro Γ hDeps hOwn
  obtain ⟨hMh, hObj⟩ := sat_append_split hDeps
  have hMalloc := has_c0_mheap_malloc hMh.right
  have hFree := has_c0_mheap_free hMh.right
  have hTag : Γ.Has "lk_obj_tag" lkObjTagSpec := has_of_sat_mem hObj (by mem_spec)
  have hExcl : Γ.Has "lk_is_exclusive" lkIsExclusiveSpec := has_of_sat_mem hObj (by mem_spec)
  have hInc : Γ.Has "lk_inc" lkIncSpec := has_of_sat_mem hObj (by mem_spec)
  have hDecInl : Γ.Has "lk_dec_ref_inline" lkDecRefInlineSpec := has_of_sat_mem hObj (by mem_spec)
  have hDecCert : Γ.Has "lk_dec" lkDecCertSpec := has_of_sat_mem hObj (by mem_spec)
  have hDec : Γ.Has "lk_dec" lkDecSpec := fun xs m Q X h => hDecCert xs m Q X (Or.inl (Or.inl h))
  have hDecExt : Γ.Has "lk_dec" lkDecExtSpec := fun xs m Q X h => hDecCert xs m Q X (Or.inr h)
  have hAllocCtor : Γ.Has "lk_alloc_ctor" lkAllocCtorSpec := has_of_sat_mem hObj (by mem_spec)
  have hSetTag : Γ.Has "lk_ctor_set_tag" lkCtorSetTagSpec := has_of_sat_mem hObj (by mem_spec)
  have hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec := has_of_sat_mem hObj (by mem_spec)
  have hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec := has_of_sat_mem hObj (by mem_spec)
  have hGetU64 : Γ.Has "lk_ctor_get_uint64" lkCtorGetU64Spec := has_of_sat_mem hObj (by mem_spec)
  have hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec := has_of_sat_mem hObj (by mem_spec)
  have hBorrow : Γ.Has "lean__borrow_ref_const" lkBorrowRefConstSpec :=
    has_of_sat_mem hOwn (by mem_spec)
  have hTake : Γ.Has "lean__take_ref_by_val" lkTakeRefByValSpec := has_of_sat_mem hOwn (by mem_spec)
  have hMake : Γ.Has "lean__make_shared_ref" lkMakeSharedRefSpec :=
    has_of_sat_mem hOwn (by mem_spec)
  have hRbIsRed : Γ.Has "lk_rb_is_red" lkRbIsRedSpec := has_of_sat_mem hOwn (by mem_spec)
  have hRbMkCert : Γ.Has "lk_rb_mk_node" lkRbMkNodeCertSpec := has_of_sat_mem hOwn (by mem_spec)
  have hRbMk : Γ.Has "lk_rb_mk_node" lkRbMkNodeSpec :=
    fun xs m Q X h => hRbMkCert xs m Q X (Or.inl h)
  have hRbMkExt : Γ.Has "lk_rb_mk_node" lkRbMkNodeExtSpec :=
    fun xs m Q X h => hRbMkCert xs m Q X (Or.inr h)
  have hRbMakeBlack : Γ.Has "lk_rb_make_black" lkRbMakeBlackSpec :=
    has_of_sat_mem hOwn (by mem_spec)
  have hRbBalance : Γ.Has "lk_rb_balance" lkRbBalanceSpec := has_of_sat_mem hOwn (by mem_spec)
  have hHash : Γ.Has "lk_hash_u64" lkHashU64Spec := has_of_sat_mem hOwn (by mem_spec)
  have hPair : Γ.Has "lk_hash_pair" lkHashPairSpec := has_of_sat_mem hOwn (by mem_spec)
  have hHmapDestroy : Γ.Has "lk_hmap_destroy" lkHmapDestroySpec :=
    has_of_sat_mem hOwn (by mem_spec)
  have hHmapRehash : Γ.Has "lk_hmap_rehash" lkHmapRehashSpec := has_of_sat_mem hOwn (by mem_spec)
  have hPsetRehash : Γ.Has "lk_pset_rehash" lkPsetRehashSpec := has_of_sat_mem hOwn (by mem_spec)
  have hPsetCont : Γ.Has "lk_pset_contains" lkPsetContainsSpec := has_of_sat_mem hOwn (by mem_spec)
  have hSlot : Γ.Has "lk_rcache16_slot" lkRcache16SlotSpec := has_of_sat_mem hOwn (by mem_spec)
  have hObjPsetInit : Γ.Has "lk_obj_pset_init" lkObjPsetInitSpec :=
    has_of_sat_mem hOwn (by mem_spec)
  have hObjPsetRehash : Γ.Has "lk_obj_pset_rehash" lkObjPsetRehashSpec :=
    has_of_sat_mem hOwn (by mem_spec)
  have hObjPsetCont : Γ.Has "lk_obj_pset_contains" lkObjPsetContainsSpec :=
    has_of_sat_mem hOwn (by mem_spec)
  have hObjPsetClear : Γ.Has "lk_obj_pset_clear" lkObjPsetClearSpec :=
    has_of_sat_mem hOwn (by mem_spec)
  simp only [TableImpl, lkContainersCert_fns, lkContainersCertSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, lean__borrow_ref_const_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lean__take_ref_by_val_wp Γ hDecInl⟩,
    ⟨⟨rfl, rfl, rfl⟩, lean__make_shared_ref_wp Γ hInc⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_objref_copy_roundtrip_wp Γ hInc hDecInl hBorrow hTake⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_objref_nrvo_make_wp Γ hDecInl hMake⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_scoped_objref_outlive_wp Γ hInc hDec⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_buf8_init_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_buf8_push_wp Γ hMalloc hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_buf8_get_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_buf8_pop_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_buf8_destroy_wp Γ hFree⟩, ⟨⟨rfl, rfl, rfl⟩, lk_rb_empty_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rb_is_empty_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_rb_is_red_wp Γ hTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => h.elim
      (lk_rb_mk_node_wp Γ hAllocCtor hDec hSet hSetU64 xs m Q X)
      (lk_rb_mk_node_ext_wp Γ hAllocCtor hDecExt hSet hSetU64 xs m Q X)⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rb_find_or_wp Γ hGet hGetU64⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rb_contains_wp Γ hGet hGetU64⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rb_find_wp Γ hGet hGetU64⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rb_make_black_wp Γ hTag hExcl hSetTag hGet hGetU64 hInc hRbMk hDec⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rb_balance_wp Γ hRbIsRed hGet hGetU64 hInc hDecExt hRbMkExt⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rb_insert_wp Γ hMalloc hFree hTag hInc hGet hGetU64 hRbMkExt hRbMakeBlack
      hRbBalance⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rb_check_inv_wp Γ hTag hMalloc hGetU64 hGet hRbIsRed hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_hash_u64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_hash_pair_wp Γ hHash⟩, ⟨⟨rfl, rfl, rfl⟩, lk_hmap_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_hmap_destroy_wp Γ hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_hmap_rehash_wp Γ hMalloc hHash hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_hmap_find_wp Γ hHash⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_hmap_get_or_wp Γ hHash⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_hmap_insert_wp Γ hHash hHmapRehash⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_hmap_erase_wp Γ hHash⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_obj_hmap_insert_wp Γ hInc hHash hDecExt hHmapRehash⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_obj_hmap_erase_wp Γ hHash hDecExt⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_obj_hmap_destroy_wp Γ hDecExt hHmapDestroy⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_pset_init_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_pset_destroy_wp Γ hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_pset_clear_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_pset_rehash_wp Γ hMalloc hPair hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_pset_contains_wp Γ hPair⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_pset_insert_wp Γ hPsetCont hPsetRehash hPair⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rcache16_init_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_rcache16_slot_wp Γ hHash⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rcache16_lookup_wp Γ hSlot⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rcache16_insert_wp Γ hSlot hInc hDec⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rcache16_clear_wp Γ hDec⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_obj_pset_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_obj_pset_rehash_wp Γ hMalloc hPair hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_obj_pset_contains_wp Γ hPair⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_obj_pset_contains_sym_wp Γ hObjPsetCont⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_obj_pset_clear_wp Γ hDecExt⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_obj_pset_destroy_wp Γ hObjPsetClear hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_obj_pset_insert_sym_wp Γ hObjPsetCont hObjPsetInit hObjPsetRehash
      hPair hInc⟩, trivial⟩

/-- Closed whole-module segment certificate for all `174` verified `LK-2a` runtime functions. -/
theorem lkRuntimeCert : SegCert [] lkRuntimeCertMod.fns lkRuntimeCertSpecs := by
  intro Γ _hDeps hOwn
  obtain ⟨hRest1, hCont⟩ := sat_append_split hOwn
  obtain ⟨hMhBnObj, hMpz⟩ := sat_append_split hRest1
  obtain ⟨hMhBn, hObj⟩ := sat_append_split hMhBnObj
  obtain ⟨hMh, hBn⟩ := sat_append_split hMhBn
  have hMhObj : Γ.Sat (multiHeapSpecs ++ lkLeanObjCertSpecs) := fun e he =>
    (List.mem_append.mp he).elim (hMh e) (hObj e)
  have hMhImpl := c0MultiHeapCert Γ (Env.Sat.nil Γ) hMh
  have hBnImpl := lkBnSegCert Γ (Env.Sat.nil Γ) hBn
  have hObjImpl := lkLeanObjSegCert Γ hMh hObj
  have hMpzImpl := lkMpzSegCert Γ hMhBnObj hMpz
  have hContImpl := lkContainersSegCert Γ hMhObj hCont
  have hLenMh : c0MultiHeapMod.fns.length = multiHeapSpecs.length := by
    have h := congrArg List.length multiHeapSpecs_sigs
    simp only [List.length_map] at h; exact h.symm
  have h1 := tableImpl_append hLenMh hMhImpl hBnImpl
  have h2 := tableImpl_append (by simp only [List.length_append, hLenMh]; rfl) h1 hObjImpl
  have h3 := tableImpl_append (by simp only [List.length_append, hLenMh]; rfl) h2 hMpzImpl
  exact tableImpl_append (by simp only [List.length_append, hLenMh]; rfl) h3 hContImpl

theorem lkRuntimeCertEnv_sat : lkRuntimeCertEnv.Sat lkRuntimeCertSpecs :=
  Env.Sat.ofTable_self lkRuntimeCertSpecs_nodup

theorem lkRuntimeCertMod_allFns_wf : AllFns Fn.Wf lkRuntimeCertMod.fns := by
  have hBnWf : AllFns Fn.Wf lkBnCert_fns := by
    simp only [AllFns, lkBnCert_fns]
    exact ⟨bn_trim_wf, bn_copy_wf, bn_zero_wf, bn_sub_wf, bn_mul_wf, bn_divmod_wf,
      bn_bitwise_wf, bn_shl_wf, bn_shr_wf, trivial⟩
  have hObjWf : AllFns Fn.Wf lkLeanObjCert_fns := by
    simp only [AllFns, lkLeanObjCert_fns]
    exact ⟨lk_rt_init_wf, lk_rt_add_region_wf, lk_rt_reserve_del_stack_wf, lk_rt_destroy_wf,
      lk_box_wf, lk_unbox_wf, lk_is_scalar_wf, lk_obj_tag_wf,
      lk_is_persistent_wf, lk_is_exclusive_wf, lk_is_exclusive_obj_wf,
      lk_is_shared_wf, lk_is_mt_or_sticky_wf, lk_set_non_heap_header_wf,
      lk_inc_n_wf, lk_inc_wf, lk_dec_ref_inline_wf,
      lk_del_push_wf, lk_dec_child_wf, lk_drop_children_wf, lk_dec_wf,
      lk_alloc_ctor_wf, lk_ctor_num_objs_wf, lk_ctor_set_tag_wf, lk_ctor_get_wf, lk_ctor_set_wf,
      lk_ctor_release_wf, lk_ctor_get_uint8_wf, lk_ctor_set_uint8_wf, lk_ctor_get_uint16_wf,
      lk_ctor_set_uint16_wf, lk_ctor_get_uint32_wf, lk_ctor_set_uint32_wf,
      lk_ctor_get_uint64_wf, lk_ctor_set_uint64_wf, lk_ctor_get_usize_wf, lk_ctor_set_usize_wf,
      lk_expr_data_wf, lk_alloc_array_wf, lk_array_size_wf, lk_array_capacity_wf, lk_array_get_wf,
      lk_array_set_wf, lk_sarray_elem_size_wf, lk_utf8_strlen_wf, lk_alloc_string_wf,
      lk_mk_string_from_bytes_wf, lk_string_size_wf, lk_string_capacity_wf, lk_string_len_wf,
      lk_string_byte_at_wf, trivial⟩
  have hMpzWf : AllFns Fn.Wf lkMpzCert_fns := by
    simp only [AllFns, lkMpzCert_fns]
    exact ⟨lk_finish_mpz_limbs_wf, lk_alloc_mpz_limbs_wf, lk_alloc_mpz_u64_wf,
      lk_nat_from_u64_wf, lk_nat_to_u64_sat_wf, lk_nat_to_u64_mod_wf, lk_nat_size_in_bytes_wf,
      lk_nat_beq_wf, lk_nat_ble_wf, lk_nat_lt_wf,
      lk_mpz_add_u64_wf, lk_mpz_add_mpz_wf, lk_nat_succ_wf, lk_nat_add_wf,
      lk_nat_sub_wf, lk_nat_mul_wf, lk_nat_divmod_wf, lk_nat_div_wf, lk_nat_mod_wf,
      lk_nat_gcd_wf, lk_nat_pow_wf, lk_nat_bitwise_slow_wf, lk_nat_land_wf, lk_nat_lor_wf,
      lk_nat_lxor_wf, lk_nat_shl_wf, lk_nat_shr_wf, trivial⟩
  have hContWf : AllFns Fn.Wf lkContainersCert_fns := by
    simp only [AllFns, lkContainersCert_fns]
    exact ⟨lean__borrow_ref_const_wf, lean__take_ref_by_val_wf, lean__make_shared_ref_wf,
      lk_objref_copy_roundtrip_wf, lk_objref_nrvo_make_wf, lk_scoped_objref_outlive_wf,
      lk_buf8_init_wf, lk_buf8_push_wf, lk_buf8_get_wf, lk_buf8_pop_wf, lk_buf8_destroy_wf,
      lk_rb_empty_wf, lk_rb_is_empty_wf, lk_rb_is_red_wf, lk_rb_mk_node_wf,
      lk_rb_find_or_wf, lk_rb_contains_wf, lk_rb_find_wf,
      lk_rb_make_black_wf, lk_rb_balance_wf, lk_rb_insert_wf, lk_rb_check_inv_wf,
      lk_hash_u64_wf, lk_hash_pair_wf, lk_hmap_init_wf, lk_hmap_destroy_wf, lk_hmap_rehash_wf,
      lk_hmap_find_wf, lk_hmap_get_or_wf, lk_hmap_insert_wf, lk_hmap_erase_wf,
      lk_obj_hmap_insert_wf, lk_obj_hmap_erase_wf, lk_obj_hmap_destroy_wf,
      lk_pset_init_wf, lk_pset_destroy_wf, lk_pset_clear_wf, lk_pset_rehash_wf,
      lk_pset_contains_wf, lk_pset_insert_wf,
      lk_rcache16_init_wf, lk_rcache16_slot_wf, lk_rcache16_lookup_wf,
      lk_rcache16_insert_wf, lk_rcache16_clear_wf,
      lk_obj_pset_init_wf, lk_obj_pset_rehash_wf, lk_obj_pset_contains_wf,
      lk_obj_pset_contains_sym_wf, lk_obj_pset_clear_wf, lk_obj_pset_destroy_wf,
      lk_obj_pset_insert_sym_wf, trivial⟩
  exact allFns_append (allFns_append (allFns_append (allFns_append
    c0MultiHeapMod_allFns_wf hBnWf) hObjWf) hMpzWf) hContWf

theorem lkRuntimeCertMod_tableImpl :
    TableImpl lkRuntimeCertEnv lkRuntimeCertMod.fns lkRuntimeCertSpecs :=
  lkRuntimeCert lkRuntimeCertEnv (Env.Sat.nil lkRuntimeCertEnv) lkRuntimeCertEnv_sat

/-- Closed whole-module soundness proof for `lkRuntimeCertMod` (`174` acyclic fns). -/
theorem lkRuntimeCertMod_moduleOk : ModuleOk lkRuntimeCertEnv lkRuntimeCertMod :=
  ModuleOk.ofCanonicalTrie lkRuntimeCertMod_checkAcyclicTrie lkRuntimeCertMod_allFns_wf
    (by have h := congrArg (List.map Prod.fst) lkRuntimeCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)
    (fun Γ hOwn => lkRuntimeCert Γ (Env.Sat.nil Γ) hOwn)

theorem lkRuntimeCertMod_fn_sound {fn : Fn} (hfn : fn ∈ lkRuntimeCertMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : lkRuntimeCertEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp lkRuntimeCertEnv fn.body xs m Q X :=
  Env.ofTable_sound (Module.fns_namesNodup_of_checkAcyclicTrie lkRuntimeCertMod_checkAcyclicTrie)
    lkRuntimeCertMod_tableImpl fn hfn xs m Q X hspec

end

/-! ## 2. Closed Public API Soundness Corollaries under `lkRuntimeCertEnv` -/

private theorem env_sat_all :
    lkRuntimeCertEnv.Sat multiHeapSpecs ∧
    lkRuntimeCertEnv.Sat lkBnCertSpecs ∧
    lkRuntimeCertEnv.Sat lkLeanObjCertSpecs ∧
    lkRuntimeCertEnv.Sat lkMpzCertSpecs ∧
    lkRuntimeCertEnv.Sat lkContainersCertSpecs := by
  obtain ⟨h1, hCont⟩ := sat_append_split lkRuntimeCertEnv_sat
  obtain ⟨h2, hMpz⟩ := sat_append_split h1
  obtain ⟨h3, hObj⟩ := sat_append_split h2
  obtain ⟨hMh, hBn⟩ := sat_append_split h3
  exact ⟨hMh, hBn, hObj, hMpz, hCont⟩

private theorem env_has_bn {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : ⟨nm, as, bs, S, false⟩ ∈ lkBnCertSpecs) : lkRuntimeCertEnv.Has nm S :=
  has_of_sat_mem env_sat_all.2.1 h

private theorem env_has_obj {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : ⟨nm, as, bs, S, false⟩ ∈ lkLeanObjCertSpecs) : lkRuntimeCertEnv.Has nm S :=
  has_of_sat_mem env_sat_all.2.2.1 h

private theorem env_has_mpz {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : ⟨nm, as, bs, S, false⟩ ∈ lkMpzCertSpecs) : lkRuntimeCertEnv.Has nm S :=
  has_of_sat_mem env_sat_all.2.2.2.1 h

private theorem env_has_cont {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : ⟨nm, as, bs, S, false⟩ ∈ lkContainersCertSpecs) : lkRuntimeCertEnv.Has nm S :=
  has_of_sat_mem env_sat_all.2.2.2.2 h

local macro "mem_spec" : tactic =>
  `(tactic| (dsimp only [lkBnCertSpecs, lkLeanObjCertSpecs, lkMpzCertSpecs, lkContainersCertSpecs]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

public section

theorem lk_rt_init_sound :
    ∀ xs m Q X, lkRtInitSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_rt_init.body xs m Q X :=
  lk_rt_init_wp lkRuntimeCertEnv (has_c0_mheap_init env_sat_all.1.right)
theorem lk_rt_reserve_del_stack_sound :
    ∀ xs m Q X, lkRtReserveDelStackSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_rt_reserve_del_stack.body xs m Q X :=
  lk_rt_reserve_del_stack_wp lkRuntimeCertEnv (has_c0_mheap_realloc env_sat_all.1.right)
theorem lk_ctor_set_tag_sound :
    ∀ xs m Q X, lkCtorSetTagSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_ctor_set_tag.body xs m Q X :=
  lk_ctor_set_tag_wp lkRuntimeCertEnv
theorem lk_set_non_heap_header_sound :
    ∀ xs m Q X, lkSetNonHeapHeaderSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_set_non_heap_header.body xs m Q X :=
  lk_set_non_heap_header_wp lkRuntimeCertEnv
theorem lk_is_persistent_sound :
    ∀ xs m Q X, lkIsPersistentSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_is_persistent.body xs m Q X :=
  lk_is_persistent_wp lkRuntimeCertEnv
theorem lk_is_exclusive_sound :
    ∀ xs m Q X, lkIsExclusiveSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_is_exclusive.body xs m Q X :=
  lk_is_exclusive_wp lkRuntimeCertEnv
theorem lk_is_exclusive_obj_sound :
    ∀ xs m Q X, lkIsExclusiveObjSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_is_exclusive_obj.body xs m Q X :=
  lk_is_exclusive_obj_wp lkRuntimeCertEnv
theorem lk_is_shared_sound :
    ∀ xs m Q X, lkIsSharedSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_is_shared.body xs m Q X :=
  lk_is_shared_wp lkRuntimeCertEnv
theorem lk_is_mt_or_sticky_sound :
    ∀ xs m Q X, lkIsMtOrStickySpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_is_mt_or_sticky.body xs m Q X :=
  lk_is_mt_or_sticky_wp lkRuntimeCertEnv
theorem lk_inc_n_sound :
    ∀ xs m Q X, lkIncNSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_inc_n.body xs m Q X :=
  lk_inc_n_wp lkRuntimeCertEnv
theorem lk_inc_sound :
    ∀ xs m Q X, lkIncSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_inc.body xs m Q X :=
  lk_inc_wp lkRuntimeCertEnv (env_has_obj (by mem_spec))
theorem lk_dec_ref_inline_sound :
    ∀ xs m Q X, lkDecRefInlineSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_dec_ref_inline.body xs m Q X :=
  lk_dec_ref_inline_wp lkRuntimeCertEnv
private theorem env_has_drop_full :
    lkRuntimeCertEnv.Has "lk_drop_children" lkDropChildrenFullSpec :=
  fun xs m Q X h => env_has_obj (by mem_spec) xs m Q X (Or.inl h)
theorem lk_dec_sound :
    ∀ xs m Q X, lkDecSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_dec.body xs m Q X :=
  fun xs m Q X h => lk_dec_full_wp lkRuntimeCertEnv env_has_drop_full
    (has_c0_mheap_free env_sat_all.1.right) xs m Q X (Or.inl h)
theorem lk_dec_uncond_sound :
    ∀ xs m Q X, lkDecUncondSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_dec.body xs m Q X :=
  fun xs m Q X h => lk_dec_full_wp lkRuntimeCertEnv env_has_drop_full
    (has_c0_mheap_free env_sat_all.1.right) xs m Q X (Or.inr h)
theorem lk_inc_n_twoZone_sound (rt p n : BitVec 64)
    (H_heap : LkHeapMap) (H_persist : LkPersistMap) (F : Mem 64 → Prop)
    (m : Mem 64) (Q : Post []) (X : XPost)
    (hvalid : p = 0#64 ∨ isTaggedScalar p = true ∨ n = 0#64 ∨
      (∃ po, H_persist p = some po) ∨ (∃ eo, H_heap p = some eo))
    (hm : (LkTwoZoneInv rt H_heap H_persist ⋆ F) m)
    (hQ : ∀ m', (LkTwoZoneInv rt (H_heap.incAtN p n.toNat) H_persist ⋆ F) m' → Q () m') :
    Func.wp lkRuntimeCertEnv lk_inc_n.body (p, n, ()) m Q X :=
  lk_inc_n_twoZone_wp lkRuntimeCertEnv rt p n H_heap H_persist F m Q X hvalid hm hQ
theorem lk_alloc_ctor_sound :
    ∀ xs m Q X, lkAllocCtorSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_alloc_ctor.body xs m Q X :=
  lk_alloc_ctor_wp lkRuntimeCertEnv (has_c0_mheap_malloc env_sat_all.1.right)

theorem lk_finish_mpz_limbs_sound :
    ∀ xs m Q X, lkFinishMpzLimbsSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_finish_mpz_limbs.body xs m Q X :=
  lk_finish_mpz_limbs_wp lkRuntimeCertEnv (has_c0_mheap_malloc env_sat_all.1.right)
    (has_c0_mheap_free env_sat_all.1.right)
theorem lk_alloc_mpz_u64_sound :
    ∀ xs m Q X, lkAllocMpzU64Spec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_alloc_mpz_u64.body xs m Q X :=
  lk_alloc_mpz_u64_wp lkRuntimeCertEnv (has_c0_mheap_malloc env_sat_all.1.right)
    (has_c0_mheap_free env_sat_all.1.right)
theorem lk_nat_from_u64_sound :
    ∀ xs m Q X, lkNatFromU64Spec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_nat_from_u64.body xs m Q X :=
  lk_nat_from_u64_wp lkRuntimeCertEnv (env_has_mpz (by mem_spec))
theorem lk_nat_to_u64_sat_sound :
    ∀ xs m Q X, lkNatToU64SatSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_nat_to_u64_sat.body xs m Q X :=
  lk_nat_to_u64_sat_wp lkRuntimeCertEnv
theorem lk_nat_beq_sound :
    ∀ xs m Q X, lkNatBeqSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_nat_beq.body xs m Q X :=
  lk_nat_beq_wp lkRuntimeCertEnv
theorem lk_nat_ble_sound :
    ∀ xs m Q X, lkNatBleSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_nat_ble.body xs m Q X :=
  lk_nat_ble_wp lkRuntimeCertEnv
theorem lk_mpz_add_u64_sound :
    ∀ xs m Q X, lkMpzAddU64Spec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_mpz_add_u64.body xs m Q X :=
  lk_mpz_add_u64_wp lkRuntimeCertEnv (has_c0_mheap_malloc env_sat_all.1.right)
    (env_has_mpz (by mem_spec))
theorem lk_mpz_add_mpz_sound :
    ∀ xs m Q X, lkMpzAddMpzSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_mpz_add_mpz.body xs m Q X :=
  lk_mpz_add_mpz_wp lkRuntimeCertEnv (has_c0_mheap_malloc env_sat_all.1.right)
    (env_has_mpz (by mem_spec))
theorem lk_nat_succ_sound :
    ∀ xs m Q X, lkNatSuccSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_nat_succ.body xs m Q X :=
  lk_nat_succ_wp lkRuntimeCertEnv (env_has_mpz (by mem_spec)) (env_has_mpz (by mem_spec))
theorem lk_nat_add_sound :
    ∀ xs m Q X, lkNatAddSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_nat_add.body xs m Q X :=
  lk_nat_add_wp lkRuntimeCertEnv (env_has_mpz (by mem_spec)) (env_has_mpz (by mem_spec))
    (env_has_mpz (by mem_spec))

theorem lk_objref_copy_roundtrip_sound :
    ∀ xs m Q X, lkObjrefCopyRoundtripSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_objref_copy_roundtrip.body xs m Q X :=
  lk_objref_copy_roundtrip_wp lkRuntimeCertEnv (env_has_obj (by mem_spec))
    (env_has_obj (by mem_spec)) (env_has_cont (by mem_spec)) (env_has_cont (by mem_spec))
theorem lk_objref_nrvo_make_sound :
    ∀ xs m Q X, lkObjrefNrvoMakeSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_objref_nrvo_make.body xs m Q X :=
  lk_objref_nrvo_make_wp lkRuntimeCertEnv (env_has_obj (by mem_spec)) (env_has_cont (by mem_spec))
private theorem env_has_dec : lkRuntimeCertEnv.Has "lk_dec" lkDecSpec :=
  fun xs m Q X h => env_has_obj (by mem_spec) xs m Q X (Or.inl (Or.inl h))
private theorem env_has_dec_ext : lkRuntimeCertEnv.Has "lk_dec" lkDecExtSpec :=
  fun xs m Q X h => env_has_obj (by mem_spec) xs m Q X (Or.inr h)
private theorem env_has_rb_mk : lkRuntimeCertEnv.Has "lk_rb_mk_node" lkRbMkNodeSpec :=
  fun xs m Q X h => env_has_cont (by mem_spec) xs m Q X (Or.inl h)
private theorem env_has_rb_mk_ext : lkRuntimeCertEnv.Has "lk_rb_mk_node" lkRbMkNodeExtSpec :=
  fun xs m Q X h => env_has_cont (by mem_spec) xs m Q X (Or.inr h)

theorem lk_scoped_objref_outlive_sound :
    ∀ xs m Q X, lkScopedObjrefOutliveSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_scoped_objref_outlive.body xs m Q X :=
  lk_scoped_objref_outlive_wp lkRuntimeCertEnv (env_has_obj (by mem_spec)) env_has_dec
theorem lk_buf8_init_sound :
    ∀ xs m Q X, lkBuf8InitSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_buf8_init.body xs m Q X :=
  lk_buf8_init_wp lkRuntimeCertEnv
theorem lk_buf8_push_sound :
    ∀ xs m Q X, lkBuf8PushSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_buf8_push.body xs m Q X :=
  lk_buf8_push_wp lkRuntimeCertEnv (has_c0_mheap_malloc env_sat_all.1.right)
    (has_c0_mheap_free env_sat_all.1.right)
theorem lk_buf8_destroy_sound :
    ∀ xs m Q X, lkBuf8DestroySpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_buf8_destroy.body xs m Q X :=
  lk_buf8_destroy_wp lkRuntimeCertEnv (has_c0_mheap_free env_sat_all.1.right)
theorem lk_rb_empty_sound :
    ∀ xs m Q X, lkRbEmptySpec xs m Q X → Func.wp lkRuntimeCertEnv lk_rb_empty.body xs m Q X :=
  lk_rb_empty_wp lkRuntimeCertEnv
theorem lk_rb_is_empty_sound :
    ∀ xs m Q X, lkRbIsEmptySpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_rb_is_empty.body xs m Q X :=
  lk_rb_is_empty_wp lkRuntimeCertEnv
theorem lk_rb_mk_node_sound :
    ∀ xs m Q X, lkRbMkNodeSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_rb_mk_node.body xs m Q X :=
  lk_rb_mk_node_wp lkRuntimeCertEnv (env_has_obj (by mem_spec)) env_has_dec
    (env_has_obj (by mem_spec)) (env_has_obj (by mem_spec))
theorem lk_rb_find_or_sound :
    ∀ xs m Q X, lkRbFindOrSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_rb_find_or.body xs m Q X :=
  lk_rb_find_or_wp lkRuntimeCertEnv (env_has_obj (by mem_spec)) (env_has_obj (by mem_spec))
theorem lk_rb_contains_sound :
    ∀ xs m Q X, lkRbContainsSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_rb_contains.body xs m Q X :=
  lk_rb_contains_wp lkRuntimeCertEnv (env_has_obj (by mem_spec)) (env_has_obj (by mem_spec))
theorem lk_rb_find_sound :
    ∀ xs m Q X, lkRbFindSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_rb_find.body xs m Q X :=
  lk_rb_find_wp lkRuntimeCertEnv (env_has_obj (by mem_spec)) (env_has_obj (by mem_spec))
theorem lk_rcache16_init_sound :
    ∀ xs m Q X, lkRcache16InitSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_rcache16_init.body xs m Q X :=
  lk_rcache16_init_wp lkRuntimeCertEnv
theorem lk_rcache16_lookup_sound :
    ∀ xs m Q X, lkRcache16LookupSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_rcache16_lookup.body xs m Q X :=
  lk_rcache16_lookup_wp lkRuntimeCertEnv (env_has_cont (by mem_spec))
theorem lk_hash_pair_sound :
    ∀ xs m Q X, lkHashPairSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_hash_pair.body xs m Q X :=
  lk_hash_pair_wp lkRuntimeCertEnv (env_has_cont (by mem_spec))
theorem lk_hmap_find_sound :
    ∀ xs m Q X, lkHmapFindSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_hmap_find.body xs m Q X :=
  lk_hmap_find_wp lkRuntimeCertEnv (env_has_cont (by mem_spec))
theorem lk_hmap_get_or_sound :
    ∀ xs m Q X, lkHmapGetOrSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_hmap_get_or.body xs m Q X :=
  lk_hmap_get_or_wp lkRuntimeCertEnv (env_has_cont (by mem_spec))
theorem lk_hmap_erase_sound :
    ∀ xs m Q X, lkHmapEraseSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_hmap_erase.body xs m Q X :=
  lk_hmap_erase_wp lkRuntimeCertEnv (env_has_cont (by mem_spec))
theorem lk_pset_clear_sound :
    ∀ xs m Q X, lkPsetClearSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_pset_clear.body xs m Q X :=
  lk_pset_clear_wp lkRuntimeCertEnv
theorem lk_pset_contains_sound :
    ∀ xs m Q X, lkPsetContainsSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_pset_contains.body xs m Q X :=
  lk_pset_contains_wp lkRuntimeCertEnv (env_has_cont (by mem_spec))
theorem lk_rcache16_insert_sound :
    ∀ xs m Q X, lkRcache16InsertSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_rcache16_insert.body xs m Q X :=
  lk_rcache16_insert_wp lkRuntimeCertEnv (env_has_cont (by mem_spec)) (env_has_obj (by mem_spec))
    env_has_dec
theorem lk_rcache16_clear_sound :
    ∀ xs m Q X, lkRcache16ClearSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_rcache16_clear.body xs m Q X :=
  lk_rcache16_clear_wp lkRuntimeCertEnv env_has_dec

/-! ## 3. Concrete `Mem 64` Non-Vacuity Witnesses (`XPost := False`, `<= std3`) -/

/-- Non-vacuity witness (`XPost := False`, `<= std3`):
Starting from a concrete `16`-byte `Mem 64` slab holding a persistent object header (`0x1000#64`)
and an exclusive ST object header (`0x1008#64`):
1. `lk_set_non_heap_header(0x1000, 8, 7, 0)` writes `m_rc = 0` (`lk_is_persistent = 1`),
2. `lk_inc(0x1000)` is an exact no-op on persistent `m_rc = 0`,
3. `lk_inc_n(0x1008, 0x7FFFFFFF)` overflows ST `m_rc = 1` and freezes at `LK_RC_STUCK_ST =
   0x80010000u` (`lk_is_mt_or_sticky = 1`, `lk_is_persistent = 0`, never wrapping to `0`!),
4. `lk_objref_copy_roundtrip(0x1000)` restores the exact persistent header with `0` RC drift. -/
theorem nv_lk_rc_bands_and_persist_noop :
    let pPers : BitVec 64 := 0x1000#64
    let pSt : BitVec 64 := 0x1008#64
    let hSt0 : LeanObjHdr := { rc := 1#32, csSz := 16#16, other := 0#8, tag := 5#8 }
    let m0 : Mem 64 := (Int.toBytes 8 (0 : Int) ++ Int.toBytes 8 hSt0.toWord.toInt).At pPers
    Func.wp lkRuntimeCertEnv lk_set_non_heap_header.body (pPers, 8#32, 7#32, 0#32, ()) m0
      (fun () m1 =>
        Func.wp lkRuntimeCertEnv lk_inc.body (pPers, ()) m1
          (fun () m2 =>
            Func.wp lkRuntimeCertEnv lk_is_persistent.body (pPers, ()) m2
              (fun (ip, ()) m3 =>
                ip = 1#32 ∧
                Func.wp lkRuntimeCertEnv lk_inc_n.body (pSt, 0x7FFFFFFF#64, ()) m3
                  (fun () m4 =>
                    Func.wp lkRuntimeCertEnv lk_is_mt_or_sticky.body (pSt, ()) m4
                      (fun (st, ()) m5 =>
                        st = 1#32 ∧
                        Func.wp lkRuntimeCertEnv lk_is_persistent.body (pSt, ()) m5
                          (fun (stP, ()) m6 =>
                            stP = 0#32 ∧
                            Func.wp lkRuntimeCertEnv lk_objref_copy_roundtrip.body (pPers, ()) m6
                              (fun (ret, ()) m7 =>
                                ret = pPers ∧
                                (LeanObjHdr.bytesRep.atPtr pPers (lkMkPersistHdr 8 7 0) ⋆
                                 LeanObjHdr.bytesRep.atPtr pSt { hSt0 with rc := lkRcStuckSt }) m7)
                              (fun _ _ _ _ => False))
                          (fun _ _ _ _ => False))
                      (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  dsimp only
  let pPers : BitVec 64 := 0x1000#64
  let pSt : BitVec 64 := 0x1008#64
  let hSt0 : LeanObjHdr := { rc := 1#32, csSz := 16#16, other := 0#8, tag := 5#8 }
  let hPers : LeanObjHdr := lkMkPersistHdr 8 7 0
  let hStuck : LeanObjHdr := { hSt0 with rc := lkRcStuckSt }
  let m0 : Mem 64 := (Int.toBytes 8 (0 : Int) ++ Int.toBytes 8 hSt0.toWord.toInt).At pPers
  have hm0 : (cell64 pPers 0#64 ⋆ LeanObjHdr.bytesRep.atPtr pSt hSt0) m0 := by
    have h1 : Eq ((Int.toBytes 8 (0 : Int) ++ Int.toBytes 8 hSt0.toWord.toInt).At pPers) m0 := rfl
    rw [eq_append_At pPers _ _ (by simp [Int.toBytes_length]), Int.toBytes_length] at h1
    exact h1
  have hPersN : ¬ (pPers = 0#64 ∨ isTaggedScalar pPers = true) := by decide
  have hStN : ¬ (pSt = 0#64 ∨ isTaggedScalar pSt = true ∨ (0x7FFFFFFF#64 : BitVec 64) = 0#64) := by
    decide
  have hStN2 : ¬ (pSt = 0#64 ∨ isTaggedScalar pSt = true) := by decide
  apply lk_set_non_heap_header_sound
  refine ⟨0#64, LeanObjHdr.bytesRep.atPtr pSt hSt0, hm0, fun m1 hm1 => ?_⟩
  apply lk_inc_sound; dsimp only [lkIncSpec]; rw [ite_eq_right hPersN]
  refine ⟨hPers, LeanObjHdr.bytesRep.atPtr pSt hSt0, hm1, fun m2 hm2 => ?_⟩
  rw [lkIncRcN_persistent_noop hPers 1 rfl] at hm2
  apply lk_is_persistent_sound; dsimp only [lkIsPersistentSpec]; rw [ite_eq_right hPersN]
  refine ⟨hPers, LeanObjHdr.bytesRep.atPtr pSt hSt0, hm2, ?_⟩
  rw [ite_eq_left (by decide : lkRcIsPersistent hPers.rc = true)]; refine ⟨rfl, ?_⟩
  apply lk_inc_n_sound; dsimp only [lkIncNSpec]; rw [ite_eq_right hStN]
  refine ⟨hSt0, LeanObjHdr.bytesRep.atPtr pPers hPers,
    sep_cast hm2 (by dsimp only [pPers, pSt]; ac_rfl), fun m4 hm4 => ?_⟩
  rw [show lkIncRcN hSt0 (0x7FFFFFFF#64 : BitVec 64).toNat = hStuck by decide] at hm4
  apply lk_is_mt_or_sticky_sound; dsimp only [lkIsMtOrStickySpec]; rw [ite_eq_right hStN2]
  refine ⟨hStuck, LeanObjHdr.bytesRep.atPtr pPers hPers, hm4, ?_⟩
  rw [ite_eq_left (by decide : lkRcIsMtOrSticky hStuck.rc = true)]; refine ⟨rfl, ?_⟩
  apply lk_is_persistent_sound; dsimp only [lkIsPersistentSpec]; rw [ite_eq_right hStN2]
  refine ⟨hStuck, LeanObjHdr.bytesRep.atPtr pPers hPers, hm4, ?_⟩
  rw [ite_eq_right (by decide : lkRcIsPersistent hStuck.rc ≠ true)]; refine ⟨rfl, ?_⟩
  apply lk_objref_copy_roundtrip_sound; dsimp only [lkObjrefCopyRoundtripSpec]
  rw [ite_eq_right hPersN]
  refine ⟨hPers, LeanObjHdr.bytesRep.atPtr pSt hStuck, Or.inl rfl,
    sep_cast hm4 (by dsimp only [pPers, pSt]; ac_rfl), fun m7 hm7 => ⟨rfl, hm7⟩⟩

/-- Non-vacuity witness (`XPost := False`, `<= std3`):
Verifies the exact upstream `LK_MAX_SMALL_NAT = 2^63 - 1` inline scalar threshold (`lk_nat_from_u64`
returns `lkBox 0x7FFFFFFFFFFFFFFF` without allocating, `lk_nat_to_u64_sat` recovers it verbatim)
and `lk_rb_empty` / `lk_rb_is_empty` on empty `Mem 64`. -/
theorem nv_lk_mpz_boundary_and_rb_empty :
    Func.wp lkRuntimeCertEnv lk_nat_from_u64.body (0x1000#64, lkMaxSmallNatBv, ()) ∅
      (fun (o, ()) m1 => o = lkBox lkMaxSmallNatBv ∧
        Func.wp lkRuntimeCertEnv lk_nat_to_u64_sat.body (o, ()) m1
          (fun (u, ()) m2 => u = lkMaxSmallNatBv ∧
            Func.wp lkRuntimeCertEnv lk_rb_empty.body () m2
              (fun (t, ()) m3 => t = 1#64 ∧
                Func.wp lkRuntimeCertEnv lk_rb_is_empty.body (t, ()) m3
                  (fun (e, ()) _ => e = 1#32) (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  apply lk_nat_from_u64_sound; dsimp only [lkNatFromU64Spec]
  rw [ite_eq_left (by decide : lkMaxSmallNatBv.toNat ≤ lkMaxSmallNat)]; refine ⟨rfl, ?_⟩
  apply lk_nat_to_u64_sat_sound; dsimp only [lkNatToU64SatSpec]
  rw [ite_eq_left (by decide : isTaggedScalar (lkBox lkMaxSmallNatBv) = true),
    show lkUnbox (lkBox lkMaxSmallNatBv) = lkMaxSmallNatBv by decide]; refine ⟨rfl, ?_⟩
  apply lk_rb_empty_sound; dsimp only [lkRbEmptySpec]; refine ⟨rfl, ?_⟩
  apply lk_rb_is_empty_sound; dsimp only [lkRbIsEmptySpec]; simp only [true_or, ↓reduceIte]

/-- Non-vacuity witness (`XPost := False`, `<= std3`, closes `P0-2`):
Starting from a concrete `8`-byte `Mem 64` holding an active MT object header (`m_rc = -1 =
0xFFFFFFFF` in `[0xA0000001, 0xFFFFFFFF]`):
1. `lk_inc(0x2000)` transitions `0xFFFFFFFF -> 0xFFFFFFFE` (`-2`, active MT increment),
2. `lk_is_mt_or_sticky` returns `1` while `lk_is_persistent` returns `0`,
3. `lk_dec_ref_inline(0x2000)` transitions `0xFFFFFFFE -> 0xFFFFFFFF` (`-1`, exact MT roundtrip). -/
theorem nv_lk_mt_active_rc_roundtrip :
    let pMt : BitVec 64 := 0x2000#64
    let hMt0 : LeanObjHdr := { rc := 0xFFFFFFFF#32, csSz := 16#16, other := 0#8, tag := 5#8 }
    let m0 : Mem 64 := (Int.toBytes 8 hMt0.toWord.toInt).At pMt
    Func.wp lkRuntimeCertEnv lk_inc.body (pMt, ()) m0
      (fun () m1 =>
        Func.wp lkRuntimeCertEnv lk_is_mt_or_sticky.body (pMt, ()) m1
          (fun (mt, ()) m2 =>
            mt = 1#32 ∧
            Func.wp lkRuntimeCertEnv lk_is_persistent.body (pMt, ()) m2
              (fun (ip, ()) m3 =>
                ip = 0#32 ∧
                Func.wp lkRuntimeCertEnv lk_dec_ref_inline.body (pMt, ()) m3
                  (fun () m4 => LeanObjHdr.bytesRep.atPtr pMt hMt0 m4)
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  dsimp only
  let pMt : BitVec 64 := 0x2000#64
  let hMt0 : LeanObjHdr := { rc := 0xFFFFFFFF#32, csSz := 16#16, other := 0#8, tag := 5#8 }
  let hMt1 : LeanObjHdr := { rc := 0xFFFFFFFE#32, csSz := 16#16, other := 0#8, tag := 5#8 }
  let m0 : Mem 64 := (Int.toBytes 8 hMt0.toWord.toInt).At pMt
  have hm0 : (LeanObjHdr.bytesRep.atPtr pMt hMt0 ⋆ emp) m0 := by rw [sep_emp]; exact rfl
  have hNs : ¬ (pMt = 0#64 ∨ isTaggedScalar pMt = true) := by decide
  apply lk_inc_sound; dsimp only [lkIncSpec]; rw [ite_eq_right hNs]
  refine ⟨hMt0, emp, hm0, fun m1 hm1 => ?_⟩
  rw [show lkIncRcN hMt0 1 = hMt1 by decide] at hm1
  apply lk_is_mt_or_sticky_sound; dsimp only [lkIsMtOrStickySpec]; rw [ite_eq_right hNs]
  refine ⟨hMt1, emp, hm1, ?_⟩
  rw [ite_eq_left (by decide : lkRcIsMtOrSticky hMt1.rc = true)]; refine ⟨rfl, ?_⟩
  apply lk_is_persistent_sound; dsimp only [lkIsPersistentSpec]; rw [ite_eq_right hNs]
  refine ⟨hMt1, emp, hm1, ?_⟩
  rw [ite_eq_right (by decide : lkRcIsPersistent hMt1.rc ≠ true)]; refine ⟨rfl, ?_⟩
  apply lk_dec_ref_inline_sound; dsimp only [lkDecRefInlineSpec]; rw [ite_eq_right hNs]
  refine ⟨hMt1, emp, by decide, hm1, fun m4 hm4 => ?_⟩
  rw [show lkDecRc1 hMt1 = hMt0 by decide, sep_emp] at hm4; exact hm4

end

/-! ## 4. Shared Arch-Free Native `QbeUnit`s Derived From `lkRuntimeCertMod_moduleOk` (`P1-9`) -/

public section

/-- Environment extending `lkRuntimeCertEnv` with a single native entry driver `name`. -/
@[expose] def lkDriverEnv (name : Sym) (as rs : List Ty) (drvSpec : Spec as rs) : Env :=
  Env.override [name] (Env.ofTable [⟨name, as, rs, drvSpec, false⟩]) lkRuntimeCertEnv

lk_c0! lk2aNatDrv "
#include \"c0_growable_alloc.h\"
#include \"lk_lean_obj.h\"
#include \"lk_hash_map.h\"

extern void lk_rt_init(LkRuntime *rt);
extern void lk_set_non_heap_header(u64 o, u32 sz, u32 tag, u32 other);
extern u32 lk_is_persistent(u64 o); extern u32 lk_is_exclusive(u64 o);
extern u32 lk_is_exclusive_obj(u64 o); extern u32 lk_is_shared(u64 o);
extern u32 lk_is_mt_or_sticky(u64 o); extern u32 lk_sarray_elem_size(u64 o);
extern void lk_inc_n(u64 o, u64 n); extern void lk_inc(u64 o);
extern void lk_dec_ref_inline(u64 o);
extern u64 lk_box(u64 n);
extern u64 lk_nat_to_u64_sat(u64 o);
extern u64 lk_nat_beq(void *pool, u64 a, u64 b);
extern u64 lk_nat_ble(void *pool, u64 a, u64 b);
extern u64 lk_rb_empty(void); extern u32 lk_rb_is_empty(u64 t);
extern u64 lk_rcache16_slot(u64 key); extern void lk_rcache16_init(LkReplaceCache16 *c);
extern u64 lk_rcache16_lookup(LkReplaceCache16 *c, u64 key);

u64 lk2a_rc_bands_native(u64 arena) {
  LkRuntime *rt = (LkRuntime *)arena;
  u64 obj = arena + 1632ULL + (arena & 1ULL);
  u64 pers = arena + 1648ULL + (arena & 1ULL);
  u64 sa = arena + 1664ULL + (arena & 1ULL);
  u64 mt = arena + 1680ULL + (arena & 1ULL);
  lk_rt_init(rt);
  *(u64 *)obj = 1ULL | (16ULL << 32ULL) | (5ULL << 56ULL);
  lk_set_non_heap_header(pers, 8u, 7u, 0u);
  *(u64 *)sa = 1ULL | (24ULL << 32ULL) | (132ULL << 48ULL) | (248ULL << 56ULL);
  *(u64 *)mt = 0xFFFFFFFFULL | (16ULL << 32ULL) | (5ULL << 56ULL);
  u64 e0 = (u64)lk_is_exclusive(obj); lk_inc(obj);
  u64 sh1 = (u64)lk_is_shared(obj); u64 e1 = (u64)lk_is_exclusive(obj);
  lk_dec_ref_inline(obj); u64 e2 = (u64)lk_is_exclusive(obj);
  lk_inc_n(obj, 0x7FFFFFFFULL);
  u64 st1 = (u64)lk_is_mt_or_sticky(obj); u64 p1 = (u64)lk_is_persistent(obj);
  lk_inc(obj); lk_dec_ref_inline(obj); u64 st2 = (u64)lk_is_mt_or_sticky(obj);
  u64 p0 = (u64)lk_is_persistent(pers); lk_inc(pers); lk_dec_ref_inline(pers);
  u64 p2 = (u64)lk_is_persistent(pers);
  u64 sc = (42ULL << 1ULL) | 1ULL;
  u64 exSc = (u64)lk_is_exclusive(sc); u64 exObjSc = (u64)lk_is_exclusive_obj(sc);
  u64 esz = (u64)lk_sarray_elem_size(sa);
  lk_inc(mt); u64 mt1 = (u64)(((*(u64 *)mt) & 0xFFFFFFFFULL) == 0xFFFFFFFEULL);
  lk_dec_ref_inline(mt); u64 mt2 = (u64)(((*(u64 *)mt) & 0xFFFFFFFFULL) == 0xFFFFFFFFULL);
  return e0 | (sh1 << 1ULL) | (e1 << 2ULL) | (e2 << 3ULL) |
         (st1 << 4ULL) | (p1 << 5ULL) | (st2 << 6ULL) | (p0 << 7ULL) |
         (p2 << 8ULL) | (exSc << 9ULL) | (exObjSc << 10ULL) | (esz << 12ULL) |
         (mt1 << 16ULL) | (mt2 << 17ULL);
}

u64 lk2a_bridge_cont_native(u64 arena) {
  void *pool = (void *)0;
  u64 o = lk_box(0x7FFFFFFFFFFFFFFFULL);
  if (lk_nat_to_u64_sat(o) != 0x7FFFFFFFFFFFFFFFULL) { return 0ULL; }
  u64 mp2 = arena + 32ULL + (arena & 1ULL);
  u64 *limbs2 = (u64 *)(arena + 64ULL);
  *(u64 *)mp2 = 1ULL | (24ULL << 32ULL) | (250ULL << 56ULL);
  ((LkMpz *)mp2)->mp_alloc = 2;
  ((LkMpz *)mp2)->mp_size = 2;
  ((LkMpz *)mp2)->mp_d = limbs2;
  *(u64 *)(arena + 64ULL) = 7ULL;
  *(u64 *)(arena + 72ULL) = 1ULL;
  u64 mp = arena + 176ULL + (arena & 1ULL);
  u64 *limbs = (u64 *)(arena + 208ULL);
  *(u64 *)mp = 1ULL | (24ULL << 32ULL) | (250ULL << 56ULL);
  ((LkMpz *)mp)->mp_alloc = 1;
  ((LkMpz *)mp)->mp_size = 1;
  ((LkMpz *)mp)->mp_d = limbs;
  *(u64 *)(arena + 208ULL) = 0x8000000000000000ULL;
  if (lk_nat_beq(pool, mp, mp) != 1ULL) { return 0ULL; }
  if (lk_nat_ble(pool, o, mp) != 1ULL) { return 0ULL; }
  if (lk_nat_ble(pool, mp, o) != 0ULL) { return 0ULL; }
  if (lk_nat_to_u64_sat(mp) != 0x8000000000000000ULL) { return 0ULL; }
  if (lk_nat_to_u64_sat(mp2) != 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  if (lk_nat_beq(pool, mp, mp2) != 0ULL) { return 0ULL; }
  if (lk_nat_ble(pool, mp, mp2) != 1ULL) { return 0ULL; }
  u64 t = lk_rb_empty();
  u64 emp = (u64)lk_rb_is_empty(t);
  LkReplaceCache16 *rc = (LkReplaceCache16 *)(arena + 256ULL);
  lk_rcache16_init(rc);
  u64 miss = lk_rcache16_lookup(rc, 42ULL);
  u64 s = lk_rcache16_slot(42ULL);
  rc->keys[s] = 42ULL;
  rc->vals[s] = 99ULL;
  u64 hit = lk_rcache16_lookup(rc, 42ULL);
  if (miss != 0ULL) { return 0ULL; }
  return (emp << 8ULL) | hit;
}
"

/-- `12`-fn certified runtime subset for the native RC-bands driver. -/
@[expose] def lk2aRcSubFns : List Fn :=
  [ c0_mheap_init, lk_rt_init, lk_set_non_heap_header, lk_is_persistent, lk_is_exclusive
  , lk_is_exclusive_obj, lk_is_shared, lk_is_mt_or_sticky, lk_inc_n, lk_inc
  , lk_dec_ref_inline, lk_sarray_elem_size ]
/-- `13`-fn closed native module for all 5 RC bands (incl. active MT) & `LkSArray` mask. -/
@[expose] def lk2aRcNativeMod : LeanQbe.T.Module :=
  { fns := lk2aRcSubFns ++ [lk2a_rc_bands_native], externs := [], exits := [] }
/-- `10`-fn certified runtime subset for the direct-limb `LkMpz` & containers native driver. -/
@[expose] def lk2aBridgeSubFns : List Fn :=
  [ lk_box, lk_nat_to_u64_sat, lk_nat_beq, lk_nat_ble, lk_rb_empty, lk_rb_is_empty
  , lk_hash_u64, lk_rcache16_slot, lk_rcache16_init, lk_rcache16_lookup ]
/-- `11`-fn closed native module for `2^63-1`/`2^63`/`2^64+7` direct-limb `LkMpz`, aliasing
`beq`/`ble` (`pool = NULL`), `RbMap`, & `LkReplaceCache16`. -/
@[expose] def lk2aBridgeNativeMod : LeanQbe.T.Module :=
  { fns := lk2aBridgeSubFns ++ [lk2a_bridge_cont_native], externs := [], exits := [] }
/-- Expected bitmask from `lk2a_rc_bands_native` (bits `0..15` = `0x45DB`, bits `16..17` = MT). -/
@[expose] def lk2aRcExpected : BitVec 64 := 0x345DB#64
/-- Expected bitmask from `lk2a_bridge_cont_native` (`(1 << 8) | 99 = 0x163`). -/
@[expose] def lk2aBridgeExpected : BitVec 64 := 0x163#64
@[expose] def rcDrvSpec : Spec [i64] [i64] := fun (arena, ()) m Q _ =>
  ∃ R : Mem 64 → Prop,
    arena.toNat + 2080 < 2 ^ 64 ∧ (region arena 2080 ⋆ R) m ∧ ∀ m', Q (lk2aRcExpected, ()) m'
@[expose] def bridgeDrvSpec : Spec [i64] [i64] := fun (arena, ()) m Q _ =>
  ∃ R : Mem 64 → Prop,
    arena.toNat + 512 < 2 ^ 64 ∧ (region arena 512 ⋆ R) m ∧ ∀ m', Q (lk2aBridgeExpected, ()) m'
abbrev lk2aRcNativeEnv : Env := lkDriverEnv "lk2a_rc_bands_native" [i64] [i64] rcDrvSpec
abbrev lk2aBridgeNativeEnv : Env := lkDriverEnv "lk2a_bridge_cont_native" [i64] [i64] bridgeDrvSpec

end

#guard lk2aRcNativeMod.fns.length == 13
#guard lk2aRcNativeMod.checkAcyclic == true
#guard lk2aBridgeNativeMod.fns.length == 11
#guard lk2aBridgeNativeMod.checkAcyclic == true

private theorem moduleOk_of_lkRuntimeCert_subset_drv {subFns : List Fn} {drv : Fn}
    {drvSpec : Spec drv.as drv.rs}
    (hcheck : ({ fns := subFns ++ [drv], externs := [], exits := [] } :
      LeanQbe.T.Module).checkAcyclic = true)
    (hsub : ∀ f ∈ subFns, f ∈ lkRuntimeCertMod.fns)
    (hdrvFresh : drv.name ∉ lkRuntimeCertMod.fns.map Fn.name)
    (hdrvWf : drv.Wf)
    (hdrvWp : ∀ xs m Q X, drvSpec xs m Q X →
      Func.wp (lkDriverEnv drv.name drv.as drv.rs drvSpec) drv.body xs m Q X) :
    ModuleOk (lkDriverEnv drv.name drv.as drv.rs drvSpec)
      { fns := subFns ++ [drv], externs := [], exits := [] } := by
  refine Module.moduleOk_of_checkAcyclic hcheck ?_ ?_
  · intro fn hfn
    rcases List.mem_append.mp hfn with hs | hd
    · obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (hsub fn hs)
      exact (lkRuntimeCertMod_moduleOk.fnsOk pre fn post hsplit).1
    · rw [List.mem_singleton.mp hd]; exact hdrvWf
  · intro fn hfn xs m Q X hspec
    rcases List.mem_append.mp hfn with hs | hd
    · have hmem := hsub fn hs
      obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmem
      have ⟨hwf, hcalls, hwp⟩ := lkRuntimeCertMod_moduleOk.fnsOk pre fn post hsplit
      have hne : fn.name ∉ [drv.name] := by
        intro h; exact hdrvFresh (List.mem_map.mpr ⟨fn, hmem, List.mem_singleton.mp h⟩)
      have hspec0 : lkRuntimeCertEnv fn.name fn.as fn.rs xs m Q X :=
        (Env.override_neg hne).mp hspec
      refine wp_env_agree_of_callsOk
        (hwf Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
        hcalls ?_ m (hwp xs m Q X hspec0)
      intro f as bs hsig xs' m' Q' X' hg
      have hf_mem : f ∈ lkRuntimeCertMod.fns.map Fn.name := by
        simp only [lkRuntimeCertMod, List.map_nil, List.append_nil] at hsig
        rw [hsplit, List.map_append]
        rcases List.mem_map.mp hsig with ⟨g, hgPre, hgeq⟩
        exact List.mem_append_left _ (List.mem_map.mpr ⟨g, hgPre, congrArg Prod.fst hgeq⟩)
      have hf_ne : f ∉ [drv.name] := by
        intro h; rw [List.mem_singleton.mp h] at hf_mem; exact hdrvFresh hf_mem
      exact (Env.override_neg hf_ne).mpr hg
    · have hfnEq := List.mem_singleton.mp hd; subst hfnEq
      have hspec' := (Env.override_pos List.mem_cons_self).mp hspec
      rcases hspec' with ⟨_, h1⟩ | ⟨hne, _⟩
      · exact hdrvWp xs m Q X h1
      · exact absurd ⟨rfl, rfl, rfl⟩ hne

private theorem lkDriverEnv_has_rt {dnm : Sym} {das drs : List Ty} {drvSpec : Spec das drs}
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hne : nm ≠ dnm) (hmem : ⟨nm, as, bs, S, false⟩ ∈ lkRuntimeCertSpecs) :
    (lkDriverEnv dnm das drs drvSpec).Has nm S :=
  fun xs m Q X h =>
    (Env.override_neg (by simp [hne])).mpr (has_of_sat_mem lkRuntimeCertEnv_sat hmem xs m Q X h)

private theorem region_split_at' {a : BitVec 64} {n1 n2 : Nat} (hfit : n1 + n2 ≤ 2 ^ 64) :
    region a (n1 + n2) = (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) :=
  (region_merge_eq rfl hfit).symm

private theorem region_to_mheapSlot (mh : BitVec 64) {m : Mem 64}
    (hm : region mh 1552 m) : mheapSlot mh m := by
  rw [show (1552 : Nat) = 8 + (8 + (512 + (512 + 512))) from rfl,
    region_split_at' (by decide), region_split_at' (by decide),
    region_split_at' (by decide), region_split_at' (by decide),
    show mh + 8#64 + 8#64 = mh + 16#64 by bv_omega,
    show mh + 16#64 + 512#64 = mh + 528#64 by bv_omega,
    show mh + 528#64 + 512#64 = mh + 1040#64 by bv_omega] at hm
  rcases sep_iff.mp hm with ⟨m1, m2345, hu1, hd1, hm1, hm2345⟩
  rcases sep_iff.mp hm2345 with ⟨m2, m345, hu2, hd2, hm2, hm345⟩
  rcases sep_iff.mp hm345 with ⟨m3, m45, hu3, hd3, hm3, hm45⟩
  rcases sep_iff.mp hm45 with ⟨m4, m5, hu4, hd4, hm4, hm5⟩
  obtain ⟨nr, hnr⟩ := region_to_cell_bits (b := 8) hm1
  obtain ⟨act, hact⟩ := region_to_cell_bits (b := 8) hm2
  obtain ⟨hs, hhs, hmh⟩ := region_to_array64 64 (by decide) hm3
  obtain ⟨bs, hbs, hmb⟩ := region_to_array64 64 (by decide) hm4
  obtain ⟨es, hes, hme⟩ := region_to_array64 64 (by decide) hm5
  exact ⟨nr, act, hs, bs, es, hhs, hbs, hes, sep_cast (sep_iff.mpr ⟨m1, m2345, hu1, hd1, hnr,
    sep_iff.mpr ⟨m2, m345, hu2, hd2, hact, sep_iff.mpr ⟨m3, m45, hu3, hd3, hmh,
      sep_iff.mpr ⟨m4, m5, hu4, hd4, hmb, hme⟩⟩⟩⟩) (by ac_rfl)⟩

private theorem region_to_lkRtSlot (rt : BitVec 64) {m : Mem 64}
    (hm : region rt 1600 m) : lkRtSlot rt m := by
  rw [show (1600 : Nat) = 1552 + 48 from rfl, region_split_at' (by decide)] at hm
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hm1, hm2⟩
  obtain ⟨xs, hlen, harr⟩ := region_to_array64 6 (by decide) hm2
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [array64, sep_emp] at harr
  rw [show rt + 1552#64 + (8 : BitVec 64) = rt + 1560#64 by bv_omega,
    show rt + 1560#64 + (8 : BitVec 64) = rt + 1568#64 by bv_omega,
    show rt + 1568#64 + (8 : BitVec 64) = rt + 1576#64 by bv_omega,
    show rt + 1576#64 + (8 : BitVec 64) = rt + 1584#64 by bv_omega,
    show rt + 1584#64 + (8 : BitVec 64) = rt + 1592#64 by bv_omega] at harr
  exact ⟨x0, x1, x2, x3, x4, x5,
    sep_cast (sep_iff.mpr ⟨m1, m2, hu, hd, region_to_mheapSlot rt hm1, harr⟩) (by ac_rfl)⟩

private theorem align_region_even (arena off : BitVec 64) (sz : Nat) (hsz : sz + 1 ≤ 2 ^ 64)
    {m : Mem 64} (h : region (arena + off) (sz + 1) m) :
    (region (arena + off + (arena &&& 1#64)) sz ⋆
     region (if (arena &&& 1#64) = 0#64
             then arena + off + BitVec.ofNat 64 sz else arena + off) 1) m := by
  have hlt : (arena &&& 1#64).toNat < 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; omega
  rcases (by omega : (arena &&& 1#64).toNat = 0 ∨ (arena &&& 1#64).toNat = 1) with h0 | h1
  · have hb : (arena &&& 1#64) = 0#64 := BitVec.eq_of_toNat_eq h0
    rw [ite_eq_left hb, hb, BitVec.add_zero]
    rw [region_split_at' hsz] at h; exact h
  · have hb : (arena &&& 1#64) = 1#64 := BitVec.eq_of_toNat_eq h1
    rw [ite_eq_right (by rw [hb]; decide), hb]
    rw [show sz + 1 = 1 + sz from Nat.add_comm _ _, region_split_at' (by omega)] at h
    exact sep_cast h (by ac_rfl)

private theorem align_cell9 (arena off : BitVec 64) {m : Mem 64}
    (h9 : region (arena + off) 9 m) :
    ∃ w : BitVec 64,
      (cell64 (arena + off + (arena &&& 1#64)) w ⋆
       region (if (arena &&& 1#64) = 0#64 then arena + off + 8#64 else arena + off) 1) m :=
  sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (align_region_even arena off 8 (by decide) h9))

private theorem aligned_nskip (arena off : BitVec 64)
    (hoff_pos : 0 < off.toNat) (hoff_even : off.toNat % 2 = 0)
    (hfit : arena.toNat + off.toNat + 1 < 2 ^ 64) :
    let p := arena + off + (arena &&& 1#64)
    ¬(p = 0#64 ∨ isTaggedScalar p = true) := by
  dsimp only
  have hpar : arena.toNat % 2 = (arena &&& 1#64).toNat := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hp_toNat : (arena + off + (arena &&& 1#64)).toNat =
      arena.toNat + off.toNat + (arena &&& 1#64).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hp_even : ((arena + off + (arena &&& 1#64)) &&& 1#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hp_toNat, show (0#64 : BitVec 64).toNat = 0 from rfl]
    omega
  have hp_ne0 : arena + off + (arena &&& 1#64) ≠ 0#64 := by
    intro hz; have h1 := congrArg BitVec.toNat hz
    rw [hp_toNat, show (0#64 : BitVec 64).toNat = 0 from rfl] at h1; omega
  simp only [hp_ne0, false_or, isTaggedScalar, hp_even]; decide

private theorem align_cell9_step {arena off : BitVec 64} {A B : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (region (arena + off) 9 ⋆ B)) m) :
    ∃ (w : BitVec 64) (R1 : Mem 64 → Prop),
      ((A ⋆ cell64 (arena + off + (arena &&& 1#64)) w ⋆ R1) ⋆ B) m := by
  rcases sep_ex_l.mp (sep_mono (fun _ hx => align_cell9 arena off hx)
    (sep_cast hm (by ac_rfl) : (region (arena + off) 9 ⋆ (A ⋆ B)) m)) with ⟨w, h⟩
  exact ⟨w, region (if (arena &&& 1#64) = 0#64 then arena + off + 8#64 else arena + off) 1,
    sep_cast h (by ac_rfl)⟩

private theorem carve_cell_step (b : Nat) {p : BitVec 64} {A B : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (region p b ⋆ B)) m) :
    ∃ (w : BitVec (8 * b)), ((A ⋆ cell (t := .bits (8 * b)) p w) ⋆ B) m := by
  rcases sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := b) hx)
    (sep_cast hm (by ac_rfl) : (region p b ⋆ (A ⋆ B)) m)) with ⟨w, h⟩
  exact ⟨w, sep_cast h (by ac_rfl)⟩

private theorem carve_arr64_step (k : Nat) (hk : 8 * k ≤ 2 ^ 64) {p : BitVec 64}
    {A B : Mem 64 → Prop} {m : Mem 64} (hm : (A ⋆ (region p (8 * k) ⋆ B)) m) :
    ∃ (xs : List (BitVec 64)), xs.length = k ∧ ((A ⋆ array64 p xs) ⋆ B) m := by
  rcases sep_ex_l.mp (sep_mono (fun _ => region_to_array64 k hk)
    (sep_cast hm (by ac_rfl) : (region p (8 * k) ⋆ (A ⋆ B)) m)) with ⟨xs, h⟩
  rcases sep_pure_l.mp h with ⟨hl, h⟩
  exact ⟨xs, hl, sep_cast h (by ac_rfl)⟩

local macro "rc_qt" hcall:ident sp:ident p:ident ns:ident hdr:ident fr:ident hm:ident : tactic =>
  `(tactic| (apply wp_call_of_spec; apply $hcall; dsimp only [vals, Arg.val]; unfold $sp
             change if $p = 0#64 ∨ isTaggedScalar $p = true then _ else _; rw [ite_eq_right $ns]
             refine ⟨$hdr, $fr, $hm, ?_⟩; rw [ite_eq_left (by decide)]))

local macro "rc_qf" hcall:ident sp:ident p:ident ns:ident hdr:ident fr:ident hm:ident : tactic =>
  `(tactic| (apply wp_call_of_spec; apply $hcall; dsimp only [vals, Arg.val]; unfold $sp
             change if $p = 0#64 ∨ isTaggedScalar $p = true then _ else _; rw [ite_eq_right $ns]
             refine ⟨$hdr, $fr, $hm, ?_⟩; rw [ite_eq_right (by decide)]))

local macro "rc_inc" hcall:ident p:ident ns:ident hdr:ident fr:ident hm:ident
    m':ident hm':ident hdr':ident : tactic =>
  `(tactic| (apply wp_call_of_spec; apply $hcall; dsimp only [vals, Arg.val]; unfold lkIncSpec
             change if $p = 0#64 ∨ isTaggedScalar $p = true then _ else _; rw [ite_eq_right $ns]
             refine ⟨$hdr, $fr, $hm, fun $m' hTmp => ?_⟩
             have $hm' := (show lkIncRcN $hdr 1 = $hdr' by decide) ▸ hTmp))

local macro "rc_dec" hcall:ident p:ident ns:ident hdr:ident fr:ident hm:ident
    m':ident hm':ident hdr':ident : tactic =>
  `(tactic| (apply wp_call_of_spec; apply $hcall; dsimp only [vals, Arg.val]
             unfold lkDecRefInlineSpec
             change if $p = 0#64 ∨ isTaggedScalar $p = true then _ else _; rw [ite_eq_right $ns]
             refine ⟨$hdr, $fr, by decide, $hm, fun $m' hTmp => ?_⟩
             have $hm' := (show lkDecRc1 $hdr = $hdr' by decide) ▸ hTmp))

private theorem lk2a_rc_bands_native_wp (Γ : Env)
    (hRtInit : Γ.Has "lk_rt_init" lkRtInitSpec)
    (hSetPers : Γ.Has "lk_set_non_heap_header" lkSetNonHeapHeaderSpec)
    (hIsPers : Γ.Has "lk_is_persistent" lkIsPersistentSpec)
    (hIsExcl : Γ.Has "lk_is_exclusive" lkIsExclusiveSpec)
    (hIsExclObj : Γ.Has "lk_is_exclusive_obj" lkIsExclusiveObjSpec)
    (hIsShared : Γ.Has "lk_is_shared" lkIsSharedSpec)
    (hIsSticky : Γ.Has "lk_is_mt_or_sticky" lkIsMtOrStickySpec)
    (hIncN : Γ.Has "lk_inc_n" lkIncNSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDecInl : Γ.Has "lk_dec_ref_inline" lkDecRefInlineSpec)
    (hSaSz : Γ.Has "lk_sarray_elem_size" lkSArrayElemSizeSpec) :
    ∀ xs m Q X, rcDrvSpec xs m Q X → Func.wp Γ lk2a_rc_bands_native.body xs m Q X := by
  dsimp [lk2a_rc_bands_native]
  rintro ⟨arena, ⟨⟩⟩ m Q X ⟨R, hfit, hm, hQ⟩
  have hm0 : (region arena 2080 ⋆ R) m := hm
  rw [show (2080 : Nat) = 1600 + (32 + (9 + (7 + (9 + (7 + (9 + (7 + (9 + 391)))))))) from rfl,
    region_split_at' (by decide), region_split_at' (by decide), region_split_at' (by decide),
    region_split_at' (by decide), region_split_at' (by decide), region_split_at' (by decide),
    region_split_at' (by decide), region_split_at' (by decide), region_split_at' (by decide)] at hm0
  rw [show arena + BitVec.ofNat 64 1600 + BitVec.ofNat 64 32 = arena + 1632#64 by bv_omega,
    show arena + 1632#64 + BitVec.ofNat 64 9 + BitVec.ofNat 64 7 = arena + 1648#64 by bv_omega,
    show arena + 1648#64 + BitVec.ofNat 64 9 + BitVec.ofNat 64 7 = arena + 1664#64 by bv_omega,
    show arena + 1664#64 + BitVec.ofNat 64 9 + BitVec.ofNat 64 7 = arena + 1680#64 by bv_omega]
    at hm0
  let obj := arena + 1632#64 + (arena &&& 1#64)
  let pers := arena + 1648#64 + (arena &&& 1#64)
  let sa := arena + 1664#64 + (arena &&& 1#64)
  let mt := arena + 1680#64 + (arena &&& 1#64)
  have hobj_ns : ¬(obj = 0#64 ∨ isTaggedScalar obj = true) :=
    aligned_nskip arena 1632#64 (by decide) (by decide)
      (by rw [show (1632#64 : BitVec 64).toNat = 1632 from rfl]; omega)
  have hobj_nsN : ¬(obj = 0#64 ∨ isTaggedScalar obj = true ∨ (0x7FFFFFFF#64 : BitVec 64) = 0#64) :=
    fun h => h.elim (fun h1 => hobj_ns (Or.inl h1))
      (fun h2 => h2.elim (fun h3 => hobj_ns (Or.inr h3)) (fun h4 => absurd h4 (by decide)))
  have hpers_ns : ¬(pers = 0#64 ∨ isTaggedScalar pers = true) :=
    aligned_nskip arena 1648#64 (by decide) (by decide)
      (by rw [show (1648#64 : BitVec 64).toNat = 1648 from rfl]; omega)
  have hmt_ns : ¬(mt = 0#64 ∨ isTaggedScalar mt = true) :=
    aligned_nskip arena 1680#64 (by decide) (by decide)
      (by rw [show (1680#64 : BitVec 64).toNat = 1680 from rfl]; omega)
  have hprep : ∃ (w0 w1 w2 w3 : BitVec 64) (Rrest : Mem 64 → Prop),
      (lkRtSlot arena ⋆ (cell64 obj w0 ⋆ cell64 pers w1 ⋆ cell64 sa w2 ⋆
        cell64 mt w3 ⋆ Rrest)) m := by
    have h1 : (emp ⋆ (region (arena + 1632#64) 9 ⋆ (region (arena + 1648#64) 9 ⋆
        (region (arena + 1664#64) 9 ⋆ (region (arena + 1680#64) 9 ⋆ (region arena 1600 ⋆
        (region (arena + BitVec.ofNat 64 1600) 32 ⋆
         region (arena + 1632#64 + BitVec.ofNat 64 9) 7 ⋆
         region (arena + 1648#64 + BitVec.ofNat 64 9) 7 ⋆
         region (arena + 1664#64 + BitVec.ofNat 64 9) 7 ⋆
         region (arena + 1680#64 + BitVec.ofNat 64 9) 391 ⋆ R))))))) m := by
      rw [emp_sep]; framecalc using hm0
    obtain ⟨w0, r0, h2⟩ := align_cell9_step h1
    obtain ⟨w1, r1, h3⟩ := align_cell9_step h2
    obtain ⟨w2, r2, h4⟩ := align_cell9_step h3
    obtain ⟨w3, r3, h5⟩ := align_cell9_step h4
    let Rrest : Mem 64 → Prop :=
      r0 ⋆ r1 ⋆ r2 ⋆ r3 ⋆ region (arena + BitVec.ofNat 64 1600) 32 ⋆
      region (arena + 1632#64 + BitVec.ofNat 64 9) 7 ⋆
      region (arena + 1648#64 + BitVec.ofNat 64 9) 7 ⋆
      region (arena + 1664#64 + BitVec.ofNat 64 9) 7 ⋆
      region (arena + 1680#64 + BitVec.ofNat 64 9) 391 ⋆ R
    have h5' : (region arena 1600 ⋆ (cell64 obj w0 ⋆ cell64 pers w1 ⋆ cell64 sa w2 ⋆
        cell64 mt w3 ⋆ Rrest)) m := by dsimp only [obj, pers, sa, mt, Rrest]; framecalc using h5
    exact ⟨w0, w1, w2, w3, Rrest,
      sep_mono (P' := lkRtSlot arena) (fun _ => region_to_lkRtSlot arena) h5'⟩
  obtain ⟨w0, w1, w2, w3, Rrest, hm_slot⟩ := hprep; clear hm0 hm
  let hObj1 : LeanObjHdr := { rc := 1#32, csSz := 16#16, other := 0#8, tag := 5#8 }
  let hObj2 : LeanObjHdr := { rc := 2#32, csSz := 16#16, other := 0#8, tag := 5#8 }
  let hStuck : LeanObjHdr := { rc := lkRcStuckSt, csSz := 16#16, other := 0#8, tag := 5#8 }
  let hPers : LeanObjHdr := lkMkPersistHdr 8 7 0
  let hSa : LeanObjHdr := { rc := 1#32, csSz := 24#16, other := 132#8, tag := 248#8 }
  let hMt0 : LeanObjHdr := { rc := 0xFFFFFFFF#32, csSz := 16#16, other := 0#8, tag := 5#8 }
  let hMt1 : LeanObjHdr := { rc := 0xFFFFFFFE#32, csSz := 16#16, other := 0#8, tag := 5#8 }
  unfold Func.wp lk2a_rc_bands_native_body
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hRtInit; dsimp only [vals, Arg.val]
    refine ⟨cell64 obj w0 ⋆ cell64 pers w1 ⋆ cell64 sa w2 ⋆ cell64 mt w3 ⋆ Rrest,
      hm_slot, fun m1 hm1 => ?_⟩
    let Rrt : Mem 64 → Prop := MultiHeapInv arena [] AllocMap.empty ⋆
      lkRtMetaMem arena { delStack := 0#64, delLen := 0, delCap := 0,
                          liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 } ⋆ Rrest
    have hm1' : (cell64 obj w0 ⋆ cell64 pers w1 ⋆ cell64 sa w2 ⋆ cell64 mt w3 ⋆ Rrt) m1 := by
      dsimp only [Rrt]; framecalc using hm1
    clear hm1 hm_slot; dsimp only [obj, pers, sa, mt] at hm1'
    sym => fsteps_nogrp; ftactic =>
      rename_i m2 hm2
      apply wp_call_of_spec; apply hSetPers; dsimp only [vals, Arg.val, lkSetNonHeapHeaderSpec]
      refine ⟨w1, cell64 obj (1#64 ||| (16#64 <<< (32 : Nat)) ||| (5#64 <<< (56 : Nat))) ⋆
        cell64 sa w2 ⋆ cell64 mt w3 ⋆ Rrt,
        by dsimp only [obj, pers, sa, mt]; framecalc using hm2, fun m3 hm3 => ?_⟩
      have hm3' : (cell64 sa w2 ⋆ cell64 mt w3 ⋆ LeanObjHdr.bytesRep.atPtr obj hObj1 ⋆
          LeanObjHdr.bytesRep.atPtr pers hPers ⋆ Rrt) m3 := by
        change (cell64 sa w2 ⋆ cell64 mt w3 ⋆ cell64 obj hObj1.toWord ⋆
          LeanObjHdr.bytesRep.atPtr pers hPers ⋆ Rrt) m3
        dsimp only [obj, pers, sa, mt]
        rw [show hObj1.toWord = (1#64 ||| (16#64 <<< (32 : Nat)) ||| (5#64 <<< (56 : Nat))) by
          decide]; framecalc using hm3
      clear hm3 hm2; dsimp only [sa, mt] at hm3'
      sym => fsteps_nogrp; ftactic =>
        rename_i m4 hm4
        let Fp : Mem 64 → Prop := LeanObjHdr.bytesRep.atPtr pers hPers ⋆
          LeanObjHdr.bytesRep.atPtr sa hSa ⋆ LeanObjHdr.bytesRep.atPtr mt hMt0 ⋆ Rrt
        have hm4_all : (LeanObjHdr.bytesRep.atPtr obj hObj1 ⋆ Fp) m4 := by
          change (LeanObjHdr.bytesRep.atPtr obj hObj1 ⋆ (LeanObjHdr.bytesRep.atPtr pers hPers ⋆
            cell64 sa hSa.toWord ⋆ cell64 mt hMt0.toWord ⋆ Rrt)) m4
          dsimp only [sa, mt]
          rw [show hSa.toWord = (1#64 ||| (24#64 <<< (32 : Nat)) |||
                (132#64 <<< (48 : Nat)) ||| (248#64 <<< (56 : Nat))) by decide,
              show hMt0.toWord = (0xFFFFFFFF#64 ||| (16#64 <<< (32 : Nat)) |||
                (5#64 <<< (56 : Nat))) by decide]
          framecalc using hm4
        clear hm4 hm3'
        rc_qt hIsExcl lkIsExclusiveSpec obj hobj_ns hObj1 Fp hm4_all
        sym => fsteps_nogrp; ftactic =>
          rc_inc hInc obj hobj_ns hObj1 Fp hm4_all m5 hm5 hObj2
          sym => fsteps_nogrp; ftactic =>
            rc_qt hIsShared lkIsSharedSpec obj hobj_ns hObj2 Fp hm5
            sym => fsteps_nogrp; ftactic =>
              rc_qf hIsExcl lkIsExclusiveSpec obj hobj_ns hObj2 Fp hm5
              sym => fsteps_nogrp; ftactic =>
                rc_dec hDecInl obj hobj_ns hObj2 Fp hm5 m6 hm6 hObj1
                sym => fsteps_nogrp; ftactic =>
                  rc_qt hIsExcl lkIsExclusiveSpec obj hobj_ns hObj1 Fp hm6
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hIncN; dsimp only [vals, Arg.val, lkIncNSpec]
                    change if obj = 0#64 ∨ isTaggedScalar obj = true ∨
                        (0x7FFFFFFF#64 : BitVec 64) = 0#64 then _ else _
                    rw [ite_eq_right hobj_nsN]
                    refine ⟨hObj1, Fp, hm6, fun m7 hm7 => ?_⟩
                    rw [show lkIncRcN hObj1 (0x7FFFFFFF : BitVec 64).toNat = hStuck by decide]
                      at hm7
                    sym => fsteps_nogrp; ftactic =>
                      rc_qt hIsSticky lkIsMtOrStickySpec obj hobj_ns hStuck Fp hm7
                      sym => fsteps_nogrp; ftactic =>
                        rc_qf hIsPers lkIsPersistentSpec obj hobj_ns hStuck Fp hm7
                        sym => fsteps_nogrp; ftactic =>
                          rc_inc hInc obj hobj_ns hStuck Fp hm7 m8 hm8 hStuck
                          sym => fsteps_nogrp; ftactic =>
                            rc_dec hDecInl obj hobj_ns hStuck Fp hm8 m9 hm9 hStuck
                            sym => fsteps_nogrp; ftactic =>
                              rc_qt hIsSticky lkIsMtOrStickySpec obj hobj_ns hStuck Fp hm9
                              let Fo : Mem 64 → Prop := LeanObjHdr.bytesRep.atPtr obj hStuck ⋆
                                LeanObjHdr.bytesRep.atPtr sa hSa ⋆
                                LeanObjHdr.bytesRep.atPtr mt hMt0 ⋆ Rrt
                              have hm9_p : (LeanObjHdr.bytesRep.atPtr pers hPers ⋆ Fo) m9 := by
                                dsimp only [Fp, Fo] at hm9 ⊢; framecalc using hm9
                              sym => fsteps_nogrp; ftactic =>
                                rc_qt hIsPers lkIsPersistentSpec pers hpers_ns hPers Fo hm9_p
                                sym => fsteps_nogrp; ftactic =>
                                  rc_inc hInc pers hpers_ns hPers Fo hm9_p m10 hm10 hPers
                                  sym => fsteps_nogrp; ftactic =>
                                    rc_dec hDecInl pers hpers_ns hPers Fo hm10 m11 hm11 hPers
                                    sym => fsteps_nogrp; ftactic =>
                                      rc_qt hIsPers lkIsPersistentSpec pers hpers_ns hPers Fo hm11
                                      sym => fsteps_nogrp; ftactic =>
                                        apply wp_call_of_spec; apply hIsExcl
                                        dsimp only [vals, Arg.val, lkIsExclusiveSpec]
                                        rw [ite_eq_left (Or.inr (by decide))]
                                        sym => fsteps_nogrp; ftactic =>
                                          apply wp_call_of_spec; apply hIsExclObj
                                          dsimp only [vals, Arg.val, lkIsExclusiveObjSpec]
                                          rw [ite_eq_left (by decide)]
                                          sym => fsteps_nogrp; ftactic =>
                                            apply wp_call_of_spec; apply hSaSz
                                            dsimp only [vals, Arg.val, lkSArrayElemSizeSpec]
                                            let Fm : Mem 64 → Prop :=
                                              LeanObjHdr.bytesRep.atPtr pers hPers ⋆
                                              LeanObjHdr.bytesRep.atPtr obj hStuck ⋆
                                              LeanObjHdr.bytesRep.atPtr sa hSa ⋆ Rrt
                                            refine ⟨hSa, LeanObjHdr.bytesRep.atPtr pers hPers ⋆
                                              LeanObjHdr.bytesRep.atPtr obj hStuck ⋆
                                              LeanObjHdr.bytesRep.atPtr mt hMt0 ⋆ Rrt,
                                              by dsimp only [Fo] at hm11; framecalc using hm11, ?_⟩
                                            rw [show (hSa.other &&& 0x7F#8).setWidth 32 = 4#32 by
                                              decide]
                                            sym => fsteps_nogrp; ftactic =>
                                              have h11m : (LeanObjHdr.bytesRep.atPtr mt hMt0 ⋆
                                                  Fm) m11 := by
                                                dsimp only [Fo, Fm] at hm11 ⊢; framecalc using hm11
                                              rc_inc hInc mt hmt_ns hMt0 Fm h11m m12 hm12 hMt1
                                              have h12c : (cell64 mt 0x05000010FFFFFFFE#64 ⋆
                                                  Fm) m12 := by
                                                change (cell64 mt hMt1.toWord ⋆ Fm) m12 at hm12
                                                rw [show hMt1.toWord = 0x05000010FFFFFFFE#64 by
                                                  decide] at hm12; exact hm12
                                              dsimp only [mt] at h12c
                                              sym => fsteps_nogrp; ftactic =>
                                                rc_dec hDecInl mt hmt_ns hMt1 Fm hm12 m13 hm13 hMt0
                                                have h13c : (cell64 mt 0x05000010FFFFFFFF#64 ⋆
                                                    Fm) m13 := by
                                                  change (cell64 mt hMt0.toWord ⋆ Fm) m13 at hm13
                                                  rw [show hMt0.toWord = 0x05000010FFFFFFFF#64 by
                                                    decide] at hm13; exact hm13
                                                dsimp only [mt] at h13c; unfold lk2aRcExpected at hQ
                                                sym => fsteps

private theorem lk2a_bridge_cont_native_wp (Γ : Env)
    (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hNatToU64 : Γ.Has "lk_nat_to_u64_sat" lkNatToU64SatSpec)
    (hNatBeq : Γ.Has "lk_nat_beq" lkNatBeqSpec)
    (hNatBle : Γ.Has "lk_nat_ble" lkNatBleSpec)
    (hRbEmpty : Γ.Has "lk_rb_empty" lkRbEmptySpec)
    (hRbIsEmpty : Γ.Has "lk_rb_is_empty" lkRbIsEmptySpec)
    (hSlot : Γ.Has "lk_rcache16_slot" lkRcache16SlotSpec)
    (hRcInit : Γ.Has "lk_rcache16_init" lkRcache16InitSpec)
    (hRcLookup : Γ.Has "lk_rcache16_lookup" lkRcache16LookupSpec) :
    ∀ xs m Q X, bridgeDrvSpec xs m Q X → Func.wp Γ lk2a_bridge_cont_native.body xs m Q X := by
  dsimp [lk2a_bridge_cont_native]
  rintro ⟨arena, ⟨⟩⟩ m Q X ⟨R, hfit, hm, hQ⟩
  let mp2 := arena + 32#64 + (arena &&& 1#64)
  let mp := arena + 176#64 + (arena &&& 1#64)
  have hmp2_ns : ¬(mp2 = 0#64 ∨ isTaggedScalar mp2 = true) :=
    aligned_nskip arena 32#64 (by decide) (by decide)
      (by rw [show (32#64 : BitVec 64).toNat = 32 from rfl]; omega)
  have hmp2_sc : isTaggedScalar mp2 = false := Bool.eq_false_iff.mpr fun h => hmp2_ns (Or.inr h)
  have hmp_ns : ¬(mp = 0#64 ∨ isTaggedScalar mp = true) :=
    aligned_nskip arena 176#64 (by decide) (by decide)
      (by rw [show (176#64 : BitVec 64).toNat = 176 from rfl]; omega)
  have hmp_sc : isTaggedScalar mp = false := Bool.eq_false_iff.mpr fun h => hmp_ns (Or.inr h)
  have hlim2_ne0 : arena + 64#64 ≠ 0#64 := by
    intro hz; have h1 := congrArg BitVec.toNat hz
    rw [BitVec.toNat_add, show (64#64 : BitVec 64).toNat = 64 from rfl,
      Nat.mod_eq_of_lt (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at h1; omega
  have hlim_ne0 : arena + 208#64 ≠ 0#64 := by
    intro hz; have h1 := congrArg BitVec.toNat hz
    rw [BitVec.toNat_add, show (208#64 : BitVec 64).toNat = 208 from rfl,
      Nat.mod_eq_of_lt (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at h1; omega
  have hprep : ∃ (ks0 vs0 : List (BitVec 64))
      (mh2 md2 ml20 ml21 mh0 md0 ml0 : BitVec 64) (ma2 ms2 ma0 ms0 : BitVec 32)
      (Rslack : Mem 64 → Prop),
      ks0.length = 16 ∧ vs0.length = 16 ∧
      (cell64 mp2 mh2 ⋆ cell (t := i32) (mp2 + 8#64) ma2 ⋆ cell (t := i32) (mp2 + 12#64) ms2 ⋆
       cell64 (mp2 + 16#64) md2 ⋆ cell64 (arena + 64#64) ml20 ⋆ cell64 (arena + 72#64) ml21 ⋆
       cell64 mp mh0 ⋆ cell (t := i32) (mp + 8#64) ma0 ⋆ cell (t := i32) (mp + 12#64) ms0 ⋆
       cell64 (mp + 16#64) md0 ⋆ cell64 (arena + 208#64) ml0 ⋆
       array64 (arena + 256#64) ks0 ⋆ array64 (arena + 256#64 + 128#64) vs0 ⋆ Rslack) m := by
    have hm0 : (region arena 512 ⋆ R) m := hm
    rw [show (512 : Nat) =
          32 + (25 + (7 + (8 + (8 + (96 + (25 + (7 + (8 + (40 + (128 + 128)))))))))) from rfl,
      region_split_at' (by decide), region_split_at' (by decide), region_split_at' (by decide),
      region_split_at' (by decide), region_split_at' (by decide), region_split_at' (by decide),
      region_split_at' (by decide), region_split_at' (by decide), region_split_at' (by decide),
      region_split_at' (by decide), region_split_at' (by decide)] at hm0
    have ha32 : arena + BitVec.ofNat 64 32 = arena + 32#64 := rfl
    have ha64 : arena + 32#64 + BitVec.ofNat 64 25 + BitVec.ofNat 64 7 = arena + 64#64 := by
      bv_omega
    have ha72 : arena + 64#64 + BitVec.ofNat 64 8 = arena + 72#64 := by bv_omega
    have ha176 : arena + 72#64 + BitVec.ofNat 64 8 + BitVec.ofNat 64 96 = arena + 176#64 := by
      bv_omega
    have ha208 : arena + 176#64 + BitVec.ofNat 64 25 + BitVec.ofNat 64 7 = arena + 208#64 := by
      bv_omega
    have ha256 : arena + 208#64 + BitVec.ofNat 64 8 + BitVec.ofNat 64 40 = arena + 256#64 := by
      bv_omega
    rw [ha32, ha64, ha72, ha176, ha208, ha256] at hm0
    let rMp2Pad : Mem 64 → Prop :=
      region (if (arena &&& 1#64) = 0#64 then arena + 32#64 + BitVec.ofNat 64 24
              else arena + 32#64) 1
    let rMpPad : Mem 64 → Prop :=
      region (if (arena &&& 1#64) = 0#64 then arena + 176#64 + BitVec.ofNat 64 24
              else arena + 176#64) 1
    have h1 : (region (arena + 32#64) 25 ⋆ (region (arena + 176#64) 25 ⋆
        (region (arena + 64#64) 8 ⋆ region (arena + 72#64) 8 ⋆ region (arena + 208#64) 8 ⋆
         region (arena + 256#64) (8 * 16) ⋆ region (arena + 256#64 + 128#64) (8 * 16) ⋆
         region arena 32 ⋆ region (arena + 32#64 + BitVec.ofNat 64 25) 7 ⋆
         region (arena + 72#64 + BitVec.ofNat 64 8) 96 ⋆
         region (arena + 176#64 + BitVec.ofNat 64 25) 7 ⋆
         region (arena + 208#64 + BitVec.ofNat 64 8) 40 ⋆ R))) m := by framecalc using hm0
    have h1a : ((region mp2 24 ⋆ rMp2Pad) ⋆ (region (arena + 176#64) 25 ⋆
        (region (arena + 64#64) 8 ⋆ region (arena + 72#64) 8 ⋆ region (arena + 208#64) 8 ⋆
         region (arena + 256#64) (8 * 16) ⋆ region (arena + 256#64 + 128#64) (8 * 16) ⋆
         region arena 32 ⋆ region (arena + 32#64 + BitVec.ofNat 64 25) 7 ⋆
         region (arena + 72#64 + BitVec.ofNat 64 8) 96 ⋆
         region (arena + 176#64 + BitVec.ofNat 64 25) 7 ⋆
         region (arena + 208#64 + BitVec.ofNat 64 8) 40 ⋆ R))) m :=
      sep_mono (P' := region mp2 24 ⋆ rMp2Pad)
        (fun _ hx => align_region_even arena 32#64 24 (by decide) hx) h1
    let Rpad : Mem 64 → Prop := rMp2Pad ⋆ rMpPad ⋆ region arena 32 ⋆
      region (arena + 32#64 + BitVec.ofNat 64 25) 7 ⋆
      region (arena + 72#64 + BitVec.ofNat 64 8) 96 ⋆
      region (arena + 176#64 + BitVec.ofNat 64 25) 7 ⋆
      region (arena + 208#64 + BitVec.ofNat 64 8) 40 ⋆ R
    have h2 : ((region mp 24 ⋆ rMpPad) ⋆ (region mp2 24 ⋆ rMp2Pad ⋆
        region (arena + 64#64) 8 ⋆ region (arena + 72#64) 8 ⋆ region (arena + 208#64) 8 ⋆
        region (arena + 256#64) (8 * 16) ⋆ region (arena + 256#64 + 128#64) (8 * 16) ⋆
        region arena 32 ⋆ region (arena + 32#64 + BitVec.ofNat 64 25) 7 ⋆
        region (arena + 72#64 + BitVec.ofNat 64 8) 96 ⋆
        region (arena + 176#64 + BitVec.ofNat 64 25) 7 ⋆
        region (arena + 208#64 + BitVec.ofNat 64 8) 40 ⋆ R)) m :=
      sep_mono (P' := region mp 24 ⋆ rMpPad)
        (fun _ hx => align_region_even arena 176#64 24 (by decide) hx)
        (by framecalc using h1a)
    have hmp2Split : region mp2 24 = (region mp2 8 ⋆ (region (mp2 + 8#64) 4 ⋆
        (region (mp2 + 12#64) 4 ⋆ region (mp2 + 16#64) 8))) := by
      rw [show (24 : Nat) = 8 + (4 + (4 + 8)) from rfl, region_split_at' (by decide),
        region_split_at' (by decide), region_split_at' (by decide),
        show mp2 + 8#64 + 4#64 = mp2 + 12#64 by bv_omega,
        show mp2 + 12#64 + 4#64 = mp2 + 16#64 by bv_omega]
    have hmpSplit : region mp 24 = (region mp 8 ⋆ (region (mp + 8#64) 4 ⋆
        (region (mp + 12#64) 4 ⋆ region (mp + 16#64) 8))) := by
      rw [show (24 : Nat) = 8 + (4 + (4 + 8)) from rfl, region_split_at' (by decide),
        region_split_at' (by decide), region_split_at' (by decide),
        show mp + 8#64 + 4#64 = mp + 12#64 by bv_omega,
        show mp + 12#64 + 4#64 = mp + 16#64 by bv_omega]
    rw [hmp2Split, hmpSplit] at h2
    have h3 : (emp ⋆ (region mp2 8 ⋆ (region (mp2 + 8#64) 4 ⋆ (region (mp2 + 12#64) 4 ⋆
        (region (mp2 + 16#64) 8 ⋆ (region (arena + 64#64) 8 ⋆ (region (arena + 72#64) 8 ⋆
        (region mp 8 ⋆ (region (mp + 8#64) 4 ⋆ (region (mp + 12#64) 4 ⋆
        (region (mp + 16#64) 8 ⋆ (region (arena + 208#64) 8 ⋆
        (region (arena + 256#64) (8 * 16) ⋆ (region (arena + 256#64 + 128#64) (8 * 16) ⋆
        Rpad)))))))))))))) m := by
      rw [emp_sep]; exact sep_cast h2 (by dsimp only [Rpad]; ac_rfl)
    obtain ⟨mh2, h4⟩ := carve_cell_step 8 h3
    obtain ⟨ma2, h5⟩ := carve_cell_step 4 h4
    obtain ⟨ms2, h6⟩ := carve_cell_step 4 h5
    obtain ⟨md2, h7⟩ := carve_cell_step 8 h6
    obtain ⟨ml20, h8⟩ := carve_cell_step 8 h7
    obtain ⟨ml21, h9⟩ := carve_cell_step 8 h8
    obtain ⟨mh0, h10⟩ := carve_cell_step 8 h9
    obtain ⟨ma0, h11⟩ := carve_cell_step 4 h10
    obtain ⟨ms0, h12⟩ := carve_cell_step 4 h11
    obtain ⟨md0, h13⟩ := carve_cell_step 8 h12
    obtain ⟨ml0, h14⟩ := carve_cell_step 8 h13
    obtain ⟨ks0, hks0L, h15⟩ := carve_arr64_step 16 (by decide) h14
    obtain ⟨vs0, hvs0L, h16⟩ := carve_arr64_step 16 (by decide) h15
    rw [emp_sep] at h16
    exact ⟨ks0, vs0, mh2, md2, ml20, ml21, mh0, md0, ml0, ma2, ms2, ma0, ms0, Rpad,
      hks0L, hvs0L, by framecalc using h16⟩
  obtain ⟨ks0, vs0, mh2, md2, ml20, ml21, mh0, md0, ml0, ma2, ms2, ma0, ms0, Rslack,
    hks0L, hvs0L, hm1⟩ := hprep
  clear hm
  let Rrc0 : Mem 64 → Prop :=
    array64 (arena + 256#64) ks0 ⋆ array64 (arena + 256#64 + 128#64) vs0 ⋆ Rslack
  dsimp only [mp2, mp] at hm1
  unfold Func.wp lk2a_bridge_cont_native_body
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val, lkBoxSpec]
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hNatToU64; dsimp only [vals, Arg.val, lkNatToU64SatSpec]
      have hsc_max : isTaggedScalar (lkBox (0x7FFFFFFFFFFFFFFF : BitVec 64)) = true := by decide
      rw [ite_eq_left hsc_max,
        show lkUnbox (lkBox (0x7FFFFFFFFFFFFFFF : BitVec 64)) =
          (0x7FFFFFFFFFFFFFFF : BitVec 64) by decide]
      sym => fsteps_nogrp; ftactic =>
        rename_i m4 hm4
        let eMp : LkHeapObj := {
          hdr := lkMkMpzHdr, cap := 24,
          pay := .mpz 1#32 1#32 (arena + 208#64) [0x8000000000000000#64] 8 }
        let eMp2 : LkHeapObj := {
          hdr := lkMkMpzHdr, cap := 24,
          pay := .mpz 2#32 2#32 (arena + 64#64) [7#64, 1#64] 16 }
        have heMp_wf : eMp.pay.Wf eMp.hdr eMp.cap := by
          dsimp only [eMp]
          exact ⟨rfl, by decide, by decide, fun h => absurd h hlim_ne0,
            fun _ => ⟨rfl, by decide, by decide, by decide⟩⟩
        have heMp2_wf : eMp2.pay.Wf eMp2.hdr eMp2.cap := by
          dsimp only [eMp2]
          exact ⟨rfl, by decide, by decide, fun h => absurd h hlim2_ne0,
            fun _ => ⟨rfl, by decide, by decide, by decide⟩⟩
        have heBoth_at : (eMp.atPtr mp ⋆ eMp2.atPtr mp2 ⋆ Rrc0) m4 := by
          unfold LkHeapObj.atPtr LkObjPayload.atPtr eMp eMp2; dsimp only
          rw [show [0x8000000000000000#64].length = 1 from rfl,
            show (8 : Nat) - 1 * 8 = 0 from rfl, ite_eq_right hlim_ne0,
            show [7#64, 1#64].length = 2 from rfl,
            show (16 : Nat) - 2 * 8 = 0 from rfl, ite_eq_right hlim2_ne0]
          simp only [array64_cons, array64_nil, region_zero, sep_emp]
          have hwd1 : LeanObjHdr.bytesRep.atPtr mp lkMkMpzHdr =
              cell64 mp 0xFA00001800000001#64 := by
            change cell64 mp lkMkMpzHdr.toWord = _; congr 1
          have hwd2 : LeanObjHdr.bytesRep.atPtr mp2 lkMkMpzHdr =
              cell64 mp2 0xFA00001800000001#64 := by
            change cell64 mp2 lkMkMpzHdr.toWord = _; congr 1
          have ha72 : arena + 64#64 + (8 : BitVec 64) = arena + 72#64 := by bv_omega
          rw [hwd1, hwd2, ha72]; dsimp only [mp, mp2, Rrc0]; framecalc using hm4
        have hMp_to_Nat : ∀ m0, eMp.atPtr mp m0 → LkNatMem mp (2 ^ 63) m0 := by
          intro m0 hx; unfold LkNatMem; rw [ite_eq_right (by unfold lkMaxSmallNat; omega)]
          exact ⟨eMp, 1#32, 1#32, arena + 208#64, [0x8000000000000000#64], 8, hmp_sc,
            rfl, heMp_wf, hlim_ne0, rfl, by decide, by decide, by decide, by simp [limbsVal], hx⟩
        have hMp2_to_Nat : ∀ m0, eMp2.atPtr mp2 m0 → LkNatMem mp2 (2 ^ 64 + 7) m0 := by
          intro m0 hx; unfold LkNatMem; rw [ite_eq_right (by unfold lkMaxSmallNat; omega)]
          exact ⟨eMp2, 2#32, 2#32, arena + 64#64, [7#64, 1#64], 16, hmp2_sc,
            rfl, heMp2_wf, hlim2_ne0, rfl, by decide, by decide, by decide,
            by simp [limbsVal], hx⟩
        have hScIff : ∀ m0, emp m0 →
            LkNatMem (lkBox (0x7FFFFFFFFFFFFFFF : BitVec 64)) (2 ^ 63 - 1) m0 := by
          intro m0 hm0e; unfold LkNatMem; rw [ite_eq_left (by unfold lkMaxSmallNat; omega)]
          exact ⟨by decide, hm0e⟩
        let Fmp : Mem 64 → Prop := eMp2.atPtr mp2 ⋆ Rrc0
        have heMp_at : (eMp.atPtr mp ⋆ Fmp) m4 := sep_cast heBoth_at (by dsimp only [Fmp]; ac_rfl)
        have hMpMem : (LkNatMem mp (2 ^ 63) ⋆ Fmp) m4 :=
          sep_mono (P := eMp.atPtr mp) (P' := LkNatMem mp (2 ^ 63)) hMp_to_Nat heMp_at
        have hPairSame : (LkNatPairMem mp mp (2 ^ 63) (2 ^ 63) ⋆ Fmp) m4 :=
          sep_mono (P := LkNatMem mp (2 ^ 63)) (P' := LkNatPairMem mp mp (2 ^ 63) (2 ^ 63))
            (fun _ hx => Or.inl ⟨rfl, rfl, hx⟩) hMpMem
        have hPairOMp : (LkNatPairMem (lkBox (0x7FFFFFFFFFFFFFFF : BitVec 64)) mp
            (2 ^ 63 - 1) (2 ^ 63) ⋆ Fmp) m4 :=
          sep_mono (P := LkNatMem mp (2 ^ 63))
            (P' := LkNatPairMem (lkBox (0x7FFFFFFFFFFFFFFF : BitVec 64)) mp
              (2 ^ 63 - 1) (2 ^ 63))
            (fun m0 hx => Or.inr (sep_mono (P := emp) (Q := LkNatMem mp (2 ^ 63)) hScIff
              (by rw [emp_sep]; exact hx : (emp ⋆ LkNatMem mp (2 ^ 63)) m0))) hMpMem
        have hPairMpO : (LkNatPairMem mp (lkBox (0x7FFFFFFFFFFFFFFF : BitVec 64))
            (2 ^ 63) (2 ^ 63 - 1) ⋆ Fmp) m4 :=
          sep_mono (P := LkNatMem mp (2 ^ 63))
            (P' := LkNatPairMem mp (lkBox (0x7FFFFFFFFFFFFFFF : BitVec 64))
              (2 ^ 63) (2 ^ 63 - 1))
            (fun m0 hx => Or.inr (sep_cast
              (sep_mono (P := emp) (Q := LkNatMem mp (2 ^ 63)) hScIff
                (by rw [emp_sep]; exact hx : (emp ⋆ LkNatMem mp (2 ^ 63)) m0)) (by ac_rfl)))
            hMpMem
        have hPairMpMp2 : (LkNatPairMem mp mp2 (2 ^ 63) (2 ^ 64 + 7) ⋆ Rrc0) m4 := by
          have h1 : (LkNatMem mp (2 ^ 63) ⋆ (eMp2.atPtr mp2 ⋆ Rrc0)) m4 := hMpMem
          have h2 : (LkNatMem mp2 (2 ^ 64 + 7) ⋆ (LkNatMem mp (2 ^ 63) ⋆ Rrc0)) m4 :=
            sep_mono hMp2_to_Nat (sep_cast h1 (by ac_rfl))
          have h3 : ((LkNatMem mp (2 ^ 63) ⋆ LkNatMem mp2 (2 ^ 64 + 7)) ⋆ Rrc0) m4 :=
            sep_cast h2 (by ac_rfl)
          exact sep_mono (fun _ hx => Or.inr hx) h3
        apply wp_call_of_spec; apply hNatBeq; dsimp only [vals, Arg.val, lkNatBeqSpec]
        refine ⟨2 ^ 63, 2 ^ 63, Fmp, hPairSame, ?_⟩; simp only [↓reduceIte]
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hNatBle; dsimp only [vals, Arg.val, lkNatBleSpec]
          refine ⟨2 ^ 63 - 1, 2 ^ 63, Fmp, hPairOMp, ?_⟩; rw [ite_eq_left (by omega)]
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hNatBle; dsimp only [vals, Arg.val, lkNatBleSpec]
            refine ⟨2 ^ 63, 2 ^ 63 - 1, Fmp, hPairMpO, ?_⟩; rw [ite_eq_right (by omega)]
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hNatToU64
              dsimp only [vals, Arg.val, lkNatToU64SatSpec]
              change if isTaggedScalar mp = true then _ else _
              rw [ite_eq_right (by simp [hmp_sc])]
              refine ⟨eMp, 1#32, 1#32, arena + 208#64, [0x8000000000000000#64], 8,
                Fmp, rfl, heMp_wf, hlim_ne0, rfl, by decide, by decide, heMp_at, ?_⟩
              rw [show lkNatToU64Sat (limbsVal [0x8000000000000000#64]) =
                  0x8000000000000000#64 by decide]
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hNatToU64
                dsimp only [vals, Arg.val, lkNatToU64SatSpec]
                change if isTaggedScalar mp2 = true then _ else _
                rw [ite_eq_right (by simp [hmp2_sc])]
                refine ⟨eMp2, 2#32, 2#32, arena + 64#64, [7#64, 1#64], 16,
                  eMp.atPtr mp ⋆ Rrc0, rfl, heMp2_wf, hlim2_ne0, rfl, by decide, by decide,
                  by dsimp only [mp2] at heBoth_at ⊢; framecalc using heBoth_at, ?_⟩
                rw [show lkNatToU64Sat (limbsVal [7#64, 1#64]) =
                    0xFFFFFFFFFFFFFFFF#64 by decide]
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hNatBeq; dsimp only [vals, Arg.val, lkNatBeqSpec]
                  refine ⟨2 ^ 63, 2 ^ 64 + 7, Rrc0, hPairMpMp2, ?_⟩
                  rw [ite_eq_right (by omega)]
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hNatBle; dsimp only [vals, Arg.val, lkNatBleSpec]
                    refine ⟨2 ^ 63, 2 ^ 64 + 7, Rrc0, hPairMpMp2, ?_⟩
                    rw [ite_eq_left (by omega)]
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hRbEmpty
                      dsimp only [vals, Arg.val, lkRbEmptySpec]
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hRbIsEmpty
                        dsimp only [vals, Arg.val, lkRbIsEmptySpec]
                        simp only [true_or, ↓reduceIte]
                        sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hRcInit
                          dsimp only [vals, Arg.val, lkRcache16InitSpec]
                          refine ⟨ks0, vs0, eMp.atPtr mp ⋆ eMp2.atPtr mp2 ⋆ Rslack,
                            hks0L, hvs0L,
                            by dsimp only [Rrc0, mp, mp2] at heBoth_at ⊢
                               framecalc using heBoth_at,
                            fun m6 hm6 => ?_⟩
                          sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hRcLookup
                            dsimp only [vals, Arg.val, lkRcache16LookupSpec]
                            refine ⟨List.replicate 16 0#64, List.replicate 16 1#64,
                              eMp.atPtr mp ⋆ eMp2.atPtr mp2 ⋆ Rslack,
                              List.length_replicate, List.length_replicate, hm6, ?_⟩
                            rw [ite_eq_right (by decide :
                              ¬((42 : BitVec 64) ≠ 0#64 ∧
                                (List.replicate 16 0#64).getD
                                  (lkRcache16Slot (42 : BitVec 64)).toNat 0#64 =
                                  (42 : BitVec 64)))]
                            sym => fsteps_nogrp; ftactic =>
                              apply wp_call_of_spec; apply hSlot
                              dsimp only [vals, Arg.val, lkRcache16SlotSpec]
                              have hksLt : (lkRcache16Slot (42 : BitVec 64)).toNat <
                                  (List.replicate 16 0#64).length := by decide
                              have hvsLt : (lkRcache16Slot (42 : BitVec 64)).toNat <
                                  (List.replicate 16 1#64).length := by decide
                              sym => fsteps_nogrp; ftactic =>
                                rename_i pk1 hpk1 hlen1 _ _ pk2 hpk2 hlen2 hm7
                                apply wp_call_of_spec; apply hRcLookup
                                dsimp only [vals, Arg.val, lkRcache16LookupSpec]
                                refine ⟨pk1, pk2, eMp.atPtr mp ⋆ eMp2.atPtr mp2 ⋆ Rslack,
                                  by rw [hlen1, List.length_replicate],
                                  by rw [hlen2, List.length_replicate],
                                  by framecalc using hm7, ?_⟩
                                rw [hpk1, hpk2,
                                  ite_eq_left (by decide : (42 : BitVec 64) ≠ 0#64 ∧
                                    ((List.replicate 16 0#64).set
                                      (lkRcache16Slot 42#64).toNat 42#64).getD
                                        (lkRcache16Slot (42 : BitVec 64)).toNat 0#64 =
                                      (42 : BitVec 64)),
                                  show ((List.replicate 16 1#64).set
                                      (lkRcache16Slot 42#64).toNat 99#64).getD
                                        (lkRcache16Slot (42 : BitVec 64)).toNat 0#64 =
                                      99#64 by decide]
                                unfold lk2aBridgeExpected at hQ
                                sym => fsteps

private theorem scratch_one {n : Nat} {scrBufs : List (BitVec 64 × List UInt8)}
    (h : ArenaMatchesScratch scrBufs #[n]) : ∃ p, scrBufs = [(p, List.replicate n 0)] := by
  obtain ⟨hlen, hval⟩ := h
  rcases scrBufs with _ | ⟨⟨p, bs⟩, _ | ⟨_, _⟩⟩
  · simp at hlen
  · have h0 := hval 0 (by simp); simp only [List.getElem_cons_zero] at h0
    exact ⟨p, by rw [h0]; rfl⟩
  · simp at hlen

private theorem arena_region {n : Nat} {inBufs : List (BitVec 64 × List UInt8)} {p : BitVec 64}
    {m : Mem 64} (hm : (arenaMem inBufs ⋆ arenaMem [(p, List.replicate n (0 : UInt8))]) m) :
    (region p n ⋆ arenaMem inBufs) m := by
  have h1 : (arenaMem inBufs ⋆ Eq ((List.replicate n (0 : UInt8)).At p)) m := by
    simpa only [arenaMem, Std.ExtHashMap.sep_emp] using hm
  have h2 : (Eq ((List.replicate n (0 : UInt8)).At p) ⋆ arenaMem inBufs) m :=
    sep_cast h1 (by ac_rfl)
  exact sep_mono (P := Eq ((List.replicate n (0 : UInt8)).At p)) (P' := region p n)
    (fun _ hx => ⟨List.replicate n 0, List.length_replicate, hx.symm⟩) h2

private theorem scratch_callSpec {U : QbeUnit} {drv : Fn} {sz : Nat} {exp : BitVec 64}
    (hmem : drv ∈ U.mod.fns) (has : drv.as = [i64]) (hrs : drv.rs = [i64])
    (hspec : ∀ (p : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64) (Q : Post [i64]) (X : XPost),
      p.toNat + sz < 2 ^ 64 → (region p sz ⋆ R) m → (∀ m', Q (exp, ()) m') →
      U.env drv.name [i64] [i64] (p, ()) m Q X) :
    QbeCallSpec U drv.name (.ofArgs #[.scratchPtr 0] #[sz])
      (nativeArenaDom (.ofArgs #[.scratchPtr 0] #[sz])) (fun _ obs => obs.rc = exp) := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmem
  cases drv with
  | mk nm as rs body =>
    dsimp only at has hrs hmem hsplit hspec; subst has hrs
    refine ⟨body, hmem, rfl, fun _ h => h, fun ins _ inBufs scrBufs _ hscr _ hnw m hm => ?_⟩
    obtain ⟨p, rfl⟩ := scratch_one hscr
    have hp_fit : p.toNat + sz < 2 ^ 64 := by
      have h0 := hnw (p, List.replicate sz 0) List.mem_cons_self
      dsimp only at h0; rw [List.length_replicate] at h0; exact h0
    exact (U.modOk.fnsOk pre ⟨nm, [i64], [i64], body⟩ post hsplit).2.2 _ m _ _
      (hspec p (arenaMem inBufs) m _ _ hp_fit (arena_region hm)
        fun _ => ⟨#[], ArenaReadsOuts.empty, rfl⟩)

public section

theorem lk2aRcNativeMod_checkAcyclic : lk2aRcNativeMod.checkAcyclic = true := by t_kernel_rfl
theorem lk2aBridgeNativeMod_checkAcyclic : lk2aBridgeNativeMod.checkAcyclic = true := by
  t_kernel_rfl

/-- `ModuleOk` for `lk2aRcNativeMod` derived directly from `lkRuntimeCertMod_moduleOk` (`P1-9`). -/
theorem lk2aRcNativeMod_moduleOk : ModuleOk lk2aRcNativeEnv lk2aRcNativeMod := by
  refine moduleOk_of_lkRuntimeCert_subset_drv lk2aRcNativeMod_checkAcyclic
    (fun f hf => ?_) (by decide) lk2a_rc_bands_native_wf
    (lk2a_rc_bands_native_wp lk2aRcNativeEnv ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [lk2aRcSubFns, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [lkRuntimeCertMod, c0MultiHeapMod, c0_mheap_fns, lkLeanObjCert_fns, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false, or_true, true_or]
  all_goals
    refine lkDriverEnv_has_rt (by decide) ?_
    simp only [lkRuntimeCertSpecs, lkLeanObjCertSpecs, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, or_true, true_or]

/-- `ModuleOk` for `lk2aBridgeNativeMod` derived directly from `lkRuntimeCertMod_moduleOk`. -/
theorem lk2aBridgeNativeMod_moduleOk : ModuleOk lk2aBridgeNativeEnv lk2aBridgeNativeMod := by
  refine moduleOk_of_lkRuntimeCert_subset_drv lk2aBridgeNativeMod_checkAcyclic
    (fun f hf => ?_) (by decide) lk2a_bridge_cont_native_wf
    (lk2a_bridge_cont_native_wp lk2aBridgeNativeEnv ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [lk2aBridgeSubFns, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [lkRuntimeCertMod, lkLeanObjCert_fns, lkMpzCert_fns, lkContainersCert_fns,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true, true_or]
  all_goals
    refine lkDriverEnv_has_rt (by decide) ?_
    simp only [lkRuntimeCertSpecs, lkLeanObjCertSpecs, lkMpzCertSpecs, lkContainersCertSpecs,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true, true_or]

/-- Shared arch-free verified `QbeUnit` for `LK-2a` RC bands (incl. active MT). -/
@[expose] def lk2aRcUnit : QbeUnit := ⟨lk2aRcNativeMod, lk2aRcNativeEnv, lk2aRcNativeMod_moduleOk⟩
/-- Shared arch-free verified `QbeUnit` for `LK-2a` `LkMpz` bridge & containers. -/
@[expose] def lk2aBridgeUnit : QbeUnit :=
  ⟨lk2aBridgeNativeMod, lk2aBridgeNativeEnv, lk2aBridgeNativeMod_moduleOk⟩
@[expose] def rcAbi : NativeAbi := .ofArgs #[.scratchPtr 0] #[2080]
@[expose] def rcDom : NativeDom := nativeArenaDom rcAbi
@[expose] def rcPost : NativePost := fun _ obs => obs.rc = lk2aRcExpected
@[expose] def bridgeAbi : NativeAbi := .ofArgs #[.scratchPtr 0] #[512]
@[expose] def bridgeDom : NativeDom := nativeArenaDom bridgeAbi
@[expose] def bridgePost : NativePost := fun _ obs => obs.rc = lk2aBridgeExpected

theorem rc_callSpec : QbeCallSpec lk2aRcUnit "lk2a_rc_bands_native" rcAbi rcDom rcPost :=
  scratch_callSpec (U := lk2aRcUnit) (drv := lk2a_rc_bands_native) (sz := 2080)
    (exp := lk2aRcExpected) (by simp [lk2aRcUnit, lk2aRcNativeMod]) rfl rfl
    fun p R m Q X hfit hm hQ => by
      dsimp only [lk2aRcUnit, lk2aRcNativeEnv, lkDriverEnv, lk2a_rc_bands_native]
      exact (Env.override_pos List.mem_cons_self).mpr (Or.inl ⟨⟨rfl, rfl, rfl⟩, ⟨R, hfit, hm, hQ⟩⟩)

theorem bridge_callSpec :
    QbeCallSpec lk2aBridgeUnit "lk2a_bridge_cont_native" bridgeAbi bridgeDom bridgePost :=
  scratch_callSpec (U := lk2aBridgeUnit) (drv := lk2a_bridge_cont_native) (sz := 512)
    (exp := lk2aBridgeExpected) (by simp [lk2aBridgeUnit, lk2aBridgeNativeMod]) rfl rfl
    fun p R m Q X hfit hm hQ => by
      dsimp only [lk2aBridgeUnit, lk2aBridgeNativeEnv, lkDriverEnv, lk2a_bridge_cont_native]
      exact (Env.override_pos List.mem_cons_self).mpr (Or.inl ⟨⟨rfl, rfl, rfl⟩, ⟨R, hfit, hm, hQ⟩⟩)

@[expose] def rcProc : NativeProc :=
  { unit := lk2aRcUnit, fn := "lk2a_rc_bands_native", abi := rcAbi,
    dom := rcDom, post := rcPost, spec := rc_callSpec }
@[expose] def bridgeProc : NativeProc :=
  { unit := lk2aBridgeUnit, fn := "lk2a_bridge_cont_native", abi := bridgeAbi,
    dom := bridgeDom, post := bridgePost, spec := bridge_callSpec }
theorem rcDom_empty : rcDom #[] = true := rfl
theorem bridgeDom_empty : bridgeDom #[] = true := rfl

end

/-! ## 5. Complete `<= std3` Axiom Hygiene Guards (100% of Exported Theorems, `P2-7`) -/

#assert_std3 lkRuntimeCert
#assert_std3 lkRuntimeCertMod_moduleOk
#assert_std3 nv_lk_rc_bands_and_persist_noop
#assert_std3 nv_lk_mpz_boundary_and_rb_empty
#assert_std3 nv_lk_mt_active_rc_roundtrip
#assert_std3 lk2aRcNativeMod_moduleOk
#assert_std3 lk2aBridgeNativeMod_moduleOk
#assert_std3 rc_callSpec
#assert_std3 bridge_callSpec

-- Exhaustive `<= std3` check over EVERY public theorem exported by this module (`P2-7`).
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let mut checked : Nat := 0
  for (nm, ci) in env.constants.map₂ do
    if let .thmInfo _ := ci then
      if !Lean.isPrivateName nm then
        Lean.withCurrHeartbeats (LeanQbe.T.Native.Std3Guard.checkDeclStd3 nm)
        checked := checked + 1
  if checked < 60 then
    throwError "expected >= 60 public Cert theorems checked for std3, got {checked}"

end LeanQbe.T.Examples.LeanKernel.Runtime.Cert
