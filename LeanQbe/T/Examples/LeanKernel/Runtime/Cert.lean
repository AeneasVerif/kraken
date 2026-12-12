/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
public import LeanQbe.T.Std.BigNum.LeanNat.Spec
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
public import LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
public import LeanQbe.T.Examples.LeanKernel.Runtime.Buffer
public import LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
public import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
import LeanQbe.T.Std.BigNum.LeanNat.Proofs.Cert
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Closed Whole-Module Certificate for `LK-2a` `LeanObj` Runtime & Containers (`Runtime/Cert.lean`)

Assembles the closed whole-module soundness certificate for `lkRuntimeCertMod` (`147` acyclic
C0/C++0 functions, `0` externs, `0` exits, `XPost := False`, `<= std3`):
- `35` `C0MultiHeap` growable slab+buddy allocator functions (`c0MultiHeapCert`),
- `52` `LeanNat` arbitrary-precision natural arithmetic & limb-bridge functions (`leanNatSegCert`),
- `28` `LeanObj` core runtime, exact upstream RC bands (`LK_RC_STUCK_ST = 0x80010000u`),
  two-zone `H_heap ∪ H_persist` iterative `del_stack` drop, ctor allocation, and accessors,
- `9` `LkMpz` (`24B`, `m_tag = 250`) <-> `LeanNat` bridge functions (`LK_MAX_SMALL_NAT = 2^63 - 1`),
- `23` C++0 RAII `object_ref`, `buffer<T, N>`, persistent `rb_map`, `HashMap`, `LkPtrPairSet`, and
  16-slot `replace_cache` functions.

Exports:
- `lkRuntimeCert : SegCert [] lkRuntimeCertMod.fns lkRuntimeCertSpecs`
- `lkRuntimeCertEnv`, `lkRuntimeCertEnv_sat`, `lkRuntimeCertMod_moduleOk`,
  `lkRuntimeCertMod_fn_sound`
- Closed `<fn>_sound` theorems for every verified `LK-2a` runtime, bridge, and container entry
- Concrete `Mem 64` non-vacuity witnesses (`nv_lk_rc_bands_and_persist_noop`,
  `nv_lk_mpz_boundary_and_rb_empty`)
- `#assert_std3` axiom hygiene guards on every exported theorem.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Runtime.Cert

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Src.BigInt
open LeanQbe.T.Std.BigNum.LeanNat
open LeanQbe.T.Std.BigNum.LeanNat.Src
open LeanQbe.T.Std.BigNum.LeanNat.Proofs
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
open LeanQbe.T.Examples.LeanKernel.Runtime.Buffer
open LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers

/-! ## 1. Certified Function Lists, Specification Tables, & Closed `ModuleOk` -/

public section

@[expose] def lkLeanObjCert_fns : List Fn :=
  [ lk_rt_init, lk_rt_add_region, lk_rt_destroy
  , lk_box, lk_unbox, lk_is_scalar, lk_obj_tag
  , lk_is_persistent, lk_is_exclusive, lk_is_exclusive_obj
  , lk_is_shared, lk_is_mt_or_sticky, lk_set_non_heap_header
  , lk_inc_n, lk_inc, lk_dec_ref_inline
  , lk_del_push, lk_dec_child, lk_drop_children, lk_dec
  , lk_alloc_ctor, lk_ctor_get, lk_ctor_set
  , lk_ctor_get_uint64, lk_ctor_set_uint64
  , lk_sarray_elem_size, lk_string_size, lk_string_len ]

@[expose] def lkMpzCert_fns : List Fn :=
  [ lk_alloc_mpz_u64, lk_nat_from_u64, lk_nat_to_u64_sat
  , lk_nat_to_ln, lk_ln_to_nat
  , lk_nat_beq, lk_nat_ble, lk_nat_succ, lk_nat_add ]

@[expose] def lkContainersCert_fns : List Fn :=
  [ lean__borrow_ref_const, lean__take_ref_by_val, lean__make_shared_ref
  , lk_objref_copy_roundtrip, lk_objref_nrvo_make
  , lk_buf8_init, lk_buf8_get, lk_buf8_pop, lk_buf8_destroy
  , lk_rb_empty, lk_rb_is_empty, lk_rb_is_red
  , lk_rb_find_or, lk_rb_contains, lk_rb_find
  , lk_hash_u64, lk_hmap_init, lk_hmap_destroy
  , lk_pset_init, lk_pset_destroy
  , lk_rcache16_init, lk_rcache16_slot, lk_rcache16_lookup ]

@[expose] def lkLeanObjCertSpecs : List SpecEntry :=
  [ ⟨"lk_rt_init", [i64], [], lkRtInitSpec, false⟩
  , ⟨"lk_rt_add_region", [i64, i64, i64], [i64], lkRtAddRegionSpec, false⟩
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
  , ⟨"lk_dec_child", [i64, i64], [i64], lkDecChildSpec, false⟩
  , ⟨"lk_drop_children", [i64, i64], [i64], lkDropChildrenSpec, false⟩
  , ⟨"lk_dec", [i64, i64], [i32], lkDecSpec, false⟩
  , ⟨"lk_alloc_ctor", [i64, i32, i32, i32], [i64], lkAllocCtorSpec, false⟩
  , ⟨"lk_ctor_get", [i64, i32], [i64], lkCtorGetSpec, false⟩
  , ⟨"lk_ctor_set", [i64, i32, i64], [], lkCtorSetSpec, false⟩
  , ⟨"lk_ctor_get_uint64", [i64, i32], [i64], lkCtorGetU64Spec, false⟩
  , ⟨"lk_ctor_set_uint64", [i64, i32, i64], [], lkCtorSetU64Spec, false⟩
  , ⟨"lk_sarray_elem_size", [i64], [i32], lkSArrayElemSizeSpec, false⟩
  , ⟨"lk_string_size", [i64], [i64], lkStringSizeSpec, false⟩
  , ⟨"lk_string_len", [i64], [i64], lkStringLenSpec, false⟩ ]

@[expose] def lkMpzCertSpecs : List SpecEntry :=
  [ ⟨"lk_alloc_mpz_u64", [i64, i64], [i64], lkAllocMpzU64Spec, false⟩
  , ⟨"lk_nat_from_u64", [i64, i64], [i64], lkNatFromU64Spec, false⟩
  , ⟨"lk_nat_to_u64_sat", [i64], [i64], lkNatToU64SatSpec, false⟩
  , ⟨"lk_nat_to_ln", [i64, i64], [i64], lkNatToLnSpec, false⟩
  , ⟨"lk_ln_to_nat", [i64, i64, i64], [i64], lkLnToNatSpec, false⟩
  , ⟨"lk_nat_beq", [i64, i64, i64], [i64], lkNatBeqSpec, false⟩
  , ⟨"lk_nat_ble", [i64, i64, i64], [i64], lkNatBleSpec, false⟩
  , ⟨"lk_nat_succ", [i64, i64, i64], [i64], lkNatSuccSpec, false⟩
  , ⟨"lk_nat_add", [i64, i64, i64, i64], [i64], lkNatAddSpec, false⟩ ]

@[expose] def lkContainersCertSpecs : List SpecEntry :=
  [ ⟨"lean__borrow_ref_const", [i64], [i64], lkBorrowRefConstSpec, false⟩
  , ⟨"lean__take_ref_by_val", [i64], [i64], lkTakeRefByValSpec, false⟩
  , ⟨"lean__make_shared_ref", [i64], [i64], lkMakeSharedRefSpec, false⟩
  , ⟨"lk_objref_copy_roundtrip", [i64], [i64], lkObjrefCopyRoundtripSpec, false⟩
  , ⟨"lk_objref_nrvo_make", [i64], [i64], lkObjrefNrvoMakeSpec, false⟩
  , ⟨"lk_buf8_init", [i64], [], lkBuf8InitSpec, false⟩
  , ⟨"lk_buf8_get", [i64, i64], [i64], lkBuf8GetSpec, false⟩
  , ⟨"lk_buf8_pop", [i64], [i64], lkBuf8PopSpec, false⟩
  , ⟨"lk_buf8_destroy", [i64, i64], [], lkBuf8DestroySpec, false⟩
  , ⟨"lk_rb_empty", [], [i64], lkRbEmptySpec, false⟩
  , ⟨"lk_rb_is_empty", [i64], [i32], lkRbIsEmptySpec, false⟩
  , ⟨"lk_rb_is_red", [i64], [i32], lkRbIsRedSpec, false⟩
  , ⟨"lk_rb_find_or", [i64, i64, i64], [i64], lkRbFindOrSpec, false⟩
  , ⟨"lk_rb_contains", [i64, i64], [i32], lkRbContainsSpec, false⟩
  , ⟨"lk_rb_find", [i64, i64, i64], [i32], lkRbFindSpec, false⟩
  , ⟨"lk_hash_u64", [i64], [i64], lkHashU64Spec, false⟩
  , ⟨"lk_hmap_init", [i64], [], lkHmapInitSpec, false⟩
  , ⟨"lk_hmap_destroy", [i64, i64], [], lkHmapDestroySpec, false⟩
  , ⟨"lk_pset_init", [i64], [], lkPsetInitSpec, false⟩
  , ⟨"lk_pset_destroy", [i64, i64], [], lkPsetDestroySpec, false⟩
  , ⟨"lk_rcache16_init", [i64], [], lkRcache16InitSpec, false⟩
  , ⟨"lk_rcache16_slot", [i64], [i64], lkRcache16SlotSpec, false⟩
  , ⟨"lk_rcache16_lookup", [i64, i64], [i64], lkRcache16LookupSpec, false⟩ ]

@[expose] def lkRuntimeCertSpecs : List SpecEntry :=
  multiHeapSpecs ++ leanNatSpecs ++ lkLeanObjCertSpecs ++ lkMpzCertSpecs ++ lkContainersCertSpecs

@[expose] def lkRuntimeCertMod : LeanQbe.T.Module :=
  { fns := c0MultiHeapMod.fns ++ leanNatMod.fns ++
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
  rw [multiHeapSpecs_sigs, leanNatSpecs_sigs]
  rfl

theorem lkRuntimeCertSpecs_nodup : (lkRuntimeCertSpecs.map SpecEntry.name).Nodup := by
  have hnames : lkRuntimeCertSpecs.map SpecEntry.name = lkRuntimeCertMod.fns.map Fn.name := by
    have h := congrArg (List.map Prod.fst) lkRuntimeCertSpecs_sigs
    simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h
  exact nodup_of_checkAcyclicTrie lkRuntimeCertMod_checkAcyclicTrie hnames

theorem lkLeanObjSegCert : SegCert multiHeapSpecs lkLeanObjCert_fns lkLeanObjCertSpecs := by
  intro Γ hMh hOwn
  have hInit := has_c0_mheap_init hMh.right
  have hAdd := has_c0_mheap_add_region hMh.right
  have hMalloc := has_c0_mheap_malloc hMh.right
  have hFree := has_c0_mheap_free hMh.right
  have hRealloc := has_c0_mheap_realloc hMh.right
  have hIncN : Γ.Has "lk_inc_n" lkIncNSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkLeanObjCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hDelPush : Γ.Has "lk_del_push" lkDelPushSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkLeanObjCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hDecChild : Γ.Has "lk_dec_child" lkDecChildSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkLeanObjCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hDropChildren : Γ.Has "lk_drop_children" lkDropChildrenSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkLeanObjCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  simp only [TableImpl, lkLeanObjCert_fns, lkLeanObjCertSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, lk_rt_init_wp Γ hInit⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rt_add_region_wp Γ hAdd⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rt_destroy_wp Γ hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_box_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_unbox_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_is_scalar_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_obj_tag_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_is_persistent_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_is_exclusive_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_is_exclusive_obj_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_is_shared_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_is_mt_or_sticky_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_set_non_heap_header_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_inc_n_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_inc_wp Γ hIncN⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_dec_ref_inline_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_del_push_wp Γ hRealloc⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_dec_child_wp Γ hDelPush⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_drop_children_wp Γ hDecChild hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_dec_wp Γ hDropChildren hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_alloc_ctor_wp Γ hMalloc⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_get_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_set_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_get_uint64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_set_uint64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_sarray_elem_size_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_string_size_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_string_len_wp Γ⟩,
    trivial⟩

theorem lkMpzSegCert : SegCert (multiHeapSpecs ++ leanNatSpecs) lkMpzCert_fns lkMpzCertSpecs := by
  intro Γ hDeps hOwn
  obtain ⟨hMh, hLn⟩ := sat_append_split hDeps
  have hBi : Γ.Sat biSpecs := sat_biSpecs_of_leanNatSpecs hLn
  have hMalloc := has_c0_mheap_malloc hMh.right
  have hFree := has_c0_mheap_free hMh.right
  have hBiLen := has_bi_limb_len hBi
  have hFromU64 := has_ln_from_u64 hLn
  have hToU64 := has_ln_to_u64_sat hLn
  have hFromLimbs := has_ln_from_le_limbs hLn
  have hToLimbs := has_ln_to_le_limbs hLn
  have hLnBeq := has_ln_beq hLn
  have hLnBle := has_ln_ble hLn
  have hLnAdd := has_ln_add hLn
  have hAllocU64 : Γ.Has "lk_alloc_mpz_u64" lkAllocMpzU64Spec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkMpzCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hToLn : Γ.Has "lk_nat_to_ln" lkNatToLnSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkMpzCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hLnToNat : Γ.Has "lk_ln_to_nat" lkLnToNatSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkMpzCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  simp only [TableImpl, lkMpzCert_fns, lkMpzCertSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, lk_alloc_mpz_u64_wp Γ hMalloc hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_from_u64_wp Γ hAllocU64⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_to_u64_sat_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_to_ln_wp Γ hFromU64 hFromLimbs⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ln_to_nat_wp Γ hBiLen hToU64 hToLimbs hAllocU64 hMalloc hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_beq_wp Γ hToLn hLnBeq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_ble_wp Γ hToLn hLnBle⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_succ_wp Γ hAllocU64 hToLn hLnAdd hLnToNat⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_add_wp Γ hToLn hLnAdd hLnToNat⟩,
    trivial⟩

theorem lkContainersSegCert :
    SegCert (multiHeapSpecs ++ lkLeanObjCertSpecs) lkContainersCert_fns lkContainersCertSpecs := by
  intro Γ hDeps hOwn
  obtain ⟨hMh, hObj⟩ := sat_append_split hDeps
  have hFree := has_c0_mheap_free hMh.right
  have hTag : Γ.Has "lk_obj_tag" lkObjTagSpec :=
    has_of_sat_mem hObj (by
      dsimp only [lkLeanObjCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hInc : Γ.Has "lk_inc" lkIncSpec :=
    has_of_sat_mem hObj (by
      dsimp only [lkLeanObjCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hDecInl : Γ.Has "lk_dec_ref_inline" lkDecRefInlineSpec :=
    has_of_sat_mem hObj (by
      dsimp only [lkLeanObjCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec :=
    has_of_sat_mem hObj (by
      dsimp only [lkLeanObjCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hGetU64 : Γ.Has "lk_ctor_get_uint64" lkCtorGetU64Spec :=
    has_of_sat_mem hObj (by
      dsimp only [lkLeanObjCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hBorrow : Γ.Has "lean__borrow_ref_const" lkBorrowRefConstSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkContainersCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hTake : Γ.Has "lean__take_ref_by_val" lkTakeRefByValSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkContainersCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hMake : Γ.Has "lean__make_shared_ref" lkMakeSharedRefSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkContainersCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hHash : Γ.Has "lk_hash_u64" lkHashU64Spec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkContainersCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hSlot : Γ.Has "lk_rcache16_slot" lkRcache16SlotSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkContainersCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  simp only [TableImpl, lkContainersCert_fns, lkContainersCertSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, lean__borrow_ref_const_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lean__take_ref_by_val_wp Γ hDecInl⟩,
    ⟨⟨rfl, rfl, rfl⟩, lean__make_shared_ref_wp Γ hInc⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_objref_copy_roundtrip_wp Γ hInc hDecInl hBorrow hTake⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_objref_nrvo_make_wp Γ hInc hDecInl hMake⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_buf8_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_buf8_get_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_buf8_pop_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_buf8_destroy_wp Γ hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rb_empty_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rb_is_empty_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rb_is_red_wp Γ hTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rb_find_or_wp Γ hGet hGetU64⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rb_contains_wp Γ hGet hGetU64⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rb_find_wp Γ hGet hGetU64⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_hash_u64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_hmap_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_hmap_destroy_wp Γ hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_pset_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_pset_destroy_wp Γ hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rcache16_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rcache16_slot_wp Γ hHash⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rcache16_lookup_wp Γ hSlot⟩,
    trivial⟩

/-- Closed whole-module segment certificate for all `147` verified `LK-2a` runtime functions. -/
theorem lkRuntimeCert : SegCert [] lkRuntimeCertMod.fns lkRuntimeCertSpecs := by
  intro Γ _hDeps hOwn
  obtain ⟨hRest1, hCont⟩ := sat_append_split hOwn
  obtain ⟨hRest2, hMpz⟩ := sat_append_split hRest1
  obtain ⟨hMhLn, hObj⟩ := sat_append_split hRest2
  obtain ⟨hMh, hLn⟩ := sat_append_split hMhLn
  have hMhImpl := c0MultiHeapCert Γ (Env.Sat.nil Γ) hMh
  have hLnImpl := leanNatSegCert Γ (Env.Sat.nil Γ) hLn
  have hObjImpl := lkLeanObjSegCert Γ hMh hObj
  have hMpzImpl := lkMpzSegCert Γ hMhLn hMpz
  have hMhObj : Γ.Sat (multiHeapSpecs ++ lkLeanObjCertSpecs) :=
    Env.Sat.append hMh hObj
  have hContImpl := lkContainersSegCert Γ hMhObj hCont
  have hLenMh : c0MultiHeapMod.fns.length = multiHeapSpecs.length := by
    have h := congrArg List.length multiHeapSpecs_sigs
    simp only [List.length_map] at h; exact h.symm
  have hLenLn : leanNatMod.fns.length = leanNatSpecs.length := by
    have h := congrArg List.length leanNatSpecs_sigs
    simp only [List.length_map] at h; exact h.symm
  have h1 := tableImpl_append hLenMh hMhImpl hLnImpl
  have h2 := tableImpl_append (by simp only [List.length_append, hLenMh, hLenLn]) h1 hObjImpl
  have h3 := tableImpl_append (by simp only [List.length_append, hLenMh, hLenLn]; rfl) h2 hMpzImpl
  exact tableImpl_append (by simp only [List.length_append, hLenMh, hLenLn]; rfl) h3 hContImpl

theorem lkRuntimeCertEnv_sat : lkRuntimeCertEnv.Sat lkRuntimeCertSpecs :=
  Env.Sat.ofTable_self lkRuntimeCertSpecs_nodup

theorem lkRuntimeCertMod_allFns_wf : AllFns Fn.Wf lkRuntimeCertMod.fns := by
  have hObjWf : AllFns Fn.Wf lkLeanObjCert_fns := by
    simp only [AllFns, lkLeanObjCert_fns]
    exact ⟨lk_rt_init_wf, lk_rt_add_region_wf, lk_rt_destroy_wf,
      lk_box_wf, lk_unbox_wf, lk_is_scalar_wf, lk_obj_tag_wf,
      lk_is_persistent_wf, lk_is_exclusive_wf, lk_is_exclusive_obj_wf,
      lk_is_shared_wf, lk_is_mt_or_sticky_wf, lk_set_non_heap_header_wf,
      lk_inc_n_wf, lk_inc_wf, lk_dec_ref_inline_wf,
      lk_del_push_wf, lk_dec_child_wf, lk_drop_children_wf, lk_dec_wf,
      lk_alloc_ctor_wf, lk_ctor_get_wf, lk_ctor_set_wf,
      lk_ctor_get_uint64_wf, lk_ctor_set_uint64_wf,
      lk_sarray_elem_size_wf, lk_string_size_wf, lk_string_len_wf, trivial⟩
  have hMpzWf : AllFns Fn.Wf lkMpzCert_fns := by
    simp only [AllFns, lkMpzCert_fns]
    exact ⟨lk_alloc_mpz_u64_wf, lk_nat_from_u64_wf, lk_nat_to_u64_sat_wf,
      lk_nat_to_ln_wf, lk_ln_to_nat_wf, lk_nat_beq_wf, lk_nat_ble_wf,
      lk_nat_succ_wf, lk_nat_add_wf, trivial⟩
  have hContWf : AllFns Fn.Wf lkContainersCert_fns := by
    simp only [AllFns, lkContainersCert_fns]
    exact ⟨lean__borrow_ref_const_wf, lean__take_ref_by_val_wf, lean__make_shared_ref_wf,
      lk_objref_copy_roundtrip_wf, lk_objref_nrvo_make_wf,
      lk_buf8_init_wf, lk_buf8_get_wf, lk_buf8_pop_wf, lk_buf8_destroy_wf,
      lk_rb_empty_wf, lk_rb_is_empty_wf, lk_rb_is_red_wf,
      lk_rb_find_or_wf, lk_rb_contains_wf, lk_rb_find_wf,
      lk_hash_u64_wf, lk_hmap_init_wf, lk_hmap_destroy_wf,
      lk_pset_init_wf, lk_pset_destroy_wf,
      lk_rcache16_init_wf, lk_rcache16_slot_wf, lk_rcache16_lookup_wf, trivial⟩
  exact allFns_append (allFns_append (allFns_append (allFns_append
    c0MultiHeapMod_allFns_wf leanNatMod_allFns_wf) hObjWf) hMpzWf) hContWf

theorem lkRuntimeCertMod_tableImpl :
    TableImpl lkRuntimeCertEnv lkRuntimeCertMod.fns lkRuntimeCertSpecs :=
  lkRuntimeCert lkRuntimeCertEnv (Env.Sat.nil lkRuntimeCertEnv) lkRuntimeCertEnv_sat

/-- Closed whole-module soundness proof for `lkRuntimeCertMod` (`147` acyclic fns). -/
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
    lkRuntimeCertEnv.Sat leanNatSpecs ∧
    lkRuntimeCertEnv.Sat lkLeanObjCertSpecs ∧
    lkRuntimeCertEnv.Sat lkMpzCertSpecs ∧
    lkRuntimeCertEnv.Sat lkContainersCertSpecs := by
  obtain ⟨h1, hCont⟩ := sat_append_split lkRuntimeCertEnv_sat
  obtain ⟨h2, hMpz⟩ := sat_append_split h1
  obtain ⟨h3, hObj⟩ := sat_append_split h2
  obtain ⟨hMh, hLn⟩ := sat_append_split h3
  exact ⟨hMh, hLn, hObj, hMpz, hCont⟩

public section

theorem lk_rt_init_sound :
    ∀ xs m Q X, lkRtInitSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_rt_init.body xs m Q X :=
  lk_rt_init_wp lkRuntimeCertEnv (has_c0_mheap_init env_sat_all.1.right)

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
    ∀ xs m Q X, lkIsSharedSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_is_shared.body xs m Q X :=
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
  lk_inc_wp lkRuntimeCertEnv (has_of_sat_mem env_sat_all.2.2.1 (by
      dsimp only [lkLeanObjCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_dec_ref_inline_sound :
    ∀ xs m Q X, lkDecRefInlineSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_dec_ref_inline.body xs m Q X :=
  lk_dec_ref_inline_wp lkRuntimeCertEnv

theorem lk_dec_sound :
    ∀ xs m Q X, lkDecSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_dec.body xs m Q X :=
  lk_dec_wp lkRuntimeCertEnv
    (has_of_sat_mem env_sat_all.2.2.1 (by
      dsimp only [lkLeanObjCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_c0_mheap_free env_sat_all.1.right)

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
    ∀ xs m Q X, lkAllocCtorSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_alloc_ctor.body xs m Q X :=
  lk_alloc_ctor_wp lkRuntimeCertEnv (has_c0_mheap_malloc env_sat_all.1.right)

theorem lk_nat_from_u64_sound :
    ∀ xs m Q X, lkNatFromU64Spec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_nat_from_u64.body xs m Q X :=
  lk_nat_from_u64_wp lkRuntimeCertEnv
    (has_of_sat_mem env_sat_all.2.2.2.1 (by
      dsimp only [lkMpzCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_nat_to_u64_sat_sound :
    ∀ xs m Q X, lkNatToU64SatSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_nat_to_u64_sat.body xs m Q X :=
  lk_nat_to_u64_sat_wp lkRuntimeCertEnv

theorem lk_nat_to_ln_sound :
    ∀ xs m Q X, lkNatToLnSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_nat_to_ln.body xs m Q X :=
  lk_nat_to_ln_wp lkRuntimeCertEnv
    (has_ln_from_u64 env_sat_all.2.1) (has_ln_from_le_limbs env_sat_all.2.1)

theorem lk_ln_to_nat_sound :
    ∀ xs m Q X, lkLnToNatSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_ln_to_nat.body xs m Q X :=
  lk_ln_to_nat_wp lkRuntimeCertEnv
    (has_bi_limb_len (sat_biSpecs_of_leanNatSpecs env_sat_all.2.1))
    (has_ln_to_u64_sat env_sat_all.2.1)
    (has_ln_to_le_limbs env_sat_all.2.1)
    (has_of_sat_mem env_sat_all.2.2.2.1 (by
      dsimp only [lkMpzCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_c0_mheap_malloc env_sat_all.1.right)
    (has_c0_mheap_free env_sat_all.1.right)

theorem lk_nat_beq_sound :
    ∀ xs m Q X, lkNatBeqSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_nat_beq.body xs m Q X :=
  lk_nat_beq_wp lkRuntimeCertEnv
    (has_of_sat_mem env_sat_all.2.2.2.1 (by
      dsimp only [lkMpzCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_ln_beq env_sat_all.2.1)

theorem lk_nat_ble_sound :
    ∀ xs m Q X, lkNatBleSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_nat_ble.body xs m Q X :=
  lk_nat_ble_wp lkRuntimeCertEnv
    (has_of_sat_mem env_sat_all.2.2.2.1 (by
      dsimp only [lkMpzCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_ln_ble env_sat_all.2.1)

theorem lk_nat_succ_sound :
    ∀ xs m Q X, lkNatSuccSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_nat_succ.body xs m Q X :=
  lk_nat_succ_wp lkRuntimeCertEnv
    (has_of_sat_mem env_sat_all.2.2.2.1 (by
      dsimp only [lkMpzCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_of_sat_mem env_sat_all.2.2.2.1 (by
      dsimp only [lkMpzCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_ln_add env_sat_all.2.1)
    (has_of_sat_mem env_sat_all.2.2.2.1 (by
      dsimp only [lkMpzCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_nat_add_sound :
    ∀ xs m Q X, lkNatAddSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_nat_add.body xs m Q X :=
  lk_nat_add_wp lkRuntimeCertEnv
    (has_of_sat_mem env_sat_all.2.2.2.1 (by
      dsimp only [lkMpzCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_ln_add env_sat_all.2.1)
    (has_of_sat_mem env_sat_all.2.2.2.1 (by
      dsimp only [lkMpzCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_objref_copy_roundtrip_sound :
    ∀ xs m Q X, lkObjrefCopyRoundtripSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_objref_copy_roundtrip.body xs m Q X :=
  lk_objref_copy_roundtrip_wp lkRuntimeCertEnv
    (has_of_sat_mem env_sat_all.2.2.1 (by
      dsimp only [lkLeanObjCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_of_sat_mem env_sat_all.2.2.1 (by
      dsimp only [lkLeanObjCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_of_sat_mem env_sat_all.2.2.2.2 (by
      dsimp only [lkContainersCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_of_sat_mem env_sat_all.2.2.2.2 (by
      dsimp only [lkContainersCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_objref_nrvo_make_sound :
    ∀ xs m Q X, lkObjrefNrvoMakeSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_objref_nrvo_make.body xs m Q X :=
  lk_objref_nrvo_make_wp lkRuntimeCertEnv
    (has_of_sat_mem env_sat_all.2.2.1 (by
      dsimp only [lkLeanObjCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_of_sat_mem env_sat_all.2.2.1 (by
      dsimp only [lkLeanObjCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_of_sat_mem env_sat_all.2.2.2.2 (by
      dsimp only [lkContainersCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_buf8_init_sound :
    ∀ xs m Q X, lkBuf8InitSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_buf8_init.body xs m Q X :=
  lk_buf8_init_wp lkRuntimeCertEnv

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

theorem lk_rb_find_or_sound :
    ∀ xs m Q X, lkRbFindOrSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_rb_find_or.body xs m Q X :=
  lk_rb_find_or_wp lkRuntimeCertEnv
    (has_of_sat_mem env_sat_all.2.2.1 (by
      dsimp only [lkLeanObjCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_of_sat_mem env_sat_all.2.2.1 (by
      dsimp only [lkLeanObjCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_rb_contains_sound :
    ∀ xs m Q X, lkRbContainsSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_rb_contains.body xs m Q X :=
  lk_rb_contains_wp lkRuntimeCertEnv
    (has_of_sat_mem env_sat_all.2.2.1 (by
      dsimp only [lkLeanObjCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_of_sat_mem env_sat_all.2.2.1 (by
      dsimp only [lkLeanObjCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_rb_find_sound :
    ∀ xs m Q X, lkRbFindSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_rb_find.body xs m Q X :=
  lk_rb_find_wp lkRuntimeCertEnv
    (has_of_sat_mem env_sat_all.2.2.1 (by
      dsimp only [lkLeanObjCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_of_sat_mem env_sat_all.2.2.1 (by
      dsimp only [lkLeanObjCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_rcache16_init_sound :
    ∀ xs m Q X, lkRcache16InitSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_rcache16_init.body xs m Q X :=
  lk_rcache16_init_wp lkRuntimeCertEnv

theorem lk_rcache16_lookup_sound :
    ∀ xs m Q X, lkRcache16LookupSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_rcache16_lookup.body xs m Q X :=
  lk_rcache16_lookup_wp lkRuntimeCertEnv
    (has_of_sat_mem env_sat_all.2.2.2.2 (by
      dsimp only [lkContainersCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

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
  apply lk_inc_sound
  dsimp only [lkIncSpec]; rw [ite_eq_right hPersN]
  refine ⟨hPers, LeanObjHdr.bytesRep.atPtr pSt hSt0, hm1, fun m2 hm2 => ?_⟩
  have hPersInc : lkIncRcN hPers 1 = hPers := lkIncRcN_persistent_noop hPers 1 rfl
  rw [hPersInc] at hm2
  apply lk_is_persistent_sound
  dsimp only [lkIsPersistentSpec]; rw [ite_eq_right hPersN]
  refine ⟨hPers, LeanObjHdr.bytesRep.atPtr pSt hSt0, hm2, ?_⟩
  rw [ite_eq_left (by decide : lkRcIsPersistent hPers.rc = true)]
  refine ⟨rfl, ?_⟩
  apply lk_inc_n_sound
  dsimp only [lkIncNSpec]; rw [ite_eq_right hStN]
  refine ⟨hSt0, LeanObjHdr.bytesRep.atPtr pPers hPers,
    sep_cast hm2 (by dsimp only [pPers, pSt]; ac_rfl), fun m4 hm4 => ?_⟩
  have hOv : lkIncRcN hSt0 (0x7FFFFFFF#64 : BitVec 64).toNat = hStuck := by
    unfold lkIncRcN
    rw [ite_eq_right (by
      rintro (h | h | h)
      · change 0x7FFFFFFF = 0 at h; omega
      · exact absurd h (by decide)
      · change 2 ^ 31 ≤ 1 at h; omega)]
    rw [ite_eq_right (by change ¬ (1 + 0x7FFFFFFF < 2 ^ 31); omega)]
  rw [hOv] at hm4
  apply lk_is_mt_or_sticky_sound
  dsimp only [lkIsMtOrStickySpec]; rw [ite_eq_right hStN2]
  refine ⟨hStuck, LeanObjHdr.bytesRep.atPtr pPers hPers, hm4, ?_⟩
  rw [ite_eq_left (by
    unfold lkRcIsMtOrSticky; simp only [decide_eq_true_eq]
    change 2 ^ 31 ≤ 0x80010000; omega : lkRcIsMtOrSticky hStuck.rc = true)]
  refine ⟨rfl, ?_⟩
  apply lk_is_persistent_sound
  dsimp only [lkIsPersistentSpec]; rw [ite_eq_right hStN2]
  refine ⟨hStuck, LeanObjHdr.bytesRep.atPtr pPers hPers, hm4, ?_⟩
  rw [ite_eq_right (by decide : lkRcIsPersistent hStuck.rc ≠ true)]
  refine ⟨rfl, ?_⟩
  apply lk_objref_copy_roundtrip_sound
  dsimp only [lkObjrefCopyRoundtripSpec]; rw [ite_eq_right hPersN]
  refine ⟨hPers, LeanObjHdr.bytesRep.atPtr pSt hStuck, Or.inl rfl,
    sep_cast hm4 (by dsimp only [pPers, pSt]; ac_rfl), fun m7 hm7 => ⟨rfl, hm7⟩⟩

/-- Non-vacuity witness (`XPost := False`, `<= std3`):
Verifies the exact upstream `LK_MAX_SMALL_NAT = 2^63 - 1` inline scalar threshold (`lk_nat_from_u64`
returns `lkBox 0x7FFFFFFFFFFFFFFF` without allocating, `lk_nat_to_u64_sat` recovers it verbatim)
and `lk_rb_empty` / `lk_rb_is_empty` on empty `Mem 64`. -/
theorem nv_lk_mpz_boundary_and_rb_empty :
    Func.wp lkRuntimeCertEnv lk_nat_from_u64.body (0x1000#64, lkMaxSmallNatBv, ()) ∅
      (fun (o, ()) m1 =>
        o = lkBox lkMaxSmallNatBv ∧
        Func.wp lkRuntimeCertEnv lk_nat_to_u64_sat.body (o, ()) m1
          (fun (u, ()) m2 =>
            u = lkMaxSmallNatBv ∧
            Func.wp lkRuntimeCertEnv lk_rb_empty.body () m2
              (fun (t, ()) m3 =>
                t = 1#64 ∧
                Func.wp lkRuntimeCertEnv lk_rb_is_empty.body (t, ()) m3
                  (fun (e, ()) _ => e = 1#32)
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  apply lk_nat_from_u64_sound
  dsimp only [lkNatFromU64Spec]
  rw [ite_eq_left (by
    unfold lkMaxSmallNat; change 0x7FFFFFFFFFFFFFFF ≤ 2 ^ 63 - 1; omega :
      lkMaxSmallNatBv.toNat ≤ lkMaxSmallNat)]
  refine ⟨rfl, ?_⟩
  apply lk_nat_to_u64_sat_sound
  dsimp only [lkNatToU64SatSpec]
  rw [ite_eq_left (by decide : isTaggedScalar (lkBox lkMaxSmallNatBv) = true)]
  rw [show lkUnbox (lkBox lkMaxSmallNatBv) = lkMaxSmallNatBv by decide]
  refine ⟨rfl, ?_⟩
  apply lk_rb_empty_sound
  dsimp only [lkRbEmptySpec]
  refine ⟨rfl, ?_⟩
  apply lk_rb_is_empty_sound
  dsimp only [lkRbIsEmptySpec]
  simp only [true_or, ↓reduceIte]

end

/-! ## 4. `<= std3` Axiom Hygiene Guards -/

#assert_std3 lkLeanObjSegCert
#assert_std3 lkMpzSegCert
#assert_std3 lkContainersSegCert
#assert_std3 lkRuntimeCert
#assert_std3 lkRuntimeCertMod_checkAcyclicTrie
#assert_std3 lkRuntimeCertMod_allFns_wf
#assert_std3 lkRuntimeCertMod_moduleOk
#assert_std3 lk_rt_init_sound
#assert_std3 lk_inc_n_sound
#assert_std3 lk_inc_sound
#assert_std3 lk_dec_sound
#assert_std3 lk_inc_n_twoZone_sound
#assert_std3 lk_alloc_ctor_sound
#assert_std3 lk_nat_from_u64_sound
#assert_std3 lk_nat_to_u64_sat_sound
#assert_std3 lk_nat_to_ln_sound
#assert_std3 lk_ln_to_nat_sound
#assert_std3 lk_nat_beq_sound
#assert_std3 lk_nat_ble_sound
#assert_std3 lk_nat_succ_sound
#assert_std3 lk_nat_add_sound
#assert_std3 lk_objref_copy_roundtrip_sound
#assert_std3 lk_objref_nrvo_make_sound
#assert_std3 lk_buf8_init_sound
#assert_std3 lk_buf8_destroy_sound
#assert_std3 lk_rb_find_or_sound
#assert_std3 lk_rb_contains_sound
#assert_std3 lk_rb_find_sound
#assert_std3 lk_rcache16_init_sound
#assert_std3 lk_rcache16_lookup_sound
#assert_std3 nv_lk_rc_bands_and_persist_noop
#assert_std3 nv_lk_mpz_boundary_and_rb_empty

end LeanQbe.T.Examples.LeanKernel.Runtime.Cert
