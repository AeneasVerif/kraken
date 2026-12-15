/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.LeanKernel.Core.Cert
public import LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsWhnf
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Proofs
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.ProofsAccelExt
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.MutationTest
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Closed Whole-Module Certificate for C++0 TypeChecker Acceleration (`TypeChecker/Cert`)

Architecture-free (`0` `Amd64`/`Arm64`/`Kraken.{X64,AArch64}` imports, `XPost := False`,
`<= std3`, `0` `sorry`) closed certificate assembling:
1. **Closed 174-function `ModuleOk` & `QbeUnit` (`lkTcHelpersMod`, `lkTcHelpersUnit`)**:
   `164` certified `LK-2b` Core/Runtime functions (`lkCoreCert`) + `3` certified `LK-2c`
   WHNF-cache functions (`lk_hash_u64`, `lk_expr_is_ground`, `lk_whnf_cache_lookup`) + `7`
   pure C++0 TypeChecker helpers (`lk_cpp0_accel_hooks_init`, `lk_cpp0_whnf_ctx_is_synced`,
   `lk_cpp0_whnf_cache_put_ground`, `lk_cpp0_whnf_cache_put_ground_alloc`,
   `lk_cpp0_mk_nat_lit_expr`, `lk_cpp0_mk_prod_nat_nat_expr`, `lk_cpp0_mk_res_ok_pair_expr`).
2. **Closed 178-function `wpRoInd` Soundness (`lkTcFullMod`, `lkTcFullMod_wpRoInd_ok`)**:
   Extends `lkTcHelpersMod` with the real 8-byte function-pointer `callInd` C++0 entrypoints
   `lk_cpp0_try_reduce_accel`, `lk_cpp0_try_reduce_accel_gated`, `lk_cpp0_whnf_core_accel`,
   and `lk_cpp0_whnf_accel`, parametric over ANY open-world callback environment `Ψ : CodeSpecEnv`.
3. **Closed End-to-End `LkTypeCheckerAccelCert` Bundle**:
   Combines `ModuleOk`, `wpRoInd`, arbitrary-`lctx` `LkWhnfAccelTopSpec`, `JitWpBackend`
   composition (`lk_cpp0_whnf_accel_sound_with_jitWpBackend` &
   `lk_cpp0_whnf_core_accel_with_jitWpBackend`), and ALL `10` formal `¬ LkWhnfAccelTopSpec`
   mutation refutations (`MutationTest`).
4. **Concrete `Mem 64` Non-Vacuity Witness (`nv_lk_tc_accel_end_to_end`, `XPost := False`)**:
   Exercises `lk_cpp0_accel_hooks_init`, contradictory-`lctx` non-ground rejection (`0` callback
   invocation!), Mode-V callback hit + `ScopedAccelGuard` restore + ground cache store, and
   subsequent `lk_whnf_cache_lookup` cache hit on a concrete `Mem 64`!
5. **`#assert_std3` Axiom Hygiene Guards** on every exported theorem.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.Cert

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsWhnf
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Proofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.ProofsAccelExt
open LeanQbe.T.Examples.LeanKernel.TypeChecker.MutationTest

-- Architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "TypeChecker.Cert leaked arch imports: {arch.toList}"

/-! ## 1. Certified Function Lists, Specification Tables, `ModuleOk`, & `wpRoInd` -/

public section

@[expose] def lkTcWhnfBridge_fns : List Fn :=
  [ lk_hash_u64, lk_expr_is_ground, lk_whnf_cache_lookup ]

@[expose] def lkTcWhnfBridgeSpecs : List SpecEntry :=
  [ ⟨"lk_hash_u64", [i64], [i64], lkHashU64Spec, false⟩
  , ⟨"lk_expr_is_ground", [i64], [i32], lkExprIsGroundSpec, false⟩
  , ⟨"lk_whnf_cache_lookup", [i64, i64], [i64], lkWhnfCacheLookupSpec, false⟩ ]

@[expose] def lkTcHelpersOwnSpecs : List SpecEntry :=
  [ ⟨"lk_cpp0_accel_hooks_init", [i64, i64, i64, i32], [], lkCpp0AccelHooksInitSpec, false⟩
  , ⟨"lk_cpp0_whnf_ctx_is_synced", [i64], [i32], lkCpp0WhnfCtxIsSyncedSpec, false⟩
  , ⟨"lk_cpp0_whnf_cache_put_ground", [i64, i64, i64], [i64], lkCpp0WhnfCachePutGroundSpec, false⟩
  , ⟨"lk_cpp0_whnf_cache_put_ground_alloc", [i64, i64, i64, i64], [i64],
      lkCpp0WhnfCachePutGroundAllocSpec, false⟩
  , ⟨"lk_cpp0_mk_nat_lit_expr", [i64, i64], [i64],
      lkCpp0MkNatLitExprSpec (lkLitMkSpec 0) lkExprMkLitSpec, false⟩
  , ⟨"lk_cpp0_mk_prod_nat_nat_expr", [i64, i64, i64, i64], [i64],
      lkCpp0MkProdNatNatExprSpec (lkCpp0MkNatLitExprSpec (lkLitMkSpec 0) lkExprMkLitSpec), false⟩
  , ⟨"lk_cpp0_mk_res_ok_pair_expr", [i64, i64, i64, i64, i64], [i64],
      lkCpp0MkResOkPairExprSpec
        (lkCpp0MkProdNatNatExprSpec (lkCpp0MkNatLitExprSpec (lkLitMkSpec 0) lkExprMkLitSpec)),
      false⟩ ]

@[expose] def lkTcHelpersSpecs : List SpecEntry :=
  lkCoreCertSpecs ++ lkTcWhnfBridgeSpecs ++ lkTcHelpersOwnSpecs

/-- Closed acyclic `174`-function helper module (`0` `callInd`, `0` externs, `0` exits). -/
@[expose] def lkTcHelpersMod : LeanQbe.T.Module :=
  { fns := lkCoreCertMod.fns ++ lkTcWhnfBridge_fns ++ lkTcAccelHelpers_fns
    externs := []
    exits := [] }

abbrev lkTcHelpersEnv : Env :=
  Env.ofTable lkTcHelpersSpecs

@[expose] def lkTcEntry_fns : List Fn :=
  [ lk_cpp0_try_reduce_accel, lk_cpp0_try_reduce_accel_gated
  , lk_cpp0_whnf_core_accel, lk_cpp0_whnf_accel ]

@[expose] def lkTcEntrySpecs (Ψ : CodeSpecEnv) : List SpecEntry :=
  [ ⟨"lk_cpp0_try_reduce_accel", [i64, i64, i64, i64], [i64], lkCpp0TryReduceAccelSpec Ψ, false⟩
  , ⟨"lk_cpp0_try_reduce_accel_gated", [i64, i64, i64, i64, i32], [i64],
      lkCpp0TryReduceAccelGatedSpec Ψ, false⟩
  , ⟨"lk_cpp0_whnf_core_accel", [i64, i64, i64, i64, i64, i64], [i64],
      lkCpp0WhnfCoreAccelSpec Ψ, false⟩
  , ⟨"lk_cpp0_whnf_accel", [i64, i64, i64, i64, i64, i64], [i64],
      lkCpp0WhnfAccelSpec Ψ, false⟩ ]

@[expose] def lkTcFullSpecs (Ψ : CodeSpecEnv) : List SpecEntry :=
  lkTcHelpersSpecs ++ lkTcEntrySpecs Ψ

/-- Full `178`-function acyclic C++0 TypeChecker + Core/Runtime module with real 8-byte
function pointer `.callInd` dispatch (`0` externs, `0` exits). -/
@[expose] def lkTcFullMod : LeanQbe.T.Module :=
  { fns := lkTcHelpersMod.fns ++ lkTcEntry_fns
    externs := []
    exits := [] }

abbrev lkTcFullEnv (Ψ : CodeSpecEnv) : Env :=
  Env.ofTable (lkTcFullSpecs Ψ)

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

theorem lkTcHelpersMod_checkAcyclicTrie : lkTcHelpersMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkTcFullMod_checkAcyclicTrie : lkTcFullMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkTcHelpersSpecs_sigs :
    lkTcHelpersSpecs.map SpecEntry.sig = lkTcHelpersMod.fns.map Fn.sig := by
  simp only [lkTcHelpersSpecs, lkTcHelpersMod, List.map_append]
  rw [lkCoreCertSpecs_sigs]
  rfl

theorem lkTcFullSpecs_sigs (Ψ : CodeSpecEnv) :
    (lkTcFullSpecs Ψ).map SpecEntry.sig = lkTcFullMod.fns.map Fn.sig := by
  simp only [lkTcFullSpecs, lkTcFullMod, List.map_append]
  rw [lkTcHelpersSpecs_sigs]
  rfl

theorem lkTcHelpersSpecs_nodup : (lkTcHelpersSpecs.map SpecEntry.name).Nodup := by
  have hnames : lkTcHelpersSpecs.map SpecEntry.name = lkTcHelpersMod.fns.map Fn.name := by
    have h := congrArg (List.map Prod.fst) lkTcHelpersSpecs_sigs
    simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h
  exact nodup_of_checkAcyclicTrie lkTcHelpersMod_checkAcyclicTrie hnames

theorem lkTcFullSpecs_nodup (Ψ : CodeSpecEnv) :
    ((lkTcFullSpecs Ψ).map SpecEntry.name).Nodup := by
  have hnames : (lkTcFullSpecs Ψ).map SpecEntry.name = lkTcFullMod.fns.map Fn.name := by
    have h := congrArg (List.map Prod.fst) (lkTcFullSpecs_sigs Ψ)
    simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h
  exact nodup_of_checkAcyclicTrie lkTcFullMod_checkAcyclicTrie hnames

theorem lkTcWhnfBridgeSegCert :
    SegCert lkCoreCertSpecs lkTcWhnfBridge_fns lkTcWhnfBridgeSpecs := by
  intro Γ hCore hOwn
  have hED : Γ.Has "lk_expr_data" lkExprDataSpec := has_of_sat_mem hCore (by
    dsimp only [lkCoreCertSpecs, lkCoreLeanObjSpecs]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ ?_)))
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hHash : Γ.Has "lk_hash_u64" lkHashU64Spec := has_of_sat_mem hOwn (by
    dsimp only [lkTcWhnfBridgeSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hGnd : Γ.Has "lk_expr_is_ground" lkExprIsGroundSpec := has_of_sat_mem hOwn (by
    dsimp only [lkTcWhnfBridgeSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  simp only [TableImpl, lkTcWhnfBridge_fns, lkTcWhnfBridgeSpecs]
  exact ⟨⟨⟨rfl, rfl, rfl⟩, lk_hash_u64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_is_ground_wp Γ hED⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_whnf_cache_lookup_wp Γ hGnd hHash⟩,
    trivial⟩

theorem lkTcHelpersOwnSegCert :
    SegCert (lkCoreCertSpecs ++ lkTcWhnfBridgeSpecs) lkTcAccelHelpers_fns lkTcHelpersOwnSpecs := by
  intro Γ hDep hOwn
  obtain ⟨hCore, hBr⟩ := sat_append_split hDep
  have hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec := has_of_sat_mem hCore (by
    dsimp only [lkCoreCertSpecs, multiHeapSpecs, mheapSpecs, e_c0_mheap_malloc]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ ?_))))
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hScal : Γ.Has "lk_is_scalar" lkIsScalarSpec := has_of_sat_mem hCore (by
    dsimp only [lkCoreCertSpecs, lkCoreLeanObjSpecs]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ ?_)))
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hInc : Γ.Has "lk_inc" lkIncSpec := has_of_sat_mem hCore (by
    dsimp only [lkCoreCertSpecs, lkCoreLeanObjSpecs]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ ?_)))
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hDec : Γ.Has "lk_dec" lkDecCoreSpec := has_of_sat_mem hCore (by
    dsimp only [lkCoreCertSpecs, lkCoreLeanObjSpecs]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ ?_)))
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hApp : Γ.Has "lk_expr_mk_app" lkExprMkAppSpec := has_of_sat_mem hCore (by
    dsimp only [lkCoreCertSpecs, lkCoreExprReplaceSpecs]
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hLit : Γ.Has "lk_lit_mk_nat" (lkLitMkSpec 0) := has_of_sat_mem hCore (by
    dsimp only [lkCoreCertSpecs, lkCoreExprReplaceSpecs]
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hELit : Γ.Has "lk_expr_mk_lit" lkExprMkLitSpec := has_of_sat_mem hCore (by
    dsimp only [lkCoreCertSpecs, lkCoreStrUpdatersSpecs]
    refine List.mem_append_right _ ?_
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hHash : Γ.Has "lk_hash_u64" lkHashU64Spec := has_of_sat_mem hBr (by
    dsimp only [lkTcWhnfBridgeSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hGnd : Γ.Has "lk_expr_is_ground" lkExprIsGroundSpec := has_of_sat_mem hBr (by
    dsimp only [lkTcWhnfBridgeSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hPut : Γ.Has "lk_cpp0_whnf_cache_put_ground" lkCpp0WhnfCachePutGroundSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkTcHelpersOwnSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hNatLit : Γ.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkSpec 0) lkExprMkLitSpec) := has_of_sat_mem hOwn (by
    dsimp only [lkTcHelpersOwnSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hProd : Γ.Has "lk_cpp0_mk_prod_nat_nat_expr"
      (lkCpp0MkProdNatNatExprSpec (lkCpp0MkNatLitExprSpec (lkLitMkSpec 0) lkExprMkLitSpec)) :=
    has_of_sat_mem hOwn (by
      dsimp only [lkTcHelpersOwnSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  simp only [TableImpl, lkTcAccelHelpers_fns, lkTcHelpersOwnSpecs]
  exact ⟨⟨⟨rfl, rfl, rfl⟩, lk_cpp0_accel_hooks_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cpp0_whnf_ctx_is_synced_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cpp0_whnf_cache_put_ground_wp Γ hScal hGnd hHash hInc⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cpp0_whnf_cache_put_ground_alloc_wp Γ hScal hGnd hMalloc hPut⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cpp0_mk_nat_lit_expr_wp Γ hLit hELit⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cpp0_mk_prod_nat_nat_expr_wp Γ hNatLit hInc hDec hApp⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cpp0_mk_res_ok_pair_expr_wp Γ hProd hInc hApp⟩,
    trivial⟩

/-- Whole-module segment certificate for all `174` certified acyclic functions of `lkTcHelpersMod`.
-/
theorem lkTcHelpersCert : SegCert [] lkTcHelpersMod.fns lkTcHelpersSpecs := by
  intro Γ _ hOwn
  obtain ⟨h0, hHlp⟩ := sat_append_split hOwn
  obtain ⟨hCore, hBr⟩ := sat_append_split h0
  have hCoreImpl := lkCoreCert Γ (Env.Sat.nil Γ) hCore
  have hBrImpl := lkTcWhnfBridgeSegCert Γ hCore hBr
  have hHlpImpl := lkTcHelpersOwnSegCert Γ h0 hHlp
  have hlenCore : lkCoreCertMod.fns.length = lkCoreCertSpecs.length := by
    have h := congrArg List.length lkCoreCertSpecs_sigs
    simp only [List.length_map] at h
    exact h.symm
  have hlen0 : (lkCoreCertMod.fns ++ lkTcWhnfBridge_fns).length =
      (lkCoreCertSpecs ++ lkTcWhnfBridgeSpecs).length := by
    simp only [List.length_append, hlenCore, lkTcWhnfBridge_fns, lkTcWhnfBridgeSpecs,
      List.length_cons, List.length_nil]
  exact tableImpl_append hlen0
    (tableImpl_append hlenCore hCoreImpl hBrImpl) hHlpImpl

theorem lkTcHelpersEnv_sat : lkTcHelpersEnv.Sat lkTcHelpersSpecs :=
  Env.Sat.ofTable_self lkTcHelpersSpecs_nodup

theorem lkTcHelpersMod_allFns_wf : AllFns Fn.Wf lkTcHelpersMod.fns := by
  have hBrWf : AllFns Fn.Wf lkTcWhnfBridge_fns := by
    simp only [AllFns, lkTcWhnfBridge_fns]
    exact ⟨lk_hash_u64_wf, lk_expr_is_ground_wf, lk_whnf_cache_lookup_wf, trivial⟩
  have hHlpWf : AllFns Fn.Wf lkTcAccelHelpers_fns := by
    simp only [AllFns, lkTcAccelHelpers_fns]
    exact ⟨lk_cpp0_accel_hooks_init_wf, lk_cpp0_whnf_ctx_is_synced_wf,
      lk_cpp0_whnf_cache_put_ground_wf, lk_cpp0_whnf_cache_put_ground_alloc_wf,
      lk_cpp0_mk_nat_lit_expr_wf, lk_cpp0_mk_prod_nat_nat_expr_wf,
      lk_cpp0_mk_res_ok_pair_expr_wf, trivial⟩
  exact allFns_append (allFns_append lkCoreCertMod_allFns_wf hBrWf) hHlpWf

/-- Closed whole-module soundness proof for `lkTcHelpersMod` (`174` acyclic fns). -/
theorem lkTcHelpersMod_moduleOk : ModuleOk lkTcHelpersEnv lkTcHelpersMod :=
  ModuleOk.ofCanonicalTrie lkTcHelpersMod_checkAcyclicTrie lkTcHelpersMod_allFns_wf
    (by have h := congrArg (List.map Prod.fst) lkTcHelpersSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)
    (fun Γ hOwn => lkTcHelpersCert Γ (Env.Sat.nil Γ) hOwn)

/-- Closed `QbeUnit` for the `174`-function helper subset. -/
@[expose] def lkTcHelpersUnit : QbeUnit :=
  ⟨lkTcHelpersMod, lkTcHelpersEnv, lkTcHelpersMod_moduleOk⟩

theorem lkTcFullEnv_sat (Ψ : CodeSpecEnv) : (lkTcFullEnv Ψ).Sat (lkTcFullSpecs Ψ) :=
  Env.Sat.ofTable_self (lkTcFullSpecs_nodup Ψ)

theorem lkTcFullMod_allFns_wf : AllFns Fn.Wf lkTcFullMod.fns :=
  allFns_append lkTcHelpersMod_allFns_wf
    ⟨lk_cpp0_try_reduce_accel_wf, lk_cpp0_try_reduce_accel_gated_wf,
     lk_cpp0_whnf_core_accel_wf, lk_cpp0_whnf_accel_wf, trivial⟩

private theorem full_has_helper (Ψ : CodeSpecEnv) {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ lkTcHelpersSpecs) : (lkTcFullEnv Ψ).Has nm S :=
  has_of_sat_mem (sat_append_split (lkTcFullEnv_sat Ψ)).1 hmem

private theorem full_has_entry (Ψ : CodeSpecEnv) {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ lkTcEntrySpecs Ψ) : (lkTcFullEnv Ψ).Has nm S :=
  has_of_sat_mem (sat_append_split (lkTcFullEnv_sat Ψ)).2 hmem

private theorem ofTable_append_left {tbl1 tbl2 : List SpecEntry}
    (hnd : ((tbl1 ++ tbl2).map SpecEntry.name).Nodup)
    {f : Sym} (hmem : f ∈ tbl1.map SpecEntry.name)
    {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : Env.ofTable (tbl1 ++ tbl2) f as bs xs m Q X) :
    Env.ofTable tbl1 f as bs xs m Q X := by
  induction tbl1 with
  | nil => simp at hmem
  | cons e es ih =>
    simp only [List.cons_append, Env.ofTable] at h ⊢
    rcases h with hl | ⟨hne, hr⟩
    · exact Or.inl hl
    · rw [List.cons_append, List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · simp only [List.map_append, List.mem_append] at hnd
        have hnot : e.name ∉ (es ++ tbl2).map SpecEntry.name := by
          simpa [List.map_append] using hnd.1
        have hfalse : ∀ {l : List SpecEntry}, e.name ∉ l.map SpecEntry.name →
            ¬ Env.ofTable l e.name as bs xs m Q X := by
          intro l; induction l with
          | nil => intro _ hf; exact hf
          | cons e' l' ihl =>
            intro hnl ho
            simp only [List.map_cons, List.mem_cons, not_or] at hnl
            rcases ho with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, ho'⟩
            · exact hnl.1 heq.symm
            · exact ihl hnl.2 ho'
        exact False.elim (hfalse hnot hr)
      · exact Or.inr ⟨hne, ih hnd.2 hmem' hr⟩

private theorem ofTable_append_right {tbl1 tbl2 : List SpecEntry}
    {f : Sym} (hnot : f ∉ tbl1.map SpecEntry.name)
    {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : Env.ofTable (tbl1 ++ tbl2) f as bs xs m Q X) :
    Env.ofTable tbl2 f as bs xs m Q X := by
  induction tbl1 with
  | nil => exact h
  | cons e es ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [List.cons_append, Env.ofTable] at h
    rcases h with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, hr⟩
    · exact absurd heq.symm hnot.1
    · exact ih hnot.2 hr

/-- Closed `wpRoInd` soundness for EVERY function `f ∈ lkTcFullMod.fns` (`178` fns, including
real 8-byte function pointer `.callInd` in `lk_cpp0_try_reduce_accel`,
`lk_cpp0_try_reduce_accel_gated`, `lk_cpp0_whnf_core_accel`, and `lk_cpp0_whnf_accel`) under ANY
Harvard `(ro, Ψ)`! -/
theorem lkTcFullMod_wpRoInd_ok (ro : RoState) (Ψ : CodeSpecEnv) :
    ∀ f ∈ lkTcFullMod.fns,
      f.Wf ∧
      ∀ xs m Q X, lkTcFullEnv Ψ f.name f.as f.rs xs m Q X →
        Func.wpRoInd ro (lkTcFullEnv Ψ) Ψ f.body xs m Q X := by
  have hHlpImpl : TableImpl (lkTcFullEnv Ψ) lkTcHelpersMod.fns lkTcHelpersSpecs :=
    lkTcHelpersCert (lkTcFullEnv Ψ) (Env.Sat.nil _) (sat_append_split (lkTcFullEnv_sat Ψ)).1
  have hTryWp : ∀ xs m Q X, lkCpp0TryReduceAccelSpec Ψ xs m Q X →
      Func.wpRoInd ro (lkTcFullEnv Ψ) Ψ lk_cpp0_try_reduce_accel.body xs m Q X :=
    lk_cpp0_try_reduce_accel_wp ro (lkTcFullEnv Ψ) Ψ
      (full_has_helper Ψ (by
        dsimp only [lkTcHelpersSpecs, lkCoreCertSpecs, lkCoreLeanObjSpecs]
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))))
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
      (full_has_helper Ψ (by
        dsimp only [lkTcHelpersSpecs, lkCoreCertSpecs, lkCoreLeanObjSpecs]
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))))
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
      (full_has_helper Ψ (by
        dsimp only [lkTcHelpersSpecs, lkTcWhnfBridgeSpecs]
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
      (full_has_helper Ψ (by
        dsimp only [lkTcHelpersSpecs, lkCoreCertSpecs, lkCoreLeanObjSpecs]
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))))
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
      (full_has_helper Ψ (by
        dsimp only [lkTcHelpersSpecs, lkCoreCertSpecs, lkCoreLeanObjSpecs]
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))))
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
  have hTryGatedWp : ∀ xs m Q X, lkCpp0TryReduceAccelGatedSpec Ψ xs m Q X →
      Func.wpRoInd ro (lkTcFullEnv Ψ) Ψ lk_cpp0_try_reduce_accel_gated.body xs m Q X :=
    lk_cpp0_try_reduce_accel_gated_wp ro (lkTcFullEnv Ψ) Ψ
      (full_has_entry Ψ (by
        dsimp only [lkTcEntrySpecs]
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
  have hWhnfWp : ∀ xs m Q X, lkCpp0WhnfCoreAccelSpec Ψ xs m Q X →
      Func.wpRoInd ro (lkTcFullEnv Ψ) Ψ lk_cpp0_whnf_core_accel.body xs m Q X :=
    lk_cpp0_whnf_core_accel_wp ro (lkTcFullEnv Ψ) Ψ
      (full_has_helper Ψ (by
        dsimp only [lkTcHelpersSpecs, lkTcWhnfBridgeSpecs]
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
      (full_has_helper Ψ (by
        dsimp only [lkTcHelpersSpecs, lkCoreCertSpecs, lkCoreLeanObjSpecs]
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))))
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
      (full_has_helper Ψ (by
        dsimp only [lkTcHelpersSpecs, lkCoreCertSpecs, lkCoreLeanObjSpecs]
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))))
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
      (full_has_entry Ψ (by
        dsimp only [lkTcEntrySpecs]
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
      (full_has_helper Ψ (by
        dsimp only [lkTcHelpersSpecs, lkTcHelpersOwnSpecs]
        refine List.mem_append_right _ ?_
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
  have hWhnfEntryWp : ∀ xs m Q X, lkCpp0WhnfAccelSpec Ψ xs m Q X →
      Func.wpRoInd ro (lkTcFullEnv Ψ) Ψ lk_cpp0_whnf_accel.body xs m Q X :=
    lk_cpp0_whnf_accel_wp ro (lkTcFullEnv Ψ) Ψ
      (full_has_helper Ψ (by
        dsimp only [lkTcHelpersSpecs, lkTcHelpersOwnSpecs]
        refine List.mem_append_right _ ?_
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
      (full_has_helper Ψ (by
        dsimp only [lkTcHelpersSpecs, lkTcWhnfBridgeSpecs]
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
      (full_has_helper Ψ (by
        dsimp only [lkTcHelpersSpecs, lkCoreCertSpecs, lkCoreLeanObjSpecs]
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))))
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
      (full_has_helper Ψ (by
        dsimp only [lkTcHelpersSpecs, lkCoreCertSpecs, lkCoreLeanObjSpecs]
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))))
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
      (full_has_entry Ψ (by
        dsimp only [lkTcEntrySpecs]
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
      (full_has_helper Ψ (by
        dsimp only [lkTcHelpersSpecs, lkTcHelpersOwnSpecs]
        refine List.mem_append_right _ ?_
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
  have hAllWf : ∀ f ∈ lkTcFullMod.fns, f.Wf := by
    have aux : ∀ {fs : List Fn}, AllFns Fn.Wf fs → ∀ f ∈ fs, f.Wf := by
      intro fs hall; induction fs with
      | nil => intro _ hm; exact nomatch hm
      | cons g gs ih =>
        intro f hm
        rcases List.mem_cons.mp hm with rfl | htl
        · exact hall.1
        · exact ih hall.2 f htl
    exact aux lkTcFullMod_allFns_wf
  have hNdHelpers := Module.fns_namesNodup_of_checkAcyclicTrie lkTcHelpersMod_checkAcyclicTrie
  have hNdFullSpecs := lkTcFullSpecs_nodup Ψ
  have hHlpNames : lkTcHelpersSpecs.map SpecEntry.name = lkTcHelpersMod.fns.map Fn.name := by
    have h := congrArg (List.map Prod.fst) lkTcHelpersSpecs_sigs
    simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h
  intro f hf
  refine ⟨hAllWf f hf, fun xs m Q X hs => ?_⟩
  simp only [lkTcFullMod, List.mem_append] at hf
  rcases hf with hH | hE
  · have hmemNm : f.name ∈ lkTcHelpersSpecs.map SpecEntry.name := by
      rw [hHlpNames]; exact List.mem_map_of_mem hH
    have hs1 : lkTcHelpersEnv f.name f.as f.rs xs m Q X :=
      ofTable_append_left hNdFullSpecs hmemNm hs
    exact func_wp_to_wpRoInd (Env.ofTable_sound hNdHelpers hHlpImpl f hH xs m Q X hs1)
  · simp only [lkTcEntry_fns, List.mem_cons, List.not_mem_nil, or_false] at hE
    have hNotInHelpers : ∀ nm ∈ (lkTcEntrySpecs Ψ).map SpecEntry.name,
        nm ∉ lkTcHelpersSpecs.map SpecEntry.name := by
      have hnd : (lkTcHelpersSpecs.map SpecEntry.name ++
          (lkTcEntrySpecs Ψ).map SpecEntry.name).Nodup := by
        simpa [lkTcFullSpecs, List.map_append] using hNdFullSpecs
      intro nm hmemE hmemH
      exact (List.nodup_append.mp hnd).2.2 _ hmemH _ hmemE rfl
    rcases hE with rfl | rfl | rfl | rfl
    · have hsE := ofTable_append_right (hNotInHelpers _ List.mem_cons_self) hs
      simp only [lkTcEntrySpecs, Env.ofTable, SpecEntry.cast, SpecEntry.eff] at hsE
      rcases hsE with ⟨_, hspec⟩ | ⟨hne, _⟩
      · exact hTryWp xs m Q X hspec
      · dsimp only [lk_cpp0_try_reduce_accel] at hne
        exact False.elim (hne ⟨trivial, rfl, rfl⟩)
    · have hsE := ofTable_append_right
        (hNotInHelpers _ (List.mem_cons_of_mem _ List.mem_cons_self)) hs
      simp only [lkTcEntrySpecs, Env.ofTable, SpecEntry.cast, SpecEntry.eff] at hsE
      rcases hsE with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, hrest⟩
      · exact absurd heq (by decide)
      · rcases hrest with ⟨_, hspec⟩ | ⟨hne, _⟩
        · exact hTryGatedWp xs m Q X hspec
        · dsimp only [lk_cpp0_try_reduce_accel_gated] at hne
          exact False.elim (hne ⟨trivial, rfl, rfl⟩)
    · have hsE := ofTable_append_right
        (hNotInHelpers _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hs
      simp only [lkTcEntrySpecs, Env.ofTable, SpecEntry.cast, SpecEntry.eff] at hsE
      rcases hsE with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, hrest⟩
      · exact absurd heq (by decide)
      · rcases hrest with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, hrest2⟩
        · exact absurd heq (by decide)
        · rcases hrest2 with ⟨_, hspec⟩ | ⟨hne, _⟩
          · exact hWhnfWp xs m Q X hspec
          · dsimp only [lk_cpp0_whnf_core_accel] at hne
            exact False.elim (hne ⟨trivial, rfl, rfl⟩)
    · have hsE := ofTable_append_right
        (hNotInHelpers _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) hs
      simp only [lkTcEntrySpecs, Env.ofTable, SpecEntry.cast, SpecEntry.eff] at hsE
      rcases hsE with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, hrest⟩
      · exact absurd heq (by decide)
      · rcases hrest with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, hrest2⟩
        · exact absurd heq (by decide)
        · rcases hrest2 with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, hrest3⟩
          · exact absurd heq (by decide)
          · rcases hrest3 with ⟨_, hspec⟩ | ⟨hne, _⟩
            · exact hWhnfEntryWp xs m Q X hspec
            · dsimp only [lk_cpp0_whnf_accel] at hne
              exact False.elim (hne ⟨trivial, rfl, rfl⟩)

/-! ## 2. Closed Public API Corollaries Under `lkTcFullEnv Ψ` -/

theorem lk_cpp0_try_reduce_accel_cert (ro : RoState) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, lkCpp0TryReduceAccelSpec Ψ xs m Q X →
      Func.wpRoInd ro (lkTcFullEnv Ψ) Ψ lk_cpp0_try_reduce_accel.body xs m Q X :=
  fun xs m Q X hs =>
    (lkTcFullMod_wpRoInd_ok ro Ψ lk_cpp0_try_reduce_accel
      (List.mem_append_right _ List.mem_cons_self)).2 xs m Q X
      (full_has_entry Ψ List.mem_cons_self xs m Q X hs)

theorem lk_cpp0_try_reduce_accel_gated_cert (ro : RoState) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, lkCpp0TryReduceAccelGatedSpec Ψ xs m Q X →
      Func.wpRoInd ro (lkTcFullEnv Ψ) Ψ lk_cpp0_try_reduce_accel_gated.body xs m Q X :=
  fun xs m Q X hs =>
    (lkTcFullMod_wpRoInd_ok ro Ψ lk_cpp0_try_reduce_accel_gated
      (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))).2 xs m Q X
      (full_has_entry Ψ (List.mem_cons_of_mem _ List.mem_cons_self) xs m Q X hs)

theorem lk_cpp0_whnf_core_accel_cert (ro : RoState) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, lkCpp0WhnfCoreAccelSpec Ψ xs m Q X →
      Func.wpRoInd ro (lkTcFullEnv Ψ) Ψ lk_cpp0_whnf_core_accel.body xs m Q X :=
  fun xs m Q X hs =>
    (lkTcFullMod_wpRoInd_ok ro Ψ lk_cpp0_whnf_core_accel
      (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))).2 xs m Q X
      (full_has_entry Ψ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)) xs m Q X hs)

theorem lk_cpp0_whnf_accel_cert (ro : RoState) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, lkCpp0WhnfAccelSpec Ψ xs m Q X →
      Func.wpRoInd ro (lkTcFullEnv Ψ) Ψ lk_cpp0_whnf_accel.body xs m Q X :=
  fun xs m Q X hs =>
    (lkTcFullMod_wpRoInd_ok ro Ψ lk_cpp0_whnf_accel
      (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))).2 xs m Q X
      (full_has_entry Ψ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))) xs m Q X hs)

/-! ## 3. Concrete `Mem 64` Non-Vacuity Witness (`XPost := False`, `<= std3`) -/

/-- Concrete `Mem 64` non-vacuity witness (`XPost := False`, `<= std3`):
Constructs an explicit concrete memory containing:
- `pHooks = 0x4000` (`48`-byte `lean::AccelHooks`),
- `pCtx = 0x4040` (`96`-byte `LkWhnfCtx` with `use_cache = 1`, `cap = 1`, `len = 0`),
- `pSlot = 0x40A0` (`24`-byte empty `LkWhnfCacheEntry`),
- `pArg = 0x4100` (ground proof `LkExpr` node, `m_rc = 0` persistent),
- `pApp = 0x4140` (ground `LK_EXPR_APP` node with `arg = pArg`, `m_rc = 0` persistent),
- `pNgApp = 0x4180` (non-ground `LK_EXPR_APP` node with `hasFVar = 1` bit 40 set — modeling
  a contradictory-`lctx` `False.elim (fvar x)`!),
- `pRes = 0x41C0` (ground `Res.ok (Prod.mk ...)` result `LkExpr` node, `m_rc = 0` persistent),
and a concrete `Ψ_nv` whose verified callback at `pCb = 0x8000` ONLY accepts ground `pApp`
(never callable on `pNgApp`!) and returns `pRes`.

Verifies sequentially in `Func.wpRoInd` (`XPost := False`):
1. `lk_cpp0_accel_hooks_init` initializes `*pHooks`,
2. `lk_cpp0_try_reduce_accel` rejects non-ground `pNgApp` -> returns `0#64` (`rejected = 1`),
3. `lk_cpp0_whnf_core_accel` on ground `pApp` -> cache miss -> Mode-V callback hit ->
   `ScopedAccelGuard` restores `in_accel_hook = 0` -> `hits = 1` -> stores `(pApp, pRes)` into
   `pSlot` -> returns `pRes`,
4. Second `lk_cpp0_whnf_core_accel` on `pApp` -> **HITS `pSlot` in `lk_whnf_cache_lookup`** ->
   returns `pRes` WITHOUT invoking callback (`hits` stays `1`)! -/
theorem nv_lk_tc_accel_end_to_end :
    let pHooks : BitVec 64 := 0x4000#64
    let pCtx   : BitVec 64 := 0x4040#64
    let pApp   : BitVec 64 := 0x4140#64
    let pNgApp : BitVec 64 := 0x4180#64
    let pRes   : BitVec 64 := 0x41C0#64
    let pCb    : BitVec 64 := 0x8000#64
    let Ψ_nv : CodeSpecEnv := fun fn as bs xs m Q _ =>
      ∃ h : fn = pCb ∧ as = [i64, i64, i64, i64] ∧ bs = [i64],
        (h.2.1 ▸ xs).2.2.1 = pApp ∧ (h.2.2 ▸ Q) (pRes, ()) m
    ∃ m0 : Mem 64,
      Func.wpRoInd RoState.empty (lkTcFullEnv Ψ_nv) Ψ_nv lk_cpp0_accel_hooks_init.body
        (pHooks, pCb, 0#64, 1#32, ()) m0
        (fun () m1 =>
          Func.wpRoInd RoState.empty (lkTcFullEnv Ψ_nv) Ψ_nv lk_cpp0_try_reduce_accel.body
            (0#64, pCtx, pHooks, pNgApp, ()) m1
            (fun (rNg, ()) m2 =>
              rNg = 0#64 ∧
              Func.wpRoInd RoState.empty (lkTcFullEnv Ψ_nv) Ψ_nv lk_cpp0_whnf_core_accel.body
                (0#64, pCtx, pHooks, pApp, 0#64, 0#64, ()) m2
                (fun (r1, ()) m3 =>
                  r1 = pRes ∧
                  Func.wpRoInd RoState.empty (lkTcFullEnv Ψ_nv) Ψ_nv lk_cpp0_whnf_core_accel.body
                    (0#64, pCtx, pHooks, pApp, 0#64, 0#64, ()) m3
                    (fun (r2, ()) m4 =>
                      r2 = pRes ∧
                      ∃ R4, (lkAccelHooksMem pHooks pCb 0#64 0#32 1#32 1#64 0#64 1#64 ⋆ R4) m4)
                    (fun _ _ _ _ => False))
                (fun _ _ _ _ => False))
            (fun _ _ _ _ => False))
        (fun _ _ _ _ => False) := by
  dsimp only [lk_cpp0_accel_hooks_init, lk_cpp0_try_reduce_accel, lk_cpp0_whnf_core_accel]
  let pHooks : BitVec 64 := 0x4000#64
  let pCtx   : BitVec 64 := 0x4040#64
  let pSlot  : BitVec 64 := 0x40A0#64
  let pArg   : BitVec 64 := 0x4100#64
  let pApp   : BitVec 64 := 0x4140#64
  let pNgApp : BitVec 64 := 0x4180#64
  let pRes   : BitVec 64 := 0x41C0#64
  let pCb    : BitVec 64 := 0x8000#64
  let hdrArg : LeanObjHdr := { rc := 0#32, csSz := 24#16, other := 1#8, tag := 9#8 }
  let hdrApp : LeanObjHdr := { rc := 0#32, csSz := 32#16, other := 2#8, tag := 5#8 }
  let Ψ_nv : CodeSpecEnv := fun fn as bs xs m Q _ =>
    ∃ h : fn = pCb ∧ as = [i64, i64, i64, i64] ∧ bs = [i64],
      (h.2.1 ▸ xs).2.2.1 = pApp ∧ (h.2.2 ▸ Q) (pRes, ()) m
  let mHooks : Mem 64 := (List.replicate 48 (0 : UInt8)).At pHooks
  let mEnv   : Mem 64 := (Int.toBytes 8 (0#64 : BitVec 64).toInt).At pCtx
  let mCtx   : Mem 64 :=
    (Int.toBytes 8 pSlot.toInt ++ Int.toBytes 8 (1#64 : BitVec 64).toInt ++
     Int.toBytes 8 (0#64 : BitVec 64).toInt).At (pCtx + 8#64)
  let mErr   : Mem 64 := (Int.toBytes 4 (0#32 : BitVec 32).toInt).At (pCtx + 64#64)
  let mUc    : Mem 64 := (Int.toBytes 4 (1#32 : BitVec 32).toInt).At (pCtx + 68#64)
  let mSync  : Mem 64 :=
    (Int.toBytes 8 (0#64 : BitVec 64).toInt ++
     Int.toBytes 8 (0#64 : BitVec 64).toInt).At (pCtx + 80#64)
  let mSlot  : Mem 64 :=
    (Int.toBytes 8 (0#64 : BitVec 64).toInt ++ Int.toBytes 8 (0#64 : BitVec 64).toInt ++
     Int.toBytes 8 (0#64 : BitVec 64).toInt).At pSlot
  let mArg   : Mem 64 :=
    (Int.toBytes 8 hdrArg.toWord.toInt ++ Int.toBytes 8 (1#64 : BitVec 64).toInt ++
     Int.toBytes 8 (0x1111#64 : BitVec 64).toInt).At pArg
  let mApp   : Mem 64 :=
    (Int.toBytes 8 hdrApp.toWord.toInt ++ Int.toBytes 8 (1#64 : BitVec 64).toInt ++
     Int.toBytes 8 pArg.toInt ++ Int.toBytes 8 (0x2222#64 : BitVec 64).toInt).At pApp
  let mNgApp : Mem 64 :=
    (Int.toBytes 8 hdrApp.toWord.toInt ++ Int.toBytes 8 (1#64 : BitVec 64).toInt ++
     Int.toBytes 8 pArg.toInt ++ Int.toBytes 8 (0x0000010000003333#64 : BitVec 64).toInt).At pNgApp
  let mRes   : Mem 64 :=
    (Int.toBytes 8 hdrApp.toWord.toInt ++ Int.toBytes 8 (1#64 : BitVec 64).toInt ++
     Int.toBytes 8 pArg.toInt ++ Int.toBytes 8 (0x4444#64 : BitVec 64).toInt).At pRes
  have hAtRange : ∀ (a : BitVec 64) (bs : List UInt8),
      a.toNat + bs.length < 2 ^ 64 →
      ∀ k ∈ bs.At a, a.toNat ≤ k.toNat ∧ k.toNat < a.toNat + bs.length := by
    intro a bs hfit k hk
    rw [mem_At_iff] at hk
    rcases hk with ⟨i, hi, rfl⟩
    have hsum : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    omega
  have hDisjOfRange : ∀ {m1 m2 : Mem 64} {lo1 hi1 lo2 hi2 : Nat},
      (∀ k ∈ m1, lo1 ≤ k.toNat ∧ k.toNat < hi1) →
      (∀ k ∈ m2, lo2 ≤ k.toNat ∧ k.toNat < hi2) →
      hi1 ≤ lo2 → m1.inter m2 = ∅ := by
    intro m1 m2 lo1 hi1 lo2 hi2 h1 h2 hle
    rw [eq_empty_iff_forall_not_mem]
    intro k hk
    rw [inter_eq, mem_inter_iff] at hk
    have := h1 k hk.1; have := h2 k hk.2; omega
  have hUnionRange : ∀ {m1 m2 : Mem 64} {lo1 hi1 lo2 hi2 : Nat},
      (∀ k ∈ m1, lo1 ≤ k.toNat ∧ k.toNat < hi1) →
      (∀ k ∈ m2, lo2 ≤ k.toNat ∧ k.toNat < hi2) →
      lo1 ≤ lo2 → hi1 ≤ hi2 →
      ∀ k ∈ m1.union m2, lo1 ≤ k.toNat ∧ k.toNat < hi2 := by
    intro m1 m2 lo1 hi1 lo2 hi2 h1 h2 hlo hhi k hk
    rw [union_eq, mem_union_iff] at hk
    rcases hk with h | h
    · have := h1 k h; omega
    · have := h2 k h; omega
  have hSepUnion : ∀ {P1 P2 : Mem 64 → Prop} {m1 m2 : Mem 64},
      P1 m1 → P2 m2 → m1.inter m2 = ∅ → (P1 ⋆ P2) (m1.union m2) :=
    fun {_ _ m1 m2} hp1 hp2 hd => sep_iff.mpr ⟨m1, m2, rfl, hd, hp1, hp2⟩
  have hCell64 : ∀ (a v : BitVec 64), cell64 a v ((Int.toBytes 8 v.toInt).At a) :=
    fun _ _ => rfl
  have hCell32 : ∀ (a : BitVec 64) (v : BitVec 32),
      cell (t := i32) a v ((Int.toBytes 4 v.toInt).At a) :=
    fun _ _ => rfl
  have hTriple64 : ∀ (a v0 v1 v2 : BitVec 64),
      (cell64 a v0 ⋆ cell64 (a + 8#64) v1 ⋆ cell64 (a + 16#64) v2)
        ((Int.toBytes 8 v0.toInt ++ Int.toBytes 8 v1.toInt ++ Int.toBytes 8 v2.toInt).At a) := by
    intro a v0 v1 v2
    have l0 : (Int.toBytes 8 v0.toInt).length = 8 := Int.toBytes_length 8 _
    have l1 : (Int.toBytes 8 v1.toInt).length = 8 := Int.toBytes_length 8 _
    have l2 : (Int.toBytes 8 v2.toInt).length = 8 := Int.toBytes_length 8 _
    have h0 :
        Eq ((Int.toBytes 8 v0.toInt ++ (Int.toBytes 8 v1.toInt ++ Int.toBytes 8 v2.toInt)).At a)
        ((Int.toBytes 8 v0.toInt ++ Int.toBytes 8 v1.toInt ++ Int.toBytes 8 v2.toInt).At a) := by
      simp [List.append_assoc]
    rw [eq_append_At a _ _ (by simp [l0, l1, l2]), l0,
      eq_append_At (a + 8#64) _ _ (by simp [l1, l2]), l1,
      show a + 8#64 + 8#64 = a + 16#64 by rw [BitVec.add_assoc]; rfl] at h0
    have hsep : (cell64 a v0 ⋆ (cell64 (a + 8#64) v1 ⋆ cell64 (a + 16#64) v2))
        ((Int.toBytes 8 v0.toInt ++ Int.toBytes 8 v1.toInt ++ Int.toBytes 8 v2.toInt).At a) := h0
    exact sep_cast hsep (by ac_rfl)
  have hQuad64 : ∀ (a v0 v1 v2 v3 : BitVec 64),
      (cell64 a v0 ⋆ cell64 (a + 8#64) v1 ⋆ cell64 (a + 16#64) v2 ⋆ cell64 (a + 24#64) v3)
        ((Int.toBytes 8 v0.toInt ++ Int.toBytes 8 v1.toInt ++
          Int.toBytes 8 v2.toInt ++ Int.toBytes 8 v3.toInt).At a) := by
    intro a v0 v1 v2 v3
    have l0 : (Int.toBytes 8 v0.toInt).length = 8 := Int.toBytes_length 8 _
    have l1 : (Int.toBytes 8 v1.toInt).length = 8 := Int.toBytes_length 8 _
    have l2 : (Int.toBytes 8 v2.toInt).length = 8 := Int.toBytes_length 8 _
    have l3 : (Int.toBytes 8 v3.toInt).length = 8 := Int.toBytes_length 8 _
    have h0 : Eq ((Int.toBytes 8 v0.toInt ++ (Int.toBytes 8 v1.toInt ++
        (Int.toBytes 8 v2.toInt ++ Int.toBytes 8 v3.toInt))).At a)
        ((Int.toBytes 8 v0.toInt ++ Int.toBytes 8 v1.toInt ++
          Int.toBytes 8 v2.toInt ++ Int.toBytes 8 v3.toInt).At a) := by
      simp [List.append_assoc]
    rw [eq_append_At a _ _ (by simp [l0, l1, l2, l3]), l0,
      eq_append_At (a + 8#64) _ _ (by simp [l1, l2, l3]), l1,
      show a + 8#64 + 8#64 = a + 16#64 by rw [BitVec.add_assoc]; rfl,
      eq_append_At (a + 16#64) _ _ (by simp [l2, l3]), l2,
      show a + 16#64 + 8#64 = a + 24#64 by rw [BitVec.add_assoc]; rfl] at h0
    have hsep : (cell64 a v0 ⋆ (cell64 (a + 8#64) v1 ⋆
        (cell64 (a + 16#64) v2 ⋆ cell64 (a + 24#64) v3)))
        ((Int.toBytes 8 v0.toInt ++ Int.toBytes 8 v1.toInt ++
          Int.toBytes 8 v2.toInt ++ Int.toBytes 8 v3.toInt).At a) := h0
    exact sep_cast hsep (by ac_rfl)
  have rHooks : ∀ k ∈ mHooks, 0x4000 ≤ k.toNat ∧ k.toNat < 0x4030 :=
    hAtRange pHooks _ (by decide)
  have rEnv : ∀ k ∈ mEnv, 0x4040 ≤ k.toNat ∧ k.toNat < 0x4048 :=
    hAtRange pCtx _ (by simp [pCtx, Int.toBytes_length])
  have rCtx : ∀ k ∈ mCtx, 0x4048 ≤ k.toNat ∧ k.toNat < 0x4060 :=
    hAtRange (pCtx + 8#64) _ (by simp [pCtx, Int.toBytes_length])
  have rErr : ∀ k ∈ mErr, 0x4080 ≤ k.toNat ∧ k.toNat < 0x4084 :=
    hAtRange (pCtx + 64#64) _ (by simp [pCtx, Int.toBytes_length])
  have rUc : ∀ k ∈ mUc, 0x4084 ≤ k.toNat ∧ k.toNat < 0x4088 :=
    hAtRange (pCtx + 68#64) _ (by simp [pCtx, Int.toBytes_length])
  have rSync : ∀ k ∈ mSync, 0x4090 ≤ k.toNat ∧ k.toNat < 0x40A0 :=
    hAtRange (pCtx + 80#64) _ (by simp [pCtx, Int.toBytes_length])
  have rSlot : ∀ k ∈ mSlot, 0x40A0 ≤ k.toNat ∧ k.toNat < 0x40B8 :=
    hAtRange pSlot _ (by simp [pSlot, Int.toBytes_length])
  have rArg : ∀ k ∈ mArg, 0x4100 ≤ k.toNat ∧ k.toNat < 0x4118 :=
    hAtRange pArg _ (by simp [pArg, Int.toBytes_length])
  have rApp : ∀ k ∈ mApp, 0x4140 ≤ k.toNat ∧ k.toNat < 0x4160 :=
    hAtRange pApp _ (by simp [pApp, Int.toBytes_length])
  have rNgApp : ∀ k ∈ mNgApp, 0x4180 ≤ k.toNat ∧ k.toNat < 0x41A0 :=
    hAtRange pNgApp _ (by simp [pNgApp, Int.toBytes_length])
  have rRes : ∀ k ∈ mRes, 0x41C0 ≤ k.toNat ∧ k.toNat < 0x41E0 :=
    hAtRange pRes _ (by simp [pRes, Int.toBytes_length])
  let m0 := mHooks.union (mEnv.union (mCtx.union (mErr.union (mUc.union (mSync.union (mSlot.union
    (mArg.union (mApp.union (mNgApp.union mRes)))))))))
  let PSync : Mem 64 → Prop :=
    lkWhnfCtxSyncCells pCtx 0#64 0#64 0#64 ⋆ cell (t := i32) (pCtx + 64#64) 0#32
  have hP0 : (region pHooks 48 ⋆ PSync ⋆ lkWhnfCacheMem (pCtx + 8#64) pSlot 1#64 0#64 ⋆
      cell (t := i32) (pCtx + 68#64) 1#32 ⋆ lkWhnfEntriesMem pSlot [⟨0#64, 0#64, 0#64⟩] ⋆
      (LeanObjHdr.bytesRep.atPtr pArg hdrArg ⋆ cell64 (pArg + 8#64) 1#64 ⋆
        cell64 (pArg + 16#64) 0x1111#64) ⋆
      (LeanObjHdr.bytesRep.atPtr pApp hdrApp ⋆ cell64 (pApp + 8#64) 1#64 ⋆
        cell64 (pApp + 16#64) pArg ⋆ cell64 (pApp + 24#64) 0x2222#64) ⋆
      (LeanObjHdr.bytesRep.atPtr pNgApp hdrApp ⋆ cell64 (pNgApp + 8#64) 1#64 ⋆
        cell64 (pNgApp + 16#64) pArg ⋆ cell64 (pNgApp + 24#64) 0x0000010000003333#64) ⋆
      (LeanObjHdr.bytesRep.atPtr pRes hdrApp ⋆ cell64 (pRes + 8#64) 1#64 ⋆
        cell64 (pRes + 16#64) pArg ⋆ cell64 (pRes + 24#64) 0x4444#64)) m0 := by
    have h7 := hUnionRange rNgApp rRes (by decide) (by decide)
    have h6 := hUnionRange rApp h7 (by decide) (by decide)
    have h5 := hUnionRange rArg h6 (by decide) (by decide)
    have h4 := hUnionRange rSlot h5 (by decide) (by decide)
    have h3s := hUnionRange rSync h4 (by decide) (by decide)
    have h3 := hUnionRange rUc h3s (by decide) (by decide)
    have h3e := hUnionRange rErr h3 (by decide) (by decide)
    have h2 := hUnionRange rCtx h3e (by decide) (by decide)
    have h2e := hUnionRange rEnv h2 (by decide) (by decide)
    have hHooksP : region pHooks 48 mHooks := ⟨List.replicate 48 0, by simp, rfl⟩
    have hEnvP : cell64 pCtx 0#64 mEnv := hCell64 pCtx 0#64
    have hCtxP : lkWhnfCacheMem (pCtx + 8#64) pSlot 1#64 0#64 mCtx :=
      hTriple64 (pCtx + 8#64) pSlot 1#64 0#64
    have hErrP : cell (t := i32) (pCtx + 64#64) 0#32 mErr := hCell32 (pCtx + 64#64) 0#32
    have hUcP : cell (t := i32) (pCtx + 68#64) 1#32 mUc := hCell32 (pCtx + 68#64) 1#32
    have hSyncP : (cell64 (pCtx + 80#64) 0#64 ⋆ cell64 (pCtx + 88#64) 0#64) mSync := by
      have h1 := Mem.At_append_sep (Int.toBytes 8 (0#64 : BitVec 64).toInt)
        (Int.toBytes 8 (0#64 : BitVec 64).toInt) (pCtx + 80#64) (by simp [Int.toBytes_length])
      rw [Int.toBytes_length, show pCtx + 80#64 + BitVec.ofNat 64 8 = pCtx + 88#64 by
        rw [BitVec.add_assoc]; rfl] at h1
      exact h1 ▸ (rfl : Eq mSync mSync)
    have hSlotP : lkWhnfEntriesMem pSlot [⟨0#64, 0#64, 0#64⟩] mSlot := by
      dsimp only [lkWhnfEntriesMem, LkWhnfEntryVal.atPtr]
      rw [sep_emp]; exact hTriple64 pSlot 0#64 0#64 0#64
    have hArgP : (LeanObjHdr.bytesRep.atPtr pArg hdrArg ⋆ cell64 (pArg + 8#64) 1#64 ⋆
        cell64 (pArg + 16#64) 0x1111#64) mArg := hTriple64 pArg hdrArg.toWord 1#64 0x1111#64
    have hAppP : (LeanObjHdr.bytesRep.atPtr pApp hdrApp ⋆ cell64 (pApp + 8#64) 1#64 ⋆
        cell64 (pApp + 16#64) pArg ⋆ cell64 (pApp + 24#64) 0x2222#64) mApp :=
      hQuad64 pApp hdrApp.toWord 1#64 pArg 0x2222#64
    have hNgP : (LeanObjHdr.bytesRep.atPtr pNgApp hdrApp ⋆ cell64 (pNgApp + 8#64) 1#64 ⋆
        cell64 (pNgApp + 16#64) pArg ⋆ cell64 (pNgApp + 24#64) 0x0000010000003333#64) mNgApp :=
      hQuad64 pNgApp hdrApp.toWord 1#64 pArg 0x0000010000003333#64
    have hResP : (LeanObjHdr.bytesRep.atPtr pRes hdrApp ⋆ cell64 (pRes + 8#64) 1#64 ⋆
        cell64 (pRes + 16#64) pArg ⋆ cell64 (pRes + 24#64) 0x4444#64) mRes :=
      hQuad64 pRes hdrApp.toWord 1#64 pArg 0x4444#64
    have hAll := hSepUnion hHooksP (hSepUnion hEnvP (hSepUnion hCtxP (hSepUnion hErrP
      (hSepUnion hUcP (hSepUnion hSyncP (hSepUnion hSlotP
        (hSepUnion hArgP (hSepUnion hAppP (hSepUnion hNgP hResP
          (hDisjOfRange rNgApp rRes (by decide)))
          (hDisjOfRange rApp h7 (by decide)))
          (hDisjOfRange rArg h6 (by decide)))
          (hDisjOfRange rSlot h5 (by decide)))
          (hDisjOfRange rSync h4 (by decide)))
          (hDisjOfRange rUc h3s (by decide)))
          (hDisjOfRange rErr h3 (by decide)))
          (hDisjOfRange rCtx h3e (by decide)))
          (hDisjOfRange rEnv h2 (by decide)))
          (hDisjOfRange rHooks h2e (by decide))
    dsimp only [PSync, lkWhnfCtxSyncCells]
    exact sep_cast hAll (by ac_rfl)
  refine ⟨m0, ?_⟩
  let PObjs : Mem 64 → Prop :=
    PSync ⋆
    (LeanObjHdr.bytesRep.atPtr pArg hdrArg ⋆ cell64 (pArg + 8#64) 1#64 ⋆
      cell64 (pArg + 16#64) 0x1111#64) ⋆
    (LeanObjHdr.bytesRep.atPtr pApp hdrApp ⋆ cell64 (pApp + 8#64) 1#64 ⋆
      cell64 (pApp + 16#64) pArg ⋆ cell64 (pApp + 24#64) 0x2222#64) ⋆
    (LeanObjHdr.bytesRep.atPtr pNgApp hdrApp ⋆ cell64 (pNgApp + 8#64) 1#64 ⋆
      cell64 (pNgApp + 16#64) pArg ⋆ cell64 (pNgApp + 24#64) 0x0000010000003333#64) ⋆
    (LeanObjHdr.bytesRep.atPtr pRes hdrApp ⋆ cell64 (pRes + 8#64) 1#64 ⋆
      cell64 (pRes + 16#64) pArg ⋆ cell64 (pRes + 24#64) 0x4444#64)
  have hInit := (lkTcFullMod_wpRoInd_ok RoState.empty Ψ_nv lk_cpp0_accel_hooks_init
    (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))).2
  apply hInit
  apply full_has_helper Ψ_nv (by
    dsimp only [lkTcHelpersSpecs, lkTcHelpersOwnSpecs]
    refine List.mem_append_right _ List.mem_cons_self)
  dsimp only [lkCpp0AccelHooksInitSpec]
  refine ⟨lkWhnfCacheMem (pCtx + 8#64) pSlot 1#64 0#64 ⋆ cell (t := i32) (pCtx + 68#64) 1#32 ⋆
    lkWhnfEntriesMem pSlot [⟨0#64, 0#64, 0#64⟩] ⋆ PObjs,
    by dsimp only [PObjs]; framecalc using hP0, fun m1 hm1 => ?_⟩
  -- Step 2: `lk_cpp0_try_reduce_accel` rejects non-ground `pNgApp` (ZERO callback invocation!)
  apply lk_cpp0_try_reduce_accel_cert RoState.empty Ψ_nv
  dsimp only [lkCpp0TryReduceAccelSpec, lkCpp0TryReduceAccelSpecGen]
  rw [ite_eq_right (by decide : pHooks ≠ 0#64)]
  refine ⟨pCb, 0#64, 0#32, 1#32, 0#64, 0#64, 0#64,
    lkWhnfCacheMem (pCtx + 8#64) pSlot 1#64 0#64 ⋆ cell (t := i32) (pCtx + 68#64) 1#32 ⋆
      lkWhnfEntriesMem pSlot [⟨0#64, 0#64, 0#64⟩] ⋆ PObjs,
    hm1, ?_⟩
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  refine ⟨hdrApp, _, by dsimp only [PObjs] at hm1; framecalc using hm1, ?_⟩
  rw [ite_eq_right (by decide : ¬ hdrApp.tag ≠ 5#8)]
  refine ⟨0x0000010000003333#64,
    ⟨_, by
      dsimp only [PObjs] at hm1
      rw [show pNgApp + 8#64 + (hdrApp.other.setWidth 64 <<< 3) = pNgApp + 24#64 by decide]
      framecalc using hm1⟩, ?_⟩
  rw [ite_eq_left (by decide : lkDataIsGround 0x0000010000003333#64 = false)]
  intro m2 hm2
  refine ⟨rfl, ?_⟩
  -- Step 3: `lk_cpp0_whnf_core_accel` on ground `pApp` -> miss -> cb hit -> store in cache!
  apply lk_cpp0_whnf_core_accel_cert RoState.empty Ψ_nv
  dsimp only [lkCpp0WhnfCoreAccelSpec, lkCpp0WhnfCoreAccelSpecGen, lkCpp0WhnfAccelSpecCore]
  rw [ite_eq_right (by decide : pApp ≠ 0#64), ite_eq_right (by decide : pCtx ≠ 0#64)]
  refine ⟨1#32, _, by framecalc using hm2, ?_⟩
  rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  refine ⟨true, ?_, ?_⟩
  · dsimp only [lkWhnfCtxSyncAt]
    rw [ite_eq_right (by decide : pCtx ≠ 0#64)]
    refine ⟨0#64, 0#64, 0#64, _, by dsimp only [PObjs, PSync] at hm2; framecalc using hm2, ?_⟩
    rw [ite_eq_right (by decide), ite_eq_left rfl]; rfl
  rw [ite_eq_right (by decide : (true : Bool) ≠ false)]
  dsimp only [lkWhnfCacheLookupSpec]
  rw [ite_eq_right (by decide)]
  refine ⟨hdrApp, 0x2222#64,
    ⟨_, by
      dsimp only [PObjs] at hm2
      rw [show pApp + 8#64 + (hdrApp.other.setWidth 64 <<< 3) = pApp + 24#64 by decide]
      framecalc using hm2⟩, ?_⟩
  rw [ite_eq_right (by decide : ¬ lkDataIsGround 0x2222#64 = false)]
  refine ⟨pSlot, 1#64, 0#64,
    lkAccelHooksMem pHooks pCb 0#64 0#32 1#32 0#64 0#64 1#64 ⋆
      cell (t := i32) (pCtx + 68#64) 1#32 ⋆ PObjs, ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨[⟨0#64, 0#64, 0#64⟩], rfl, by decide, by decide, by framecalc using hm2, ?_⟩
  have hlk0 : lkWhnfProbeLookup [⟨0#64, 0#64, 0#64⟩] (1#64 - 1#64).toNat pApp
      (lkHashU64 pApp &&& (1#64 - 1#64)).toNat
        ([⟨0#64, 0#64, 0#64⟩] : List LkWhnfEntryVal).length = 0#64 := by
    dsimp only [pApp]; decide
  dsimp only [pApp] at hlk0
  rw [hlk0, ite_eq_right (by intro h; exact h rfl)]
  dsimp only [lkCpp0TryReduceAccelSpec, lkCpp0TryReduceAccelSpecGen]
  rw [ite_eq_right (by decide : pHooks ≠ 0#64)]
  refine ⟨pCb, 0#64, 0#32, 1#32, 0#64, 0#64, 1#64,
    lkWhnfCacheMem (pCtx + 8#64) pSlot 1#64 0#64 ⋆ cell (t := i32) (pCtx + 68#64) 1#32 ⋆
      lkWhnfEntriesMem pSlot [⟨0#64, 0#64, 0#64⟩] ⋆ PObjs,
    hm2, ?_⟩
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  refine ⟨hdrApp, _, by dsimp only [PObjs] at hm2; framecalc using hm2, ?_⟩
  rw [ite_eq_right (by decide : ¬ hdrApp.tag ≠ 5#8)]
  refine ⟨0x2222#64,
    ⟨_, by
      dsimp only [PObjs] at hm2
      rw [show pApp + 8#64 + (hdrApp.other.setWidth 64 <<< 3) = pApp + 24#64 by decide]
      framecalc using hm2⟩, ?_⟩
  rw [ite_eq_right (by decide : ¬ lkDataIsGround 0x2222#64 = false)]
  refine ⟨pArg, _, by dsimp only [PObjs] at hm2; framecalc using hm2, ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨hdrArg, 0x1111#64,
    ⟨_, by
      dsimp only [PObjs] at hm2
      rw [show pArg + 8#64 + (hdrArg.other.setWidth 64 <<< 3) = pArg + 16#64 by decide]
      framecalc using hm2⟩, ?_⟩
  rw [ite_eq_right (by decide : ¬ lkDataIsGround 0x1111#64 = false)]
  intro m2a hm2a
  refine ⟨⟨rfl, rfl, rfl⟩, rfl, ?_⟩
  refine ⟨pCb, 0#64, 1#32, 1#32, 0#64, 0#64, 1#64,
    lkWhnfCacheMem (pCtx + 8#64) pSlot 1#64 0#64 ⋆ cell (t := i32) (pCtx + 68#64) 1#32 ⋆
      lkWhnfEntriesMem pSlot [⟨0#64, 0#64, 0#64⟩] ⋆ PObjs,
    hm2a, ?_⟩
  rw [ite_eq_right (by decide : pRes ≠ 0#64), ite_eq_right (by decide)]
  refine ⟨hdrApp, 0x4444#64,
    ⟨_, by
      dsimp only [PObjs] at hm2a
      rw [show pRes + 8#64 + (hdrApp.other.setWidth 64 <<< 3) = pRes + 24#64 by decide]
      framecalc using hm2a⟩, ?_⟩
  rw [ite_eq_right (by decide : ¬ lkDataIsGround 0x4444#64 = false)]
  intro m2b hm2b
  rw [ite_eq_right (by decide : pCtx ≠ 0#64)]
  refine ⟨0#32, _, by dsimp only [PObjs, PSync] at hm2b; framecalc using hm2b, ?_⟩
  rw [ite_eq_right (by intro h; exact h rfl), ite_eq_left (by decide : pRes ≠ 0#64),
    ite_eq_right (by decide : pCtx ≠ 0#64)]
  refine ⟨1#32, _, by framecalc using hm2b, ?_⟩
  rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  dsimp only [lkCpp0WhnfCachePutGroundSpec]
  rw [ite_eq_right (by decide)]
  refine ⟨hdrApp, hdrApp, 0x2222#64, 0x4444#64,
    ⟨_, by
      dsimp only [PObjs] at hm2b
      rw [show pApp + 8#64 + (hdrApp.other.setWidth 64 <<< 3) = pApp + 24#64 by decide]
      framecalc using hm2b⟩,
    ⟨_, by
      dsimp only [PObjs] at hm2b
      rw [show pRes + 8#64 + (hdrApp.other.setWidth 64 <<< 3) = pRes + 24#64 by decide]
      framecalc using hm2b⟩, ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨pSlot, 1#64, 0#64,
    lkAccelHooksMem pHooks pCb 0#64 0#32 1#32 1#64 0#64 1#64 ⋆
      cell (t := i32) (pCtx + 68#64) 1#32 ⋆ PObjs, ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨[⟨0#64, 0#64, 0#64⟩], rfl, by decide, by decide, by framecalc using hm2b, ?_⟩
  have hputEq : lkWhnfProbePut [⟨0#64, 0#64, 0#64⟩] (1#64 - 1#64).toNat pApp pRes
      (lkHashU64 pApp &&& (1#64 - 1#64)).toNat
        ([⟨0#64, 0#64, 0#64⟩] : List LkWhnfEntryVal).length =
      ([⟨pApp, pRes, 1#64⟩], true) := by
    rw [show (lkHashU64 pApp &&& (1#64 - 1#64)).toNat = 0 by dsimp only [pApp]; decide]
    rfl
  dsimp only [pApp, pRes] at hputEq
  rw [hputEq]
  simp only [Bool.true_eq_false, ↓reduceIte]
  dsimp only [lkIncSpec]
  rw [ite_eq_right (by decide)]
  refine ⟨hdrApp, _, by dsimp only [PObjs] at hm2b; framecalc using hm2b, fun m2c hm2c => ?_⟩
  rw [show lkIncRcN hdrApp 1 = hdrApp by rfl] at hm2c
  rw [ite_eq_right (by decide)]
  refine ⟨hdrApp, _, by framecalc using hm2c, fun m2d hm2d => ?_⟩
  rw [show lkIncRcN hdrApp 1 = hdrApp by rfl] at hm2d
  refine ⟨lkAccelHooksMem pHooks pCb 0#64 0#32 1#32 1#64 0#64 1#64 ⋆
      cell (t := i32) (pCtx + 68#64) 1#32 ⋆ PObjs,
    by dsimp only [PObjs, PSync]; framecalc using hm2d, fun m3 hm3 => ?_⟩
  refine ⟨rfl, ?_⟩
  -- Step 4: Second `lk_cpp0_whnf_core_accel` on `pApp` -> CACHE HIT (0 callback call, hits = 1)!
  apply lk_cpp0_whnf_core_accel_cert RoState.empty Ψ_nv
  dsimp only [lkCpp0WhnfCoreAccelSpec, lkCpp0WhnfCoreAccelSpecGen, lkCpp0WhnfAccelSpecCore]
  rw [ite_eq_right (by decide : pApp ≠ 0#64), ite_eq_right (by decide : pCtx ≠ 0#64)]
  refine ⟨1#32, _, by framecalc using hm3, ?_⟩
  rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  refine ⟨true, ?_, ?_⟩
  · dsimp only [lkWhnfCtxSyncAt]
    rw [ite_eq_right (by decide : pCtx ≠ 0#64)]
    refine ⟨0#64, 0#64, 0#64, _, by dsimp only [PObjs, PSync] at hm3; framecalc using hm3, ?_⟩
    rw [ite_eq_right (by decide), ite_eq_left rfl]; rfl
  rw [ite_eq_right (by decide : (true : Bool) ≠ false)]
  dsimp only [lkWhnfCacheLookupSpec]
  rw [ite_eq_right (by decide)]
  refine ⟨hdrApp, 0x2222#64,
    ⟨_, by
      dsimp only [PObjs] at hm3
      rw [show pApp + 8#64 + (hdrApp.other.setWidth 64 <<< 3) = pApp + 24#64 by decide]
      framecalc using hm3⟩, ?_⟩
  rw [ite_eq_right (by decide : ¬ lkDataIsGround 0x2222#64 = false)]
  refine ⟨pSlot, 1#64, 1#64,
    lkAccelHooksMem pHooks pCb 0#64 0#32 1#32 1#64 0#64 1#64 ⋆
      cell (t := i32) (pCtx + 68#64) 1#32 ⋆ PObjs, ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨[⟨pApp, pRes, 1#64⟩], rfl, by decide, by decide, by framecalc using hm3, ?_⟩
  have hlk1 : lkWhnfProbeLookup [⟨pApp, pRes, 1#64⟩] (1#64 - 1#64).toNat pApp
      (lkHashU64 pApp &&& (1#64 - 1#64)).toNat
        ([⟨pApp, pRes, 1#64⟩] : List LkWhnfEntryVal).length = pRes := by
    dsimp only [pApp, pRes]; decide
  dsimp only [pApp, pRes] at hlk1
  rw [hlk1, ite_eq_left (by decide : pRes ≠ 0#64)]
  dsimp only [lkIncSpec]
  rw [ite_eq_right (by decide)]
  refine ⟨hdrApp, _, by dsimp only [PObjs] at hm3; framecalc using hm3, fun m4 hm4 => ?_⟩
  rw [show lkIncRcN hdrApp 1 = hdrApp by rfl] at hm4
  exact ⟨rfl, _, by framecalc using hm4⟩

private theorem nv_at_range (a : BitVec 64) (bs : List UInt8)
    (hfit : a.toNat + bs.length < 2 ^ 64) :
    ∀ k ∈ bs.At a, a.toNat ≤ k.toNat ∧ k.toNat < a.toNat + bs.length := by
  intro k hk
  rw [mem_At_iff] at hk
  rcases hk with ⟨i, hi, rfl⟩
  have hsum : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  omega

private theorem nv_at_range_eq (a : BitVec 64) (bs : List UInt8) (lo hi : Nat)
    (ha : a.toNat = lo) (hlen : bs.length = hi - lo) (hlo : lo ≤ hi) (hfit : hi < 2 ^ 64) :
    ∀ k ∈ bs.At a, lo ≤ k.toNat ∧ k.toNat < hi := by
  intro k hk
  have h := nv_at_range a bs (by omega) k hk
  omega

private theorem nv_range_cast {m : Mem 64} {a b a' b' : Nat}
    (h : ∀ k ∈ m, a ≤ k.toNat ∧ k.toNat < b) (ha : a = a') (hb : b = b') :
    ∀ k ∈ m, a' ≤ k.toNat ∧ k.toNat < b' :=
  ha ▸ hb ▸ h

private theorem nv_disj_of_range {m1 m2 : Mem 64} {lo1 hi1 lo2 hi2 : Nat}
    (h1 : ∀ k ∈ m1, lo1 ≤ k.toNat ∧ k.toNat < hi1)
    (h2 : ∀ k ∈ m2, lo2 ≤ k.toNat ∧ k.toNat < hi2)
    (hle : hi1 ≤ lo2) : m1.inter m2 = ∅ := by
  rw [eq_empty_iff_forall_not_mem]
  intro k hk
  rw [inter_eq, mem_inter_iff] at hk
  have := h1 k hk.1; have := h2 k hk.2; omega

private theorem nv_union_range {m1 m2 : Mem 64} {lo1 hi1 lo2 hi2 : Nat}
    (h1 : ∀ k ∈ m1, lo1 ≤ k.toNat ∧ k.toNat < hi1)
    (h2 : ∀ k ∈ m2, lo2 ≤ k.toNat ∧ k.toNat < hi2)
    (hlo : lo1 ≤ lo2) (hhi : hi1 ≤ hi2) :
    ∀ k ∈ m1.union m2, lo1 ≤ k.toNat ∧ k.toNat < hi2 := by
  intro k hk
  rw [union_eq, mem_union_iff] at hk
  rcases hk with h | h
  · have := h1 k h; omega
  · have := h2 k h; omega

private theorem nv_objDataAt_of_sep (off : BitVec 64) {p : BitVec 64} {hdr : LeanObjHdr}
    {d : BitVec 64} {m : Mem 64} {F : Mem 64 → Prop}
    (hoff : p + 8#64 + (hdr.other.setWidth 64 <<< 3) = off)
    (h : (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 off d ⋆ F) m) :
    lkExprObjDataAt p hdr d m :=
  ⟨F, hoff.symm ▸ h⟩

/-- Concrete O(1)-depth builder: `n` zero `u64` words at `a` satisfying `array64 a (replicate n 0)`
and contained strictly within `[a, a + 8 * n)` (zero large-list kernel unfolding!). -/
private theorem nv_array64_zero_exists :
    ∀ (n : Nat) (a : BitVec 64), a.toNat + 8 * n < 2 ^ 64 →
      ∃ m : Mem 64,
        array64 a (List.replicate n 0#64) m ∧
        ∀ k ∈ m, a.toNat ≤ k.toNat ∧ k.toNat < a.toNat + 8 * n
  | 0, a, _ =>
    ⟨∅, by dsimp only [List.replicate, array64]; exact emp_iff.mpr rfl,
      fun _ hk => by simp at hk⟩
  | n + 1, a, hfit => by
    have ha8 : (a + 8#64).toNat = a.toNat + 8 := by
      rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    obtain ⟨mRest, hmRest, hrRest⟩ := nv_array64_zero_exists n (a + 8#64) (by omega)
    let m0 : Mem 64 := (Int.toBytes 8 (0#64 : BitVec 64).toInt).At a
    have hr0 : ∀ k ∈ m0, a.toNat ≤ k.toNat ∧ k.toNat < a.toNat + 8 := by
      have hlen : (Int.toBytes 8 (0#64 : BitVec 64).toInt).length = 8 := Int.toBytes_length _ _
      have h := nv_at_range a (Int.toBytes 8 (0#64 : BitVec 64).toInt) (by rw [hlen]; omega)
      rw [hlen] at h; exact h
    have hrRest' : ∀ k ∈ mRest, a.toNat + 8 ≤ k.toNat ∧ k.toNat < a.toNat + 8 * (n + 1) := by
      intro k hk; have := hrRest k hk; omega
    refine ⟨m0.union mRest, ?_, nv_union_range hr0 hrRest' (by omega) (by omega)⟩
    dsimp only [List.replicate_succ, array64]
    exact sep_iff.mpr ⟨m0, mRest, rfl, nv_disj_of_range hr0 hrRest' (by omega), rfl, hmRest⟩

private theorem nv_expr_realizes_mem_dom {H : LkHeapMap} {P : LkPersistMap}
    {e : LkExpr} {r : BitVec 64}
    (hr : e.Realizes H P r) (hH : H = LkHeapMap.empty) :
    ∃ po, P r = some po := by
  have hctor : ∀ {tag objs scalars},
      LkTwoZoneCtor H P r tag objs scalars → ∃ po, P r = some po := by
    intro _ _ _ ⟨_, _, hor⟩
    rcases hor with ⟨_, hHe, _⟩ | ⟨po, hP, _⟩
    · rw [hH] at hHe; cases hHe
    · exact ⟨po, hP⟩
  cases e with
  | bvar _ => obtain ⟨_, hc, _⟩ := hr; exact hctor hc
  | fvar _ => obtain ⟨_, hc, _⟩ := hr; exact hctor hc
  | mvar _ => obtain ⟨_, hc, _⟩ := hr; exact hctor hc
  | sort _ => obtain ⟨_, hc, _⟩ := hr; exact hctor hc
  | const _ _ => obtain ⟨_, _, hc, _⟩ := hr; exact hctor hc
  | app _ _ => obtain ⟨_, _, hc, _⟩ := hr; exact hctor hc
  | lam _ _ _ _ => obtain ⟨_, _, _, hc, _⟩ := hr; exact hctor hc
  | forallE _ _ _ _ => obtain ⟨_, _, _, hc, _⟩ := hr; exact hctor hc
  | letE _ _ _ _ _ => obtain ⟨_, _, _, _, hc, _⟩ := hr; exact hctor hc
  | lit _ => obtain ⟨_, hc, _⟩ := hr; exact hctor hc
  | mdata _ _ => obtain ⟨_, _, hc, _⟩ := hr; exact hctor hc
  | proj _ _ _ => obtain ⟨_, _, _, hc, _⟩ := hr; exact hctor hc

private theorem nv_at3 (a v0 v1 v2 : BitVec 64) (_hfit : a.toNat + 24 < 2 ^ 64) :
    (cell64 a v0 ⋆ cell64 (a + 8#64) v1 ⋆ cell64 (a + 16#64) v2)
      ((Int.toBytes 8 v0.toInt ++ Int.toBytes 8 v1.toInt ++ Int.toBytes 8 v2.toInt).At a) := by
  have h1 := Mem.At_append_sep (Int.toBytes 8 v0.toInt)
    (Int.toBytes 8 v1.toInt ++ Int.toBytes 8 v2.toInt) a (by simp [Int.toBytes_length])
  have h2 := Mem.At_append_sep (Int.toBytes 8 v1.toInt) (Int.toBytes 8 v2.toInt) (a + 8#64)
    (by simp [Int.toBytes_length])
  have h16 : a + 8#64 + 8#64 = a + 16#64 := by rw [BitVec.add_assoc]; rfl
  have h0 : Eq ((Int.toBytes 8 v0.toInt ++
      (Int.toBytes 8 v1.toInt ++ Int.toBytes 8 v2.toInt)).At a)
      ((Int.toBytes 8 v0.toInt ++ Int.toBytes 8 v1.toInt ++ Int.toBytes 8 v2.toInt).At a) := by
    rw [List.append_assoc]
  rw [h1, Int.toBytes_length, h2, Int.toBytes_length, h16] at h0
  exact sep_cast h0 (by ac_rfl)

private theorem nv_at4 (a v0 v1 v2 v3 : BitVec 64) (hfit : a.toNat + 32 < 2 ^ 64) :
    (cell64 a v0 ⋆ cell64 (a + 8#64) v1 ⋆ cell64 (a + 16#64) v2 ⋆ cell64 (a + 24#64) v3)
      ((Int.toBytes 8 v0.toInt ++ Int.toBytes 8 v1.toInt ++
        Int.toBytes 8 v2.toInt ++ Int.toBytes 8 v3.toInt).At a) := by
  have h1 := Mem.At_append_sep (Int.toBytes 8 v0.toInt)
    (Int.toBytes 8 v1.toInt ++ Int.toBytes 8 v2.toInt ++ Int.toBytes 8 v3.toInt) a
    (by simp [Int.toBytes_length])
  have h2 := nv_at3 (a + 8#64) v1 v2 v3 (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  have h0 : Eq ((Int.toBytes 8 v0.toInt ++
      (Int.toBytes 8 v1.toInt ++ Int.toBytes 8 v2.toInt ++ Int.toBytes 8 v3.toInt)).At a)
      ((Int.toBytes 8 v0.toInt ++ Int.toBytes 8 v1.toInt ++
        Int.toBytes 8 v2.toInt ++ Int.toBytes 8 v3.toInt).At a) := by
    simp only [List.append_assoc]
  rw [h1, Int.toBytes_length] at h0
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h0
  subst hm1; subst hm2
  have h16 : a + 8#64 + 8#64 = a + 16#64 := by rw [BitVec.add_assoc]; rfl
  have h24 : a + 8#64 + 16#64 = a + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [h16, h24] at h2
  exact sep_cast (sep_iff.mpr ⟨_, _, hu, hd, rfl, h2⟩) (by ac_rfl)

private theorem nv_rt_heapZone_exists :
    ∃ mRt : Mem 64,
      LkHeapZoneInv 0x10000#64 LkHeapMap.empty [] LkHeapMap.empty mRt ∧
      ∀ k ∈ mRt, 0x10000 ≤ k.toNat ∧ k.toNat < 0x10640 := by
  let pRt : BitVec 64 := 0x10000#64
  obtain ⟨mHdr, hmHdr, hrHdr⟩ := nv_array64_zero_exists 2 pRt (by decide)
  obtain ⟨mH, hmH, hrH⟩ := nv_array64_zero_exists 64 (pRt + 16#64) (by decide)
  obtain ⟨mB, hmB, hrB⟩ := nv_array64_zero_exists 64 (pRt + 528#64) (by decide)
  obtain ⟨mE, hmE, hrE⟩ := nv_array64_zero_exists 64 (pRt + 1040#64) (by decide)
  obtain ⟨mMeta, hmMeta, hrMeta⟩ := nv_array64_zero_exists 6 (pRt + 1552#64) (by decide)
  have hrHdr' : ∀ k ∈ mHdr, 0x10000 ≤ k.toNat ∧ k.toNat < 0x10010 :=
    nv_range_cast hrHdr (by simp only [pRt, BitVec.toNat_ofNat])
      (by simp only [pRt, BitVec.toNat_ofNat])
  have hrH' : ∀ k ∈ mH, 0x10010 ≤ k.toNat ∧ k.toNat < 0x10210 :=
    nv_range_cast hrH (by simp only [pRt, BitVec.toNat_add, BitVec.toNat_ofNat])
      (by simp only [pRt, BitVec.toNat_add, BitVec.toNat_ofNat])
  have hrB' : ∀ k ∈ mB, 0x10210 ≤ k.toNat ∧ k.toNat < 0x10410 :=
    nv_range_cast hrB (by simp only [pRt, BitVec.toNat_add, BitVec.toNat_ofNat])
      (by simp only [pRt, BitVec.toNat_add, BitVec.toNat_ofNat])
  have hrE' : ∀ k ∈ mE, 0x10410 ≤ k.toNat ∧ k.toNat < 0x10610 :=
    nv_range_cast hrE (by simp only [pRt, BitVec.toNat_add, BitVec.toNat_ofNat])
      (by simp only [pRt, BitVec.toNat_add, BitVec.toNat_ofNat])
  have hrMeta' : ∀ k ∈ mMeta, 0x10610 ≤ k.toNat ∧ k.toNat < 0x10640 :=
    nv_range_cast hrMeta (by simp only [pRt, BitVec.toNat_add, BitVec.toNat_ofNat])
      (by simp only [pRt, BitVec.toNat_add, BitVec.toNat_ofNat])
  let m01 := mHdr.union mH
  let m02 := m01.union mB
  let m03 := m02.union mE
  let mRt := m03.union mMeta
  have r01 := nv_union_range hrHdr' hrH' (by decide) (by decide)
  have r02 := nv_union_range r01 hrB' (by decide) (by decide)
  have r03 := nv_union_range r02 hrE' (by decide) (by decide)
  have rRt := nv_union_range r03 hrMeta' (by decide) (by decide)
  let emptySt : MultiHeapState :=
    { active := 0, heaps := List.replicate mheapMaxRegions 0#64
      bases := List.replicate mheapMaxRegions 0#64
      ends := List.replicate mheapMaxRegions 0#64, regs := [] }
  let rm0 : LkRtMeta :=
    { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0,
      liveMpzLimbs := 0, oomDrops := 0 }
  have hmHdr2 : (cell64 pRt 0#64 ⋆ cell64 (pRt + 8#64) 0#64) mHdr := by
    dsimp only [List.replicate, array64] at hmHdr; rw [sep_emp] at hmHdr; exact hmHdr
  have hmh : MultiHeapInv pRt [] AllocMap.empty m03 := by
    refine ⟨emptySt, ⟨by decide, by simp [emptySt], by simp [emptySt], by simp [emptySt],
      fun _ => rfl, fun h => absurd h (by decide), fun _ _ hi => by simp [emptySt] at hi,
      fun _ hi => by simp [emptySt] at hi⟩, rfl, rfl, ?_⟩
    dsimp only [mheapMem, emptySt, regionsMem]; rw [sep_emp]
    have ha := sep_iff.mpr ⟨mHdr, mH, rfl, nv_disj_of_range hrHdr' hrH' (by decide), hmHdr2, hmH⟩
    have hb := sep_iff.mpr ⟨m01, mB, rfl, nv_disj_of_range r01 hrB' (by decide), ha, hmB⟩
    have hc := sep_iff.mpr ⟨m02, mE, rfl, nv_disj_of_range r02 hrE' (by decide), hb, hmE⟩
    exact sep_cast hc (by ac_rfl)
  have hrm : lkRtMetaMem pRt rm0 mMeta := by
    dsimp only [List.replicate, array64] at hmMeta; rw [sep_emp] at hmMeta
    dsimp only [lkRtMetaMem, rm0]
    rw [show pRt + 1552#64 + 8 = pRt + 1560#64 by decide,
        show pRt + 1560#64 + 8 = pRt + 1568#64 by decide,
        show pRt + 1568#64 + 8 = pRt + 1576#64 by decide,
        show pRt + 1576#64 + 8 = pRt + 1584#64 by decide,
        show pRt + 1584#64 + 8 = pRt + 1592#64 by decide] at hmMeta
    exact sep_cast hmMeta (by ac_rfl)
  refine ⟨mRt, ⟨[], AllocMap.empty, rm0, [], [], 0, List.nodup_nil, List.nodup_nil,
    fun _ => Or.inl rfl, (fun _ => by simp [LkHeapMap.empty]),
    (fun _ => by simp [LkHeapMap.empty]),
    rfl, Nat.zero_le _, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun h => absurd h (by decide),
    (fun _ _ hc => by rcases hc with h | h <;> cases h),
    (fun _ => by simp [AllocMap.empty, LkHeapMap.empty, rm0]), ?_⟩, rRt⟩
  simp only [rm0, ↓reduceIte, lkHeapObjsMem, sep_emp]
  exact sep_iff.mpr ⟨m03, mMeta, rfl, nv_disj_of_range r03 hrMeta' (by decide), hmh, hrm⟩

private theorem nv_hooks_at (pHooks pCb : BitVec 64) (hfit : pHooks.toNat + 48 < 2 ^ 64) :
    lkAccelHooksMem pHooks pCb 0#64 0#32 1#32 0#64 0#64 0#64
      ((Int.toBytes 8 pCb.toInt ++ Int.toBytes 8 (0#64 : BitVec 64).toInt ++
        Int.toBytes 4 (0#32 : BitVec 32).toInt ++ Int.toBytes 4 (1#32 : BitVec 32).toInt ++
        Int.toBytes 8 (0#64 : BitVec 64).toInt ++ Int.toBytes 8 (0#64 : BitVec 64).toInt ++
        Int.toBytes 8 (0#64 : BitVec 64).toInt).At pHooks) := by
  let mHooks : Mem 64 :=
    (Int.toBytes 8 pCb.toInt ++ Int.toBytes 8 (0#64 : BitVec 64).toInt ++
     Int.toBytes 4 (0#32 : BitVec 32).toInt ++ Int.toBytes 4 (1#32 : BitVec 32).toInt ++
     Int.toBytes 8 (0#64 : BitVec 64).toInt ++ Int.toBytes 8 (0#64 : BitVec 64).toInt ++
     Int.toBytes 8 (0#64 : BitVec 64).toInt).At pHooks
  have hs1 := Mem.At_append_sep (Int.toBytes 8 pCb.toInt)
    (Int.toBytes 8 (0#64 : BitVec 64).toInt ++
     (Int.toBytes 4 (0#32 : BitVec 32).toInt ++
      (Int.toBytes 4 (1#32 : BitVec 32).toInt ++
       (Int.toBytes 8 (0#64 : BitVec 64).toInt ++
        Int.toBytes 8 (0#64 : BitVec 64).toInt ++
        Int.toBytes 8 (0#64 : BitVec 64).toInt)))) pHooks
    (by simp [Int.toBytes_length])
  have hs2 := Mem.At_append_sep (Int.toBytes 8 (0#64 : BitVec 64).toInt)
    (Int.toBytes 4 (0#32 : BitVec 32).toInt ++
     (Int.toBytes 4 (1#32 : BitVec 32).toInt ++
      (Int.toBytes 8 (0#64 : BitVec 64).toInt ++
       Int.toBytes 8 (0#64 : BitVec 64).toInt ++
       Int.toBytes 8 (0#64 : BitVec 64).toInt))) (pHooks + 8#64) (by simp [Int.toBytes_length])
  have hs3 := Mem.At_append_sep (Int.toBytes 4 (0#32 : BitVec 32).toInt)
    (Int.toBytes 4 (1#32 : BitVec 32).toInt ++
     (Int.toBytes 8 (0#64 : BitVec 64).toInt ++
      Int.toBytes 8 (0#64 : BitVec 64).toInt ++
      Int.toBytes 8 (0#64 : BitVec 64).toInt))
    (pHooks + 16#64) (by simp [Int.toBytes_length])
  have hs4 := Mem.At_append_sep (Int.toBytes 4 (1#32 : BitVec 32).toInt)
    (Int.toBytes 8 (0#64 : BitVec 64).toInt ++ Int.toBytes 8 (0#64 : BitVec 64).toInt ++
     Int.toBytes 8 (0#64 : BitVec 64).toInt) (pHooks + 20#64) (by simp [Int.toBytes_length])
  have hs5 := nv_at3 (pHooks + 24#64) 0#64 0#64 0#64 (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  have h0 : Eq ((Int.toBytes 8 pCb.toInt ++
      (Int.toBytes 8 (0#64 : BitVec 64).toInt ++
       (Int.toBytes 4 (0#32 : BitVec 32).toInt ++
        (Int.toBytes 4 (1#32 : BitVec 32).toInt ++
         (Int.toBytes 8 (0#64 : BitVec 64).toInt ++
          Int.toBytes 8 (0#64 : BitVec 64).toInt ++
          Int.toBytes 8 (0#64 : BitVec 64).toInt))))).At pHooks) mHooks := by
    simp [mHooks, List.append_assoc]
  have h8eq : BitVec.ofNat 64 8 = 8#64 := rfl
  have h4eq : BitVec.ofNat 64 4 = 4#64 := rfl
  rw [hs1, Int.toBytes_length, h8eq, hs2, Int.toBytes_length, h8eq,
    show pHooks + 8#64 + 8#64 = pHooks + 16#64 by rw [BitVec.add_assoc]; rfl,
    hs3, Int.toBytes_length, h4eq,
    show pHooks + 16#64 + 4#64 = pHooks + 20#64 by rw [BitVec.add_assoc]; rfl,
    hs4, Int.toBytes_length, h4eq,
    show pHooks + 20#64 + 4#64 = pHooks + 24#64 by rw [BitVec.add_assoc]; rfl] at h0
  have h5' : (cell64 (pHooks + 24#64) 0#64 ⋆ cell64 (pHooks + 32#64) 0#64 ⋆
      cell64 (pHooks + 40#64) 0#64)
      ((Int.toBytes 8 (0#64 : BitVec 64).toInt ++ Int.toBytes 8 (0#64 : BitVec 64).toInt ++
        Int.toBytes 8 (0#64 : BitVec 64).toInt).At (pHooks + 24#64)) := by
    simpa [show pHooks + 24#64 + 8#64 = pHooks + 32#64 by rw [BitVec.add_assoc]; rfl,
      show pHooks + 24#64 + 16#64 = pHooks + 40#64 by rw [BitVec.add_assoc]; rfl] using hs5
  obtain ⟨m1, m2, hu1, hd1, h1, h2⟩ := sep_iff.mp h0
  obtain ⟨m21, m22, hu2, hd2, h21, h22⟩ := sep_iff.mp h2
  obtain ⟨m31, m32, hu3, hd3, h31, h32⟩ := sep_iff.mp h22
  obtain ⟨m41, m42, hu4, hd4, h41, h42⟩ := sep_iff.mp h32
  have h4 : (cell64 pHooks pCb ⋆ (cell64 (pHooks + 8#64) 0#64 ⋆
      (cell (t := i32) (pHooks + 16#64) 0#32 ⋆ (cell (t := i32) (pHooks + 20#64) 1#32 ⋆
        (cell64 (pHooks + 24#64) 0#64 ⋆ cell64 (pHooks + 32#64) 0#64 ⋆
          cell64 (pHooks + 40#64) 0#64))))) mHooks :=
    sep_iff.mpr ⟨m1, m2, hu1, hd1, h1,
      sep_iff.mpr ⟨m21, m22, hu2, hd2, h21,
        sep_iff.mpr ⟨m31, m32, hu3, hd3, h31,
          sep_iff.mpr ⟨m41, m42, hu4, hd4, h41, h42 ▸ h5'⟩⟩⟩⟩
  unfold lkAccelHooksMem; exact sep_cast h4 (by ac_rfl)

private abbrev nvESort : LkExpr := .sort .zero
private abbrev nvEApp  : LkExpr := .app nvESort nvESort
private abbrev nvHdrSort : LeanObjHdr := { rc := 0#32, csSz := 24#16, other := 1#8, tag := 3#8 }
private abbrev nvHdrApp  : LeanObjHdr := { rc := 0#32, csSz := 32#16, other := 2#8, tag := 5#8 }
private abbrev nvPoSort : LkPersistObj :=
  { hdr := nvHdrSort
    payBytes := scalarToBytes i64 1#64 ++ scalarToBytes i64 nvESort.data }
private abbrev nvPoApp : LkPersistObj :=
  { hdr := nvHdrApp
    payBytes := scalarToBytes i64 0x4100#64 ++ scalarToBytes i64 0x4100#64 ++
      scalarToBytes i64 nvEApp.data }
private abbrev nvPersistMap : LkPersistMap := fun p =>
  if p = 0x4100#64 then some nvPoSort else if p = 0x4140#64 then some nvPoApp else none
private def nvCbMem : BitVec 64 → BitVec 64 → LkHeapMap → Mem 64 → Prop :=
  fun _ _ H mC => H = LkHeapMap.empty ∧ emp mC
private abbrev nvRh : Mem 64 → Prop :=
  lkWhnfCtxSyncCells 0x4040#64 0#64 0#64 0#64 ⋆
  cell (t := i32) (0x4040#64 + 64#64) 0#32 ⋆
  lkWhnfCacheMem (0x4040#64 + 8#64) 0x40A0#64 1#64 0#64 ⋆
  cell (t := i32) (0x4040#64 + 68#64) 1#32 ⋆
  lkWhnfEntriesMem 0x40A0#64 [⟨0#64, 0#64, 0#64⟩] ⋆
  (LeanObjHdr.bytesRep.atPtr 0x4100#64 nvHdrSort ⋆ cell64 (0x4100#64 + 8#64) 1#64 ⋆
    cell64 (0x4100#64 + 16#64) nvESort.data) ⋆
  (LeanObjHdr.bytesRep.atPtr 0x4140#64 nvHdrApp ⋆ cell64 (0x4140#64 + 8#64) 0x4100#64 ⋆
    cell64 (0x4140#64 + 16#64) 0x4100#64 ⋆ cell64 (0x4140#64 + 24#64) nvEApp.data)

private theorem nv_tc_nonvac_mem_exists :
    ∃ (mTZ m : Mem 64),
      LkTwoZoneInv 0x10000#64 LkHeapMap.empty nvPersistMap mTZ ∧
      (lkAccelHooksMem 0x4000#64 0x8000#64 0#64 0#32 1#32 0#64 0#64 0#64 ⋆
        nvCbMem 0x10000#64 0x4040#64 LkHeapMap.empty ⋆ nvRh) m := by
  let pRt    : BitVec 64 := 0x10000#64
  let pHooks : BitVec 64 := 0x4000#64
  let pCtx   : BitVec 64 := 0x4040#64
  let pSlot  : BitVec 64 := 0x40A0#64
  let pSort  : BitVec 64 := 0x4100#64
  let pApp   : BitVec 64 := 0x4140#64
  let pCb    : BitVec 64 := 0x8000#64
  obtain ⟨mRt, hmRt, rRt⟩ := nv_rt_heapZone_exists
  let mSort : Mem 64 :=
    (Int.toBytes 8 nvHdrSort.toWord.toInt ++
     scalarToBytes i64 1#64 ++ scalarToBytes i64 nvESort.data).At pSort
  let mApp  : Mem 64 :=
    (Int.toBytes 8 nvHdrApp.toWord.toInt ++
     scalarToBytes i64 pSort ++ scalarToBytes i64 pSort ++ scalarToBytes i64 nvEApp.data).At pApp
  let mHooks : Mem 64 :=
    (Int.toBytes 8 pCb.toInt ++ Int.toBytes 8 (0#64 : BitVec 64).toInt ++
     Int.toBytes 4 (0#32 : BitVec 32).toInt ++ Int.toBytes 4 (1#32 : BitVec 32).toInt ++
     Int.toBytes 8 (0#64 : BitVec 64).toInt ++ Int.toBytes 8 (0#64 : BitVec 64).toInt ++
     Int.toBytes 8 (0#64 : BitVec 64).toInt).At pHooks
  let mEnv  : Mem 64 := (Int.toBytes 8 (0#64 : BitVec 64).toInt).At pCtx
  let mCtx  : Mem 64 :=
    (Int.toBytes 8 pSlot.toInt ++ Int.toBytes 8 (1#64 : BitVec 64).toInt ++
     Int.toBytes 8 (0#64 : BitVec 64).toInt).At (pCtx + 8#64)
  let mErr  : Mem 64 := (Int.toBytes 4 (0#32 : BitVec 32).toInt).At (pCtx + 64#64)
  let mUc   : Mem 64 := (Int.toBytes 4 (1#32 : BitVec 32).toInt).At (pCtx + 68#64)
  let mSync : Mem 64 :=
    (Int.toBytes 8 (0#64 : BitVec 64).toInt ++
     Int.toBytes 8 (0#64 : BitVec 64).toInt).At (pCtx + 80#64)
  let mSlot : Mem 64 :=
    (Int.toBytes 8 (0#64 : BitVec 64).toInt ++ Int.toBytes 8 (0#64 : BitVec 64).toInt ++
     Int.toBytes 8 (0#64 : BitVec 64).toInt).At pSlot
  have hmSortCell : (LeanObjHdr.bytesRep.atPtr pSort nvHdrSort ⋆ cell64 (pSort + 8#64) 1#64 ⋆
      cell64 (pSort + 16#64) nvESort.data) mSort :=
    nv_at3 pSort nvHdrSort.toWord 1#64 nvESort.data (by decide)
  have hmAppCell : (LeanObjHdr.bytesRep.atPtr pApp nvHdrApp ⋆ cell64 (pApp + 8#64) pSort ⋆
      cell64 (pApp + 16#64) pSort ⋆ cell64 (pApp + 24#64) nvEApp.data) mApp :=
    nv_at4 pApp nvHdrApp.toWord pSort pSort nvEApp.data (by decide)
  have hmSortPo : nvPoSort.atPtr pSort mSort := by
    dsimp only [LkPersistObj.atPtr, nvPoSort]; rw [sep_emp]
    have hsep := Mem.At_append_sep (Int.toBytes 8 nvHdrSort.toWord.toInt)
      (scalarToBytes i64 1#64 ++ scalarToBytes i64 nvESort.data) pSort
      (by simp [Int.toBytes_length, scalarToBytes]; decide)
    have h0 : Eq ((Int.toBytes 8 nvHdrSort.toWord.toInt ++
        (scalarToBytes i64 1#64 ++ scalarToBytes i64 nvESort.data)).At pSort) mSort := by
      simp [mSort, List.append_assoc]
    rw [hsep, Int.toBytes_length] at h0; exact h0
  have hmAppPo : nvPoApp.atPtr pApp mApp := by
    dsimp only [LkPersistObj.atPtr, nvPoApp]; rw [sep_emp]
    have hsep := Mem.At_append_sep (Int.toBytes 8 nvHdrApp.toWord.toInt)
      (scalarToBytes i64 pSort ++ scalarToBytes i64 pSort ++ scalarToBytes i64 nvEApp.data) pApp
      (by simp [Int.toBytes_length, scalarToBytes]; decide)
    have h0 : Eq ((Int.toBytes 8 nvHdrApp.toWord.toInt ++
        (scalarToBytes i64 pSort ++ scalarToBytes i64 pSort ++
         scalarToBytes i64 nvEApp.data)).At pApp) mApp := by
      simp [mApp, List.append_assoc]
    rw [hsep, Int.toBytes_length] at h0; exact h0
  have rSort : ∀ k ∈ mSort, 0x4100 ≤ k.toNat ∧ k.toNat < 0x4118 :=
    nv_at_range_eq pSort _ 0x4100 0x4118
      (by simp only [pSort, BitVec.toNat_ofNat])
      (by simp [Int.toBytes_length, scalarToBytes]; decide) (by decide) (by decide)
  have rApp : ∀ k ∈ mApp, 0x4140 ≤ k.toNat ∧ k.toNat < 0x4160 :=
    nv_at_range_eq pApp _ 0x4140 0x4160
      (by simp only [pApp, BitVec.toNat_ofNat])
      (by simp [Int.toBytes_length, scalarToBytes]; decide) (by decide) (by decide)
  have hmPers : LkPersistMem nvPersistMap (mSort.union mApp) := by
    refine ⟨[pSort, pApp], by decide, fun p => ?_, fun p po hp => ?_, ?_⟩
    · dsimp only [nvPersistMap, pSort, pApp]
      by_cases h1 : p = 0x4100#64
      · subst h1; simp
      · by_cases h2 : p = 0x4140#64
        · subst h2; simp [h1]
        · simp [h1, h2]
    · dsimp only [nvPersistMap] at hp
      by_cases h1 : p = 0x4100#64
      · subst h1; simp at hp; subst hp; exact ⟨by decide, by decide, rfl⟩
      · by_cases h2 : p = 0x4140#64
        · subst h2; simp [h1] at hp; subst hp; exact ⟨by decide, by decide, rfl⟩
        · simp [h1, h2] at hp
    · dsimp only [lkPersistObjsMem, nvPersistMap, pSort, pApp]; rw [sep_emp]
      simp only [↓reduceIte, show (0x4140#64 : BitVec 64) ≠ 0x4100#64 by decide]
      exact sep_iff.mpr ⟨mSort, mApp, rfl, nv_disj_of_range rSort rApp (by decide),
        hmSortPo, hmAppPo⟩
  have htz0 : LkTwoZoneInv pRt LkHeapMap.empty nvPersistMap (mRt.union (mSort.union mApp)) := by
    refine ⟨fun _ => Or.inl rfl, sep_iff.mpr ⟨mRt, mSort.union mApp, rfl, ?_,
      hmRt, hmPers⟩⟩
    exact disjoint_symm (nv_disj_of_range
      (nv_union_range rSort rApp (by decide) (by decide)) rRt (by decide))
  have hmHooks : lkAccelHooksMem pHooks pCb 0#64 0#32 1#32 0#64 0#64 0#64 mHooks :=
    nv_hooks_at pHooks pCb (by decide)
  have hmEnv : cell64 pCtx 0#64 mEnv := rfl
  have hmCtx : lkWhnfCacheMem (pCtx + 8#64) pSlot 1#64 0#64 mCtx :=
    nv_at3 (pCtx + 8#64) pSlot 1#64 0#64 (by decide)
  have hmErr : cell (t := i32) (pCtx + 64#64) 0#32 mErr := rfl
  have hmSync : (cell64 (pCtx + 80#64) 0#64 ⋆ cell64 (pCtx + 88#64) 0#64) mSync := by
    have h1 := Mem.At_append_sep (Int.toBytes 8 (0#64 : BitVec 64).toInt)
      (Int.toBytes 8 (0#64 : BitVec 64).toInt) (pCtx + 80#64) (by simp [Int.toBytes_length])
    rw [Int.toBytes_length, show pCtx + 80#64 + BitVec.ofNat 64 8 = pCtx + 88#64 by
      rw [BitVec.add_assoc]; rfl] at h1
    exact h1 ▸ (rfl : Eq mSync mSync)
  have hmSlot : lkWhnfEntriesMem pSlot [⟨0#64, 0#64, 0#64⟩] mSlot := by
    dsimp only [lkWhnfEntriesMem, LkWhnfEntryVal.atPtr]; rw [sep_emp]
    exact nv_at3 pSlot 0#64 0#64 0#64 (by decide)
  have rHooks : ∀ k ∈ mHooks, 0x4000 ≤ k.toNat ∧ k.toNat < 0x4030 :=
    nv_at_range_eq pHooks _ 0x4000 0x4030
      (by simp only [pHooks, BitVec.toNat_ofNat])
      (by simp [Int.toBytes_length]) (by decide) (by decide)
  have rEnv : ∀ k ∈ mEnv, 0x4040 ≤ k.toNat ∧ k.toNat < 0x4048 :=
    nv_at_range_eq pCtx _ 0x4040 0x4048
      (by simp only [pCtx, BitVec.toNat_ofNat])
      (by simp [Int.toBytes_length]) (by decide) (by decide)
  have rCtx : ∀ k ∈ mCtx, 0x4048 ≤ k.toNat ∧ k.toNat < 0x4060 :=
    nv_at_range_eq (pCtx + 8#64) _ 0x4048 0x4060
      (by simp only [pCtx, BitVec.toNat_add, BitVec.toNat_ofNat])
      (by simp [Int.toBytes_length]) (by decide) (by decide)
  have rErr : ∀ k ∈ mErr, 0x4080 ≤ k.toNat ∧ k.toNat < 0x4084 :=
    nv_at_range_eq (pCtx + 64#64) _ 0x4080 0x4084
      (by simp only [pCtx, BitVec.toNat_add, BitVec.toNat_ofNat])
      (by simp [Int.toBytes_length]) (by decide) (by decide)
  have rUc : ∀ k ∈ mUc, 0x4084 ≤ k.toNat ∧ k.toNat < 0x4088 :=
    nv_at_range_eq (pCtx + 68#64) _ 0x4084 0x4088
      (by simp only [pCtx, BitVec.toNat_add, BitVec.toNat_ofNat])
      (by simp [Int.toBytes_length]) (by decide) (by decide)
  have rSync : ∀ k ∈ mSync, 0x4090 ≤ k.toNat ∧ k.toNat < 0x40A0 :=
    nv_at_range_eq (pCtx + 80#64) _ 0x4090 0x40A0
      (by simp only [pCtx, BitVec.toNat_add, BitVec.toNat_ofNat])
      (by simp [Int.toBytes_length]) (by decide) (by decide)
  have rSlot : ∀ k ∈ mSlot, 0x40A0 ≤ k.toNat ∧ k.toNat < 0x40B8 :=
    nv_at_range_eq pSlot _ 0x40A0 0x40B8
      (by simp only [pSlot, BitVec.toNat_ofNat])
      (by simp [Int.toBytes_length]) (by decide) (by decide)
  let m0e := mHooks.union mEnv
  let m01 := m0e.union mCtx
  let m01e := m01.union mErr
  let m02 := m01e.union mUc
  let m02s := m02.union mSync
  let m03 := m02s.union mSlot
  let m04 := m03.union mSort
  let m0 := m04.union mApp
  have r0e := nv_union_range rHooks rEnv (by decide) (by decide)
  have r01 := nv_union_range r0e rCtx (by decide) (by decide)
  have r01e := nv_union_range r01 rErr (by decide) (by decide)
  have r02 := nv_union_range r01e rUc (by decide) (by decide)
  have r02s := nv_union_range r02 rSync (by decide) (by decide)
  have r03 := nv_union_range r02s rSlot (by decide) (by decide)
  have r04 := nv_union_range r03 rSort (by decide) (by decide)
  have hmFull0 : (lkAccelHooksMem pHooks pCb 0#64 0#32 1#32 0#64 0#64 0#64 ⋆
      nvCbMem pRt pCtx LkHeapMap.empty ⋆ nvRh) m0 := by
    have h1 : (lkAccelHooksMem pHooks pCb 0#64 0#32 1#32 0#64 0#64 0#64 ⋆ nvRh) m0 := by
      have hae := sep_iff.mpr ⟨mHooks, mEnv, rfl, nv_disj_of_range rHooks rEnv (by decide),
        hmHooks, hmEnv⟩
      have ha := sep_iff.mpr ⟨m0e, mCtx, rfl, nv_disj_of_range r0e rCtx (by decide), hae, hmCtx⟩
      have ha2 := sep_iff.mpr ⟨m01, mErr, rfl, nv_disj_of_range r01 rErr (by decide), ha, hmErr⟩
      have hb : (((((lkAccelHooksMem pHooks pCb 0#64 0#32 1#32 0#64 0#64 0#64 ⋆ cell64 pCtx 0#64) ⋆
          lkWhnfCacheMem (pCtx + 8#64) pSlot 1#64 0#64) ⋆ cell (t := i32) (pCtx + 64#64) 0#32) ⋆
          cell (t := i32) (pCtx + 68#64) 1#32)) m02 :=
        sep_iff.mpr ⟨m01e, mUc, rfl, nv_disj_of_range r01e rUc (by decide), ha2, rfl⟩
      have hbs := sep_iff.mpr ⟨m02, mSync, rfl, nv_disj_of_range r02 rSync (by decide), hb, hmSync⟩
      have hc := sep_iff.mpr
        ⟨m02s, mSlot, rfl, nv_disj_of_range r02s rSlot (by decide), hbs, hmSlot⟩
      have hd := sep_iff.mpr ⟨m03, mSort, rfl, nv_disj_of_range r03 rSort (by decide),
        hc, hmSortCell⟩
      have he := sep_iff.mpr ⟨m04, mApp, rfl, nv_disj_of_range r04 rApp (by decide), hd, hmAppCell⟩
      dsimp only [nvRh, lkWhnfCtxSyncCells, pRt, pHooks, pCtx, pSlot, pSort, pApp, pCb] at he ⊢
      exact sep_cast he (by ac_rfl)
    have hcbEq : nvCbMem pRt pCtx LkHeapMap.empty = emp :=
      funext fun _ => propext ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
    rw [hcbEq, sep_emp]
    exact h1
  exact ⟨mRt.union (mSort.union mApp), m0, htz0, hmFull0⟩

/-- **Concrete `Mem 64` Non-Vacuity Instantiation of `lk_cpp0_whnf_core_accel_sound` (`<= std3`):**
Proves mathematically that ALL hypotheses of `lk_cpp0_whnf_core_accel_sound` (including non-null
active `ctx` with `useCache = 1#32`, non-null active `hooks` with `cb ≠ 0#64`, contradictory
`lctx = [(x, False)]`, real `LkTwoZoneInv`, real `WhnfCacheInv`, real `LkWpAccelCallbackSound`,
AND real non-vacuous `hputSafe` executing `lkCpp0WhnfCachePutGroundSpec`!) are simultaneously
satisfiable on a concrete `Mem 64`! -/
theorem nv_lk_cpp0_whnf_core_accel_sound_nonvacuous :
    let env : LkEnv := { constants := [] }
    let e : LkExpr := .app (.sort .zero) (.sort .zero)
    let pRt    : BitVec 64 := 0x10000#64
    let pHooks : BitVec 64 := 0x4000#64
    let pCtx   : BitVec 64 := 0x4040#64
    let pApp   : BitVec 64 := 0x4140#64
    let pCb    : BitVec 64 := 0x8000#64
    ∃ (P : LkPersistMap) (Ψ : CodeSpecEnv) (m : Mem 64),
      Func.wpRoInd RoState.empty (lkTcFullEnv Ψ) Ψ lk_cpp0_whnf_core_accel.body
        (pRt, pCtx, pHooks, pApp, 0#64, 0#64, ()) m
        (fun (r, ()) m' =>
          (r = 0#64 ∨
           ∃ (H_out : LkHeapMap) (e' : LkExpr),
             e'.Realizes H_out P r ∧ LkWhnfRel env e e' ∧ LkDefEqRel env e e') ∧
          (∃ (h' mi' rj' : BitVec 64) (Fh : Mem 64 → Prop),
            (lkAccelHooksMem pHooks pCb 0#64 0#32 1#32 h' mi' rj' ⋆ Fh) m') ∧
          (∃ (H_c : LkHeapMap) (slots' : List LkWhnfEntryVal),
            WhnfCacheInv env LkHeapMap.empty H_c P slots'))
        (fun _ _ _ _ => False) := by
  let env : LkEnv := { constants := [] }
  let lctx : LkLocalCtx := [(lkStrName1 "x", .const (lkStrName1 "False") [])]
  let pRt    : BitVec 64 := 0x10000#64
  let pHooks : BitVec 64 := 0x4000#64
  let pCtx   : BitVec 64 := 0x4040#64
  let pSlot  : BitVec 64 := 0x40A0#64
  let pSort  : BitVec 64 := 0x4100#64
  let pApp   : BitVec 64 := 0x4140#64
  let pCb    : BitVec 64 := 0x8000#64
  let Ψ : CodeSpecEnv := fun fn as bs xs m Q _ =>
    ∃ h : fn = pCb ∧ as = [i64, i64, i64, i64] ∧ bs = [i64],
      let ePtr' := (h.2.1 ▸ xs).2.2.1
      ((ePtr' = pApp ∧ lkExprObjDataAt pApp nvHdrApp nvEApp.data m) ∧
        (h.2.2 ▸ Q) (pApp, ()) m) ∨
      (¬ (ePtr' = pApp ∧ lkExprObjDataAt pApp nvHdrApp nvEApp.data m) ∧
        (h.2.2 ▸ Q) (0#64, ()) m)
  obtain ⟨mTZ, m, htz, hmFull⟩ := nv_tc_nonvac_mem_exists
  have hgdSort : lkDataIsGround nvESort.data = true := by decide
  have hgdE : lkDataIsGround nvEApp.data = true := by decide
  have hrealSort : nvESort.Realizes LkHeapMap.empty nvPersistMap pSort :=
    ⟨1#64, ⟨by decide, by decide, Or.inr ⟨nvPoSort, by simp [nvPersistMap, pSort], rfl, rfl, [],
        by dsimp only [nvPoSort, List.flatMap, List.append_nil]; rfl⟩⟩,
      rfl, by unfold LkLevel.DepthBounded LkLevel.structDepth; decide⟩
  have hreal : nvEApp.Realizes LkHeapMap.empty nvPersistMap pApp :=
    ⟨pSort, pSort,
      ⟨by decide, by decide,
        Or.inr ⟨nvPoApp, by simp [nvPersistMap, pApp], rfl, rfl, [],
          by dsimp only [nvPoApp, List.flatMap, List.append_nil]
             simp only [List.append_assoc, List.append_nil]; rfl⟩⟩,
      hrealSort, hrealSort⟩
  have hinv0 : WhnfCacheInv env LkHeapMap.empty LkHeapMap.empty nvPersistMap
      [⟨0#64, 0#64, 0#64⟩] := by
    intro ent hmem hst; simp at hmem; subst hmem; simp at hst
  have hcbSound : pCb ≠ 0#64 → LkWpAccelCallbackSound env nvPersistMap Ψ pCb 0#64 nvCbMem := by
    intro _ rt' ctx' hooks' ePtr' H0 e0 wpM' h0 m0 r0 F mS Q heg hre hmS hQ
    refine ⟨⟨rfl, rfl, rfl⟩, ?_⟩
    dsimp only
    by_cases hcond : ePtr' = pApp ∧ lkExprObjDataAt pApp nvHdrApp nvEApp.data mS
    · refine Or.inl ⟨hcond, ?_⟩
      rcases hcond with ⟨rfl, hobj⟩
      exact hQ pApp mS (Or.inr ⟨by decide, by decide, H0, e0, nvHdrApp, nvEApp.data,
        fun _ _ h => ⟨_, h, rfl, rfl, rfl⟩, hmS, heg, hre, hobj, hgdE, .refl e0, .refl e0⟩)
    · exact Or.inr ⟨hcond, hQ 0#64 mS (Or.inl ⟨rfl, hmS⟩)⟩
  have hHasLookup : (lkTcFullEnv Ψ).Has "lk_whnf_cache_lookup" lkWhnfCacheLookupSpec :=
    full_has_helper Ψ (by
      dsimp only [lkTcHelpersSpecs, lkTcWhnfBridgeSpecs]
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hHasInc : (lkTcFullEnv Ψ).Has "lk_inc" lkIncSpec :=
    full_has_helper Ψ (by
      dsimp only [lkTcHelpersSpecs, lkCoreCertSpecs, lkCoreLeanObjSpecs]
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))))
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hHasDec : (lkTcFullEnv Ψ).Has "lk_dec" lkDecCoreSpec :=
    full_has_helper Ψ (by
      dsimp only [lkTcHelpersSpecs, lkCoreCertSpecs, lkCoreLeanObjSpecs]
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))))
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hHasTry : (lkTcFullEnv Ψ).Has "lk_cpp0_try_reduce_accel" (lkCpp0TryReduceAccelSpec Ψ) :=
    full_has_entry Ψ (by
      dsimp only [lkTcEntrySpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hHasPut : (lkTcFullEnv Ψ).Has "lk_cpp0_whnf_cache_put_ground"
      lkCpp0WhnfCachePutGroundSpec :=
    full_has_helper Ψ (by
      dsimp only [lkTcHelpersSpecs, lkTcHelpersOwnSpecs]
      refine List.mem_append_right _ ?_
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hbvE : nvEApp.BVarRangeBounded :=
    ⟨by unfold LkExpr.BVarRangeBounded LkLevel.DepthBounded LkLevel.structDepth; decide,
     by unfold LkExpr.BVarRangeBounded LkLevel.DepthBounded LkLevel.structDepth; decide⟩
  have hObjApp : lkExprObjDataAt pApp nvHdrApp nvEApp.data m :=
    nv_objDataAt_of_sep (pApp + 24#64) (by decide)
      (by dsimp only [nvRh, pApp] at hmFull ⊢; framecalc using hmFull)
  have hObjSort : lkExprObjDataAt pSort nvHdrSort nvESort.data m :=
    nv_objDataAt_of_sep (pSort + 16#64) (by decide)
      (by dsimp only [nvRh, pSort] at hmFull ⊢; framecalc using hmFull)
  have hHash0 : (lkHashU64 pApp &&& (1#64 - 1#64)).toNat = 0 := by
    rw [show (1#64 : BitVec 64) - 1#64 = 0#64 from rfl, BitVec.and_zero]; rfl
  have hSound :=
    lk_cpp0_whnf_core_accel_sound RoState.empty (lkTcFullEnv Ψ) Ψ
      hHasLookup hHasInc hHasDec hHasTry hHasPut lctx
      (fbCb := 0#64) (fbCtx := 0#64)
      (CbMem := nvCbMem) (FbMem := nvCbMem) (Rc := _) (Rwc := _) (Rh := nvRh) (Re := _)
      (m := m) (m_in := mTZ)
      htz hinv0 (by decide : pApp ≠ 0#64) (by decide : isTaggedScalar pApp = false)
      hreal hbvE
      hcbSound (fun h => absurd rfl h) (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
      (Or.inr ⟨by dsimp only [nvRh, pCtx] at hmFull ⊢; framecalc using hmFull,
        fun hh0 => absurd hh0 (by decide),
        fun _ mB hmB =>
          ⟨0#32,
           nvCbMem pRt pCtx LkHeapMap.empty ⋆
             lkWhnfCtxSyncCells pCtx 0#64 0#64 0#64 ⋆
             lkWhnfCacheMem (pCtx + 8#64) pSlot 1#64 0#64 ⋆
             cell (t := i32) (pCtx + 68#64) 1#32 ⋆
             lkWhnfEntriesMem pSlot [⟨0#64, 0#64, 0#64⟩] ⋆
             (LeanObjHdr.bytesRep.atPtr pSort nvHdrSort ⋆ cell64 (pSort + 8#64) 1#64 ⋆
               cell64 (pSort + 16#64) nvESort.data) ⋆
             (LeanObjHdr.bytesRep.atPtr pApp nvHdrApp ⋆ cell64 (pApp + 8#64) pSort ⋆
               cell64 (pApp + 16#64) pSort ⋆ cell64 (pApp + 24#64) nvEApp.data),
           by dsimp only [nvRh, pRt, pCtx, pSlot, pSort, pApp] at hmB ⊢; framecalc using hmB⟩,
        fun _ =>
        ⟨true,
         by dsimp only [lkWhnfCtxSyncAt]; rw [ite_eq_right (by decide : pCtx ≠ 0#64)]
            refine ⟨0#64, 0#64, 0#64, _,
              by dsimp only [nvRh, pCtx] at hmFull ⊢; framecalc using hmFull, ?_⟩
            rw [ite_eq_right (by decide), ite_eq_left rfl]; rfl,
         fun _ =>
         ⟨hObjApp, rfl, by decide,
          by dsimp only [nvRh, pCtx, pSlot] at hmFull ⊢; framecalc using hmFull,
          fun hit hne hlk => by
            have h0 : lkWhnfProbeLookup [⟨0#64, 0#64, 0#64⟩] (1#64 - 1#64).toNat pApp
                (lkHashU64 pApp &&& (1#64 - 1#64)).toNat
                  ([⟨0#64, 0#64, 0#64⟩] : List LkWhnfEntryVal).length = 0#64 := by
              rw [hHash0]; rfl
            rw [h0] at hlk; exact absurd hlk hne⟩⟩⟩)
      (Or.inr ⟨hmFull, fun _ _ _ =>
        ⟨by dsimp only [nvRh, pApp] at hmFull ⊢; framecalc using hmFull,
         fun _ => hObjApp,
         fun _ _ => ⟨nvESort, nvESort, pSort, nvHdrSort,
           lkAccelHooksMem pHooks pCb 0#64 0#32 1#32 0#64 0#64 0#64 ⋆
             nvCbMem pRt pCtx LkHeapMap.empty ⋆
             lkWhnfCtxSyncCells pCtx 0#64 0#64 0#64 ⋆
             cell (t := i32) (pCtx + 64#64) 0#32 ⋆
             lkWhnfCacheMem (pCtx + 8#64) pSlot 1#64 0#64 ⋆
             cell (t := i32) (pCtx + 68#64) 1#32 ⋆ lkWhnfEntriesMem pSlot [⟨0#64, 0#64, 0#64⟩] ⋆
             (LeanObjHdr.bytesRep.atPtr pSort nvHdrSort ⋆ cell64 (pSort + 8#64) 1#64 ⋆
               cell64 (pSort + 16#64) nvESort.data) ⋆
             LeanObjHdr.bytesRep.atPtr pApp nvHdrApp ⋆ cell64 (pApp + 8#64) pSort ⋆
             cell64 (pApp + 24#64) nvEApp.data,
           rfl, by decide, by decide,
           by dsimp only [nvRh, pRt, pHooks, pCtx, pSlot, pSort, pApp, pCb] at hmFull ⊢
              framecalc using hmFull, hObjSort⟩⟩⟩)
      (fun r H_out e' mB _ hrNe hrNs _ _ hrealR hwhnf _ hmB => by
        obtain ⟨mH1, m2, hu1, hd1, hH1, h2⟩ := sep_iff.mp (sep_cast hmB (by ac_rfl) :
          (nvCbMem pRt pCtx H_out ⋆ (lkAccelHooksMem pHooks pCb 0#64 0#32 1#32 (0#64 + 1#64)
            0#64 0#64 ⋆ nvRh)) mB)
        rcases hH1 with ⟨hHout, _⟩
        subst hHout
        have hdom : ∃ po, nvPersistMap r = some po := nv_expr_realizes_mem_dom hrealR rfl
        have hrCase : r = pSort ∨ r = pApp := by
          obtain ⟨po, hpo⟩ := hdom
          dsimp only [nvPersistMap] at hpo
          dsimp only [pSort, pApp]
          by_cases h1 : r = 0x4100#64
          · exact Or.inl h1
          · by_cases h2 : r = 0x4140#64
            · exact Or.inr h2
            · simp [h1, h2] at hpo
        refine ⟨0#32, _, by dsimp only [nvRh, pCtx] at hmB ⊢; framecalc using hmB,
          fun hne => absurd rfl hne, fun _ => ?_⟩
        refine ⟨1#32, _, by dsimp only [nvRh, pCtx] at hmB ⊢; framecalc using hmB, fun _ => ?_⟩
        have hputCore : ∀ (rHdr : LeanObjHdr) (rData : BitVec 64),
            lkExprObjDataAt r rHdr rData mB → lkDataIsGround rData = true →
            lkCpp0WhnfCachePutGroundSpec (pCtx + 8#64, pApp, r, ()) mB
              (fun _ mC =>
                (∃ Fh, (lkAccelHooksMem pHooks pCb 0#64 0#32 1#32 (0#64 + 1#64) 0#64 0#64 ⋆
                  Fh) mC) ∧
                (∃ H_c slots', WhnfCacheInv env LkHeapMap.empty H_c nvPersistMap slots'))
              (fun _ _ _ _ => False) := fun rHdr rData hobjR hgdR => by
          dsimp only [lkCpp0WhnfCachePutGroundSpec]
          rw [ite_eq_right (by intro hc; rcases hc with h1 | h2 | h3 | h4 | h5
                               · exact absurd h1 (by decide)
                               · exact absurd h2 (by decide)
                               · exact hrNe h3
                               · exact absurd h4 (by decide)
                               · rw [hrNs] at h5; cases h5)]
          have hObjAppB : lkExprObjDataAt pApp nvHdrApp nvEApp.data mB :=
            nv_objDataAt_of_sep (pApp + 24#64) (by decide)
              (by dsimp only [nvRh, pApp] at hmB ⊢; framecalc using hmB)
          refine ⟨nvHdrApp, rHdr, nvEApp.data, rData, hObjAppB, hobjR, ?_⟩
          rw [ite_eq_right (by simp [hgdE, hgdR])]
          refine ⟨pSlot, 1#64, 0#64,
            lkAccelHooksMem pHooks pCb 0#64 0#32 1#32 (0#64 + 1#64) 0#64 0#64 ⋆
              nvCbMem pRt pCtx LkHeapMap.empty ⋆
              lkWhnfCtxSyncCells pCtx 0#64 0#64 0#64 ⋆
              cell (t := i32) (pCtx + 64#64) 0#32 ⋆
              cell (t := i32) (pCtx + 68#64) 1#32 ⋆
              (LeanObjHdr.bytesRep.atPtr pSort nvHdrSort ⋆ cell64 (pSort + 8#64) 1#64 ⋆
                cell64 (pSort + 16#64) nvESort.data) ⋆
              (LeanObjHdr.bytesRep.atPtr pApp nvHdrApp ⋆ cell64 (pApp + 8#64) pSort ⋆
                cell64 (pApp + 16#64) pSort ⋆ cell64 (pApp + 24#64) nvEApp.data), ?_⟩
          rw [ite_eq_right (by decide)]
          refine ⟨[⟨0#64, 0#64, 0#64⟩], rfl, by decide, by decide,
            by dsimp only [nvRh, pRt, pHooks, pCtx, pSlot, pSort, pApp, pCb] at hmB ⊢
               framecalc using hmB, ?_⟩
          have hputEq : lkWhnfProbePut [⟨0#64, 0#64, 0#64⟩] (1#64 - 1#64).toNat pApp r
              (lkHashU64 pApp &&& (1#64 - 1#64)).toNat
                ([⟨0#64, 0#64, 0#64⟩] : List LkWhnfEntryVal).length =
              ([⟨pApp, r, 1#64⟩], true) := by
            rw [hHash0]; rfl
          have hinvPut : WhnfCacheInv env LkHeapMap.empty LkHeapMap.empty nvPersistMap
              [⟨pApp, r, 1#64⟩] := by
            have h := lkWhnfProbePut_preserves_inv hinv0 (by decide : lkExprIsGround nvEApp = true)
              hreal hrealR hwhnf (1#64 - 1#64).toNat (lkHashU64 pApp &&& (1#64 - 1#64)).toNat
              ([⟨0#64, 0#64, 0#64⟩] : List LkWhnfEntryVal).length
            rw [hputEq] at h; exact h
          rw [hputEq]
          simp only [Bool.true_eq_false, ↓reduceIte]
          dsimp only [lkIncSpec]
          rw [ite_eq_right (by decide)]
          refine ⟨nvHdrApp, _, by dsimp only [nvRh, pApp] at hmB ⊢; framecalc using hmB,
            fun mC1 hmC1 => ?_⟩
          rw [show lkIncRcN nvHdrApp 1 = nvHdrApp by rfl] at hmC1
          rw [ite_eq_right (by
            intro hc; rcases hc with h0 | hs; exact hrNe h0; rw [hrNs] at hs; cases hs)]
          rcases hrCase with rfl | rfl
          · refine ⟨nvHdrSort, _, by dsimp only [pSort] at hmC1 ⊢; framecalc using hmC1,
              fun mC2 hmC2 => ?_⟩
            rw [show lkIncRcN nvHdrSort 1 = nvHdrSort by rfl] at hmC2
            refine ⟨_, by dsimp only [pCtx, pSlot] at hmC2 ⊢; framecalc using hmC2,
              fun mC3 hmC3 => ?_⟩
            refine ⟨?_, LkHeapMap.empty, [⟨pApp, pSort, 1#64⟩], hinvPut⟩
            dsimp only [pHooks, pCb] at hmC3 ⊢
            exact ⟨_, by framecalc using hmC3⟩
          · refine ⟨nvHdrApp, _, by dsimp only [pApp] at hmC1 ⊢; framecalc using hmC1,
              fun mC2 hmC2 => ?_⟩
            rw [show lkIncRcN nvHdrApp 1 = nvHdrApp by rfl] at hmC2
            refine ⟨_, by dsimp only [pCtx, pSlot] at hmC2 ⊢; framecalc using hmC2,
              fun mC3 hmC3 => ?_⟩
            refine ⟨?_, LkHeapMap.empty, [⟨pApp, pApp, 1#64⟩], hinvPut⟩
            dsimp only [pHooks, pCb] at hmC3 ⊢
            exact ⟨_, by framecalc using hmC3⟩
        rcases hrCase with rfl | rfl
        · exact hputCore nvHdrSort nvESort.data
            (nv_objDataAt_of_sep (pSort + 16#64) (by decide)
              (by dsimp only [nvRh, pSort] at hmB ⊢; framecalc using hmB))
            hgdSort
        · exact hputCore nvHdrApp nvEApp.data
            (nv_objDataAt_of_sep (pApp + 24#64) (by decide)
              (by dsimp only [nvRh, pApp] at hmB ⊢; framecalc using hmB))
            hgdE)
  refine ⟨nvPersistMap, Ψ, m, wpRoInd_conseq (RoState.CodeExtends.refl RoState.empty)
    (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2 (by decide) rfl, h3⟩)
    (fun _ _ _ _ h => h) _ m hSound⟩

/-! ## 4. Closed End-to-End Certificate Bundle (`LkTypeCheckerAccelCert`) & `#assert_std3` -/

/-- Closed certificate bundle aggregating all C++0 TypeChecker acceleration proofs, arbitrary-`lctx`
top-level soundness, Mode-V `JitWpBackend` composition, and ALL `10` formal mutation refutations. -/
structure LkTypeCheckerAccelCert : Prop where
  helpers_moduleOk : ModuleOk lkTcHelpersEnv lkTcHelpersMod
  full_wpRoInd_ok : ∀ (ro : RoState) (Ψ : CodeSpecEnv),
    ∀ f ∈ lkTcFullMod.fns,
      f.Wf ∧
      ∀ xs m Q X, lkTcFullEnv Ψ f.name f.as f.rs xs m Q X →
        Func.wpRoInd ro (lkTcFullEnv Ψ) Ψ f.body xs m Q X
  top_spec_sound : ∀ (ns : LkAccelNames) (gate : LkEnv → LkExpr → LkExpr → Prop),
    (∀ env, LkEnvPinnedForLqb0 ns env → LkKernelStd3Sound ns env (gate env)) →
    ∀ (I : SoundInterp), LkWhnfAccelTopSpec (lkVerifiedAccelKernel ns gate I)
  mutation1_refuted : ∀ ext,
    ¬ LkWhnfAccelTopSpec
        (mutatedAxiomsOnlyKernel {} (fun env => LkEnvPinnedOn {} env mutationCallDomain) ext)
  mutation2_refuted : ∀ ext,
    ¬ LkWhnfAccelTopSpec
        (mutatedClosedNoStd3Kernel {} (fun env => LkEnvPinnedOn {} env mutationCallDomain) ext)
  mutation3_refuted : ∀ ext,
    ¬ LkWhnfAccelTopSpec (mutatedNoEnvPinKernel {} ext)
  mutation4_wp_only_no_det_refuted : ¬ LkWhnfAccelTopSpec (mutatedWpOnlyNoDetKernel {})
  mutation5_det_contra_ctx_refuted : ∀ ext, ¬ LkWhnfAccelTopSpec (mutatedDetContraCtxKernel {} ext)
  mutation6_wrong_prog_refuted : ¬ LkWhnfAccelTopSpec (mutatedWrongProgramProofKernel {})
  mutation7_open_term_refuted : ¬ LkWhnfAccelTopSpec (mutatedOpenTermDispatchKernel {})
  mutation8_whnf_core_delta_off_refuted : ¬ LkWhnfAccelTopSpec (mutatedWhnfCoreDeltaOffKernel {})
  mutation9_spoofed_std3_refuted : ¬ LkWhnfAccelTopSpec (mutatedSpoofedStd3AxiomKernel {})
  mutation10_unpinned_quot_refuted : ¬ LkWhnfAccelTopSpec (mutatedUnpinnedQuotKernel {})

theorem lkTypeCheckerAccelCert : LkTypeCheckerAccelCert where
  helpers_moduleOk := lkTcHelpersMod_moduleOk
  full_wpRoInd_ok := lkTcFullMod_wpRoInd_ok
  top_spec_sound := lkVerifiedAccelKernel_satisfies_topSpec
  mutation1_refuted := mutation_axioms_only_refuted_concrete
  mutation2_refuted := mutation_closed_no_std3_refuted_concrete
  mutation3_refuted := mutation_no_env_pin_refuted
  mutation4_wp_only_no_det_refuted := mutation_wp_only_no_det_refuted
  mutation5_det_contra_ctx_refuted := mutation_det_from_contra_ctx_refuted
  mutation6_wrong_prog_refuted := mutation_wrong_program_proof_refuted
  mutation7_open_term_refuted := mutation_open_term_dispatch_refuted
  mutation8_whnf_core_delta_off_refuted := mutation_whnf_core_delta_off_refuted
  mutation9_spoofed_std3_refuted := mutation_spoofed_std3_axiom_refuted
  mutation10_unpinned_quot_refuted := mutation_unpinned_quot_refuted

end

private theorem lkTypeCheckerCert_std3_bundle : True := by
  let _ := @lkTcHelpersMod_moduleOk
  let _ := @lkTcHelpersUnit
  let _ := @lkTcFullMod_wpRoInd_ok
  let _ := @lk_cpp0_try_reduce_accel_cert
  let _ := @lk_cpp0_try_reduce_accel_gated_cert
  let _ := @lk_cpp0_whnf_core_accel_cert
  let _ := @lk_cpp0_whnf_accel_cert
  let _ := @lk_cpp0_whnf_ctx_is_synced_wp
  let _ := @lk_cpp0_whnf_cache_put_ground_alloc_wp
  let _ := @lk_cpp0_mk_prod_nat_nat_expr_wp
  let _ := @lk_cpp0_try_reduce_accel_passthrough
  let _ := @lk_cpp0_try_reduce_accel_sound
  let _ := @lk_cpp0_whnf_core_accel_sound
  let _ := @lk_cpp0_whnf_accel_sound
  let _ := @lk_cpp0_whnf_accel_sound_with_jitWpBackend
  let _ := @lkWp_callbackSound_of_jitWpBackend
  let _ := @lkWp_callbackSound_of_topSpecKernel
  let _ := @lk_cpp0_whnf_core_accel_with_jitWpBackend
  let _ := @lk_cpp0_whnf_core_accel_of_verifiedKernel
  let _ := @lkWp_soundInterp_whnfRel
  let _ := @lkWp_accel_result_det
  let _ := @lkWp_jitBackend_returns_whnfRel
  let _ := @lkWp_evalWp_det_sound
  let _ := @lkVerifiedAccelKernel_satisfies_topSpec
  let _ := @mutation_axioms_only_refuted_concrete
  let _ := @mutation_closed_no_std3_refuted_concrete
  let _ := @mutation_no_env_pin_refuted
  let _ := @mutation_wp_only_no_det_refuted
  let _ := @mutation_det_from_contra_ctx_refuted
  let _ := @mutation_wrong_program_proof_refuted
  let _ := @mutation_open_term_dispatch_refuted
  let _ := @mutation_whnf_core_delta_off_refuted
  let _ := @mutation_spoofed_std3_axiom_refuted
  let _ := @mutation_unpinned_quot_refuted
  let _ := @spoofed_propext_not_closedStd3
  let _ := @shadowed_defn_quot_not_closedStd3_and_not_pinned
  let _ := @envShadowedResIsOk_not_pinned
  let _ := @envShadowedCallSafe_not_pinned
  let _ := @thm_using_sorryAx_not_closedStd3
  let _ := @opaque_const_not_closedStd3
  let _ := @nonprim_quot_not_closedStd3
  let _ := @nv_lk_tc_accel_end_to_end
  let _ := @nv_lk_cpp0_whnf_core_accel_sound_nonvacuous
  let _ := @lkTypeCheckerAccelCert
  trivial

#assert_std3 lkTypeCheckerCert_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.Cert
