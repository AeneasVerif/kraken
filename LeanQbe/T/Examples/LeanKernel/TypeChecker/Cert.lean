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
1. **Closed 135-function `ModuleOk` & `QbeUnit` (`lkTcHelpersMod`, `lkTcHelpersUnit`)**:
   `128` certified `LK-2b` Core/Runtime functions (`lkCoreCert`) + `3` certified `LK-2c`
   WHNF-cache functions (`lk_hash_u64`, `lk_expr_is_ground`, `lk_whnf_cache_lookup`) + `4`
   pure C++0 TypeChecker helpers (`lk_cpp0_accel_hooks_init`, `lk_cpp0_whnf_cache_put_ground`,
   `lk_cpp0_mk_nat_lit_expr`, `lk_cpp0_mk_res_ok_pair_expr`).
2. **Closed 137-function `wpRoInd` Soundness (`lkTcFullMod`, `lkTcFullMod_wpRoInd_ok`)**:
   Extends `lkTcHelpersMod` with the real 8-byte function-pointer `callInd` C++0 entrypoints
   `lk_cpp0_try_reduce_accel` and `lk_cpp0_whnf_core_accel`, parametric over ANY open-world
   callback environment `Ψ : CodeSpecEnv`.
3. **Closed End-to-End `LkTypeCheckerAccelCert` Bundle**:
   Combines `ModuleOk`, `wpRoInd`, arbitrary-`lctx` `LkWhnfAccelTopSpec`, `JitWpBackend`
   composition (`lk_cpp0_whnf_core_accel_with_jitWpBackend`), and all `3` formal mutation
   refutations (`mutation_axioms_only_refuted_concrete`, `mutation_closed_no_std3_refuted_concrete`,
   `mutation_no_env_pin_refuted`).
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
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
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
  , ⟨"lk_cpp0_whnf_cache_put_ground", [i64, i64, i64], [i64], lkCpp0WhnfCachePutGroundSpec, false⟩
  , ⟨"lk_cpp0_mk_nat_lit_expr", [i64, i64], [i64],
      lkCpp0MkNatLitExprSpec (lkLitMkSpec 0) lkExprMkLitSpec, false⟩
  , ⟨"lk_cpp0_mk_res_ok_pair_expr", [i64, i64, i64, i64, i64], [i64],
      lkCpp0MkResOkPairExprSpec (lkCpp0MkNatLitExprSpec (lkLitMkSpec 0) lkExprMkLitSpec), false⟩ ]

@[expose] def lkTcHelpersSpecs : List SpecEntry :=
  lkCoreCertSpecs ++ lkTcWhnfBridgeSpecs ++ lkTcHelpersOwnSpecs

/-- Closed acyclic `135`-function helper module (`0` `callInd`, `0` externs, `0` exits). -/
@[expose] def lkTcHelpersMod : LeanQbe.T.Module :=
  { fns := lkCoreCertMod.fns ++ lkTcWhnfBridge_fns ++ lkTcAccelHelpers_fns
    externs := []
    exits := [] }

abbrev lkTcHelpersEnv : Env :=
  Env.ofTable lkTcHelpersSpecs

@[expose] def lkTcEntry_fns : List Fn :=
  [ lk_cpp0_try_reduce_accel, lk_cpp0_whnf_core_accel ]

@[expose] def lkTcEntrySpecs (Ψ : CodeSpecEnv) : List SpecEntry :=
  [ ⟨"lk_cpp0_try_reduce_accel", [i64, i64, i64, i64], [i64], lkCpp0TryReduceAccelSpec Ψ, false⟩
  , ⟨"lk_cpp0_whnf_core_accel", [i64, i64, i64, i64, i64, i64], [i64],
      lkCpp0WhnfCoreAccelSpec Ψ, false⟩ ]

@[expose] def lkTcFullSpecs (Ψ : CodeSpecEnv) : List SpecEntry :=
  lkTcHelpersSpecs ++ lkTcEntrySpecs Ψ

/-- Full `137`-function acyclic C++0 TypeChecker + Core/Runtime module with real 8-byte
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
  have hNatLit : Γ.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkSpec 0) lkExprMkLitSpec) := has_of_sat_mem hOwn (by
    dsimp only [lkTcHelpersOwnSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  simp only [TableImpl, lkTcAccelHelpers_fns, lkTcHelpersOwnSpecs]
  exact ⟨⟨⟨rfl, rfl, rfl⟩, lk_cpp0_accel_hooks_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cpp0_whnf_cache_put_ground_wp Γ hScal hGnd hHash hInc⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cpp0_mk_nat_lit_expr_wp Γ hLit hELit⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cpp0_mk_res_ok_pair_expr_wp Γ hNatLit hInc hDec hApp⟩,
    trivial⟩

/-- Whole-module segment certificate for all `135` certified acyclic functions of `lkTcHelpersMod`.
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
    exact ⟨lk_cpp0_accel_hooks_init_wf, lk_cpp0_whnf_cache_put_ground_wf,
      lk_cpp0_mk_nat_lit_expr_wf, lk_cpp0_mk_res_ok_pair_expr_wf, trivial⟩
  exact allFns_append (allFns_append lkCoreCertMod_allFns_wf hBrWf) hHlpWf

/-- Closed whole-module soundness proof for `lkTcHelpersMod` (`135` acyclic fns). -/
theorem lkTcHelpersMod_moduleOk : ModuleOk lkTcHelpersEnv lkTcHelpersMod :=
  ModuleOk.ofCanonicalTrie lkTcHelpersMod_checkAcyclicTrie lkTcHelpersMod_allFns_wf
    (by have h := congrArg (List.map Prod.fst) lkTcHelpersSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)
    (fun Γ hOwn => lkTcHelpersCert Γ (Env.Sat.nil Γ) hOwn)

/-- Closed `QbeUnit` for the `135`-function helper subset. -/
@[expose] def lkTcHelpersUnit : QbeUnit :=
  ⟨lkTcHelpersMod, lkTcHelpersEnv, lkTcHelpersMod_moduleOk⟩

theorem lkTcFullEnv_sat (Ψ : CodeSpecEnv) : (lkTcFullEnv Ψ).Sat (lkTcFullSpecs Ψ) :=
  Env.Sat.ofTable_self (lkTcFullSpecs_nodup Ψ)

theorem lkTcFullMod_allFns_wf : AllFns Fn.Wf lkTcFullMod.fns :=
  allFns_append lkTcHelpersMod_allFns_wf
    ⟨lk_cpp0_try_reduce_accel_wf, lk_cpp0_whnf_core_accel_wf, trivial⟩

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

/-- Closed `wpRoInd` soundness for EVERY function `f ∈ lkTcFullMod.fns` (`137` fns, including
real 8-byte function pointer `.callInd` in `lk_cpp0_try_reduce_accel` and
`lk_cpp0_whnf_core_accel`) under ANY Harvard `(ro, Ψ)`! -/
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
    rcases hE with rfl | rfl
    · have hnot : "lk_cpp0_try_reduce_accel" ∉ lkTcHelpersSpecs.map SpecEntry.name := by
        have hnd : (lkTcHelpersSpecs.map SpecEntry.name ++
            (lkTcEntrySpecs Ψ).map SpecEntry.name).Nodup := by
          simpa [lkTcFullSpecs, List.map_append] using hNdFullSpecs
        intro hmem
        exact (List.nodup_append.mp hnd).2.2 _ hmem _ (List.mem_cons_self) rfl
      have hsE := ofTable_append_right hnot hs
      simp only [lkTcEntrySpecs, Env.ofTable, SpecEntry.cast, SpecEntry.eff] at hsE
      rcases hsE with ⟨_, hspec⟩ | ⟨hne, _⟩
      · exact hTryWp xs m Q X hspec
      · dsimp only [lk_cpp0_try_reduce_accel] at hne
        exact False.elim (hne ⟨trivial, rfl, rfl⟩)
    · have hnot : "lk_cpp0_whnf_core_accel" ∉ lkTcHelpersSpecs.map SpecEntry.name := by
        have hnd : (lkTcHelpersSpecs.map SpecEntry.name ++
            (lkTcEntrySpecs Ψ).map SpecEntry.name).Nodup := by
          simpa [lkTcFullSpecs, List.map_append] using hNdFullSpecs
        intro hmem
        exact (List.nodup_append.mp hnd).2.2 _ hmem _
          (List.mem_cons_of_mem _ List.mem_cons_self) rfl
      have hsE := ofTable_append_right hnot hs
      simp only [lkTcEntrySpecs, Env.ofTable, SpecEntry.cast, SpecEntry.eff] at hsE
      rcases hsE with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, hrest⟩
      · exact absurd heq (by decide)
      · rcases hrest with ⟨_, hspec⟩ | ⟨hne, _⟩
        · exact hWhnfWp xs m Q X hspec
        · dsimp only [lk_cpp0_whnf_core_accel] at hne
          exact False.elim (hne ⟨trivial, rfl, rfl⟩)

/-! ## 2. Closed Public API Corollaries Under `lkTcFullEnv Ψ` -/

theorem lk_cpp0_try_reduce_accel_cert (ro : RoState) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, lkCpp0TryReduceAccelSpec Ψ xs m Q X →
      Func.wpRoInd ro (lkTcFullEnv Ψ) Ψ lk_cpp0_try_reduce_accel.body xs m Q X :=
  fun xs m Q X hs =>
    (lkTcFullMod_wpRoInd_ok ro Ψ lk_cpp0_try_reduce_accel
      (List.mem_append_right _ List.mem_cons_self)).2 xs m Q X
      (full_has_entry Ψ List.mem_cons_self xs m Q X hs)

theorem lk_cpp0_whnf_core_accel_cert (ro : RoState) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, lkCpp0WhnfCoreAccelSpec Ψ xs m Q X →
      Func.wpRoInd ro (lkTcFullEnv Ψ) Ψ lk_cpp0_whnf_core_accel.body xs m Q X :=
  fun xs m Q X hs =>
    (lkTcFullMod_wpRoInd_ok ro Ψ lk_cpp0_whnf_core_accel
      (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))).2 xs m Q X
      (full_has_entry Ψ (List.mem_cons_of_mem _ List.mem_cons_self) xs m Q X hs)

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
  let mCtx   : Mem 64 :=
    (Int.toBytes 8 pSlot.toInt ++ Int.toBytes 8 (1#64 : BitVec 64).toInt ++
     Int.toBytes 8 (0#64 : BitVec 64).toInt).At (pCtx + 8#64)
  let mUc    : Mem 64 := (Int.toBytes 4 (1#32 : BitVec 32).toInt).At (pCtx + 68#64)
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
  have rCtx : ∀ k ∈ mCtx, 0x4048 ≤ k.toNat ∧ k.toNat < 0x4060 :=
    hAtRange (pCtx + 8#64) _ (by simp [pCtx, Int.toBytes_length])
  have rUc : ∀ k ∈ mUc, 0x4084 ≤ k.toNat ∧ k.toNat < 0x4088 :=
    hAtRange (pCtx + 68#64) _ (by simp [pCtx, Int.toBytes_length])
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
  let m0 := mHooks.union (mCtx.union (mUc.union (mSlot.union
    (mArg.union (mApp.union (mNgApp.union mRes))))))
  have hP0 : (region pHooks 48 ⋆ lkWhnfCacheMem (pCtx + 8#64) pSlot 1#64 0#64 ⋆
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
    have h3 := hUnionRange rUc h4 (by decide) (by decide)
    have h2 := hUnionRange rCtx h3 (by decide) (by decide)
    have hHooksP : region pHooks 48 mHooks := ⟨List.replicate 48 0, by simp, rfl⟩
    have hCtxP : lkWhnfCacheMem (pCtx + 8#64) pSlot 1#64 0#64 mCtx :=
      hTriple64 (pCtx + 8#64) pSlot 1#64 0#64
    have hUcP : cell (t := i32) (pCtx + 68#64) 1#32 mUc := hCell32 (pCtx + 68#64) 1#32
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
    exact sep_cast
      (hSepUnion hHooksP (hSepUnion hCtxP (hSepUnion hUcP (hSepUnion hSlotP
        (hSepUnion hArgP (hSepUnion hAppP (hSepUnion hNgP hResP
          (hDisjOfRange rNgApp rRes (by decide)))
          (hDisjOfRange rApp h7 (by decide)))
          (hDisjOfRange rArg h6 (by decide)))
          (hDisjOfRange rSlot h5 (by decide)))
          (hDisjOfRange rUc h4 (by decide)))
          (hDisjOfRange rCtx h3 (by decide)))
          (hDisjOfRange rHooks h2 (by decide))) (by ac_rfl)
  refine ⟨m0, ?_⟩
  let PObjs : Mem 64 → Prop :=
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
  dsimp only [lkCpp0WhnfCoreAccelSpec, lkCpp0WhnfCoreAccelSpecGen]
  rw [ite_eq_right (by decide : pApp ≠ 0#64), ite_eq_right (by decide : pCtx ≠ 0#64)]
  refine ⟨1#32, _, by framecalc using hm2, ?_⟩
  rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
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
  rw [ite_eq_left (by decide : pRes ≠ 0#64), ite_eq_right (by decide : pCtx ≠ 0#64)]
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
    by dsimp only [PObjs]; framecalc using hm2d, fun m3 hm3 => ?_⟩
  refine ⟨rfl, ?_⟩
  -- Step 4: Second `lk_cpp0_whnf_core_accel` on `pApp` -> CACHE HIT (0 callback call, hits = 1)!
  apply lk_cpp0_whnf_core_accel_cert RoState.empty Ψ_nv
  dsimp only [lkCpp0WhnfCoreAccelSpec, lkCpp0WhnfCoreAccelSpecGen]
  rw [ite_eq_right (by decide : pApp ≠ 0#64), ite_eq_right (by decide : pCtx ≠ 0#64)]
  refine ⟨1#32, _, by framecalc using hm3, ?_⟩
  rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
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

/-! ## 4. Closed End-to-End Certificate Bundle (`LkTypeCheckerAccelCert`) & `#assert_std3` -/

/-- Closed certificate bundle aggregating all C++0 TypeChecker acceleration proofs, arbitrary-`lctx`
top-level soundness, Mode-V `JitWpBackend` composition, and all `3` formal mutation refutations. -/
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

theorem lkTypeCheckerAccelCert : LkTypeCheckerAccelCert where
  helpers_moduleOk := lkTcHelpersMod_moduleOk
  full_wpRoInd_ok := lkTcFullMod_wpRoInd_ok
  top_spec_sound := lkVerifiedAccelKernel_satisfies_topSpec
  mutation1_refuted := mutation_axioms_only_refuted_concrete
  mutation2_refuted := mutation_closed_no_std3_refuted_concrete
  mutation3_refuted := mutation_no_env_pin_refuted

end

private theorem lkTypeCheckerCert_std3_bundle : True := by
  let _ := @lkTcHelpersMod_moduleOk
  let _ := @lkTcHelpersUnit
  let _ := @lkTcFullMod_wpRoInd_ok
  let _ := @lk_cpp0_try_reduce_accel_cert
  let _ := @lk_cpp0_whnf_core_accel_cert
  let _ := @lk_cpp0_try_reduce_accel_passthrough
  let _ := @lk_cpp0_try_reduce_accel_sound
  let _ := @lk_cpp0_whnf_core_accel_sound
  let _ := @lkWp_callbackSound_of_jitWpBackend
  let _ := @lk_cpp0_whnf_core_accel_with_jitWpBackend
  let _ := @lkWp_soundInterp_whnfRel
  let _ := @lkWp_accel_result_det
  let _ := @lkWp_jitBackend_returns_whnfRel
  let _ := @lkWp_evalWp_det_sound
  let _ := @lkVerifiedAccelKernel_satisfies_topSpec
  let _ := @mutation_axioms_only_refuted_concrete
  let _ := @mutation_closed_no_std3_refuted_concrete
  let _ := @mutation_no_env_pin_refuted
  let _ := @nv_lk_tc_accel_end_to_end
  let _ := @lkTypeCheckerAccelCert
  trivial

#assert_std3 lkTypeCheckerCert_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.Cert
