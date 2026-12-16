/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
public import LeanQbe.T.Examples.LeanKernel.Env.Decl
public import LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
public import LeanQbe.T.Examples.LeanKernel.Env.Environment
public import LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstream
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
public import LeanQbe.T.Examples.LeanKernel.Env.CertSegs
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsWhnf
import LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
import LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Closed Whole-Module Certificate for `LK-2c`/`LK-3a.1`/`LK-3c.2` Env/Decl/UpstreamEnv/Whnf
(`Env/Cert.lean`)

Assembles the closed whole-module soundness certificate for `lkEnvCertMod` (`235` acyclic C0
functions, `0` externs, `0` exits, `XPost := False`, `<= std3`):
- `35` `C0MultiHeap` growable slab+buddy allocator functions (`c0MultiHeapCert`),
- `34` Runtime & Core primitives (`lkEnvRuntimeSegCert`),
- `119/119 = 100%` `Env/Decl.lean` functions (`lkEnvDeclFullSegCert`),
- `15/15 = 100%` read-only `Env/UpstreamEnv.lean` functions (`lkEnvUpstreamSegCert`),
- `22/22 = 100%` `Env/Environment.lean` functions (`lkEnvTableFullSegCert`),
- `10` `WhnfCore` groundness, `Prop` sort, unfold eligibility, `LkWhnfCache`, and `LkWhnfCtx`
  operations (`lkEnvWhnfSegCert`).

Exports:
- `lkEnvCert : SegCert [] lkEnvCertMod.fns lkEnvCertSpecs`
- `lkEnvCertEnv`, `lkEnvCertEnv_sat`, `lkEnvCertMod_moduleOk`, `lkEnvCertMod_fn_sound`
- Closed `<fn>_sound` theorems + `lk_whnf_cache_lookup_twoZone_cert`
- Concrete `Mem 64` non-vacuity witnesses (`nv_lk_decl_cinfo_hints`, `nv_lk_env_and_whnf_cache`)
- `#assert_std3` axiom hygiene guards on all exported theorems.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Env.Cert

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
open LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstream
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
open LeanQbe.T.Examples.LeanKernel.Env.CertSegs
open LeanQbe.T.Examples.LeanKernel.Env.ProofsWhnf

/-! ## 1. Certified Function Lists, Specification Tables, & Closed `ModuleOk` -/

public section

@[expose] def lkEnvWhnfCert_fns : List Fn :=
  [ lk_hash_u64, lk_pset_init
  , lk_expr_is_ground, lk_is_prop_sort, lk_cinfo_can_unfold
  , lk_whnf_cache_init, lk_whnf_cache_lookup
  , lk_whnf_ctx_init, lk_whnf_ctx_set_fuel, lk_whnf_ctx_last_err ]

@[expose] def lkEnvWhnfCertSpecs : List SpecEntry :=
  [ ⟨"lk_hash_u64", [i64], [i64], lkHashU64Spec, false⟩
  , ⟨"lk_pset_init", [i64], [], lkPsetInitSpec, false⟩
  , ⟨"lk_expr_is_ground", [i64], [i32], lkExprIsGroundSpec, false⟩
  , ⟨"lk_is_prop_sort", [i64], [i32], lkIsPropSortSpec, false⟩
  , ⟨"lk_cinfo_can_unfold", [i64, i64], [i32], lkCinfoCanUnfoldSpec, false⟩
  , ⟨"lk_whnf_cache_init", [i64], [], lkWhnfCacheInitSpec, false⟩
  , ⟨"lk_whnf_cache_lookup", [i64, i64], [i64], lkWhnfCacheLookupSpec, false⟩
  , ⟨"lk_whnf_ctx_init", [i64, i64, i64], [], lkWhnfCtxInitSpec, false⟩
  , ⟨"lk_whnf_ctx_set_fuel", [i64, i64], [], lkWhnfCtxSetFuelSpec, false⟩
  , ⟨"lk_whnf_ctx_last_err", [i64], [i32], lkWhnfCtxLastErrSpec, false⟩ ]

@[expose] def lkEnvCertSpecs : List SpecEntry :=
  multiHeapSpecs ++ lkEnvRuntimeSpecs ++ lkEnvDeclFullSpecs ++
  lkEnvUpstreamCertSpecs ++ lkEnvTableFullSpecs ++ lkEnvWhnfCertSpecs

@[expose] def lkEnvCertMod : LeanQbe.T.Module :=
  { fns := c0MultiHeapMod.fns ++ lkEnvRuntime_fns ++ lkEnvDeclFull_fns ++
      lkEnvUpstreamCert_fns ++ lkEnvTableFull_fns ++ lkEnvWhnfCert_fns
    externs := []
    exits := [] }

abbrev lkEnvCertEnv : Env :=
  Env.ofTable lkEnvCertSpecs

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
    (nm : Sym) {as bs : List Ty} (S : Spec as bs)
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

local macro "mem_spec" tbl:ident : tactic =>
  `(tactic|
    dsimp only [$tbl:ident] <;>
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

public section

theorem lkEnvCertMod_checkAcyclicTrie : lkEnvCertMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkEnvCertSpecs_sigs :
    lkEnvCertSpecs.map SpecEntry.sig = lkEnvCertMod.fns.map Fn.sig := by
  simp only [lkEnvCertSpecs, lkEnvCertMod, List.map_append]
  rw [multiHeapSpecs_sigs]
  rfl

theorem lkEnvCertSpecs_nodup : (lkEnvCertSpecs.map SpecEntry.name).Nodup := by
  have hnames : lkEnvCertSpecs.map SpecEntry.name = lkEnvCertMod.fns.map Fn.name := by
    have h := congrArg (List.map Prod.fst) lkEnvCertSpecs_sigs
    simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h
  exact nodup_of_checkAcyclicTrie lkEnvCertMod_checkAcyclicTrie hnames

theorem lkEnvWhnfSegCert :
    SegCert (lkEnvRuntimeSpecs ++ lkEnvDeclFullSpecs) lkEnvWhnfCert_fns lkEnvWhnfCertSpecs := by
  intro Γ hDep hOwn
  obtain ⟨hRt, hDecl⟩ := sat_append_split hDep
  have hTag := has_of_sat_mem hRt "lk_obj_tag" lkObjTagSpec (by mem_spec lkEnvRuntimeSpecs)
  have hGet := has_of_sat_mem hRt "lk_ctor_get" lkCtorGetSpec (by mem_spec lkEnvRuntimeSpecs)
  have hED := has_of_sat_mem hRt "lk_expr_data" lkExprDataSpec (by mem_spec lkEnvRuntimeSpecs)
  have hKind := has_of_sat_mem hDecl "lk_cinfo_kind" lkCinfoKindSpec
    (by mem_spec lkEnvDeclFullSpecs)
  have hNumLp := has_of_sat_mem hDecl "lk_cinfo_num_lparams" lkCinfoNumLParamsSpec
    (by mem_spec lkEnvDeclFullSpecs)
  have hLen := has_of_sat_mem hDecl "lk_list_length" lkListLengthSpec
    (by mem_spec lkEnvDeclFullSpecs)
  have hHash := has_of_sat_mem hOwn "lk_hash_u64" lkHashU64Spec (by mem_spec lkEnvWhnfCertSpecs)
  have hPs := has_of_sat_mem hOwn "lk_pset_init" lkPsetInitSpec (by mem_spec lkEnvWhnfCertSpecs)
  have hGnd := has_of_sat_mem hOwn "lk_expr_is_ground" lkExprIsGroundSpec
    (by mem_spec lkEnvWhnfCertSpecs)
  have hWc := has_of_sat_mem hOwn "lk_whnf_cache_init" lkWhnfCacheInitSpec
    (by mem_spec lkEnvWhnfCertSpecs)
  simp only [TableImpl, lkEnvWhnfCert_fns, lkEnvWhnfCertSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, lk_hash_u64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_pset_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_is_ground_wp Γ hED⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_is_prop_sort_wp Γ hTag hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_can_unfold_wp Γ hKind hNumLp hLen⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_whnf_cache_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_whnf_cache_lookup_wp Γ hGnd hHash⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_whnf_ctx_init_wp Γ hWc hPs⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_whnf_ctx_set_fuel_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_whnf_ctx_last_err_wp Γ⟩,
    trivial⟩

/-- Whole-module segment certificate for all `235` certified acyclic functions of `lkEnvCertMod`. -/
theorem lkEnvCert : SegCert [] lkEnvCertMod.fns lkEnvCertSpecs := by
  intro Γ _ hOwn
  obtain ⟨h0, hWhnf⟩ := sat_append_split hOwn
  obtain ⟨h1, hTbl⟩ := sat_append_split h0
  obtain ⟨h2, hUp⟩ := sat_append_split h1
  obtain ⟨h3, hDecl⟩ := sat_append_split h2
  obtain ⟨hMh, hRt⟩ := sat_append_split h3
  have hMhImpl := c0MultiHeapCert Γ (Env.Sat.nil Γ) hMh
  have hRtImpl := lkEnvRuntimeSegCert Γ hMh hRt
  have hDeclImpl := lkEnvDeclFullSegCert Γ hRt hDecl
  have hUpImpl := lkEnvUpstreamSegCert Γ hRt hUp
  have hTblImpl := lkEnvTableFullSegCert Γ h1 hTbl
  have hWhnfImpl := lkEnvWhnfSegCert Γ (fun e he => by
    rcases List.mem_append.mp he with h | h
    · exact hRt e h
    · exact hDecl e h) hWhnf
  have hlMh : c0MultiHeapMod.fns.length = multiHeapSpecs.length := by
    simpa only [List.length_map] using (congrArg List.length multiHeapSpecs_sigs).symm
  have hlRt : lkEnvRuntime_fns.length = lkEnvRuntimeSpecs.length := rfl
  have hlDecl : lkEnvDeclFull_fns.length = lkEnvDeclFullSpecs.length := by
    simp only [lkEnvDeclFull_fns, lkDecl_fns, lkDeclHints_fns, lkDeclVals_fns, lkDeclCInfo_fns,
      lkEnvDeclFullSpecs, List.length_append, List.length_cons, List.length_nil]
  have hlUp : lkEnvUpstreamCert_fns.length = lkEnvUpstreamCertSpecs.length := rfl
  have hlTbl : lkEnvTableFull_fns.length = lkEnvTableFullSpecs.length := rfl
  exact tableImpl_append (by simp only [List.length_append, hlMh, hlRt, hlDecl, hlUp, hlTbl])
    (tableImpl_append (by simp only [List.length_append, hlMh, hlRt, hlDecl, hlUp])
      (tableImpl_append (by simp only [List.length_append, hlMh, hlRt, hlDecl])
        (tableImpl_append (by simp only [List.length_append, hlMh, hlRt])
          (tableImpl_append hlMh hMhImpl hRtImpl) hDeclImpl) hUpImpl) hTblImpl) hWhnfImpl

theorem lkEnvCertEnv_sat : lkEnvCertEnv.Sat lkEnvCertSpecs :=
  Env.Sat.ofTable_self lkEnvCertSpecs_nodup

theorem lkEnvCertMod_allFns_wf : AllFns Fn.Wf lkEnvCertMod.fns := by
  have hWhnfWf : AllFns Fn.Wf lkEnvWhnfCert_fns := by
    simp only [AllFns, lkEnvWhnfCert_fns]
    exact ⟨lk_hash_u64_wf, lk_pset_init_wf, lk_expr_is_ground_wf, lk_is_prop_sort_wf,
      lk_cinfo_can_unfold_wf, lk_whnf_cache_init_wf, lk_whnf_cache_lookup_wf,
      lk_whnf_ctx_init_wf, lk_whnf_ctx_set_fuel_wf, lk_whnf_ctx_last_err_wf, trivial⟩
  exact allFns_append
    (allFns_append
      (allFns_append
        (allFns_append
          (allFns_append c0MultiHeapMod_allFns_wf lkEnvRuntime_allFns_wf)
          lkEnvDeclFull_allFns_wf)
        lkEnvUpstreamCert_allFns_wf)
      lkEnvTableFull_allFns_wf)
    hWhnfWf

theorem lkEnvCertMod_tableImpl :
    TableImpl lkEnvCertEnv lkEnvCertMod.fns lkEnvCertSpecs :=
  lkEnvCert lkEnvCertEnv (Env.Sat.nil lkEnvCertEnv) lkEnvCertEnv_sat

/-- Closed whole-module soundness proof for `lkEnvCertMod` (`235` acyclic fns). -/
theorem lkEnvCertMod_moduleOk : ModuleOk lkEnvCertEnv lkEnvCertMod :=
  ModuleOk.ofCanonicalTrie lkEnvCertMod_checkAcyclicTrie lkEnvCertMod_allFns_wf
    (by have h := congrArg (List.map Prod.fst) lkEnvCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)
    (fun Γ hOwn => lkEnvCert Γ (Env.Sat.nil Γ) hOwn)

theorem lkEnvCertMod_fn_sound {fn : Fn} (hfn : fn ∈ lkEnvCertMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : lkEnvCertEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp lkEnvCertEnv fn.body xs m Q X :=
  Env.ofTable_sound (Module.fns_namesNodup_of_checkAcyclicTrie lkEnvCertMod_checkAcyclicTrie)
    lkEnvCertMod_tableImpl fn hfn xs m Q X hspec

end

/-! ## 2. Closed Public API Soundness Corollaries under `lkEnvCertEnv` -/

private theorem env_sat_all :
    lkEnvCertEnv.Sat multiHeapSpecs ∧
    lkEnvCertEnv.Sat lkEnvRuntimeSpecs ∧
    lkEnvCertEnv.Sat lkEnvDeclFullSpecs ∧
    lkEnvCertEnv.Sat lkEnvUpstreamCertSpecs ∧
    lkEnvCertEnv.Sat lkEnvTableFullSpecs ∧
    lkEnvCertEnv.Sat lkEnvWhnfCertSpecs := by
  obtain ⟨h0, hWhnf⟩ := sat_append_split lkEnvCertEnv_sat
  obtain ⟨h1, hTbl⟩ := sat_append_split h0
  obtain ⟨h2, hUp⟩ := sat_append_split h1
  obtain ⟨h3, hDecl⟩ := sat_append_split h2
  obtain ⟨hMh, hRt⟩ := sat_append_split h3
  exact ⟨hMh, hRt, hDecl, hUp, hTbl, hWhnf⟩

private theorem has_rt (nm : Sym) {as bs : List Ty} (S : Spec as bs)
    (h : ⟨nm, as, bs, S, false⟩ ∈ lkEnvRuntimeSpecs) : lkEnvCertEnv.Has nm S :=
  has_of_sat_mem env_sat_all.2.1 nm S h

private theorem has_decl (nm : Sym) {as bs : List Ty} (S : Spec as bs)
    (h : ⟨nm, as, bs, S, false⟩ ∈ lkEnvDeclFullSpecs) : lkEnvCertEnv.Has nm S :=
  has_of_sat_mem env_sat_all.2.2.1 nm S h

private theorem has_up (nm : Sym) {as bs : List Ty} (S : Spec as bs)
    (h : ⟨nm, as, bs, S, false⟩ ∈ lkEnvUpstreamCertSpecs) : lkEnvCertEnv.Has nm S :=
  has_of_sat_mem env_sat_all.2.2.2.1 nm S h

private theorem has_tbl (nm : Sym) {as bs : List Ty} (S : Spec as bs)
    (h : ⟨nm, as, bs, S, false⟩ ∈ lkEnvTableFullSpecs) : lkEnvCertEnv.Has nm S :=
  has_of_sat_mem env_sat_all.2.2.2.2.1 nm S h

private theorem has_whnf (nm : Sym) {as bs : List Ty} (S : Spec as bs)
    (h : ⟨nm, as, bs, S, false⟩ ∈ lkEnvWhnfCertSpecs) : lkEnvCertEnv.Has nm S :=
  has_of_sat_mem env_sat_all.2.2.2.2.2 nm S h

public section

theorem lk_rh_mk_regular_sound :
    ∀ xs m Q X, lkRhMkRegularSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_rh_mk_regular.body xs m Q X :=
  lk_rh_mk_regular_wp lkEnvCertEnv
    (has_rt "lk_alloc_ctor" lkAllocCtorRegionSpec (by mem_spec lkEnvRuntimeSpecs))
    (has_rt "lk_ctor_set_uint32" lkCtorSetU32Spec (by mem_spec lkEnvRuntimeSpecs))

theorem lk_rh_compare_sound :
    ∀ xs m Q X, lkRhCompareSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_rh_compare.body xs m Q X :=
  lk_rh_compare_wp lkEnvCertEnv
    (has_rt "lk_obj_tag" lkObjTagSpec (by mem_spec lkEnvRuntimeSpecs))
    (has_decl "lk_rh_get_height" lkRhGetHeightSpec (by mem_spec lkEnvDeclFullSpecs))

theorem lk_rh_lt_sound :
    ∀ xs m Q X, lkRhLtSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_rh_lt.body xs m Q X :=
  lk_rh_lt_wp lkEnvCertEnv
    (has_decl "lk_rh_compare" lkRhCompareSpec (by mem_spec lkEnvDeclFullSpecs))

theorem lk_cinfo_has_value_sound :
    ∀ xs m Q X, lkCinfoHasValueSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_cinfo_has_value.body xs m Q X :=
  lk_cinfo_has_value_wp lkEnvCertEnv
    (has_rt "lk_obj_tag" lkObjTagSpec (by mem_spec lkEnvRuntimeSpecs))

theorem lk_cinfo_hints_sound :
    ∀ xs m Q X, lkCinfoHintsSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_cinfo_hints.body xs m Q X :=
  lk_cinfo_hints_wp lkEnvCertEnv
    (has_rt "lk_obj_tag" lkObjTagSpec (by mem_spec lkEnvRuntimeSpecs))
    (has_rt "lk_ctor_get" lkCtorGetSpec (by mem_spec lkEnvRuntimeSpecs))
    (has_decl "lk_defn_val_hints" (lkFieldGetSpec 2) (by mem_spec lkEnvDeclFullSpecs))

theorem lk_cinfo_is_partial_sound :
    ∀ xs m Q X, lkCinfoIsPartialSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_cinfo_is_partial.body xs m Q X :=
  lk_cinfo_is_partial_wp lkEnvCertEnv
    (has_rt "lk_obj_tag" lkObjTagSpec (by mem_spec lkEnvRuntimeSpecs))
    (has_rt "lk_ctor_get" lkCtorGetSpec (by mem_spec lkEnvRuntimeSpecs))
    (has_decl "lk_defn_val_safety" (lkScalarU8GetSpec 32) (by mem_spec lkEnvDeclFullSpecs))

theorem lk_cinfo_can_unfold_sound :
    ∀ xs m Q X, lkCinfoCanUnfoldSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_cinfo_can_unfold.body xs m Q X :=
  lk_cinfo_can_unfold_wp lkEnvCertEnv
    (has_decl "lk_cinfo_kind" lkCinfoKindSpec (by mem_spec lkEnvDeclFullSpecs))
    (has_decl "lk_cinfo_num_lparams" lkCinfoNumLParamsSpec (by mem_spec lkEnvDeclFullSpecs))
    (has_decl "lk_list_length" lkListLengthSpec (by mem_spec lkEnvDeclFullSpecs))

theorem lk_mk_rec_name_sound :
    ∀ xs m Q X, lkMkRecNameSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_mk_rec_name.body xs m Q X :=
  lk_mk_rec_name_wp lkEnvCertEnv
    (has_rt "lk_alloc_string" lkAllocStringRegionSpec (by mem_spec lkEnvRuntimeSpecs))
    (has_rt "lk_inc" lkIncSpec (by mem_spec lkEnvRuntimeSpecs))
    (has_rt "lk_name_mk_str" lkNameMkStrSpec (by mem_spec lkEnvRuntimeSpecs))

theorem lk_decl_is_unsafe_sound :
    ∀ xs m Q X, lkDeclIsUnsafeSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_decl_is_unsafe.body xs m Q X :=
  lk_decl_is_unsafe_wp lkEnvCertEnv
    (has_rt "lk_obj_tag" lkObjTagSpec (by mem_spec lkEnvRuntimeSpecs))
    (has_rt "lk_ctor_get" lkCtorGetSpec (by mem_spec lkEnvRuntimeSpecs))
    (has_rt "lk_ctor_get_uint8" lkCtorGetU8Spec (by mem_spec lkEnvRuntimeSpecs))
    (has_decl "lk_ax_val_is_unsafe" (lkScalarU8GetSpec 8) (by mem_spec lkEnvDeclFullSpecs))
    (has_decl "lk_defn_val_safety" (lkScalarU8GetSpec 32) (by mem_spec lkEnvDeclFullSpecs))
    (has_decl "lk_opaque_val_is_unsafe" (lkScalarU8GetSpec 24) (by mem_spec lkEnvDeclFullSpecs))

theorem lk_rec_val_get_major_induct_sound :
    ∀ xs m Q X, lkRecValMajorInductSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_rec_val_get_major_induct.body xs m Q X :=
  lk_rec_val_get_major_induct_wp lkEnvCertEnv
    (has_rt "lk_obj_tag" lkObjTagSpec (by mem_spec lkEnvRuntimeSpecs))
    (has_rt "lk_ctor_get" lkCtorGetSpec (by mem_spec lkEnvRuntimeSpecs))
    (has_decl "lk_cval_type" (lkFieldGetSpec 2) (by mem_spec lkEnvDeclFullSpecs))
    (has_decl "lk_rec_val_get_major_idx" lkRecValMajorIdxSpec (by mem_spec lkEnvDeclFullSpecs))

theorem lk_expr_is_ground_sound :
    ∀ xs m Q X, lkExprIsGroundSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_expr_is_ground.body xs m Q X :=
  lk_expr_is_ground_wp lkEnvCertEnv
    (has_rt "lk_expr_data" lkExprDataSpec (by mem_spec lkEnvRuntimeSpecs))

theorem lk_is_prop_sort_sound :
    ∀ xs m Q X, lkIsPropSortSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_is_prop_sort.body xs m Q X :=
  lk_is_prop_sort_wp lkEnvCertEnv
    (has_rt "lk_obj_tag" lkObjTagSpec (by mem_spec lkEnvRuntimeSpecs))
    (has_rt "lk_ctor_get" lkCtorGetSpec (by mem_spec lkEnvRuntimeSpecs))

theorem lk_up_env_find_sound :
    ∀ xs m Q X, lkUpEnvFindSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_up_env_find.body xs m Q X :=
  lk_up_env_find_wp lkEnvCertEnv
    (has_up "lk_up_is_ptr" lkUpIsPtrSpec (by mem_spec lkEnvUpstreamCertSpecs))
    (has_rt "lk_ctor_get" lkCtorGetSpec (by mem_spec lkEnvRuntimeSpecs))
    (has_up "lk_up_phashmap_find" lkUpPHashMapFindSpec (by mem_spec lkEnvUpstreamCertSpecs))
    (has_up "lk_up_itree_find" lkUpITreeFindSpec (by mem_spec lkEnvUpstreamCertSpecs))
    (has_up "lk_up_itree_find_noalloc" lkUpITreeFindNoallocSpec
      (by mem_spec lkEnvUpstreamCertSpecs))

theorem lk_up_env_is_quot_init_sound :
    ∀ xs m Q X, lkUpEnvIsQuotInitSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_up_env_is_quot_init.body xs m Q X :=
  lk_up_env_is_quot_init_wp lkEnvCertEnv
    (has_up "lk_up_is_ptr" lkUpIsPtrSpec (by mem_spec lkEnvUpstreamCertSpecs))
    (has_rt "lk_ctor_get_uint8" lkCtorGetU8Spec (by mem_spec lkEnvRuntimeSpecs))

theorem lk_up_env_trust_level_sound :
    ∀ xs m Q X, lkUpEnvTrustLevelSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_up_env_trust_level.body xs m Q X :=
  lk_up_env_trust_level_wp lkEnvCertEnv
    (has_up "lk_up_is_ptr" lkUpIsPtrSpec (by mem_spec lkEnvUpstreamCertSpecs))
    (has_rt "lk_ctor_get" lkCtorGetSpec (by mem_spec lkEnvRuntimeSpecs))
    (has_rt "lk_ctor_get_uint32" lkCtorGetU32Spec (by mem_spec lkEnvRuntimeSpecs))

theorem lk_env_init_sound :
    ∀ xs m Q X, lkEnvInitSpec xs m Q X → Func.wp lkEnvCertEnv lk_env_init.body xs m Q X :=
  lk_env_init_wp lkEnvCertEnv

theorem lk_env_mark_quot_init_sound :
    ∀ xs m Q X, lkEnvMarkQuotInitSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_env_mark_quot_init.body xs m Q X :=
  lk_env_mark_quot_init_wp lkEnvCertEnv

theorem lk_env_is_quot_init_sound :
    ∀ xs m Q X, lkEnvIsQuotInitSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_env_is_quot_init.body xs m Q X :=
  lk_env_is_quot_init_wp lkEnvCertEnv
    (has_up "lk_up_env_is_quot_init" lkUpEnvIsQuotInitSpec (by mem_spec lkEnvUpstreamCertSpecs))

theorem lk_env_trust_level_sound :
    ∀ xs m Q X, lkEnvTrustLevelSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_env_trust_level.body xs m Q X :=
  lk_env_trust_level_wp lkEnvCertEnv
    (has_up "lk_up_env_trust_level" lkUpEnvTrustLevelSpec (by mem_spec lkEnvUpstreamCertSpecs))

theorem lk_env_find_sound :
    ∀ xs m Q X, lkEnvFindSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_env_find.body xs m Q X :=
  lk_env_find_wp lkEnvCertEnv
    (has_tbl "lk_env_find_raw" lkEnvFindRawSpec (by mem_spec lkEnvTableFullSpecs))

theorem lk_env_find_delta_sound :
    ∀ xs m Q X, lkEnvFindDeltaSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_env_find_delta.body xs m Q X :=
  lk_env_find_delta_wp lkEnvCertEnv
    (has_tbl "lk_env_find" lkEnvFindSpec (by mem_spec lkEnvTableFullSpecs))
    (has_decl "lk_cinfo_kind" lkCinfoKindSpec (by mem_spec lkEnvDeclFullSpecs))

theorem lk_env_rehash_sound :
    ∀ xs m Q X, lkEnvRehashSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_env_rehash.body xs m Q X :=
  lk_env_rehash_wp lkEnvCertEnv
    (has_c0_mheap_malloc env_sat_all.1.right)
    (has_c0_mheap_free env_sat_all.1.right)

theorem lk_env_insert_core_sound :
    ∀ xs m Q X, lkEnvInsertCoreSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_env_insert_core.body xs m Q X :=
  lk_env_insert_core_wp lkEnvCertEnv
    (has_decl "lk_cinfo_kind" lkCinfoKindSpec (by mem_spec lkEnvDeclFullSpecs))
    (has_decl "lk_cinfo_name" (lkCinfoCValFieldSpec 0) (by mem_spec lkEnvDeclFullSpecs))
    (has_rt "lk_name_hash" lkNameHashSpec (by mem_spec lkEnvRuntimeSpecs))
    (has_rt "lk_name_eq" lkNameEqSpec (by mem_spec lkEnvRuntimeSpecs))
    (has_up "lk_up_env_find" lkUpEnvFindSpec (by mem_spec lkEnvUpstreamCertSpecs))
    (has_tbl "lk_env_rehash" lkEnvRehashSpec (by mem_spec lkEnvTableFullSpecs))
    (has_tbl "lk_env_insert_slot" lkEnvInsertSlotSpec (by mem_spec lkEnvTableFullSpecs))
    (has_rt "lk_inc" lkIncSpec (by mem_spec lkEnvRuntimeSpecs))
    (has_rt "lk_dec" lkDecCoreSpec (by mem_spec lkEnvRuntimeSpecs))

theorem lk_env_erase_sound :
    ∀ xs m Q X, lkEnvEraseSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_env_erase.body xs m Q X :=
  lk_env_erase_wp lkEnvCertEnv
    (has_rt "lk_name_hash" lkNameHashSpec (by mem_spec lkEnvRuntimeSpecs))
    (has_rt "lk_name_eq" lkNameEqSpec (by mem_spec lkEnvRuntimeSpecs))
    (has_rt "lk_dec" lkDecCoreSpec (by mem_spec lkEnvRuntimeSpecs))

theorem lk_env_destroy_sound :
    ∀ xs m Q X, lkEnvDestroySpec xs m Q X →
      Func.wp lkEnvCertEnv lk_env_destroy.body xs m Q X :=
  lk_env_destroy_wp lkEnvCertEnv
    (has_rt "lk_dec" lkDecCoreSpec (by mem_spec lkEnvRuntimeSpecs))
    (has_c0_mheap_free env_sat_all.1.right)

theorem lk_whnf_ctx_init_sound :
    ∀ xs m Q X, lkWhnfCtxInitSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_whnf_ctx_init.body xs m Q X :=
  lk_whnf_ctx_init_wp lkEnvCertEnv
    (has_whnf "lk_whnf_cache_init" lkWhnfCacheInitSpec (by mem_spec lkEnvWhnfCertSpecs))
    (has_whnf "lk_pset_init" lkPsetInitSpec (by mem_spec lkEnvWhnfCertSpecs))

theorem lk_whnf_cache_lookup_sound :
    ∀ xs m Q X, lkWhnfCacheLookupSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_whnf_cache_lookup.body xs m Q X :=
  lk_whnf_cache_lookup_wp lkEnvCertEnv
    (has_whnf "lk_expr_is_ground" lkExprIsGroundSpec (by mem_spec lkEnvWhnfCertSpecs))
    (has_whnf "lk_hash_u64" lkHashU64Spec (by mem_spec lkEnvWhnfCertSpecs))

theorem lk_whnf_cache_lookup_twoZone_cert
    {rt c key es cap len : BitVec 64} {env : LkEnv}
    {H_in H_out : LkHeapMap} {P : LkPersistMap}
    {slots : List LkWhnfEntryVal} {e : LkExpr} {hdr : LeanObjHdr} {d : BitVec 64}
    {R : Mem 64 → Prop} {m m_in : Mem 64}
    (htz : LkTwoZoneInv rt H_in P m_in)
    (hinv : WhnfCacheInv env H_in H_out P slots)
    (hreal : e.Realizes H_in P key)
    (hobj : lkExprObjDataAt key hdr d m)
    (hcap_eq : cap.toNat = slots.length) (hlen_lt : slots.length < 2 ^ 64)
    (hm : (lkWhnfCacheMem c es cap len ⋆ lkWhnfEntriesMem es slots ⋆ R) m) :
    Func.wp lkEnvCertEnv lk_whnf_cache_lookup.body (c, key, ()) m
      (fun (r, ()) m' => m' = m ∧
        (r ≠ 0#64 → lkExprIsGround e = true ∧
          ∃ e' : LkExpr, e'.Realizes H_out P r ∧ LkWhnfRel env e e'))
      (fun _ _ _ _ => False) :=
  lk_whnf_cache_lookup_twoZone_sound lkEnvCertEnv
    (has_whnf "lk_expr_is_ground" lkExprIsGroundSpec (by mem_spec lkEnvWhnfCertSpecs))
    (has_whnf "lk_hash_u64" lkHashU64Spec (by mem_spec lkEnvWhnfCertSpecs))
    htz hinv hreal hobj hcap_eq hlen_lt hm

/-! ## 3. Concrete `Mem 64` Non-Vacuity Witnesses (`XPost := False`, `<= std3`) -/

/-- Non-vacuity witness (`XPost := False`, `<= std3`):
On a concrete `96`-byte `Mem 64` containing two `regular` `ReducibilityHints` (`height = 7` and
`height = 3`), a `DefinitionVal` (`safety = partial (2)`, `hints = pH7`), and a `defnInfo`
`ConstantInfo` (`tag = 1`), verifies:
1. `lk_rh_compare(pH7, pH3) = 0#32` (`LT`: higher height unfolds first!) & `lk_rh_lt = 1#32`,
2. `lk_cinfo_hints(pCI) = pH7`,
3. `lk_cinfo_is_partial(pCI) = 1#32`,
4. `lk_cinfo_has_value(pCI, 0#32) = 1#32`. -/
theorem nv_lk_decl_cinfo_hints :
    let pH7 : BitVec 64 := 0x2000#64
    let pH3 : BitVec 64 := 0x2010#64
    let pDV : BitVec 64 := 0x2020#64
    let pCI : BitVec 64 := 0x2050#64
    let hdrRH : LeanObjHdr := lkMkCtorHdr 2 0 4
    let hdrDV : LeanObjHdr := lkMkCtorHdr 0 4 1
    let hdrCI : LeanObjHdr := lkMkCtorHdr 1 1 0
    let m0 : Mem 64 :=
      (Int.toBytes 8 hdrRH.toWord.toInt ++ Int.toBytes 4 (7#32 : BitVec 32).toInt ++
       List.replicate 4 (0 : UInt8) ++
       Int.toBytes 8 hdrRH.toWord.toInt ++ Int.toBytes 4 (3#32 : BitVec 32).toInt ++
       List.replicate 4 (0 : UInt8) ++
       Int.toBytes 8 hdrDV.toWord.toInt ++ List.replicate 16 (0 : UInt8) ++
       Int.toBytes 8 pH7.toInt ++ List.replicate 8 (0 : UInt8) ++
       Int.toBytes 1 (2#8 : BitVec 8).toInt ++ List.replicate 7 (0 : UInt8) ++
       Int.toBytes 8 hdrCI.toWord.toInt ++ Int.toBytes 8 pDV.toInt).At pH7
    Func.wp lkEnvCertEnv lk_rh_compare.body (pH7, pH3, ()) m0
      (fun (ord, ()) m1 =>
        ord = 0#32 ∧
        Func.wp lkEnvCertEnv lk_rh_lt.body (pH7, pH3, ()) m1
          (fun (lt, ()) m2 =>
            lt = 1#32 ∧
            Func.wp lkEnvCertEnv lk_cinfo_hints.body (pCI, ()) m2
              (fun (hp, ()) m3 =>
                hp = pH7 ∧
                Func.wp lkEnvCertEnv lk_cinfo_is_partial.body (pCI, ()) m3
                  (fun (isp, ()) m4 =>
                    isp = 1#32 ∧
                    Func.wp lkEnvCertEnv lk_cinfo_has_value.body (pCI, 0#32, ()) m4
                      (fun (hv, ()) _ => hv = 1#32)
                      (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  dsimp only
  let pH7 : BitVec 64 := 0x2000#64
  let pH3 : BitVec 64 := 0x2010#64
  let pDV : BitVec 64 := 0x2020#64
  let pCI : BitVec 64 := 0x2050#64
  let hdrRH : LeanObjHdr := lkMkCtorHdr 2 0 4
  let hdrDV : LeanObjHdr := lkMkCtorHdr 0 4 1
  let hdrCI : LeanObjHdr := lkMkCtorHdr 1 1 0
  let b1 := Int.toBytes 8 hdrRH.toWord.toInt
  let b2 := Int.toBytes 4 (7#32 : BitVec 32).toInt
  let g1 := List.replicate 4 (0 : UInt8)
  let b3 := Int.toBytes 8 hdrRH.toWord.toInt
  let b4 := Int.toBytes 4 (3#32 : BitVec 32).toInt
  let g2 := List.replicate 4 (0 : UInt8)
  let b5 := Int.toBytes 8 hdrDV.toWord.toInt
  let g3 := List.replicate 16 (0 : UInt8)
  let b6 := Int.toBytes 8 pH7.toInt
  let g4 := List.replicate 8 (0 : UInt8)
  let b7 := Int.toBytes 1 (2#8 : BitVec 8).toInt
  let g5 := List.replicate 7 (0 : UInt8)
  let b8 := Int.toBytes 8 hdrCI.toWord.toInt
  let b9 := Int.toBytes 8 pDV.toInt
  let m0 : Mem 64 :=
    (b1 ++ b2 ++ g1 ++ b3 ++ b4 ++ g2 ++ b5 ++ g3 ++ b6 ++ g4 ++ b7 ++ g5 ++ b8 ++ b9).At pH7
  have hm0 :
      (LeanObjHdr.bytesRep.atPtr pH7 hdrRH ⋆ cell (t := i32) (pH7 + 8#64) 7#32 ⋆
       LeanObjHdr.bytesRep.atPtr pH3 hdrRH ⋆ cell (t := i32) (pH3 + 8#64) 3#32 ⋆
       cell64 (pDV + 24#64) pH7 ⋆ cell (t := i8) (pDV + 40#64) 2#8 ⋆
       LeanObjHdr.bytesRep.atPtr pCI hdrCI ⋆ cell64 (pCI + 8#64) pDV ⋆
       (Eq (g1.At (pH7 + 12#64)) ⋆ Eq (g2.At (pH3 + 12#64)) ⋆
        Eq (b5.At pDV) ⋆ Eq (g3.At (pDV + 8#64)) ⋆
        Eq (g4.At (pDV + 32#64)) ⋆ Eq (g5.At (pDV + 41#64)))) m0 := by
    have l1 : b1.length = 8 := Int.toBytes_length 8 _
    have l2 : b2.length = 4 := Int.toBytes_length 4 _
    have lg1 : g1.length = 4 := List.length_replicate
    have l3 : b3.length = 8 := Int.toBytes_length 8 _
    have l4 : b4.length = 4 := Int.toBytes_length 4 _
    have lg2 : g2.length = 4 := List.length_replicate
    have l5 : b5.length = 8 := Int.toBytes_length 8 _
    have lg3 : g3.length = 16 := List.length_replicate
    have l6 : b6.length = 8 := Int.toBytes_length 8 _
    have lg4 : g4.length = 8 := List.length_replicate
    have l7 : b7.length = 1 := Int.toBytes_length 1 _
    have lg5 : g5.length = 7 := List.length_replicate
    have l8 : b8.length = 8 := Int.toBytes_length 8 _
    have l9 : b9.length = 8 := Int.toBytes_length 8 _
    have h0 : Eq ((b1 ++ (b2 ++ (g1 ++ (b3 ++ (b4 ++ (g2 ++ (b5 ++ (g3 ++
        (b6 ++ (g4 ++ (b7 ++ (g5 ++ (b8 ++ b9))))))))))))).At pH7) m0 := by
      simp only [m0, List.append_assoc]
    have hlen1 : (b1 ++ (b2 ++ (g1 ++ (b3 ++ (b4 ++ (g2 ++ (b5 ++ (g3 ++
        (b6 ++ (g4 ++ (b7 ++ (g5 ++ (b8 ++ b9))))))))))))).length ≤ 2 ^ 64 := by
      simp only [List.length_append, l1, l2, lg1, l3, l4, lg2, l5, lg3, l6, lg4, l7, lg5, l8, l9]
      omega
    have hl2 : b2.length + (g1 ++ (b3 ++ (b4 ++ (g2 ++ (b5 ++ (g3 ++
        (b6 ++ (g4 ++ (b7 ++ (g5 ++ (b8 ++ b9))))))))))).length ≤ 2 ^ 64 := by
      simp only [List.length_append, l2, lg1, l3, l4, lg2, l5, lg3, l6, lg4, l7, lg5, l8, l9]
      omega
    have hl3 : g1.length + (b3 ++ (b4 ++ (g2 ++ (b5 ++ (g3 ++
        (b6 ++ (g4 ++ (b7 ++ (g5 ++ (b8 ++ b9)))))))))).length ≤ 2 ^ 64 := by
      simp only [List.length_append, lg1, l3, l4, lg2, l5, lg3, l6, lg4, l7, lg5, l8, l9]; omega
    have hl4 : b3.length + (b4 ++ (g2 ++ (b5 ++ (g3 ++
        (b6 ++ (g4 ++ (b7 ++ (g5 ++ (b8 ++ b9))))))))).length ≤ 2 ^ 64 := by
      simp only [List.length_append, l3, l4, lg2, l5, lg3, l6, lg4, l7, lg5, l8, l9]; omega
    have hl5 : b4.length + (g2 ++ (b5 ++ (g3 ++
        (b6 ++ (g4 ++ (b7 ++ (g5 ++ (b8 ++ b9)))))))).length ≤ 2 ^ 64 := by
      simp only [List.length_append, l4, lg2, l5, lg3, l6, lg4, l7, lg5, l8, l9]; omega
    have hl6 : g2.length + (b5 ++ (g3 ++
        (b6 ++ (g4 ++ (b7 ++ (g5 ++ (b8 ++ b9))))))).length ≤ 2 ^ 64 := by
      simp only [List.length_append, lg2, l5, lg3, l6, lg4, l7, lg5, l8, l9]; omega
    have hl7 : b5.length + (g3 ++
        (b6 ++ (g4 ++ (b7 ++ (g5 ++ (b8 ++ b9)))))).length ≤ 2 ^ 64 := by
      simp only [List.length_append, l5, lg3, l6, lg4, l7, lg5, l8, l9]; omega
    have hl8 : g3.length + (b6 ++ (g4 ++ (b7 ++ (g5 ++ (b8 ++ b9))))).length ≤ 2 ^ 64 := by
      simp only [List.length_append, lg3, l6, lg4, l7, lg5, l8, l9]; omega
    have hl9 : b6.length + (g4 ++ (b7 ++ (g5 ++ (b8 ++ b9)))).length ≤ 2 ^ 64 := by
      simp only [List.length_append, l6, lg4, l7, lg5, l8, l9]; omega
    have hl10 : g4.length + (b7 ++ (g5 ++ (b8 ++ b9))).length ≤ 2 ^ 64 := by
      simp only [List.length_append, lg4, l7, lg5, l8, l9]; omega
    have hl11 : b7.length + (g5 ++ (b8 ++ b9)).length ≤ 2 ^ 64 := by
      simp only [List.length_append, l7, lg5, l8, l9]; omega
    have hl12 : g5.length + (b8 ++ b9).length ≤ 2 ^ 64 := by
      simp only [List.length_append, lg5, l8, l9]; omega
    have hl13 : b8.length + b9.length ≤ 2 ^ 64 := by simp only [l8, l9]; omega
    rw [eq_append_At pH7 b1 _ (by simpa [List.length_append] using hlen1), l1] at h0
    rw [eq_append_At (pH7 + 8#64) b2 _ hl2, l2,
      show pH7 + 8#64 + 4#64 = pH7 + 12#64 from rfl] at h0
    rw [eq_append_At (pH7 + 12#64) g1 _ hl3, lg1,
      show pH7 + 12#64 + 4#64 = pH3 from rfl] at h0
    rw [eq_append_At pH3 b3 _ hl4, l3] at h0
    rw [eq_append_At (pH3 + 8#64) b4 _ hl5, l4,
      show pH3 + 8#64 + 4#64 = pH3 + 12#64 from rfl] at h0
    rw [eq_append_At (pH3 + 12#64) g2 _ hl6, lg2,
      show pH3 + 12#64 + 4#64 = pDV from rfl] at h0
    rw [eq_append_At pDV b5 _ hl7, l5] at h0
    rw [eq_append_At (pDV + 8#64) g3 _ hl8, lg3,
      show pDV + 8#64 + 16#64 = pDV + 24#64 from rfl] at h0
    rw [eq_append_At (pDV + 24#64) b6 _ hl9, l6,
      show pDV + 24#64 + 8#64 = pDV + 32#64 from rfl] at h0
    rw [eq_append_At (pDV + 32#64) g4 _ hl10, lg4,
      show pDV + 32#64 + 8#64 = pDV + 40#64 from rfl] at h0
    rw [eq_append_At (pDV + 40#64) b7 _ hl11, l7,
      show pDV + 40#64 + 1#64 = pDV + 41#64 from rfl] at h0
    rw [eq_append_At (pDV + 41#64) g5 _ hl12, lg5,
      show pDV + 41#64 + 7#64 = pCI from rfl] at h0
    rw [eq_append_At pCI b8 _ hl13, l8] at h0
    have h1 : (LeanObjHdr.bytesRep.atPtr pH7 hdrRH ⋆
        (cell (t := i32) (pH7 + 8#64) 7#32 ⋆
         (Eq (g1.At (pH7 + 12#64)) ⋆
          (LeanObjHdr.bytesRep.atPtr pH3 hdrRH ⋆
           (cell (t := i32) (pH3 + 8#64) 3#32 ⋆
            (Eq (g2.At (pH3 + 12#64)) ⋆
             (Eq (b5.At pDV) ⋆
              (Eq (g3.At (pDV + 8#64)) ⋆
               (cell64 (pDV + 24#64) pH7 ⋆
                (Eq (g4.At (pDV + 32#64)) ⋆
                 (cell (t := i8) (pDV + 40#64) 2#8 ⋆
                  (Eq (g5.At (pDV + 41#64)) ⋆
                   (LeanObjHdr.bytesRep.atPtr pCI hdrCI ⋆ cell64 (pCI + 8#64) pDV))))))))))))) m0 :=
      h0
    sep_ac h1
  let FRest := Eq (g1.At (pH7 + 12#64)) ⋆ Eq (g2.At (pH3 + 12#64)) ⋆ Eq (b5.At pDV) ⋆
    Eq (g3.At (pDV + 8#64)) ⋆ Eq (g4.At (pDV + 32#64)) ⋆ Eq (g5.At (pDV + 41#64))
  have hrH7 : lkRhValAt pH7 (.regularHint 7#32) m0 :=
    ⟨by decide, hdrRH, LeanObjHdr.bytesRep.atPtr pH3 hdrRH ⋆ cell (t := i32) (pH3 + 8#64) 3#32 ⋆
      cell64 (pDV + 24#64) pH7 ⋆ cell (t := i8) (pDV + 40#64) 2#8 ⋆
      LeanObjHdr.bytesRep.atPtr pCI hdrCI ⋆ cell64 (pCI + 8#64) pDV ⋆ FRest,
      by decide, by dsimp only [FRest]; sep_ac hm0⟩
  have hrH3 : lkRhValAt pH3 (.regularHint 3#32) m0 :=
    ⟨by decide, hdrRH, LeanObjHdr.bytesRep.atPtr pH7 hdrRH ⋆ cell (t := i32) (pH7 + 8#64) 7#32 ⋆
      cell64 (pDV + 24#64) pH7 ⋆ cell (t := i8) (pDV + 40#64) 2#8 ⋆
      LeanObjHdr.bytesRep.atPtr pCI hdrCI ⋆ cell64 (pCI + 8#64) pDV ⋆ FRest,
      by decide, by dsimp only [FRest]; sep_ac hm0⟩
  let FNoCIHdr := LeanObjHdr.bytesRep.atPtr pH7 hdrRH ⋆ cell (t := i32) (pH7 + 8#64) 7#32 ⋆
    LeanObjHdr.bytesRep.atPtr pH3 hdrRH ⋆ cell (t := i32) (pH3 + 8#64) 3#32 ⋆
    cell64 (pDV + 24#64) pH7 ⋆ cell (t := i8) (pDV + 40#64) 2#8 ⋆ cell64 (pCI + 8#64) pDV ⋆ FRest
  let FNoCIVal := LeanObjHdr.bytesRep.atPtr pH7 hdrRH ⋆ cell (t := i32) (pH7 + 8#64) 7#32 ⋆
    LeanObjHdr.bytesRep.atPtr pH3 hdrRH ⋆ cell (t := i32) (pH3 + 8#64) 3#32 ⋆
    cell64 (pDV + 24#64) pH7 ⋆ cell (t := i8) (pDV + 40#64) 2#8 ⋆
    LeanObjHdr.bytesRep.atPtr pCI hdrCI ⋆ FRest
  let FNoDVH := LeanObjHdr.bytesRep.atPtr pH7 hdrRH ⋆ cell (t := i32) (pH7 + 8#64) 7#32 ⋆
    LeanObjHdr.bytesRep.atPtr pH3 hdrRH ⋆ cell (t := i32) (pH3 + 8#64) 3#32 ⋆
    cell (t := i8) (pDV + 40#64) 2#8 ⋆ LeanObjHdr.bytesRep.atPtr pCI hdrCI ⋆
    cell64 (pCI + 8#64) pDV ⋆ FRest
  let FNoDVS := LeanObjHdr.bytesRep.atPtr pH7 hdrRH ⋆ cell (t := i32) (pH7 + 8#64) 7#32 ⋆
    LeanObjHdr.bytesRep.atPtr pH3 hdrRH ⋆ cell (t := i32) (pH3 + 8#64) 3#32 ⋆
    cell64 (pDV + 24#64) pH7 ⋆ LeanObjHdr.bytesRep.atPtr pCI hdrCI ⋆
    cell64 (pCI + 8#64) pDV ⋆ FRest
  apply lk_rh_compare_sound
  refine ⟨.regularHint 7#32, .regularHint 3#32, hrH7, hrH3, by decide, ?_⟩
  apply lk_rh_lt_sound
  refine ⟨.regularHint 7#32, .regularHint 3#32, hrH7, hrH3, by decide, ?_⟩
  apply lk_cinfo_hints_sound
  refine ⟨by decide, hdrCI, FNoCIHdr, by dsimp only [FNoCIHdr, FRest]; sep_ac hm0, ?_⟩
  rw [ite_eq_left (by decide : hdrCI.tag = 1#8)]
  refine ⟨pDV, pH7, FNoCIVal, FNoDVH,
    by dsimp only [FNoCIVal, FRest]; sep_ac hm0,
    by dsimp only [FNoDVH, FRest]; sep_ac hm0, rfl, ?_⟩
  apply lk_cinfo_is_partial_sound
  refine ⟨by decide, hdrCI, FNoCIHdr, by dsimp only [FNoCIHdr, FRest]; sep_ac hm0, ?_⟩
  rw [ite_eq_left (by decide : hdrCI.tag = 1#8)]
  refine ⟨pDV, 2#8, FNoCIVal, FNoDVS,
    by dsimp only [FNoCIVal, FRest]; sep_ac hm0,
    by dsimp only [FNoDVS, FRest]; sep_ac hm0, by decide, ?_⟩
  apply lk_cinfo_has_value_sound
  dsimp only [lkCinfoHasValueSpec, lkObjTagSpec]
  rw [ite_eq_right (by decide : isTaggedScalar pCI ≠ true)]
  exact ⟨hdrCI, FNoCIHdr, by dsimp only [FNoCIHdr, FRest]; sep_ac hm0, by decide⟩

/-- Non-vacuity witness (`XPost := False`, `<= std3`):
On a concrete contiguous `184`-byte `Mem 64` containing a ground `Sort 0` (`Prop`) `Expr`, a
`64`-byte `LkEnv`, and a `96`-byte `LkWhnfCtx`, verifies:
1. `lk_expr_is_ground(pSort) = 1#32` (`NON_GROUND_MASK == 0`) & `lk_is_prop_sort(pSort) = 1#32`,
2. `lk_env_init(pEnv, 2#32)` → `lk_env_mark_quot_init(pEnv)` → `lk_env_is_quot_init = 1#32` &
   `lk_env_trust_level = 2#32`,
3. `lk_whnf_ctx_init(pCtx, pEnv, 1000#64)` → `lk_whnf_cache_lookup(pCtx + 8, pSort) = 0#64`. -/
theorem nv_lk_env_and_whnf_cache :
    let pS : BitVec 64 := 0x3000#64
    let pEnv : BitVec 64 := 0x3018#64
    let pCtx : BitVec 64 := 0x3058#64
    let hdrS : LeanObjHdr := lkMkCtorHdr 3 1 8
    let edS : BitVec 64 := (LkExpr.sort .zero).data
    let m0 : Mem 64 :=
      (Int.toBytes 8 hdrS.toWord.toInt ++
       Int.toBytes 8 (1#64 : BitVec 64).toInt ++
       Int.toBytes 8 edS.toInt ++
       List.replicate 40 (0 : UInt8) ++
       Int.toBytes 8 (0#64 : BitVec 64).toInt ++
       Int.toBytes 8 (0#64 : BitVec 64).toInt ++
       Int.toBytes 8 (0#64 : BitVec 64).toInt ++
       List.replicate 96 (0 : UInt8)).At pS
    Func.wp lkEnvCertEnv lk_expr_is_ground.body (pS, ()) m0
      (fun (gnd, ()) m1 =>
        gnd = 1#32 ∧
        Func.wp lkEnvCertEnv lk_is_prop_sort.body (pS, ()) m1
          (fun (ip, ()) m2 =>
            ip = 1#32 ∧
            Func.wp lkEnvCertEnv lk_env_init.body (pEnv, 2#32, ()) m2
              (fun () m3 =>
                Func.wp lkEnvCertEnv lk_env_mark_quot_init.body (pEnv, ()) m3
                  (fun () m4 =>
                    Func.wp lkEnvCertEnv lk_env_is_quot_init.body (pEnv, ()) m4
                      (fun (qi, ()) m5 =>
                        qi = 1#32 ∧
                        Func.wp lkEnvCertEnv lk_env_trust_level.body (pEnv, ()) m5
                          (fun (tl, ()) m6 =>
                            tl = 2#32 ∧
                            Func.wp lkEnvCertEnv lk_whnf_ctx_init.body (pCtx, pEnv, 1000#64, ()) m6
                              (fun () m7 =>
                                Func.wp lkEnvCertEnv lk_whnf_cache_lookup.body
                                  (pCtx + 8#64, pS, ()) m7
                                  (fun (hit, ()) _ => hit = 0#64)
                                  (fun _ _ _ _ => False))
                              (fun _ _ _ _ => False))
                          (fun _ _ _ _ => False))
                      (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  dsimp only
  let pS : BitVec 64 := 0x3000#64
  let pEnv : BitVec 64 := 0x3018#64
  let pCtx : BitVec 64 := 0x3058#64
  let hdrS : LeanObjHdr := lkMkCtorHdr 3 1 8
  let edS : BitVec 64 := (LkExpr.sort .zero).data
  let bH := Int.toBytes 8 hdrS.toWord.toInt
  let bU := Int.toBytes 8 (1#64 : BitVec 64).toInt
  let bD := Int.toBytes 8 edS.toInt
  let bE := List.replicate 40 (0 : UInt8)
  let bV := Int.toBytes 8 (0#64 : BitVec 64).toInt
  let bUp := Int.toBytes 8 (0#64 : BitVec 64).toInt
  let bGen := Int.toBytes 8 (0#64 : BitVec 64).toInt
  let bC := List.replicate 96 (0 : UInt8)
  let m0 : Mem 64 := (bH ++ bU ++ bD ++ bE ++ bV ++ bUp ++ bGen ++ bC).At pS
  have hm0 :
      (LeanObjHdr.bytesRep.atPtr pS hdrS ⋆ cell64 (pS + 8#64) 1#64 ⋆
       cell64 (pS + 16#64) edS ⋆ region pEnv 40 ⋆ cell64 (pEnv + 40#64) 0#64 ⋆
       cell64 (pEnv + 48#64) 0#64 ⋆ cell64 (pEnv + 56#64) 0#64 ⋆
       region pCtx 96) m0 := by
    have lH : bH.length = 8 := Int.toBytes_length 8 _
    have lU : bU.length = 8 := Int.toBytes_length 8 _
    have lD : bD.length = 8 := Int.toBytes_length 8 _
    have lE : bE.length = 40 := List.length_replicate
    have lV : bV.length = 8 := Int.toBytes_length 8 _
    have lUp : bUp.length = 8 := Int.toBytes_length 8 _
    have lGen : bGen.length = 8 := Int.toBytes_length 8 _
    have lC : bC.length = 96 := List.length_replicate
    have h0 : Eq ((bH ++ (bU ++ (bD ++ (bE ++ (bV ++ (bUp ++ (bGen ++ bC))))))).At pS) m0 := by
      simp only [m0, List.append_assoc]
    rw [eq_append_At pS bH _
        (by simp only [List.length_append, lH, lU, lD, lE, lV, lUp, lGen, lC]; omega),
      lH] at h0
    rw [eq_append_At (pS + 8#64) bU _
        (by simp only [List.length_append, lU, lD, lE, lV, lUp, lGen, lC]; omega),
      lU, show pS + 8#64 + 8#64 = pS + 16#64 from rfl] at h0
    rw [eq_append_At (pS + 16#64) bD _
        (by simp only [List.length_append, lD, lE, lV, lUp, lGen, lC]; omega),
      lD, show pS + 16#64 + 8#64 = pEnv from rfl] at h0
    rw [eq_append_At pEnv bE _
        (by simp only [List.length_append, lE, lV, lUp, lGen, lC]; omega), lE] at h0
    rw [eq_append_At (pEnv + 40#64) bV _
        (by simp only [List.length_append, lV, lUp, lGen, lC]; omega), lV,
      show pEnv + 40#64 + 8#64 = pEnv + 48#64 from rfl] at h0
    rw [eq_append_At (pEnv + 48#64) bUp _
        (by simp only [List.length_append, lUp, lGen, lC]; omega), lUp,
      show pEnv + 48#64 + 8#64 = pEnv + 56#64 from rfl] at h0
    rw [eq_append_At (pEnv + 56#64) bGen _ (by simp only [lGen, lC]; omega), lGen,
      show pEnv + 56#64 + 8#64 = pCtx from rfl] at h0
    have h1 : (LeanObjHdr.bytesRep.atPtr pS hdrS ⋆ (cell64 (pS + 8#64) 1#64 ⋆
        (cell64 (pS + 16#64) edS ⋆ (Eq (bE.At pEnv) ⋆
        (cell64 (pEnv + 40#64) 0#64 ⋆ (cell64 (pEnv + 48#64) 0#64 ⋆
        (cell64 (pEnv + 56#64) 0#64 ⋆ Eq (bC.At pCtx)))))))) m0 := h0
    have h2 := sep_mono (P' := region pEnv 40) (fun _ hx => ⟨bE, lE, hx.symm⟩)
      (sep_cast h1 (by ac_rfl) : (Eq (bE.At pEnv) ⋆ (LeanObjHdr.bytesRep.atPtr pS hdrS ⋆
        cell64 (pS + 8#64) 1#64 ⋆ cell64 (pS + 16#64) edS ⋆ cell64 (pEnv + 40#64) 0#64 ⋆
        cell64 (pEnv + 48#64) 0#64 ⋆ cell64 (pEnv + 56#64) 0#64 ⋆ Eq (bC.At pCtx))) m0)
    have h3 := sep_mono (P' := region pCtx 96) (fun _ hx => ⟨bC, lC, hx.symm⟩)
      (sep_cast h2 (by ac_rfl) : (Eq (bC.At pCtx) ⋆ (LeanObjHdr.bytesRep.atPtr pS hdrS ⋆
        cell64 (pS + 8#64) 1#64 ⋆ cell64 (pS + 16#64) edS ⋆ region pEnv 40 ⋆
        cell64 (pEnv + 40#64) 0#64 ⋆ cell64 (pEnv + 48#64) 0#64 ⋆
        cell64 (pEnv + 56#64) 0#64)) m0)
    sep_ac h3
  let FSort := LeanObjHdr.bytesRep.atPtr pS hdrS ⋆ cell64 (pS + 8#64) 1#64 ⋆
    cell64 (pS + 16#64) edS
  let FEnvExt := cell64 (pEnv + 48#64) 0#64 ⋆ cell64 (pEnv + 56#64) 0#64
  apply lk_expr_is_ground_sound
  dsimp only [lkExprIsGroundSpec, lkExprDataSpec]
  refine ⟨hdrS, edS, cell64 (pS + 8#64) 1#64 ⋆ region pEnv 40 ⋆ cell64 (pEnv + 40#64) 0#64 ⋆
    FEnvExt ⋆ region pCtx 96, ?_, ?_⟩
  · change (LeanObjHdr.bytesRep.atPtr pS hdrS ⋆ cell64 (pS + 16#64) edS ⋆ _) m0
    dsimp only [FEnvExt]; sep_ac hm0
  · refine ⟨by decide, ?_⟩
    apply lk_is_prop_sort_sound
    dsimp only [lkIsPropSortSpec]
    rw [ite_eq_right (by decide : ¬ (pS = 0#64 ∨ isTaggedScalar pS = true))]
    refine ⟨hdrS, cell64 (pS + 8#64) 1#64 ⋆ cell64 (pS + 16#64) edS ⋆
      region pEnv 40 ⋆ cell64 (pEnv + 40#64) 0#64 ⋆ FEnvExt ⋆ region pCtx 96,
      by dsimp only [FEnvExt]; sep_ac hm0, ?_⟩
    rw [ite_eq_left (by decide : hdrS.tag = 3#8)]
    refine ⟨1#64, LeanObjHdr.bytesRep.atPtr pS hdrS ⋆ cell64 (pS + 16#64) edS ⋆
      region pEnv 40 ⋆ cell64 (pEnv + 40#64) 0#64 ⋆ FEnvExt ⋆ region pCtx 96, ?_, by decide, ?_⟩
    · change (cell64 (pS + 8#64) 1#64 ⋆
        (LeanObjHdr.bytesRep.atPtr pS hdrS ⋆ cell64 (pS + 16#64) edS ⋆
         region pEnv 40 ⋆ cell64 (pEnv + 40#64) 0#64 ⋆ FEnvExt ⋆ region pCtx 96)) m0
      dsimp only [FEnvExt]; sep_ac hm0
    apply lk_env_init_sound
    refine ⟨0#64, 0#64, 0#64, FSort ⋆ region pCtx 96, ?_, fun m3 hm3 => ?_⟩
    · change (region pEnv 40 ⋆ cell64 (pEnv + 40#64) 0#64 ⋆ cell64 (pEnv + 48#64) 0#64 ⋆
        cell64 (pEnv + 56#64) 0#64 ⋆ (FSort ⋆ region pCtx 96)) m0
      dsimp only [FSort]; sep_ac hm0
    unfold lkEnvStructMem at hm3
    let FSortExt := FEnvExt ⋆ FSort
    have hm3 : (cell64 pEnv 0#64 ⋆ cell64 (pEnv + 8#64) 0#64 ⋆ cell64 (pEnv + 16#64) 0#64 ⋆
        cell64 (pEnv + 24#64) 0#64 ⋆ cell (t := i32) (pEnv + 32#64) 0x100#32 ⋆
        cell (t := i32) (pEnv + 36#64) 2#32 ⋆ cell64 (pEnv + 40#64) 0#64 ⋆
        (FSortExt ⋆ region pCtx 96)) m3 := by
      dsimp only [FSortExt, FEnvExt]; sep_ac hm3
    let FEnvRest := cell64 pEnv 0#64 ⋆ cell64 (pEnv + 8#64) 0#64 ⋆ cell64 (pEnv + 16#64) 0#64 ⋆
      cell64 (pEnv + 24#64) 0#64 ⋆ cell (t := i32) (pEnv + 36#64) 2#32 ⋆ FSortExt ⋆
      region pCtx 96
    apply lk_env_mark_quot_init_sound
    refine ⟨0x100#32, 0#64, FEnvRest, ?_, fun m4 hm4 => ?_⟩
    · change (cell (t := i32) (pEnv + 32#64) 0x100#32 ⋆ cell64 (pEnv + 40#64) 0#64 ⋆ FEnvRest) m3
      dsimp only [FEnvRest]; sep_ac hm3
    change (cell (t := i32) (pEnv + 32#64) (0x100#32 ||| 1#32) ⋆
      cell64 (pEnv + 40#64) (0#64 + 1#64) ⋆ FEnvRest) m4 at hm4
    apply lk_env_is_quot_init_sound
    refine ⟨0x100#32 ||| 1#32, 0#64, cell64 (pEnv + 40#64) (0#64 + 1#64) ⋆
      cell64 pEnv 0#64 ⋆ cell64 (pEnv + 8#64) 0#64 ⋆ cell64 (pEnv + 16#64) 0#64 ⋆
      cell64 (pEnv + 24#64) 0#64 ⋆ cell (t := i32) (pEnv + 36#64) 2#32 ⋆
      cell64 (pEnv + 56#64) 0#64 ⋆ FSort ⋆ region pCtx 96, ?_, ?_⟩
    · change (cell (t := i32) (pEnv + 32#64) (0x100#32 ||| 1#32) ⋆
        cell64 (pEnv + 48#64) 0#64 ⋆ _) m4
      dsimp only [FEnvRest, FSortExt, FEnvExt] at hm4 ⊢; sep_ac hm4
    · rw [ite_eq_left (by decide : ((0x100#32 ||| 1#32 : BitVec 32) &&& 1#32) ≠ 0#32)]
      refine ⟨by decide, ?_⟩
      let FEnvNoTL := cell64 pEnv 0#64 ⋆ cell64 (pEnv + 8#64) 0#64 ⋆ cell64 (pEnv + 16#64) 0#64 ⋆
        cell64 (pEnv + 24#64) 0#64 ⋆ cell (t := i32) (pEnv + 32#64) (0x100#32 ||| 1#32) ⋆
        cell64 (pEnv + 40#64) (0#64 + 1#64) ⋆ cell64 (pEnv + 56#64) 0#64 ⋆ FSort ⋆ region pCtx 96
      apply lk_env_trust_level_sound
      refine ⟨2#32, 0#64, FEnvNoTL, ?_, ?_⟩
      · change (cell (t := i32) (pEnv + 36#64) 2#32 ⋆ cell64 (pEnv + 48#64) 0#64 ⋆ FEnvNoTL) m4
        dsimp only [FEnvNoTL, FEnvRest, FSortExt, FEnvExt] at hm4 ⊢; sep_ac hm4
      · rw [ite_eq_left (rfl : (0#64 : BitVec 64) = 0#64)]
        refine ⟨rfl, ?_⟩
        let FEnvAll := cell64 pEnv 0#64 ⋆ cell64 (pEnv + 8#64) 0#64 ⋆
          cell64 (pEnv + 16#64) 0#64 ⋆ cell64 (pEnv + 24#64) 0#64 ⋆
          cell (t := i32) (pEnv + 32#64) (0x100#32 ||| 1#32) ⋆
          cell (t := i32) (pEnv + 36#64) 2#32 ⋆
          cell64 (pEnv + 40#64) (0#64 + 1#64) ⋆ FSortExt
        apply lk_whnf_ctx_init_sound
        refine ⟨FEnvAll, ?_, fun m7 hm7 => ?_⟩
        · change (region pCtx 96 ⋆ FEnvAll) m4
          dsimp only [FEnvAll, FEnvRest] at hm4 ⊢; sep_ac hm4
        unfold lkWhnfCtxMem at hm7
        change (cell64 pCtx pEnv ⋆ lkWhnfCacheMem (pCtx + 8#64) 0#64 0#64 0#64 ⋆
          lkPtrPairSetMem (pCtx + 32#64) 0#64 0#64 0#64 ⋆ cell64 (pCtx + 56#64) 1000#64 ⋆
          cell (t := i32) (pCtx + 64#64) 0#32 ⋆ cell (t := i32) (pCtx + 68#64) 1#32 ⋆
          cell (t := i32) (pCtx + 72#64) 1#32 ⋆ cell (t := i32) (pCtx + 76#64) 0xFFFFFFFF#32 ⋆
          cell64 (pCtx + 80#64) 0#64 ⋆ cell64 (pCtx + 88#64) 0#64 ⋆ FEnvAll) m7 at hm7
        let FCtxRest := cell64 pCtx pEnv ⋆ lkPtrPairSetMem (pCtx + 32#64) 0#64 0#64 0#64 ⋆
          cell64 (pCtx + 56#64) 1000#64 ⋆ cell (t := i32) (pCtx + 64#64) 0#32 ⋆
          cell (t := i32) (pCtx + 68#64) 1#32 ⋆ cell (t := i32) (pCtx + 72#64) 1#32 ⋆
          cell (t := i32) (pCtx + 76#64) 0xFFFFFFFF#32 ⋆ cell64 (pCtx + 80#64) 0#64 ⋆
          cell64 (pCtx + 88#64) 0#64
        apply lk_whnf_cache_lookup_sound
        dsimp only [lkWhnfCacheLookupSpec]
        rw [ite_eq_right (by decide : ¬ (pS = 0#64 ∨ isTaggedScalar pS = true))]
        refine ⟨hdrS, edS, ⟨cell64 (pS + 8#64) 1#64 ⋆
          cell64 pEnv 0#64 ⋆ cell64 (pEnv + 8#64) 0#64 ⋆ cell64 (pEnv + 16#64) 0#64 ⋆
          cell64 (pEnv + 24#64) 0#64 ⋆ cell (t := i32) (pEnv + 32#64) (0x100#32 ||| 1#32) ⋆
          cell (t := i32) (pEnv + 36#64) 2#32 ⋆ cell64 (pEnv + 40#64) (0#64 + 1#64) ⋆ FEnvExt ⋆
          lkWhnfCacheMem (pCtx + 8#64) 0#64 0#64 0#64 ⋆ FCtxRest, ?_⟩, ?_⟩
        · change (LeanObjHdr.bytesRep.atPtr pS hdrS ⋆ cell64 (pS + 16#64) edS ⋆ _) m7
          dsimp only [FCtxRest, FEnvAll, FSortExt, FEnvExt, FSort] at hm7 ⊢; sep_ac hm7
        · rw [ite_eq_right (by decide : lkDataIsGround edS ≠ false)]
          refine ⟨0#64, 0#64, 0#64, FEnvAll ⋆ FCtxRest, ?_⟩
          rw [ite_eq_left (Or.inl rfl)]
          refine ⟨?_, rfl⟩
          change (lkWhnfCacheMem (pCtx + 8#64) 0#64 0#64 0#64 ⋆ (FEnvAll ⋆ FCtxRest)) m7
          dsimp only [FCtxRest] at hm7 ⊢; sep_ac hm7

end

/-! ## 4. `<= std3` Axiom Hygiene Guards -/

#assert_std3 lkDeclMod_checkAcyclic
#assert_std3 lkEnvMod_checkAcyclic
#assert_std3 lkEnvFullMod_checkAcyclic
#assert_std3 lkReducibilityHints_realizes_det
#assert_std3 lkReducibilityHints_realizes_mono
#assert_std3 lkConstantVal_realizes_det
#assert_std3 lkConstantVal_realizes_mono
#assert_std3 lkConstInfo_realizes_det
#assert_std3 lkConstInfo_realizes_mono
#assert_std3 lkDecl_realizes_det
#assert_std3 lkDataIsGround_iff
#assert_std3 lkExpr_data_isGround_iff
#assert_std3 lkExpr_isGround_fixed_points
#assert_std3 lkWhnfRel_trans
#assert_std3 lkWhnfPure_sound
#assert_std3 lkDefEqRel_of_whnf
#assert_std3 lkWhnfProbeLookup_sound
#assert_std3 whnfCacheInv_empty
#assert_std3 whnfCacheInv_mono
#assert_std3 whnfCacheInv_set_ground
#assert_std3 lkEnvTableInv_empty
#assert_std3 lkEnvTableInv_mono
#assert_std3 lkEnvTableInv_find_sound
#assert_std3 lkEnvRuntimeSegCert
#assert_std3 lkEnvDeclFullSegCert
#assert_std3 lkEnvUpstreamSegCert
#assert_std3 lkEnvTableFullSegCert
#assert_std3 lkEnvWhnfSegCert
#assert_std3 lkEnvCert
#assert_std3 lkEnvCertMod_checkAcyclicTrie
#assert_std3 lkEnvCertMod_allFns_wf
#assert_std3 lkEnvCertMod_moduleOk
#assert_std3 lk_rh_mk_regular_sound
#assert_std3 lk_rh_compare_sound
#assert_std3 lk_rh_lt_sound
#assert_std3 lk_cinfo_has_value_sound
#assert_std3 lk_cinfo_hints_sound
#assert_std3 lk_cinfo_is_partial_sound
#assert_std3 lk_cinfo_can_unfold_sound
#assert_std3 lk_mk_rec_name_sound
#assert_std3 lk_decl_is_unsafe_sound
#assert_std3 lk_rec_val_get_major_induct_sound
#assert_std3 lk_expr_is_ground_sound
#assert_std3 lk_is_prop_sort_sound
#assert_std3 lk_up_env_find_sound
#assert_std3 lk_up_env_is_quot_init_sound
#assert_std3 lk_up_env_trust_level_sound
#assert_std3 lk_env_init_sound
#assert_std3 lk_env_find_sound
#assert_std3 lk_env_find_delta_sound
#assert_std3 lk_env_rehash_sound
#assert_std3 lk_env_insert_core_sound
#assert_std3 lk_env_erase_sound
#assert_std3 lk_env_destroy_sound
#assert_std3 lk_whnf_ctx_init_sound
#assert_std3 lk_whnf_cache_lookup_sound
#assert_std3 lk_whnf_cache_lookup_twoZone_cert
#assert_std3 nv_lk_decl_cinfo_hints
#assert_std3 nv_lk_env_and_whnf_cache

end LeanQbe.T.Examples.LeanKernel.Env.Cert
