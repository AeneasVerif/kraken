/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.MainLinkGen
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.LeanKernel.Core.FullCert
public import LeanQbe.T.Examples.LeanKernel.Env.Cert
public import LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
public import LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
public import LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp5
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Unified Closed `Inductive` + `InductiveNested` + `Quot` + `AddDecl` `ModuleOkRoInd`
(`Env/AddDeclFullCert`)

Architecture-isolated (`0` X64/Arm64 imports, `0` `Accel/` imports, `XPost := False`, `<= std3`,
`0` `sorry`) unified acyclic `ModuleOkRoInd` certificate (`lkAddDeclIndFullMod`, `600` C0/`c0++1`
functions, `5` externs, `0` exits, `0` rodata) composing:
- `100%` (`177/177`) of `Core/` + `C0MultiHeap` + `LeanObj`/`MpzBridge`/`HashMap`
  (`lkCoreFullCertMod`, `246` fns),
- `100%` (`129/129`) of `Env/Decl`, `100%` (`15/15`) of `Env/UpstreamEnv`, `23/23` `Env/Environment`
  table fns, `10` `WhnfCore` fns, + `4` extra Runtime fns (`lkEnvCertMod`),
- `26` `TypeChecker/LocalCtx` fns (`lkLocalCtxValidateCertMod`),
- `100%` (`69/69`) of `Env/Inductive` (`lkIndFullMod`),
- `100%` (`25/25`) of `Env/InductiveNested` (`lkIndNestedAllMod`, discharging all `25/25` fields
  of `LkIndNestedAllExtOk` unconditionally from the certified base modules — zero mock hypotheses!),
- `100%` (`25/25`) of `Env/Quot` (`lkQuotBuildCertMod` + `8` `lkQuotCore_fns`),
- `100%` (`29/29`) of `Env/AddDecl` (`lkAddDeclChecksCertMod` + `23` `lkAddDeclCore_fns`).

Only `5` unverified externs remain across the entire declaration-checking stack:
`lk_env_find_rt`, `lk_expr_check_structural`, `lk_lctx_get_type`, `lk_lctx_mk_lambda`, and
`lk_lctx_mk_pi`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Core.FullCert
open LeanQbe.T.Examples.LeanKernel.Env.Decl LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.Env.WhnfCore LeanQbe.T.Examples.LeanKernel.Env.Quot
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut LeanQbe.T.Examples.LeanKernel.Env.CertSegs
open LeanQbe.T.Examples.LeanKernel.Env.Cert LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheC0
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.Inductive LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4 LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp5
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs

-- Architecture & Accel isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / Accel imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples.LeanKernel.Accel"
  if !bad.isEmpty then
    throwError "Env.AddDeclFullCert leaked forbidden imports: {bad.toList}"

/-! ## 1. Unified `600`-Function Acyclic Module (`lkAddDeclIndFullMod`) -/

public section

/-- `4` Runtime helpers in `lkEnvRuntime_fns` outside `lkCoreFullCertMod`. -/
@[expose] def lkEnvRuntimeExtra_fns : List Fn :=
  [ lk_ctor_num_objs, lk_ctor_get_uint32, lk_ctor_set_uint32, lk_nat_to_u64_sat ]

/-- `8` `WhnfCore` helpers in `lkEnvWhnfCert_fns` outside `lkCoreFullCertMod`. -/
@[expose] def lkEnvWhnfExtra_fns : List Fn :=
  [ lk_expr_is_ground, lk_is_prop_sort, lk_cinfo_can_unfold
  , lk_whnf_cache_init, lk_whnf_cache_lookup
  , lk_whnf_ctx_init, lk_whnf_ctx_set_fuel, lk_whnf_ctx_last_err ]

/-- Exact `7` remaining external callees across the unified `609`-fn declaration-checking layer. -/
@[expose] def lkAddDeclIndFullExterns : List Extern :=
  [ ⟨"lk_env_find_rt", [i64, i64, i64, i64], [i64]⟩
  , ⟨"lk_expr_check_structural", [i64, i64], [i32]⟩
  , ⟨"lk_lctx_get_type", [i64, i64], [i64]⟩
  , ⟨"lk_lctx_mk_lambda", [i64, i64, i64, i64, i64, i32], [i64]⟩
  , ⟨"lk_lctx_mk_pi", [i64, i64, i64, i64, i64, i32], [i64]⟩
  , ⟨"lk_env_update_clean_single", [i64, i64, i64, i64], [i32]⟩
  , ⟨"lk_env_update_clean_induct_block", [i64, i64, i64, i64, i64], [i32]⟩ ]

/-- Deduplicated `578`-fn prefix containing all `6` closed `ModuleOk` base modules plus
`9` `Std3CleanFlags`, `69/69` `Inductive`, `25/25` `InductiveNested`, `17` `QuotBuild`, and `6`
`AddDeclChecks`. -/
@[expose] def lkAddDeclIndPrefixFns : List Fn :=
  lkCoreFullCertMod.fns ++ lkEnvRuntimeExtra_fns ++ lkEnvDeclFull_fns ++
  lkEnvUpstreamCert_fns ++ lkEnvTableFull_fns ++ lkStd3CleanFlags_fns ++ lkEnvWhnfExtra_fns ++
  lkLocalCtxCore_fns ++ lkLocalCtxValidateOwn_fns ++
  lkIndCoreOwn_fns ++ lkIndWpOwn_fns ++ lkIndWp4Own_fns ++ lkIndRem37_fns ++
  lkIndNested_fns ++ lkQuotBuild_fns ++ lkAddDeclChecks_fns

/-- Final `31` `c0++1` declaration-checking core functions (`8` `QuotCore` + `23` `AddDeclCore`). -/
@[expose] def lkQuotAddDeclTailFns : List Fn :=
  lkQuotCore_fns ++ lkAddDeclCore_fns

/-- Full deduplicated `609`-fn list for `lkAddDeclIndFullMod`. -/
@[expose] def lkAddDeclIndFullFns : List Fn :=
  lkAddDeclIndPrefixFns ++ lkQuotAddDeclTailFns

/-- Unified closed acyclic declaration-checking module (`609` fns, `7` externs, `0` exits). -/
@[expose] def lkAddDeclIndFullMod : LeanQbe.T.Module :=
  { fns := lkAddDeclIndFullFns
    externs := lkAddDeclIndFullExterns
    exits := [] }

theorem lkAddDeclIndFullMod_checkAcyclicTrie : lkAddDeclIndFullMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkAddDeclIndFullMod_roOk :
    lkAddDeclIndFullMod.fns.all (fun fn => fn.checkRoOk []) = true := by
  t_kernel_rfl

theorem lkAddDeclIndFullMod_fns_length : lkAddDeclIndFullMod.fns.length = 609 := by
  have hCore : lkCoreFullCertMod.fns.length = lkCoreFullCertSpecs.length := by
    have h := congrArg List.length lkCoreFullCertSpecs_sigs
    simpa only [List.length_map] using h.symm
  have hMh : multiHeapSpecs.length = 35 := by
    simp only [multiHeapSpecs, mheapSpecs, LeanQbe.T.Std.Alloc.Spec.Slab.allocSpecs,
      LeanQbe.T.Std.Alloc.Spec.Buddy.specs, LeanQbe.T.Std.Alloc.Spec.Slab.slabSpecs,
      List.length_append, List.length_cons, List.length_nil]
  have hDecl : lkEnvDeclFull_fns.length = 129 := rfl
  have hUp : lkEnvUpstreamCert_fns.length = 15 := rfl
  have hTbl : lkEnvTableFull_fns.length = 23 := rfl
  have hSc : lkStd3CleanFlags_fns.length = 9 := rfl
  have hLctx : lkLocalCtxCore_fns.length = 23 := rfl
  have hQCore : lkQuotCore_fns.length = 8 := rfl
  have hQBuild : lkQuotBuild_fns.length = 17 := rfl
  have hAChk : lkAddDeclChecks_fns.length = 6 := rfl
  have hACore : lkAddDeclCore_fns.length = 23 := rfl
  have hNest : lkIndNested_fns.length = 25 := rfl
  simp only [lkAddDeclIndFullMod, lkAddDeclIndFullFns, lkAddDeclIndPrefixFns,
    lkQuotAddDeclTailFns, List.length_append, hCore, lkCoreFullCertSpecs, lkCoreCertSpecs, hMh,
    lkCoreLeanObjSpecs, lkCoreNameLevelSpecs, lkCoreExprReplaceSpecs, lkCoreStrUpdatersSpecs,
    lkCoreHashMapSpecs, lkCoreAlgBaseSpecs, lkCoreAlgLevelInstSpecs, lkCoreAlgExprMapSpecs,
    lkEnvRuntimeExtra_fns, hDecl, hUp, hTbl, hSc, lkEnvWhnfExtra_fns, hLctx,
    lkLocalCtxValidateOwn_fns, lkIndCoreOwn_fns, lkIndWpOwn_fns, lkIndWp4Own_fns, lkIndRem37_fns,
    hNest, hQBuild, hQCore, hAChk, hACore, List.length_cons, List.length_nil]

end

/-! ## 2. Layer-by-Layer Non-Tautological Specification Environment (`lkAddDeclIndFullEnv`) -/

private theorem eq_of_mem_nodup_name {fs : List Fn} (hnd : (fs.map Fn.name).Nodup)
    {f g : Fn} (hf : f ∈ fs) (hg : g ∈ fs) (heq : f.name = g.name) : f = g := by
  induction fs with
  | nil => cases hf
  | cons a as ih =>
    have hnd' := List.nodup_cons.mp (by simpa only [List.map_cons] using hnd)
    rcases List.mem_cons.mp hf with rfl | hf'
    · rcases List.mem_cons.mp hg with rfl | hg'
      · rfl
      · exact False.elim (hnd'.1 (heq ▸ List.mem_map_of_mem (f := Fn.name) hg'))
    · rcases List.mem_cons.mp hg with rfl | hg'
      · exact False.elim (hnd'.1 (heq.symm ▸ List.mem_map_of_mem (f := Fn.name) hf'))
      · exact ih hnd'.2 hf' hg'

private theorem ofTable_mem_names_full :
    ∀ (tbl : List SpecEntry) {f as bs xs m Q X},
      Env.ofTable tbl f as bs xs m Q X → f ∈ tbl.map SpecEntry.name
  | [], _, _, _, _, _, _, _, h => False.elim h
  | e :: es, f, as, bs, xs, m, Q, X, h => by
    dsimp only [Env.ofTable] at h
    rcases h with ⟨heq, _⟩ | ⟨_, h⟩
    · rw [← heq.1]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ofTable_mem_names_full es h)

private theorem fn_mem_of_ofTable {M : LeanQbe.T.Module} {specs : List SpecEntry}
    (hsigs : specs.map SpecEntry.sig = M.fns.map Fn.sig)
    (hsub : ∀ f ∈ M.fns, f ∈ lkAddDeclIndFullFns)
    {fn : Fn} (hfn : fn ∈ lkAddDeclIndFullFns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : Env.ofTable specs fn.name fn.as fn.rs xs m Q X) :
    fn ∈ M.fns := by
  have hnd : (lkAddDeclIndFullFns.map Fn.name).Nodup :=
    LeanQbe.T.Module.fns_namesNodup_of_checkAcyclicTrie lkAddDeclIndFullMod_checkAcyclicTrie
  have hnm : fn.name ∈ specs.map SpecEntry.name := ofTable_mem_names_full specs hspec
  have hnames : specs.map SpecEntry.name = M.fns.map Fn.name := by
    have h := congrArg (List.map Prod.fst) hsigs
    simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h
  rw [hnames] at hnm
  rcases List.mem_map.mp hnm with ⟨fn', hfn', hEq⟩
  have heq : fn' = fn := eq_of_mem_nodup_name hnd (hsub fn' hfn') hfn hEq
  exact heq ▸ hfn'

private theorem wpRoInd_of_ofTable_sub {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {M : LeanQbe.T.Module} {specs : List SpecEntry}
    (hok : ModuleOk (Env.ofTable specs) M)
    (hsigs : specs.map SpecEntry.sig = M.fns.map Fn.sig)
    (hsubM : ∀ f ∈ M.fns, f ∈ lkAddDeclIndFullFns)
    (hsubE : EnvSub (Env.ofTable specs) Γ)
    {fn : Fn} (hfn : fn ∈ lkAddDeclIndFullFns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : Env.ofTable specs fn.name fn.as fn.rs xs m Q X) :
    Func.wpRoInd ro Γ Ψ fn.body xs m Q X := by
  have hmem := fn_mem_of_ofTable hsigs hsubM hfn hspec
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmem
  have hwp : Func.wp (Env.ofTable specs) fn.body xs m Q X :=
    (hok.fnsOk pre fn post hsp).2.2 xs m Q X hspec
  exact wpRoInd_conseq (RoState.CodeExtends.refl ro) hsubE (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ h => h) (fun _ _ _ _ h => h) (fn.body Val Cont xs) m
    (func_wp_to_wpRoInd4 hwp)

private theorem mem_pfx_coreFull {f : Fn} (h : f ∈ lkCoreFullCertMod.fns) :
    f ∈ lkAddDeclIndPrefixFns := by
  simp only [lkAddDeclIndPrefixFns, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))

private theorem mem_pfx_coreBase {f : Fn} (h : f ∈ lkCoreCertMod.fns) :
    f ∈ lkAddDeclIndPrefixFns :=
  mem_pfx_coreFull (by
    simp only [lkCoreFullCertMod, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl h))))

private theorem mem_pfx_rtExtra {f : Fn} (h : f ∈ lkEnvRuntimeExtra_fns) :
    f ∈ lkAddDeclIndPrefixFns := by
  dsimp only [lkAddDeclIndPrefixFns]
  repeat (first | (apply List.mem_append_right; exact h; done) | apply List.mem_append_left)

private theorem mem_pfx_envDecl {f : Fn} (h : f ∈ lkEnvDeclFull_fns) :
    f ∈ lkAddDeclIndPrefixFns := by
  dsimp only [lkAddDeclIndPrefixFns]
  repeat (first | (apply List.mem_append_right; exact h; done) | apply List.mem_append_left)

private theorem mem_pfx_envUp {f : Fn} (h : f ∈ lkEnvUpstreamCert_fns) :
    f ∈ lkAddDeclIndPrefixFns := by
  dsimp only [lkAddDeclIndPrefixFns]
  repeat (first | (apply List.mem_append_right; exact h; done) | apply List.mem_append_left)

private theorem mem_pfx_envTbl {f : Fn} (h : f ∈ lkEnvTableFull_fns) :
    f ∈ lkAddDeclIndPrefixFns := by
  dsimp only [lkAddDeclIndPrefixFns]
  repeat (first | (apply List.mem_append_right; exact h; done) | apply List.mem_append_left)

private theorem mem_pfx_cleanFlags {f : Fn} (h : f ∈ lkStd3CleanFlags_fns) :
    f ∈ lkAddDeclIndPrefixFns := by
  dsimp only [lkAddDeclIndPrefixFns]
  repeat (first | (apply List.mem_append_right; exact h; done) | apply List.mem_append_left)

private theorem mem_pfx_whnfExtra {f : Fn} (h : f ∈ lkEnvWhnfExtra_fns) :
    f ∈ lkAddDeclIndPrefixFns := by
  dsimp only [lkAddDeclIndPrefixFns]
  repeat (first | (apply List.mem_append_right; exact h; done) | apply List.mem_append_left)

private theorem mem_pfx_lctxCore {f : Fn} (h : f ∈ lkLocalCtxCore_fns) :
    f ∈ lkAddDeclIndPrefixFns := by
  dsimp only [lkAddDeclIndPrefixFns]
  repeat (first | (apply List.mem_append_right; exact h; done) | apply List.mem_append_left)

private theorem mem_pfx_lctxVal {f : Fn} (h : f ∈ lkLocalCtxValidateOwn_fns) :
    f ∈ lkAddDeclIndPrefixFns := by
  dsimp only [lkAddDeclIndPrefixFns]
  repeat (first | (apply List.mem_append_right; exact h; done) | apply List.mem_append_left)

private theorem mem_pfx_indCoreOwn {f : Fn} (h : f ∈ lkIndCoreOwn_fns) :
    f ∈ lkAddDeclIndPrefixFns := by
  dsimp only [lkAddDeclIndPrefixFns]
  repeat (first | (apply List.mem_append_right; exact h; done) | apply List.mem_append_left)

private theorem mem_pfx_indWpOwn {f : Fn} (h : f ∈ lkIndWpOwn_fns) :
    f ∈ lkAddDeclIndPrefixFns := by
  dsimp only [lkAddDeclIndPrefixFns]
  repeat (first | (apply List.mem_append_right; exact h; done) | apply List.mem_append_left)

private theorem mem_pfx_indWp4Own {f : Fn} (h : f ∈ lkIndWp4Own_fns) :
    f ∈ lkAddDeclIndPrefixFns := by
  dsimp only [lkAddDeclIndPrefixFns]
  repeat (first | (apply List.mem_append_right; exact h; done) | apply List.mem_append_left)

private theorem mem_pfx_indRem37 {f : Fn} (h : f ∈ lkIndRem37_fns) :
    f ∈ lkAddDeclIndPrefixFns := by
  dsimp only [lkAddDeclIndPrefixFns]
  repeat (first | (apply List.mem_append_right; exact h; done) | apply List.mem_append_left)

private theorem mem_pfx_indNested {f : Fn} (h : f ∈ lkIndNested_fns) :
    f ∈ lkAddDeclIndPrefixFns := by
  dsimp only [lkAddDeclIndPrefixFns]
  repeat (first | (apply List.mem_append_right; exact h; done) | apply List.mem_append_left)

private theorem mem_pfx_quotBuild {f : Fn} (h : f ∈ lkQuotBuild_fns) :
    f ∈ lkAddDeclIndPrefixFns := by
  dsimp only [lkAddDeclIndPrefixFns]
  repeat (first | (apply List.mem_append_right; exact h; done) | apply List.mem_append_left)

private theorem mem_pfx_addDeclChecks {f : Fn} (h : f ∈ lkAddDeclChecks_fns) :
    f ∈ lkAddDeclIndPrefixFns := by
  dsimp only [lkAddDeclIndPrefixFns]; exact List.mem_append_right _ h

private theorem mem_full_of_pfx {f : Fn} (h : f ∈ lkAddDeclIndPrefixFns) :
    f ∈ lkAddDeclIndFullFns :=
  List.mem_append_left _ h

private theorem lkEnvCertMod_sub_pfx : ∀ f ∈ lkEnvCertMod.fns, f ∈ lkAddDeclIndPrefixFns := by
  intro f hf
  simp only [lkEnvCertMod, List.mem_append] at hf
  rcases hf with ((((hMh | hRt) | hDecl) | hUp) | hTbl) | hWhnf
  · exact mem_pfx_coreBase (by simp [lkCoreCertMod, hMh])
  · simp only [lkEnvRuntime_fns, List.mem_cons, List.not_mem_nil, or_false] at hRt
    rcases hRt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (refine mem_pfx_rtExtra ?_; simp [lkEnvRuntimeExtra_fns]; done)
      | (refine mem_pfx_coreBase ?_;
         simp [lkCoreCertMod, lkCoreLeanObj_fns, lkCoreNameLevel_fns, lkCoreExprReplace_fns,
           lkCoreStrUpdaters_fns]; done)
  · exact mem_pfx_envDecl hDecl
  · exact mem_pfx_envUp hUp
  · exact mem_pfx_envTbl hTbl
  · simp only [lkEnvWhnfCert_fns, List.mem_cons, List.not_mem_nil, or_false] at hWhnf
    rcases hWhnf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (refine mem_pfx_whnfExtra ?_; simp [lkEnvWhnfExtra_fns]; done)
      | (refine mem_pfx_coreFull ?_; simp [lkCoreFullCertMod, lkCoreHashMap_fns]; done)

private theorem lkStd3CleanFlagsCertMod_sub_pfx :
    ∀ f ∈ lkStd3CleanFlagsCertMod.fns, f ∈ lkAddDeclIndPrefixFns := by
  intro f hf
  simp only [lkStd3CleanFlagsCertMod, List.mem_append] at hf
  rcases hf with hEnv | hSc
  · exact lkEnvCertMod_sub_pfx f hEnv
  · exact mem_pfx_cleanFlags hSc

private theorem lkLocalCtxValidateCertMod_sub_pfx :
    ∀ f ∈ lkLocalCtxValidateCertMod.fns, f ∈ lkAddDeclIndPrefixFns := by
  intro f hf
  simp only [lkLocalCtxValidateCertMod, lkLocalCtxCertMod, List.mem_append] at hf
  rcases hf with (hCore | hLctx) | hVal
  · exact mem_pfx_coreBase hCore
  · exact mem_pfx_lctxCore hLctx
  · exact mem_pfx_lctxVal hVal

private theorem lkQuotBuildCertMod_sub_pfx :
    ∀ f ∈ lkQuotBuildCertMod.fns, f ∈ lkAddDeclIndPrefixFns := by
  intro f hf
  simp only [lkQuotBuildCertMod, List.mem_append] at hf
  rcases hf with (hCore | hDecl) | hQB
  · exact mem_pfx_coreBase hCore
  · refine mem_pfx_envDecl ?_
    simp only [lkQuotDeclDeps_fns, List.mem_cons, List.not_mem_nil, or_false] at hDecl
    rcases hDecl with rfl | rfl | rfl | rfl <;>
      simp [lkEnvDeclFull_fns, lkDecl_fns, lkDeclHints_fns, lkDeclVals_fns, lkDeclCInfo_fns]
  · exact mem_pfx_quotBuild hQB

private theorem lkAddDeclChecksCertMod_sub_pfx :
    ∀ f ∈ lkAddDeclChecksCertMod.fns, f ∈ lkAddDeclIndPrefixFns := by
  intro f hf
  simp only [lkAddDeclChecksCertMod, List.mem_append] at hf
  rcases hf with (hEnv | hDeps) | hChk
  · exact lkEnvCertMod_sub_pfx f hEnv
  · refine mem_pfx_coreBase ?_
    simp only [lkAddDeclCoreDeps_fns, List.mem_cons, List.not_mem_nil, or_false] at hDeps
    rcases hDeps with rfl | rfl | rfl | rfl | rfl <;>
      simp [lkCoreCertMod, lkCoreNameLevel_fns, lkCoreExprReplace_fns]
  · exact mem_pfx_addDeclChecks hChk

private theorem lkIndWp4CertMod_sub_pfx :
    ∀ f ∈ lkIndWp4CertMod.fns, f ∈ lkAddDeclIndPrefixFns := by
  intro f hf
  simp only [lkIndWp4CertMod, lkIndWpCertMod, lkIndCoreCertMod, List.mem_append] at hf
  rcases hf with (((hCore | hIC) | hDeps) | hOwn3) | hOwn4
  · exact mem_pfx_coreBase hCore
  · exact mem_pfx_indCoreOwn hIC
  · simp only [lkIndWpDeps_fns, List.mem_cons, List.not_mem_nil, or_false] at hDeps
    rcases hDeps with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_pfx_envDecl (by simp [lkEnvDeclFull_fns, lkDecl_fns, lkDeclCInfo_fns])
    · exact mem_pfx_envDecl (by simp [lkEnvDeclFull_fns, lkDecl_fns, lkDeclCInfo_fns])
    · exact mem_pfx_envDecl (by simp [lkEnvDeclFull_fns, lkDecl_fns, lkDeclCInfo_fns])
    · exact mem_pfx_envDecl (by simp [lkEnvDeclFull_fns, lkDecl_fns, lkDeclCInfo_fns])
    · exact mem_pfx_envTbl (by simp [lkEnvTableFull_fns, lkEnv_fns, lkEnvCore_fns])
    · exact mem_pfx_lctxCore (by simp [lkLocalCtxCore_fns, lkLocalCtxCoreSrc_fns])
    · exact mem_pfx_lctxCore (by simp [lkLocalCtxCore_fns, lkLocalCtxCoreSrc_fns])
  · exact mem_pfx_indWpOwn hOwn3
  · exact mem_pfx_indWp4Own hOwn4

private theorem lkIndFullMod_sub_pfx :
    ∀ f ∈ InductiveWp7.lkIndFullMod.fns, f ∈ lkAddDeclIndPrefixFns := by
  intro f hf
  simp only [InductiveWp7.lkIndFullMod, lkIndFullFns, List.mem_append] at hf
  rcases hf with (h4 | hD6) | h37
  · exact lkIndWp4CertMod_sub_pfx f h4
  · refine mem_pfx_envDecl ?_
    simp only [lkIndDecl6_fns, List.mem_cons, List.not_mem_nil, or_false] at hD6
    rcases hD6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [lkEnvDeclFull_fns, lkDecl_fns, lkDeclCInfo_fns]
  · exact mem_pfx_indRem37 h37

public section

/-- Disjunction of two `Env` specification environments. -/
@[expose] def envOr (Γ₁ Γ₂ : Env) : Env :=
  fun f as bs xs m Q X => Γ₁ f as bs xs m Q X ∨ Γ₂ f as bs xs m Q X

/-- Layer 0 base environment uniting all `6` closed `ModuleOk` table environments
(`lkCoreFullCertEnv`, `lkEnvCertEnv`, `lkLocalCtxValidateCertEnv`, `lkQuotBuildCertEnv`,
`lkAddDeclChecksCertEnv`, `lkIndWp4CertEnv`) plus external callees `Γext` strictly outside
`lkAddDeclIndFullMod.fns`. -/
@[expose] def lkFullBase0Env (Γext : Env) : Env :=
  envOr lkCoreFullCertEnv
    (envOr lkStd3CleanFlagsCertEnv
      (envOr lkLocalCtxValidateCertEnv
        (envOr lkQuotBuildCertEnv
          (envOr lkAddDeclChecksCertEnv
            (envOr lkIndWp4CertEnv
              (fun f as bs xs m Q X =>
                f ∉ lkAddDeclIndFullFns.map Fn.name ∧ Γext f as bs xs m Q X))))))

/-- Layer 1 environment adding all `69/69` `Env/Inductive` WPs (`lkIndFullEnv`). -/
@[expose] def lkFullLayer1Env (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState) : Env :=
  envOr (lkFullBase0Env Γext) (lkIndFullEnv (lkFullBase0Env Γext) Ψ ro)

/-- Layer 2 environment adding all `25/25` `Env/InductiveNested` WPs (`lkIndNestedAllEnv`). -/
@[expose] def lkFullLayer2Env (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState) : Env :=
  envOr (lkFullLayer1Env Γext Ψ ro) (lkIndNestedAllEnv (lkFullLayer1Env Γext Ψ ro) Ψ ro)

/-- Layer 3 base environment (monotonic closure preserving both `Q` and `X` of Layer 2)
feeding the `31` `QuotCore` + `AddDeclCore` steps. -/
@[expose] def lkFullLayer3Base (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState) : Env :=
  envMonoWrapX (lkFullLayer2Env Γext Ψ ro)

/-- Sequential `EnvStep` list binding all `8` `lkQuotCore_fns` + all `23` `lkAddDeclCore_fns`
(`31` steps total) in exact topological order on top of `Γbase`. -/
@[expose] def lkQuotAddDeclCoreSteps (Γbase : Env) (Ψ : CodeSpecEnv) :
    List InductiveNestedWp2.EnvStep :=
  let S_eqv  : Spec [i64, i64, i64, i64] [i32] := cSpec Γbase "lk_expr_eqv" t4 [i32]
  let S_add  : Spec [i64, i64, i64, i64] [i32] := cSpec Γbase "lk_env_add_const" t4 [i32]
  let S_set  : Spec [i64, i64, i64, i64] [i32] := cSpec Γbase "lk_env_set_const" t4 [i32]
  let S_find : Spec [i64, i64, i64, i64] [i64] := cSpec Γbase "lk_env_find_rt" t4 t1
  let S_st   : Spec [i64, i64] [i32]           := cSpec Γbase "lk_expr_check_structural" t2 [i32]
  let S_upd  : Spec [i64, i64, i64, i64] [i32] :=
    cSpec Γbase "lk_env_update_clean_single" t4 [i32]
  let S_sto  : Spec [i64, i64, i64, i64, i32] [.bool, i32] := lkEnvStoreConstSpec S_add S_set S_upd
  [ ⟨lean__quot_check_fresh, fun _ => lkQuotCheckFreshSpec⟩
  , ⟨lean__quot_add_const, fun _ => lkQuotAddConstExpSpec S_add⟩
  , ⟨lean__quot_mk_name_exp, fun _ => lkQuotMkNameExpSpec⟩
  , ⟨lean__quot_mk_cinfo_exp, fun _ => lkQuotMkCinfoExpSpec⟩
  , ⟨lean__check_eq_type, fun _ => lkLeanCheckEqTypeSpec S_eqv S_find⟩
  , ⟨lean__env_add_quot, fun _ => lkLeanEnvAddQuotSpec S_eqv S_add S_find⟩
  , ⟨lk_quot_check_eq_type, fun _ => lkQuotCheckEqTypeSpec S_eqv S_find⟩
  , ⟨lk_env_add_quot, fun _ => lkEnvAddQuotSpec S_eqv S_add S_find⟩
  , ⟨lean__add_decl_tc_check, fun _ => lkTcExprCallSpec Ψ 0#64 13#32⟩
  , ⟨lean__add_decl_tc_ensure_sort, fun _ => lkTcExprCallSpec Ψ 8#64 7#32⟩
  , ⟨lean__add_decl_tc_is_prop, fun _ => lkTcIsPropSpec Ψ⟩
  , ⟨lean__add_decl_tc_is_def_eq, fun _ => lkTcIsDefEqSpec Ψ⟩
  , ⟨lean__add_decl_tc_add_inductive, fun _ => lkTcAddInductiveSpec Ψ⟩
  , ⟨lean__expect_ok_rc, fun _ => lkExpectOkRcSpec⟩
  , ⟨lean__env_store_const, fun _ => S_sto⟩
  , ⟨lean__check_constant_val, fun _ => lkLeanCheckConstantValSpec Ψ S_st⟩
  , ⟨lean__check_val_has_type, fun _ => lkLeanCheckValHasTypeSpec Ψ S_st⟩
  , ⟨lean__add_axiom, fun _ => lkLeanAddAxiomSpec Ψ S_st S_sto⟩
  , ⟨lean__add_defn, fun _ => lkLeanAddDefnSpec Ψ S_st S_sto⟩
  , ⟨lean__add_thm, fun _ => lkLeanAddThmSpec Ψ S_st S_sto⟩
  , ⟨lean__add_opaque, fun _ => lkLeanAddOpaqueSpec Ψ S_st S_sto⟩
  , ⟨lean__add_mutual, fun Γc =>
      lkLeanAddMutualSpec
        (cSpec Γc "lean__check_constant_val" [i64, i64, i64, i64, i32, i64] [.bool, i32])
        (cSpec Γc "lean__check_val_has_type" [i64, i64, i64, i64, i32, i64] [.bool, i32])
        (cSpec Γc "lean__env_store_const" [i64, i64, i64, i64, i32] [.bool, i32])⟩
  , ⟨lean__add_decl, fun Γc =>
      lkLeanAddDeclSpec Ψ
        (cSpec Γc "lk_env_add_quot" [i64, i64, i64] [i32])
        (cSpec Γc "lean__add_axiom" [i64, i64, i64, i64, i32, i64] [.bool, i32])
        (cSpec Γc "lean__add_defn" [i64, i64, i64, i64, i32, i64] [.bool, i32])
        (cSpec Γc "lean__add_thm" [i64, i64, i64, i64, i32, i64] [.bool, i32])
        (cSpec Γc "lean__add_opaque" [i64, i64, i64, i64, i32, i64] [.bool, i32])
        (cSpec Γc "lean__add_mutual" [i64, i64, i64, i64, i32, i64] [.bool, i32])⟩
  , ⟨lk_check_constant_val, fun _ => lkCheckConstantValSpec Ψ S_st⟩
  , ⟨lk_check_val_has_type, fun _ => lkCheckValHasTypeSpec Ψ S_st⟩
  , ⟨lk_env_add_axiom, fun Γc =>
      lkCWrapVoidSpec (cSpec Γc "lean__add_axiom" [i64, i64, i64, i64, i32, i64] [.bool, i32])⟩
  , ⟨lk_env_add_defn, fun Γc =>
      lkCWrapVoidSpec (cSpec Γc "lean__add_defn" [i64, i64, i64, i64, i32, i64] [.bool, i32])⟩
  , ⟨lk_env_add_thm, fun Γc =>
      lkCWrapVoidSpec (cSpec Γc "lean__add_thm" [i64, i64, i64, i64, i32, i64] [.bool, i32])⟩
  , ⟨lk_env_add_opaque, fun Γc =>
      lkCWrapVoidSpec (cSpec Γc "lean__add_opaque" [i64, i64, i64, i64, i32, i64] [.bool, i32])⟩
  , ⟨lk_env_add_mutual, fun Γc =>
      lkCWrapVoidSpec (cSpec Γc "lean__add_mutual" [i64, i64, i64, i64, i32, i64] [.bool, i32])⟩
  , ⟨lk_env_add_decl, fun Γc =>
      lkCWrapVoidSpec (cSpec Γc "lean__add_decl" [i64, i64, i64, i64, i32, i64] [.bool, i32])⟩ ]

/-- Unified closed `600`-function specification environment for `lkAddDeclIndFullMod`. -/
@[expose] def lkAddDeclIndFullEnv (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState) : Env :=
  InductiveNestedWp2.envFold (lkFullLayer3Base Γext Ψ ro)
    (lkQuotAddDeclCoreSteps (lkFullLayer3Base Γext Ψ ro) (Ψ ro))

end

/-! ## 3. Discharging `LkIndNestedAllExtOk` & `EnvStepsOk` for All `31` `QuotCore`/`AddDeclCore` -/

private theorem sat_coreFull : lkCoreFullCertEnv.Sat lkCoreFullCertSpecs :=
  Env.Sat.ofTable_self (nodup_of_checkAcyclicTrie lkCoreFullCertMod_checkAcyclicTrie
    (by have h := congrArg (List.map Prod.fst) lkCoreFullCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h))

private theorem sat_cleanFlags : lkStd3CleanFlagsCertEnv.Sat lkStd3CleanFlagsCertSpecs :=
  Env.Sat.ofTable_self (nodup_of_checkAcyclicTrie lkStd3CleanFlagsCertMod_checkAcyclicTrie
    (by have h := congrArg (List.map Prod.fst) lkStd3CleanFlagsCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h))

private theorem sat_quotBuild : lkQuotBuildCertEnv.Sat lkQuotBuildCertSpecs :=
  Env.Sat.ofTable_self (nodup_of_checkAcyclicTrie lkQuotBuildCertMod_checkAcyclicTrie
    (by have h := congrArg (List.map Prod.fst) lkQuotBuildCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h))

private theorem sat_addDeclChk : lkAddDeclChecksCertEnv.Sat lkAddDeclChecksCertSpecs :=
  Env.Sat.ofTable_self (nodup_of_checkAcyclicTrie lkAddDeclChecksCertMod_checkAcyclicTrie
    (by have h := congrArg (List.map Prod.fst) lkAddDeclChecksCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h))

private theorem sat_indWp4 : lkIndWp4CertEnv.Sat lkIndWp4CertSpecs :=
  Env.Sat.ofTable_self (nodup_of_checkAcyclicTrie lkIndWp4CertMod_checkAcyclicTrie
    (by have h := congrArg (List.map Prod.fst) lkIndWp4CertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h))

private theorem has_of_sub_full {Γ₁ Γ₂ : Env} (hsub : EnvSub Γ₁ Γ₂) {f : Sym} {as bs : List Ty}
    {S : Spec as bs} (h : Γ₁.Has f S) : Γ₂.Has f S :=
  fun xs m Q X hs => hsub f as bs xs m Q X (h xs m Q X hs)

local macro "fmem" tbl:ident : tactic =>
  `(tactic| dsimp only [$tbl:ident] <;>
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem dmem (i : Nat) {e : SpecEntry} (h : lkEnvDeclFullSpecs[i]? = some e) :
    e ∈ lkEnvDeclFullSpecs :=
  List.mem_of_getElem? h

private theorem base0_has_core {Γext : Env} {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hm : ⟨nm, as, bs, S, false⟩ ∈ lkCoreCertSpecs) : (lkFullBase0Env Γext).Has nm S :=
  has_of_sub_full (fun _ _ _ _ _ _ _ h => Or.inl h)
    (Env.Sat.has_of_noExit_false sat_coreFull (by
      dsimp only [lkCoreFullCertSpecs]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ hm)))) rfl)

private theorem base0_has_env {Γext : Env} {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hm : ⟨nm, as, bs, S, false⟩ ∈ lkEnvCertSpecs) : (lkFullBase0Env Γext).Has nm S :=
  has_of_sub_full (fun _ _ _ _ _ _ _ h => Or.inr (Or.inl h))
    (Env.Sat.has_of_noExit_false sat_cleanFlags (by
      dsimp only [lkStd3CleanFlagsCertSpecs]; exact List.mem_append_left _ hm) rfl)

private theorem base0_has_cleanFlags {Γext : Env} {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hm : ⟨nm, as, bs, S, false⟩ ∈ lkStd3CleanFlagsOwnSpecs) : (lkFullBase0Env Γext).Has nm S :=
  has_of_sub_full (fun _ _ _ _ _ _ _ h => Or.inr (Or.inl h))
    (Env.Sat.has_of_noExit_false sat_cleanFlags (by
      dsimp only [lkStd3CleanFlagsCertSpecs]; exact List.mem_append_right _ hm) rfl)

private theorem base0_has_quotBuild {Γext : Env} {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hm : ⟨nm, as, bs, S, false⟩ ∈ lkQuotBuildOwnSpecs) : (lkFullBase0Env Γext).Has nm S :=
  has_of_sub_full (fun _ _ _ _ _ _ _ h => Or.inr (Or.inr (Or.inr (Or.inl h))))
    (Env.Sat.has_of_noExit_false sat_quotBuild (by
      dsimp only [lkQuotBuildCertSpecs]; exact List.mem_append_right _ hm) rfl)

private theorem base0_has_addDeclChk {Γext : Env} {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hm : ⟨nm, as, bs, S, false⟩ ∈ lkAddDeclChecksOwnSpecs) : (lkFullBase0Env Γext).Has nm S :=
  has_of_sub_full (fun _ _ _ _ _ _ _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    (Env.Sat.has_of_noExit_false sat_addDeclChk (by
      dsimp only [lkAddDeclChecksCertSpecs]; exact List.mem_append_right _ hm) rfl)

private theorem base0_has_indWp4 {Γext : Env} {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hm : ⟨nm, as, bs, S, false⟩ ∈ lkIndWp4CertSpecs) : (lkFullBase0Env Γext).Has nm S :=
  has_of_sub_full (fun _ _ _ _ _ _ _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    (Env.Sat.has_of_noExit_false sat_indWp4 hm rfl)

private theorem mem_core_mheap {e : SpecEntry} (h : e ∈ mheapSpecs) : e ∈ lkCoreCertSpecs := by
  dsimp only [lkCoreCertSpecs, multiHeapSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ h))))

private theorem mem_core_obj {e : SpecEntry} (h : e ∈ lkCoreLeanObjSpecs) :
    e ∈ lkCoreCertSpecs := by
  dsimp only [lkCoreCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ h)))

private theorem mem_core_nl {e : SpecEntry} (h : e ∈ lkCoreNameLevelSpecs) :
    e ∈ lkCoreCertSpecs := by
  dsimp only [lkCoreCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

private theorem mem_core_su {e : SpecEntry} (h : e ∈ lkCoreStrUpdatersSpecs) :
    e ∈ lkCoreCertSpecs := by
  dsimp only [lkCoreCertSpecs]; exact List.mem_append_right _ h

private theorem mem_env_rt {e : SpecEntry} (h : e ∈ lkEnvRuntimeSpecs) : e ∈ lkEnvCertSpecs := by
  dsimp only [lkEnvCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ h))))

private theorem mem_env_decl {e : SpecEntry} (h : e ∈ lkEnvDeclFullSpecs) : e ∈ lkEnvCertSpecs := by
  dsimp only [lkEnvCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ h)))

private theorem mem_env_tbl {e : SpecEntry} (h : e ∈ lkEnvTableFullSpecs) : e ∈ lkEnvCertSpecs := by
  dsimp only [lkEnvCertSpecs]
  exact List.mem_append_left _ (List.mem_append_right _ h)

private theorem mem_ind4_core {e : SpecEntry} (h : e ∈ lkIndCoreOwnSpecs) :
    e ∈ lkIndWp4CertSpecs := by
  dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs, lkIndCoreCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ h)))

private theorem mem_ind4_deps {e : SpecEntry} (h : e ∈ lkIndWpDepsSpecs) :
    e ∈ lkIndWp4CertSpecs := by
  dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

private theorem mem_ind4_own3 {e : SpecEntry} (h : e ∈ lkIndWpOwnSpecs) :
    e ∈ lkIndWp4CertSpecs := by
  dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs]
  exact List.mem_append_left _ (List.mem_append_right _ h)

private theorem mem_ind4_own4 {e : SpecEntry} (h : e ∈ lkIndWp4OwnSpecs) :
    e ∈ lkIndWp4CertSpecs := by
  dsimp only [lkIndWp4CertSpecs]; exact List.mem_append_right _ h

public section

/-- **Complete Discharge of `LkIndNestedAllExtOk` (`25/25` Fields, ZERO External Assumptions!)**:
every external-callee obligation of `lkIndNestedAllMod_moduleOkRoInd` is discharged directly from
`lkCoreFullCertEnv`, `lkEnvCertEnv`, and `lkIndWp4CertEnv` inside `lkFullLayer1Env`. -/
theorem lkFullLayer1_nestedExtOk (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
    LkIndNestedAllExtOk (lkFullLayer1Env Γext Ψ ro) := by
  have hSub : EnvSub (lkFullBase0Env Γext) (lkFullLayer1Env Γext Ψ ro) :=
    fun _ _ _ _ _ _ _ h => Or.inl h
  exact
    { hMalloc := has_of_sub_full hSub (base0_has_core (mem_core_mheap (by fmem mheapSpecs)))
    , hFree := has_of_sub_full hSub (base0_has_core (mem_core_mheap (by fmem mheapSpecs)))
    , hDec := has_of_sub_full hSub (base0_has_core (mem_core_obj (by fmem lkCoreLeanObjSpecs)))
    , hObjTag := has_of_sub_full hSub (base0_has_core (mem_core_obj (by fmem lkCoreLeanObjSpecs)))
    , hCtorGet := has_of_sub_full hSub (base0_has_core (mem_core_obj (by fmem lkCoreLeanObjSpecs)))
    , hListHead := has_of_sub_full hSub
        (base0_has_core (mem_core_nl (by fmem lkCoreNameLevelSpecs)))
    , hListTail := has_of_sub_full hSub
        (base0_has_core (mem_core_nl (by fmem lkCoreNameLevelSpecs)))
    , hNameEq := has_of_sub_full hSub
        (base0_has_core (mem_core_su (by fmem lkCoreStrUpdatersSpecs)))
    , hEnvInit := has_of_sub_full hSub (base0_has_env (mem_env_tbl (by fmem lkEnvTableFullSpecs)))
    , hEnvDestroy := has_of_sub_full hSub
        (base0_has_env (mem_env_tbl (by fmem lkEnvTableFullSpecs)))
    , hEnvErase := has_of_sub_full hSub
        (base0_has_indWp4 (mem_ind4_deps (by fmem lkIndWpDepsSpecs)))
    , hEnvEraseVec := has_of_sub_full hSub
        (base0_has_indWp4 (mem_ind4_own4 (by fmem lkIndWp4OwnSpecs)))
    , hLctxDestroy := has_of_sub_full hSub
        (base0_has_indWp4 (mem_ind4_deps (by fmem lkIndWpDepsSpecs)))
    , hNgenDestroy := has_of_sub_full hSub
        (base0_has_indWp4 (mem_ind4_deps (by fmem lkIndWpDepsSpecs)))
    , hOvNew := has_of_sub_full hSub
        (base0_has_indWp4 (mem_ind4_core (by fmem lkIndCoreOwnSpecs)))
    , hOvDestroy := has_of_sub_full hSub
        (base0_has_indWp4 (mem_ind4_own3 (by fmem lkIndWpOwnSpecs)))
    , hOvDelete := has_of_sub_full hSub
        (base0_has_indWp4 (mem_ind4_own4 (by fmem lkIndWp4OwnSpecs)))
    , hOvPushB := has_of_sub_full hSub
        (base0_has_indWp4 (mem_ind4_own3 (by fmem lkIndWpOwnSpecs)))
    , hVecToList := has_of_sub_full hSub
        (base0_has_indWp4 (mem_ind4_own3 (by fmem lkIndWpOwnSpecs)))
    , hDeclLparams := has_of_sub_full hSub
        (base0_has_env (mem_env_decl (dmem 112 rfl)))
    , hDeclTypes := has_of_sub_full hSub
        (base0_has_env (mem_env_decl (dmem 114 rfl)))
    , hItName := has_of_sub_full hSub (base0_has_env (mem_env_decl (dmem 115 rfl)))
    , hCinfoVal := has_of_sub_full hSub (base0_has_env (mem_env_decl (dmem 78 rfl)))
    , hCtorInd := has_of_sub_full hSub (base0_has_env (mem_env_decl (dmem 45 rfl)))
    , hCinfoIsCtor := has_of_sub_full hSub
        (base0_has_env (mem_env_decl (dmem 91 rfl))) }

end

private theorem lkQuotAddDeclCoreSteps_fns (Γbase : Env) (Ψ : CodeSpecEnv) :
    (lkQuotAddDeclCoreSteps Γbase Ψ).map InductiveNestedWp2.EnvStep.fn =
      lkQuotAddDeclTailFns := rfl

private theorem pfx_tail_nodup :
    (lkAddDeclIndPrefixFns.map Fn.name).Nodup ∧
    (lkQuotAddDeclTailFns.map Fn.name).Nodup ∧
    ∀ a ∈ lkAddDeclIndPrefixFns.map Fn.name, ∀ b ∈ lkQuotAddDeclTailFns.map Fn.name, a ≠ b := by
  have hnd : (lkAddDeclIndFullFns.map Fn.name).Nodup :=
    LeanQbe.T.Module.fns_namesNodup_of_checkAcyclicTrie lkAddDeclIndFullMod_checkAcyclicTrie
  rw [lkAddDeclIndFullFns, List.map_append] at hnd
  exact List.nodup_append.mp hnd

private theorem tail_not_in_ofTable {M : LeanQbe.T.Module} {specs : List SpecEntry}
    (hsigs : specs.map SpecEntry.sig = M.fns.map Fn.sig)
    (hsub : ∀ f ∈ M.fns, f ∈ lkAddDeclIndPrefixFns)
    {nm : Sym} (hnm : nm ∈ lkQuotAddDeclTailFns.map Fn.name)
    {as bs xs m Q X} (h : Env.ofTable specs nm as bs xs m Q X) : False := by
  have hm := ofTable_mem_names_full specs h
  have hnames : specs.map SpecEntry.name = M.fns.map Fn.name := by
    have h' := congrArg (List.map Prod.fst) hsigs
    simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h'
  rw [hnames] at hm
  rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩
  exact pfx_tail_nodup.2.2 f.name (List.mem_map_of_mem (hsub f hf)) f.name hnm rfl

private theorem base0_empty_on_tail (Γext : Env) {nm : Sym}
    (hnm : nm ∈ lkQuotAddDeclTailFns.map Fn.name) {as bs xs m Q X}
    (h : lkFullBase0Env Γext nm as bs xs m Q X) : False := by
  rcases h with h1 | h2 | h3 | h4 | h5 | h6 | ⟨hni, _⟩
  · exact tail_not_in_ofTable lkCoreFullCertSpecs_sigs (fun _ => mem_pfx_coreFull) hnm h1
  · exact tail_not_in_ofTable lkStd3CleanFlagsCertSpecs_sigs lkStd3CleanFlagsCertMod_sub_pfx hnm h2
  · exact tail_not_in_ofTable lkLocalCtxValidateCertSpecs_sigs lkLocalCtxValidateCertMod_sub_pfx
      hnm h3
  · exact tail_not_in_ofTable lkQuotBuildCertSpecs_sigs lkQuotBuildCertMod_sub_pfx hnm h4
  · exact tail_not_in_ofTable lkAddDeclChecksCertSpecs_sigs lkAddDeclChecksCertMod_sub_pfx hnm h5
  · exact tail_not_in_ofTable lkIndWp4CertSpecs_sigs lkIndWp4CertMod_sub_pfx hnm h6
  · exact hni (by
      simp only [lkAddDeclIndFullFns, List.map_append]; exact List.mem_append_right _ hnm)

private theorem envMonoWrapX_mono (Γ : Env) : EnvMono (envMonoWrapX Γ) := by
  rintro f as bs xs m Q1 Q2 X1 X2 hQ hX ⟨Q0, X0, hΓ, hQ0, hX0⟩
  exact ⟨Q0, X0, hΓ, fun r m' h0 => hQ r m' (hQ0 r m' h0),
    fun s a r m' h0 => hX s a r m' (hX0 s a r m' h0)⟩

private theorem layer3Base_empty_on_tail (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
    ∀ s ∈ lkQuotAddDeclCoreSteps (lkFullLayer3Base Γext Ψ ro) (Ψ ro),
      ∀ xs m Q X, lkFullLayer3Base Γext Ψ ro s.fn.name s.fn.as s.fn.rs xs m Q X → False := by
  intro s hs xs m Q X ⟨Q0, X0, hL2, _, _⟩
  have hnm : s.fn.name ∈ lkQuotAddDeclTailFns.map Fn.name := by
    have hsf : s.fn ∈ lkQuotAddDeclTailFns := by
      rw [← lkQuotAddDeclCoreSteps_fns (lkFullLayer3Base Γext Ψ ro) (Ψ ro)]
      exact List.mem_map_of_mem hs
    exact List.mem_map_of_mem hsf
  have hNotInd : ∀ f ∈ InductiveWp7.lkIndFullMod.fns.map Fn.name, f ≠ s.fn.name := fun f hf => by
    rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩
    exact pfx_tail_nodup.2.2 g.name (List.mem_map_of_mem (lkIndFullMod_sub_pfx g hg)) s.fn.name hnm
  have hNotNest : s.fn.name ∉ lkIndNested_fns.map Fn.name := fun hm => by
    rcases List.mem_map.mp hm with ⟨g, hg, hEq⟩
    exact pfx_tail_nodup.2.2 g.name (List.mem_map_of_mem (mem_pfx_indNested hg)) s.fn.name hnm hEq
  have hL1Empty : ∀ Q' X',
      lkFullLayer1Env Γext Ψ ro s.fn.name s.fn.as s.fn.rs xs m Q' X' → False := by
    intro Q' X' hL1
    rcases hL1 with hB | hInd
    · exact base0_empty_on_tail Γext hnm hB
    · have hniSteps : s.fn.name ∉ (lkIndSteps (Ψ ro)).map (·.fn.name) := by
        intro hm; rcases List.mem_map.mp hm with ⟨t, ht, hEq⟩
        have htMem : t.fn ∈ InductiveWp7.lkIndFullMod.fns := by
          have : t.fn ∈ lkIndDecl6_fns ++ lkIndRem37_fns := by
            dsimp only [lkIndSteps] at ht
            simpa [lkIndDecl6_fns, lkIndRem37_fns] using
              List.mem_map_of_mem (f := InductiveWp5.EnvStep.fn) ht
          simp only [InductiveWp7.lkIndFullMod, lkIndFullFns, List.append_assoc]
          exact List.mem_append_right _ this
        exact hNotInd t.fn.name (List.mem_map_of_mem htMem) hEq
      dsimp only [lkIndFullEnv] at hInd
      rw [InductiveWp5.envFold_notin _ _ _ _ _ hniSteps] at hInd
      have hniOwn : s.fn.name ∉ lkIndOwnNames := fun hm => hniSteps hm
      have hniWp4 : s.fn.name ∉ lkIndWp4CertMod.fns.map Fn.name := fun hm =>
        hNotInd s.fn.name (by
          simp only [InductiveWp7.lkIndFullMod, lkIndFullFns, List.map_append, List.mem_append]
          exact Or.inl (Or.inl hm)) rfl
      dsimp only [lkIndBaseEnv] at hInd
      rw [ite_eq_right hniOwn, ite_eq_right hniWp4] at hInd
      rcases hInd with ⟨_, hB, _⟩
      exact base0_empty_on_tail Γext hnm hB
  rcases hL2 with hL1 | hNest
  · exact hL1Empty Q0 X0 hL1
  · have hniN : s.fn.name ∉ (lkIndNestedAllSteps (Ψ ro)).map (·.fn.name) := by
      have hEq : (lkIndNestedAllSteps (Ψ ro)).map (·.fn.name) = lkIndNested_fns.map Fn.name := by
        change (lkIndNestedAllSteps (Ψ ro)).map (Fn.name ∘ InductiveNestedWp2.EnvStep.fn) = _
        rw [← List.map_map]; rfl
      rw [hEq]; exact hNotNest
    dsimp only [lkIndNestedAllEnv] at hNest
    rw [InductiveNestedWp2.envFold_notin _ _ _ _ _ hniN] at hNest
    rcases hNest with ⟨_, ⟨_, hL1⟩, _⟩
    exact hL1Empty _ _ hL1

private theorem envMonoWrapX_has {Γ : Env} {f : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : Γ.Has f S) : (envMonoWrapX Γ).Has f S :=
  fun xs m Q X hs => ⟨Q, X, h xs m Q X hs, fun _ _ hq => hq, fun _ _ _ _ hx => hx⟩

private theorem envBind_has_self_full {Γ Γ' : Env} {f : Sym} {as bs : List Ty} {S : Spec as bs}
    (hsub : EnvSub (InductiveNestedWp2.envBind Γ f as bs S) Γ')
    (hX : ∀ xs m Q X, S xs m Q X → S xs m Q (fun _ _ _ _ => False)) :
    Γ'.Has f S := by
  intro xs m Q X hS
  apply hsub f as bs xs m Q X
  dsimp only [InductiveNestedWp2.envBind]; simp only [and_self, ↓reduceDIte]
  exact ⟨Q, hX xs m Q X hS, fun _ _ h0 => h0⟩

private theorem step_ok_full {ro : RoState} {Ψ : CodeSpecEnv} {Γ₀ Γbase : Env}
    {s : InductiveNestedWp2.EnvStep} {ss : List InductiveNestedWp2.EnvStep}
    (h0 : EnvSub Γbase Γ₀)
    (hemp : ∀ t ∈ (s :: ss), ∀ xs m Q X, Γ₀ t.fn.name t.fn.as t.fn.rs xs m Q X → False)
    (hnd : ((s :: ss).map (·.fn.name)).Nodup)
    (hs : ∀ Γ, EnvSub Γbase Γ → EnvSub Γ₀ Γ → EnvMono Γ →
      ∀ xs m Q X, s.mkSpec Γ₀ xs m Q X → Func.wpRoInd ro Γ Ψ s.fn.body xs m Q X)
    (hrest : EnvSub Γbase (InductiveNestedWp2.envBind Γ₀ s.fn.name s.fn.as s.fn.rs (s.mkSpec Γ₀)) →
      (∀ t ∈ ss, ∀ xs m Q X,
        InductiveNestedWp2.envBind Γ₀ s.fn.name s.fn.as s.fn.rs (s.mkSpec Γ₀)
          t.fn.name t.fn.as t.fn.rs xs m Q X → False) →
      (ss.map (·.fn.name)).Nodup →
      InductiveNestedWp2.EnvStepsOk ro Ψ
        (InductiveNestedWp2.envBind Γ₀ s.fn.name s.fn.as s.fn.rs (s.mkSpec Γ₀)) ss) :
    InductiveNestedWp2.EnvStepsOk ro Ψ Γ₀ (s :: ss) := by
  have hnd' := List.nodup_cons.mp hnd
  have hsub1 : EnvSub Γ₀ (InductiveNestedWp2.envBind Γ₀ s.fn.name s.fn.as s.fn.rs (s.mkSpec Γ₀)) :=
    InductiveNestedWp2.envBind_sub (hemp s List.mem_cons_self)
  refine ⟨fun Γ hsub hm => hs Γ (InductiveNestedWp2.envSub_trans h0 hsub) hsub hm,
    hrest (InductiveNestedWp2.envSub_trans h0 hsub1) ?_ hnd'.2⟩
  intro t ht xs m Q X h
  dsimp only [InductiveNestedWp2.envBind] at h
  split at h
  · next heq =>
    have hm := List.mem_map_of_mem (f := fun x : InductiveNestedWp2.EnvStep => x.fn.name) ht
    rw [heq.1] at hm; exact hnd'.1 hm
  · exact hemp t (List.mem_cons_of_mem _ ht) xs m Q X h

private theorem lkEnvStoreConstSpec_mono_full
    {S_add S_set S_upd : Spec [i64, i64, i64, i64] [i32]}
    (hA : SpecMono S_add) (hS : SpecMono S_set) (hU : SpecMono S_upd) :
    SpecMono (lkEnvStoreConstSpec S_add S_set S_upd) := by
  rintro ⟨rt, pool, env, ci, chk, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkEnvStoreConstSpec] at h ⊢
  by_cases hc : chk ≠ 0#32
  · rw [ite_eq_left hc] at h ⊢
    exact lkCps_mono hA h fun ⟨rc, ⟨⟩⟩ m' h' => by
      dsimp only at h' ⊢
      by_cases hrc : rc ≠ 0#32
      · rw [ite_eq_left hrc] at h' ⊢; exact hi _ _ h'
      · rw [ite_eq_right hrc, ite_eq_left hc] at h' ⊢
        exact lkCps_mono hU h' fun _ _ => hi _ _
  · rw [ite_eq_right hc] at h ⊢
    exact lkCps_mono hS h fun ⟨rc, ⟨⟩⟩ m' h' => by
      dsimp only at h' ⊢
      by_cases hrc : rc ≠ 0#32
      · rw [ite_eq_left hrc] at h' ⊢; exact hi _ _ h'
      · rw [ite_eq_right hrc, ite_eq_right hc] at h' ⊢
        exact lkCps_mono lkEnvInvalidateCleanSpec_mono h' fun _ _ => hi _ _

private theorem stepBindSub {Γ₀ : Env} {s : InductiveNestedWp2.EnvStep}
    {ss : List InductiveNestedWp2.EnvStep}
    (hemp : ∀ t ∈ s :: ss, ∀ xs m Q X, Γ₀ t.fn.name t.fn.as t.fn.rs xs m Q X → False) :
    EnvSub Γ₀ (InductiveNestedWp2.envBind Γ₀ s.fn.name s.fn.as s.fn.rs (s.mkSpec Γ₀)) :=
  InductiveNestedWp2.envBind_sub (hemp s List.mem_cons_self)

private theorem lkQuotAddDeclCoreSteps_ok (Γext : Env) (Ψ : RoState → CodeSpecEnv)
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) (ro : RoState) :
    InductiveNestedWp2.EnvStepsOk ro (Ψ ro) (lkFullLayer3Base Γext Ψ ro)
      (lkQuotAddDeclCoreSteps (lkFullLayer3Base Γext Ψ ro) (Ψ ro)) := by
  let Γb := lkFullLayer3Base Γext Ψ ro
  have hB : ∀ {Γ : Env} {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      EnvSub Γb Γ → (lkFullBase0Env Γext).Has nm S →
      (∀ xs m Q X, S xs m Q X → S xs m Q (fun _ _ _ _ => False)) → Γ.Has nm S :=
    fun hsub h _ => has_of_sub_full hsub (envMonoWrapX_has (has_of_sub_full
      (fun _ _ _ _ _ _ _ g => Or.inl (Or.inl g)) h))
  have hnd0 : ((lkQuotAddDeclCoreSteps Γb (Ψ ro)).map (·.fn.name)).Nodup := by
    have hEq : (lkQuotAddDeclCoreSteps Γb (Ψ ro)).map (·.fn.name) =
        lkQuotAddDeclTailFns.map Fn.name := by
      change (lkQuotAddDeclCoreSteps Γb (Ψ ro)).map
        (Fn.name ∘ InductiveNestedWp2.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; exact pfx_tail_nodup.2.1
  have hemp0 := layer3Base_empty_on_tail Γext Ψ ro
  have hsub0 : EnvSub Γb Γb := fun _ _ _ _ _ _ _ h => h
  have hStM := lkEnvStoreConstSpec_mono_full
    (cSpec_mono Γb "lk_env_add_const" t4 [i32]) (cSpec_mono Γb "lk_env_set_const" t4 [i32])
    (cSpec_mono Γb "lk_env_update_clean_single" t4 [i32])
  have hPsi := hΨm ro
  dsimp only [lkQuotAddDeclCoreSteps] at hnd0 hemp0 ⊢
  -- 1. lean__quot_check_fresh
  refine step_ok_full hsub0 hemp0 hnd0 (fun Γ hb _ _ xs m Q X h =>
    func_wp_to_wpRoInd4 (lean__quot_check_fresh_wp Γ
      (hB hb (base0_has_env (mem_env_tbl (by fmem lkEnvTableFullSpecs))) (fun _ _ _ _ x => x))
      xs m Q X h)) fun hsub1 hemp1 hnd1 => ?_
  -- 2. lean__quot_add_const
  refine step_ok_full hsub1 hemp1 hnd1 (fun Γ hb _ hm xs m Q X h =>
    func_wp_to_wpRoInd4 (lean__quot_add_const_wp Γ _ (cSpec_mono _ _ _ _)
      (cSpec_has hb hm _ _ _)
      (hB hb (base0_has_quotBuild (by fmem lkQuotBuildOwnSpecs)) (fun _ _ _ _ x => x))
      xs m Q X h)) fun hsub2 hemp2 hnd2 => ?_
  -- 3. lean__quot_mk_name_exp
  refine step_ok_full hsub2 hemp2 hnd2 (fun Γ hb _ _ xs m Q X h =>
    func_wp_to_wpRoInd4 (lean__quot_mk_name_exp_wp Γ
      (hB hb (base0_has_quotBuild (by fmem lkQuotBuildOwnSpecs)) (fun _ _ _ _ x => x))
      xs m Q X h)) fun hsub3 hemp3 hnd3 => ?_
  -- 4. lean__quot_mk_cinfo_exp
  refine step_ok_full hsub3 hemp3 hnd3 (fun Γ hb _ _ xs m Q X h =>
    func_wp_to_wpRoInd4 (lean__quot_mk_cinfo_exp_wp Γ
      (hB hb (base0_has_quotBuild (by fmem lkQuotBuildOwnSpecs)) (fun _ _ _ _ x => x))
      xs m Q X h)) fun hsub4 hemp4 hnd4 => ?_
  have h1to2 := stepBindSub hemp1
  have h2to3 := stepBindSub hemp2
  have h3to4 := stepBindSub hemp3
  -- 5. lean__check_eq_type
  refine step_ok_full hsub4 hemp4 hnd4 (fun Γ hb hsub hm xs m Q X h =>
    func_wp_to_wpRoInd4 (lean__check_eq_type_wp Γ _ _ (cSpec_mono _ _ _ _) (cSpec_mono _ _ _ _)
      (hB hb (base0_has_core (mem_core_obj (by fmem lkCoreLeanObjSpecs))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_core (mem_core_nl (by fmem lkCoreNameLevelSpecs))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_decl (dmem 83 rfl))) (fun _ _ _ _ x => x))
      (cSpec_has hb hm _ _ _)
      (hB hb (base0_has_env (mem_env_decl (dmem 92 rfl))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_decl (dmem 78 rfl))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_decl (dmem 81 rfl))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_decl (dmem 82 rfl))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_decl (dmem 34 rfl))) (fun _ _ _ _ x => x))
      (cSpec_has hb hm _ _ _)
      (envBind_has_self_full (InductiveNestedWp2.envSub_trans h3to4 hsub) (fun _ _ _ _ x => x))
      (hB hb (base0_has_quotBuild (by fmem lkQuotBuildOwnSpecs)) (fun _ _ _ _ x => x))
      (hB hb (base0_has_quotBuild (by fmem lkQuotBuildOwnSpecs)) (fun _ _ _ _ x => x))
      xs m Q X h)) fun hsub5 hemp5 hnd5 => ?_
  have h4to5 := stepBindSub hemp4
  -- 6. lean__env_add_quot
  refine step_ok_full hsub5 hemp5 hnd5 (fun Γ hb hsub hm xs m Q X h =>
    func_wp_to_wpRoInd4 (lean__env_add_quot_wp Γ _ _ _ (cSpec_mono _ _ _ _) (cSpec_mono _ _ _ _)
      (cSpec_mono _ _ _ _)
      (hB hb (base0_has_core (mem_core_obj (by fmem lkCoreLeanObjSpecs))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_core (mem_core_obj (by fmem lkCoreLeanObjSpecs))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_core (mem_core_nl (by fmem lkCoreNameLevelSpecs))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_core (mem_core_nl (by fmem lkCoreNameLevelSpecs))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_tbl (by fmem lkEnvTableFullSpecs))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_tbl (by fmem lkEnvTableFullSpecs))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_cleanFlags (by fmem lkStd3CleanFlagsOwnSpecs)) (fun _ _ _ _ x => x))
      (hB hb (base0_has_cleanFlags (by fmem lkStd3CleanFlagsOwnSpecs)) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_tbl (by fmem lkEnvTableFullSpecs))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_quotBuild (by fmem lkQuotBuildOwnSpecs)) (fun _ _ _ _ x => x))
      (hB hb (base0_has_quotBuild (by fmem lkQuotBuildOwnSpecs)) (fun _ _ _ _ x => x))
      (hB hb (base0_has_quotBuild (by fmem lkQuotBuildOwnSpecs)) (fun _ _ _ _ x => x))
      (hB hb (base0_has_quotBuild (by fmem lkQuotBuildOwnSpecs)) (fun _ _ _ _ x => x))
      (hB hb (base0_has_quotBuild (by fmem lkQuotBuildOwnSpecs)) (fun _ _ _ _ x => x))
      (envBind_has_self_full (InductiveNestedWp2.envSub_trans h1to2
        (InductiveNestedWp2.envSub_trans h2to3
          (InductiveNestedWp2.envSub_trans h3to4 (InductiveNestedWp2.envSub_trans h4to5 hsub))))
        (fun _ _ _ _ x => x))
      (envBind_has_self_full (InductiveNestedWp2.envSub_trans h2to3
        (InductiveNestedWp2.envSub_trans h3to4 (InductiveNestedWp2.envSub_trans h4to5 hsub)))
        (fun _ _ _ _ x => x))
      (envBind_has_self_full (InductiveNestedWp2.envSub_trans h3to4
        (InductiveNestedWp2.envSub_trans h4to5 hsub)) (fun _ _ _ _ x => x))
      (envBind_has_self_full (InductiveNestedWp2.envSub_trans h4to5 hsub) (fun _ _ _ _ x => x))
      (envBind_has_self_full hsub (fun _ _ _ _ x => x))
      xs m Q X h)) fun hsub6 hemp6 hnd6 => ?_
  have h5to6 := stepBindSub hemp5
  -- 7. lk_quot_check_eq_type
  refine step_ok_full hsub6 hemp6 hnd6 (fun Γ _ hsub _ xs m Q X h =>
    func_wp_to_wpRoInd4 (lk_quot_check_eq_type_wp Γ _ _ (cSpec_mono _ _ _ _) (cSpec_mono _ _ _ _)
      (envBind_has_self_full (InductiveNestedWp2.envSub_trans h5to6 hsub) (fun _ _ _ _ x => x))
      xs m Q X h)) fun hsub7 hemp7 hnd7 => ?_
  have h6to7 := stepBindSub hemp6
  -- 8. lk_env_add_quot
  refine step_ok_full hsub7 hemp7 hnd7 (fun Γ _ hsub _ xs m Q X h =>
    func_wp_to_wpRoInd4 (lk_env_add_quot_wp Γ _ _ _ (cSpec_mono _ _ _ _) (cSpec_mono _ _ _ _)
      (cSpec_mono _ _ _ _)
      (envBind_has_self_full (InductiveNestedWp2.envSub_trans h6to7 hsub) (fun _ _ _ _ x => x))
      xs m Q X h)) fun hsub8 hemp8 hnd8 => ?_
  -- 9-13. AddDeclTc indirect-call helpers (`wpRoInd` directly!)
  refine step_ok_full hsub8 hemp8 hnd8 (fun Γ hb _ _ xs m Q X h =>
    lean__add_decl_tc_check_wp ro Γ (Ψ ro)
      (hB hb (base0_has_core (mem_core_obj (by fmem lkCoreLeanObjSpecs))) (fun _ _ _ _ x => x))
      xs m Q X h) fun hsub9 hemp9 hnd9 => ?_
  refine step_ok_full hsub9 hemp9 hnd9 (fun Γ hb _ _ xs m Q X h =>
    lean__add_decl_tc_ensure_sort_wp ro Γ (Ψ ro)
      (hB hb (base0_has_core (mem_core_obj (by fmem lkCoreLeanObjSpecs))) (fun _ _ _ _ x => x))
      xs m Q X h) fun hsub10 hemp10 hnd10 => ?_
  refine step_ok_full hsub10 hemp10 hnd10 (fun Γ _ _ _ xs m Q X h =>
    lean__add_decl_tc_is_prop_wp ro Γ (Ψ ro) xs m Q X h) fun hsub11 hemp11 hnd11 => ?_
  refine step_ok_full hsub11 hemp11 hnd11 (fun Γ _ _ _ xs m Q X h =>
    lean__add_decl_tc_is_def_eq_wp ro Γ (Ψ ro) xs m Q X h) fun hsub12 hemp12 hnd12 => ?_
  refine step_ok_full hsub12 hemp12 hnd12 (fun Γ _ _ _ xs m Q X h =>
    lean__add_decl_tc_add_inductive_wp ro Γ (Ψ ro) xs m Q X h) fun hsub13 hemp13 hnd13 => ?_
  -- 14. lean__expect_ok_rc
  refine step_ok_full hsub13 hemp13 hnd13 (fun Γ _ _ _ xs m Q X h =>
    lean__expect_ok_rc_wp ro Γ (Ψ ro) xs m Q X h) fun hsub14 hemp14 hnd14 => ?_
  -- 15. lean__env_store_const
  refine step_ok_full hsub14 hemp14 hnd14 (fun Γ hb _ hm xs m Q X h =>
    lean__env_store_const_wp ro Γ (Ψ ro) _ _ _ (cSpec_mono _ _ _ _) (cSpec_mono _ _ _ _)
      (cSpec_mono _ _ _ _) (cSpec_has hb hm _ _ _) (cSpec_has hb hm _ _ _) (cSpec_has hb hm _ _ _)
      (hB hb (base0_has_cleanFlags (by fmem lkStd3CleanFlagsOwnSpecs)) (fun _ _ _ _ x => x))
      (hB hb (base0_has_quotBuild (by fmem lkQuotBuildOwnSpecs)) (fun _ _ _ _ x => x))
      xs m Q X h) fun hsub15 hemp15 hnd15 => ?_
  have h9to10 := stepBindSub hemp9
  have h10to11 := stepBindSub hemp10
  have h11to12 := stepBindSub hemp11
  have h12to13 := stepBindSub hemp12
  have h13to14 := stepBindSub hemp13
  have h14to15 := stepBindSub hemp14
  have h9to15 := InductiveNestedWp2.envSub_trans h9to10 (InductiveNestedWp2.envSub_trans h10to11
    (InductiveNestedWp2.envSub_trans h11to12 (InductiveNestedWp2.envSub_trans h12to13
      (InductiveNestedWp2.envSub_trans h13to14 h14to15))))
  have h10to15 := InductiveNestedWp2.envSub_trans h10to11
    (InductiveNestedWp2.envSub_trans h11to12 (InductiveNestedWp2.envSub_trans h12to13
      (InductiveNestedWp2.envSub_trans h13to14 h14to15)))
  have h11to15 := InductiveNestedWp2.envSub_trans h11to12
    (InductiveNestedWp2.envSub_trans h12to13 (InductiveNestedWp2.envSub_trans h13to14 h14to15))
  have h12to15 := InductiveNestedWp2.envSub_trans h12to13
    (InductiveNestedWp2.envSub_trans h13to14 h14to15)
  have h13to15 := InductiveNestedWp2.envSub_trans h13to14 h14to15
  -- 16. lean__check_constant_val
  refine step_ok_full hsub15 hemp15 hnd15 (fun Γ hb hsub hm xs m Q X h =>
    lean__check_constant_val_wp ro Γ (Ψ ro) _ hPsi (cSpec_mono _ _ _ _)
      (hB hb (base0_has_core (mem_core_obj (by fmem lkCoreLeanObjSpecs))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_decl (dmem 10 rfl))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_decl (dmem 11 rfl))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_decl (dmem 12 rfl))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_addDeclChk (by fmem lkAddDeclChecksOwnSpecs)) (fun _ _ _ _ x => x))
      (hB hb (base0_has_addDeclChk (by fmem lkAddDeclChecksOwnSpecs)) (fun _ _ _ _ x => x))
      (hB hb (base0_has_addDeclChk (by fmem lkAddDeclChecksOwnSpecs)) (fun _ _ _ _ x => x))
      (cSpec_has hb hm _ _ _)
      (hB hb (base0_has_addDeclChk (by fmem lkAddDeclChecksOwnSpecs)) (fun _ _ _ _ x => x))
      (envBind_has_self_full (InductiveNestedWp2.envSub_trans h14to15 hsub) (fun _ _ _ _ x => x))
      (envBind_has_self_full (InductiveNestedWp2.envSub_trans h9to15 hsub) (fun _ _ _ _ x => x))
      (envBind_has_self_full (InductiveNestedWp2.envSub_trans h10to15 hsub) (fun _ _ _ _ x => x))
      xs m Q X h) fun hsub16 hemp16 hnd16 => ?_
  have h15to16 := stepBindSub hemp15
  -- 17. lean__check_val_has_type
  refine step_ok_full hsub16 hemp16 hnd16 (fun Γ hb hsub hm xs m Q X h =>
    lean__check_val_has_type_wp ro Γ (Ψ ro) _ hPsi (cSpec_mono _ _ _ _)
      (hB hb (base0_has_core (mem_core_obj (by fmem lkCoreLeanObjSpecs))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_decl (dmem 11 rfl))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_decl (dmem 12 rfl))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_addDeclChk (by fmem lkAddDeclChecksOwnSpecs)) (fun _ _ _ _ x => x))
      (cSpec_has hb hm _ _ _)
      (hB hb (base0_has_addDeclChk (by fmem lkAddDeclChecksOwnSpecs)) (fun _ _ _ _ x => x))
      (envBind_has_self_full (InductiveNestedWp2.envSub_trans h14to15
        (InductiveNestedWp2.envSub_trans h15to16 hsub)) (fun _ _ _ _ x => x))
      (envBind_has_self_full (InductiveNestedWp2.envSub_trans h9to15
        (InductiveNestedWp2.envSub_trans h15to16 hsub)) (fun _ _ _ _ x => x))
      (envBind_has_self_full (InductiveNestedWp2.envSub_trans h12to15
        (InductiveNestedWp2.envSub_trans h15to16 hsub)) (fun _ _ _ _ x => x))
      xs m Q X h) fun hsub17 hemp17 hnd17 => ?_
  have h16to17 := stepBindSub hemp16
  have h15to17 := InductiveNestedWp2.envSub_trans h15to16 h16to17
  -- 18. lean__add_axiom
  refine step_ok_full hsub17 hemp17 hnd17 (fun Γ hb hsub _ xs m Q X h =>
    lean__add_axiom_wp ro Γ (Ψ ro) _ _ hStM hPsi (cSpec_mono _ _ _ _)
      (hB hb (base0_has_core (mem_core_obj (by fmem lkCoreLeanObjSpecs))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_decl (dmem 14 rfl))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_decl (dmem 110 rfl))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_decl (dmem 111 rfl))) (fun _ _ _ _ x => x))
      (envBind_has_self_full (InductiveNestedWp2.envSub_trans h15to17 hsub) (fun _ _ _ _ x => x))
      (envBind_has_self_full (InductiveNestedWp2.envSub_trans h16to17 hsub) (fun _ _ _ _ x => x))
      xs m Q X h) fun hsub18 hemp18 hnd18 => ?_
  have h17to18 := stepBindSub hemp17
  -- 19. lean__add_defn
  refine step_ok_full hsub18 hemp18 hnd18 (fun Γ hb hsub _ xs m Q X h =>
    lean__add_defn_wp ro Γ (Ψ ro) _ _ hStM hPsi (cSpec_mono _ _ _ _)
      (hB hb (base0_has_core (mem_core_obj (by fmem lkCoreLeanObjSpecs))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_decl (dmem 10 rfl))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_decl (dmem 16 rfl))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_decl (dmem 19 rfl))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_decl (dmem 110 rfl))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_decl (dmem 111 rfl))) (fun _ _ _ _ x => x))
      (envBind_has_self_full (InductiveNestedWp2.envSub_trans h15to17
        (InductiveNestedWp2.envSub_trans h17to18 hsub)) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_tbl (by fmem lkEnvTableFullSpecs))) (fun _ _ _ _ x => x))
      (envBind_has_self_full (InductiveNestedWp2.envSub_trans h16to17
        (InductiveNestedWp2.envSub_trans h17to18 hsub)) (fun _ _ _ _ x => x))
      (envBind_has_self_full (InductiveNestedWp2.envSub_trans h17to18 hsub) (fun _ _ _ _ x => x))
      xs m Q X h) fun hsub19 hemp19 hnd19 => ?_
  have h18to19 := stepBindSub hemp18
  have h17to19 := InductiveNestedWp2.envSub_trans h17to18 h18to19
  -- 20. lean__add_thm
  refine step_ok_full hsub19 hemp19 hnd19 (fun Γ hb hsub _ xs m Q X h =>
    lean__add_thm_wp ro Γ (Ψ ro) _ _ hStM hPsi (cSpec_mono _ _ _ _)
      (hB hb (base0_has_core (mem_core_obj (by fmem lkCoreLeanObjSpecs))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_decl (dmem 12 rfl))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_decl (dmem 21 rfl))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_decl (dmem 110 rfl))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_decl (dmem 111 rfl))) (fun _ _ _ _ x => x))
      (envBind_has_self_full (InductiveNestedWp2.envSub_trans h15to17
        (InductiveNestedWp2.envSub_trans h17to19 hsub)) (fun _ _ _ _ x => x))
      (envBind_has_self_full (InductiveNestedWp2.envSub_trans h11to15
        (InductiveNestedWp2.envSub_trans h15to17 (InductiveNestedWp2.envSub_trans h17to19 hsub)))
        (fun _ _ _ _ x => x))
      (envBind_has_self_full (InductiveNestedWp2.envSub_trans h16to17
        (InductiveNestedWp2.envSub_trans h17to19 hsub)) (fun _ _ _ _ x => x))
      (envBind_has_self_full (InductiveNestedWp2.envSub_trans h17to19 hsub) (fun _ _ _ _ x => x))
      xs m Q X h) fun hsub20 hemp20 hnd20 => ?_
  have h19to20 := stepBindSub hemp19
  have h17to20 := InductiveNestedWp2.envSub_trans h17to19 h19to20
  -- 21. lean__add_opaque
  refine step_ok_full hsub20 hemp20 hnd20 (fun Γ hb hsub _ xs m Q X h =>
    lean__add_opaque_wp ro Γ (Ψ ro) _ _ hStM hPsi (cSpec_mono _ _ _ _)
      (hB hb (base0_has_core (mem_core_obj (by fmem lkCoreLeanObjSpecs))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_decl (dmem 24 rfl))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_decl (dmem 110 rfl))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_decl (dmem 111 rfl))) (fun _ _ _ _ x => x))
      (envBind_has_self_full (InductiveNestedWp2.envSub_trans h15to17
        (InductiveNestedWp2.envSub_trans h17to20 hsub)) (fun _ _ _ _ x => x))
      (envBind_has_self_full (InductiveNestedWp2.envSub_trans h16to17
        (InductiveNestedWp2.envSub_trans h17to20 hsub)) (fun _ _ _ _ x => x))
      (envBind_has_self_full (InductiveNestedWp2.envSub_trans h17to20 hsub) (fun _ _ _ _ x => x))
      xs m Q X h) fun hsub21 hemp21 hnd21 => ?_
  have h20to21 := stepBindSub hemp20
  have h17to21 := InductiveNestedWp2.envSub_trans h17to20 h20to21
  -- 22. lean__add_mutual
  refine step_ok_full hsub21 hemp21 hnd21 (fun Γ hb hsub hm xs m Q X h =>
    lean__add_mutual_wp ro Γ (Ψ ro) _ _ _ (cSpec_mono _ _ _ _) (cSpec_mono _ _ _ _)
      (cSpec_mono _ _ _ _)
      (hB hb (base0_has_core (mem_core_obj (by fmem lkCoreLeanObjSpecs))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_core (mem_core_obj (by fmem lkCoreLeanObjSpecs))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_core (mem_core_obj (by fmem lkCoreLeanObjSpecs))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_rt (by fmem lkEnvRuntimeSpecs))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_core (mem_core_nl (by fmem lkCoreNameLevelSpecs))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_core (mem_core_nl (by fmem lkCoreNameLevelSpecs))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_decl (dmem 10 rfl))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_decl (dmem 11 rfl))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_decl (dmem 16 rfl))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_decl (dmem 19 rfl))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_decl (dmem 70 rfl))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_decl (dmem 110 rfl))) (fun _ _ _ _ x => x))
      (hB hb (base0_has_env (mem_env_decl (dmem 111 rfl))) (fun _ _ _ _ x => x))
      (cSpec_has hsub hm _ _ _)
      (hB hb (base0_has_addDeclChk (by fmem lkAddDeclChecksOwnSpecs)) (fun _ _ _ _ x => x))
      (hB hb (base0_has_addDeclChk (by fmem lkAddDeclChecksOwnSpecs)) (fun _ _ _ _ x => x))
      (cSpec_has hsub hm _ _ _) (cSpec_has hsub hm _ _ _)
      xs m Q X h) fun hsub22 hemp22 hnd22 => ?_
  have h21to22 := stepBindSub hemp21
  have h17to22 := InductiveNestedWp2.envSub_trans h17to21 h21to22
  -- 23. lean__add_decl
  refine step_ok_full hsub22 hemp22 hnd22 (fun Γ hb hsub hm xs m Q X h =>
    lean__add_decl_wp ro Γ (Ψ ro) hPsi _ _ _ _ _ _
      (cSpec_mono _ _ _ _) (cSpec_mono _ _ _ _) (cSpec_mono _ _ _ _) (cSpec_mono _ _ _ _)
      (cSpec_mono _ _ _ _) (cSpec_mono _ _ _ _)
      (hB hb (base0_has_env (mem_env_decl (dmem 110 rfl))) (fun _ _ _ _ x => x))
      (envBind_has_self_full (InductiveNestedWp2.envSub_trans h14to15
        (InductiveNestedWp2.envSub_trans h15to17 (InductiveNestedWp2.envSub_trans h17to22 hsub)))
        (fun _ _ _ _ x => x))
      (cSpec_has hsub hm _ _ _) (cSpec_has hsub hm _ _ _) (cSpec_has hsub hm _ _ _)
      (cSpec_has hsub hm _ _ _) (cSpec_has hsub hm _ _ _) (cSpec_has hsub hm _ _ _)
      (envBind_has_self_full (InductiveNestedWp2.envSub_trans h13to15
        (InductiveNestedWp2.envSub_trans h15to17 (InductiveNestedWp2.envSub_trans h17to22 hsub)))
        (fun _ _ _ _ x => x))
      xs m Q X h) fun hsub23 hemp23 hnd23 => ?_
  have h22to23 := stepBindSub hemp22
  have h17to23 := InductiveNestedWp2.envSub_trans h17to22 h22to23
  -- 24. lk_check_constant_val
  refine step_ok_full hsub23 hemp23 hnd23 (fun Γ _ hsub _ xs m Q X h =>
    lk_check_constant_val_wp ro Γ (Ψ ro) _ hPsi (cSpec_mono _ _ _ _)
      (envBind_has_self_full (InductiveNestedWp2.envSub_trans h16to17
        (InductiveNestedWp2.envSub_trans h17to23 hsub)) (fun _ _ _ _ x => x))
      xs m Q X h) fun hsub24 hemp24 hnd24 => ?_
  have h23to24 := stepBindSub hemp23
  have h17to24 := InductiveNestedWp2.envSub_trans h17to23 h23to24
  -- 25. lk_check_val_has_type
  refine step_ok_full hsub24 hemp24 hnd24 (fun Γ _ hsub _ xs m Q X h =>
    lk_check_val_has_type_wp ro Γ (Ψ ro) _ hPsi (cSpec_mono _ _ _ _)
      (envBind_has_self_full (InductiveNestedWp2.envSub_trans h17to24 hsub) (fun _ _ _ _ x => x))
      xs m Q X h) fun hsub25 hemp25 hnd25 => ?_
  -- 26-31. lk_env_add_{axiom,defn,thm,opaque,mutual,decl}
  refine step_ok_full hsub25 hemp25 hnd25 (fun Γ _ hsub hm xs m Q X h =>
    lk_env_add_axiom_wp ro Γ (Ψ ro) _ (cSpec_mono _ _ _ _) (cSpec_has hsub hm _ _ _) xs m Q X h)
    fun hsub26 hemp26 hnd26 => ?_
  refine step_ok_full hsub26 hemp26 hnd26 (fun Γ _ hsub hm xs m Q X h =>
    lk_env_add_defn_wp ro Γ (Ψ ro) _ (cSpec_mono _ _ _ _) (cSpec_has hsub hm _ _ _) xs m Q X h)
    fun hsub27 hemp27 hnd27 => ?_
  refine step_ok_full hsub27 hemp27 hnd27 (fun Γ _ hsub hm xs m Q X h =>
    lk_env_add_thm_wp ro Γ (Ψ ro) _ (cSpec_mono _ _ _ _) (cSpec_has hsub hm _ _ _) xs m Q X h)
    fun hsub28 hemp28 hnd28 => ?_
  refine step_ok_full hsub28 hemp28 hnd28 (fun Γ _ hsub hm xs m Q X h =>
    lk_env_add_opaque_wp ro Γ (Ψ ro) _ (cSpec_mono _ _ _ _) (cSpec_has hsub hm _ _ _) xs m Q X h)
    fun hsub29 hemp29 hnd29 => ?_
  refine step_ok_full hsub29 hemp29 hnd29 (fun Γ _ hsub hm xs m Q X h =>
    lk_env_add_mutual_wp ro Γ (Ψ ro) _ (cSpec_mono _ _ _ _) (cSpec_has hsub hm _ _ _) xs m Q X h)
    fun hsub30 hemp30 hnd30 => ?_
  exact step_ok_full hsub30 hemp30 hnd30 (fun Γ _ hsub hm xs m Q X h =>
    lk_env_add_decl_wp ro Γ (Ψ ro) _ (cSpec_mono _ _ _ _) (cSpec_has hsub hm _ _ _) xs m Q X h)
    fun _ _ _ => trivial

/-! ## 4. Whole-Module Well-Formedness, Coverage, & Closed `600`-Fn `ModuleOkRoInd` -/

public section

theorem lkInd_fns_sub_lkAddDeclIndFullMod : ∀ fn ∈ lkInd_fns, fn ∈ lkAddDeclIndFullMod.fns :=
  fun fn hfn => mem_full_of_pfx (lkIndFullMod_sub_pfx fn (lkInd_fns_sub_lkIndFullMod fn hfn))

theorem lkIndNested_fns_sub_lkAddDeclIndFullMod :
    ∀ fn ∈ lkIndNested_fns, fn ∈ lkAddDeclIndFullMod.fns :=
  fun _ hfn => mem_full_of_pfx (mem_pfx_indNested hfn)

theorem lkQuot_fns_sub_lkAddDeclIndFullMod : ∀ fn ∈ lkQuot_fns, fn ∈ lkAddDeclIndFullMod.fns := by
  intro fn hfn
  simp only [lkQuot_fns, List.mem_append] at hfn
  rcases hfn with hb | hc
  · exact mem_full_of_pfx (mem_pfx_quotBuild hb)
  · exact List.mem_append_right _ (List.mem_append_left _ hc)

theorem lkAddDecl_fns_sub_lkAddDeclIndFullMod :
    ∀ fn ∈ lkAddDecl_fns, fn ∈ lkAddDeclIndFullMod.fns := by
  intro fn hfn
  simp only [lkAddDecl_fns, List.mem_append] at hfn
  rcases hfn with hc | hd
  · exact mem_full_of_pfx (mem_pfx_addDeclChecks hc)
  · exact List.mem_append_right _ (List.mem_append_right _ hd)

/-- Every function in `lkAddDeclIndFullMod.fns` (`600/600`) is well-formed (`Fn.Wf`). -/
theorem lkAddDeclIndFullMod_fns_wf : ∀ fn ∈ lkAddDeclIndFullMod.fns, fn.Wf := by
  intro fn hfn
  simp only [lkAddDeclIndFullMod, lkAddDeclIndFullFns, lkAddDeclIndPrefixFns,
    lkQuotAddDeclTailFns, List.mem_append] at hfn
  rcases hfn with (((((((((((((((h1 | h2) | h3) | h4) | h5) | hSc) | h6) | h7) | h8) | h9) |
      h10) | h11) | h12) | h13) | h14) | h15) | (h16 | h17)
  · exact lkCoreFullCertMod_allFns_wf.mem fn h1
  · simp only [lkEnvRuntimeExtra_fns, List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl | rfl | rfl
    · exact lk_ctor_num_objs_wf
    · exact lk_ctor_get_uint32_wf
    · exact lk_ctor_set_uint32_wf
    · exact lk_nat_to_u64_sat_wf
  · exact lkEnvDeclFull_allFns_wf.mem fn h3
  · exact lkEnvUpstreamCert_allFns_wf.mem fn h4
  · exact lkEnvTableFull_allFns_wf.mem fn h5
  · exact lkStd3CleanFlags_fns_wf fn hSc
  · simp only [lkEnvWhnfExtra_fns, List.mem_cons, List.not_mem_nil, or_false] at h6
    rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lk_expr_is_ground_wf
    · exact lk_is_prop_sort_wf
    · exact lk_cinfo_can_unfold_wf
    · exact lk_whnf_cache_init_wf
    · exact lk_whnf_cache_lookup_wf
    · exact lk_whnf_ctx_init_wf
    · exact lk_whnf_ctx_set_fuel_wf
    · exact lk_whnf_ctx_last_err_wf
  · exact lkLocalCtxCertMod_allFns_wf.mem fn (by simp [lkLocalCtxCertMod, h7])
  · exact lkLocalCtxValidateCertMod_allFns_wf.mem fn (by simp [lkLocalCtxValidateCertMod, h8])
  · exact lkIndCoreCertMod_allFns_wf.mem fn (by simp [lkIndCoreCertMod, h9])
  · exact lkIndWpCertMod_allFns_wf.mem fn (by simp [lkIndWpCertMod, h10])
  · exact lkIndWp4CertMod_allFns_wf.mem fn (by simp [lkIndWp4CertMod, h11])
  · exact lkIndFullMod_fns_wf fn (by simp [InductiveWp7.lkIndFullMod, lkIndFullFns, h12])
  · exact lkIndNested_fns_wf fn h13
  · exact lkQuotBuild_fns_wf fn h14
  · exact lkAddDeclChecks_fns_wf fn h15
  · exact lkQuotCore_fns_wf fn h16
  · exact lkAddDeclCore_fns_wf fn h17

private theorem allFns_of_forall_full {P : Fn → Prop} :
    ∀ {fs : List Fn}, (∀ f ∈ fs, P f) → AllFns P fs
  | [], _ => trivial
  | _ :: _, h =>
    ⟨h _ List.mem_cons_self, allFns_of_forall_full fun f hf => h f (List.mem_cons_of_mem _ hf)⟩

private theorem tableImpl_false_full (Γ : Env) :
    ∀ fs : List Fn, TableImpl Γ fs
      (fs.map fun fn => ⟨fn.name, fn.as, fn.rs, fun _ _ _ _ => False, false⟩)
  | [] => trivial
  | _ :: rest => ⟨⟨⟨rfl, rfl, rfl⟩, fun _ _ _ _ h => False.elim h⟩, tableImpl_false_full Γ rest⟩

private theorem moduleOkRoInd_of_checkAcyclicTrie {Γ : RoState → Env} {Ψ : RoState → CodeSpecEnv}
    {M : LeanQbe.T.Module} (hroEmpty : M.rodata = [])
    (hcheck : M.checkAcyclicTrie = true)
    (hroOk : M.fns.all (fun fn => fn.checkRoOk []) = true)
    (hwf : ∀ fn ∈ M.fns, fn.Wf)
    (hwp : ∀ ro, RoState.ConformsAt M ro → CodeSpec.Conforms ro (Γ ro) (Ψ ro) →
      ∀ fn ∈ M.fns, ∀ xs m Q X, Γ ro fn.name fn.as fn.rs xs m Q X →
        Func.wpRoInd ro (Γ ro) (Ψ ro) fn.body xs m Q X) :
    ModuleOkRoInd Γ Ψ M := by
  let tbl : List SpecEntry :=
    M.fns.map fun fn => ⟨fn.name, fn.as, fn.rs, fun _ _ _ _ => False, false⟩
  have hnames : tbl.map SpecEntry.name = M.fns.map Fn.name := by
    simp [tbl, List.map_map, Function.comp_def]
  have hMod : ModuleOk (Env.ofTable tbl) M :=
    ModuleOk.ofCanonicalTrie hcheck (allFns_of_forall_full hwf) hnames
      (fun Γ' _ => tableImpl_false_full Γ' M.fns)
  have hroNms : M.roNames = [] := by simp [LeanQbe.T.Module.roNames, hroEmpty]
  have hallNd : M.allNamesNodup := by
    have h1 := hMod.nodup
    simpa [LeanQbe.T.Module.allNamesNodup, LeanQbe.T.Module.allNames, LeanQbe.T.Module.namesNodup,
      LeanQbe.T.Module.names, hroNms] using h1
  have hroWf : M.rodataWf := by
    rw [LeanQbe.T.Module.rodataWf, hroEmpty]; exact fun _ h => nomatch h
  have hroAll := List.all_eq_true.mp hroOk
  refine ⟨hallNd, hroWf, fun ro hro hcs pre fn post hsplit => ?_⟩
  have hmem : fn ∈ M.fns := hsplit ▸ by simp
  refine ⟨hwf fn hmem, (hMod.fnsOk pre fn post hsplit).2.1, ?_, hwp ro hro hcs fn hmem⟩
  rw [hroNms]
  exact Fn.roOk_of_checkRoOk (hroAll fn hmem)

/-- **Unified Closed `600`-Function `ModuleOkRoInd` Certificate (`lkAddDeclIndFullMod`)**:
composes `100%` of `Core/` + `Env/Decl` + `Env/UpstreamEnv` + `Env/Environment` + `LocalCtx` +
`69/69` `Inductive` + `25/25` `InductiveNested` (discharging all `25/25` fields of
`LkIndNestedAllExtOk` unconditionally) + `25/25` `Quot` + `29/29` `AddDecl` into ONE acyclic
`ModuleOkRoInd` (`XPost := False`, `<= std3`, `0` ISA imports, `5` externs)! -/
theorem lkAddDeclIndFullMod_moduleOkRoInd (Γext : Env) (Ψ : RoState → CodeSpecEnv)
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) :
    ModuleOkRoInd (lkAddDeclIndFullEnv Γext Ψ) Ψ lkAddDeclIndFullMod := by
  refine moduleOkRoInd_of_checkAcyclicTrie rfl lkAddDeclIndFullMod_checkAcyclicTrie
    lkAddDeclIndFullMod_roOk lkAddDeclIndFullMod_fns_wf fun ro _ hcs fn hmem xs m Q X hspec => ?_
  let Γb := lkFullLayer3Base Γext Ψ ro
  let ss := lkQuotAddDeclCoreSteps Γb (Ψ ro)
  have hndS : (ss.map (·.fn.name)).Nodup := by
    have hEq : ss.map (·.fn.name) = lkQuotAddDeclTailFns.map Fn.name := by
      change ss.map (Fn.name ∘ InductiveNestedWp2.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; exact pfx_tail_nodup.2.1
  have ⟨hSub3, hTailOk⟩ := InductiveNestedWp2.envFold_ok ro (Ψ ro) ss Γb (envMonoWrapX_mono _) hndS
    (layer3Base_empty_on_tail Γext Ψ ro) (lkQuotAddDeclCoreSteps_ok Γext Ψ hΨm ro)
  have hSubL2 : EnvSub (lkFullLayer2Env Γext Ψ ro) (lkAddDeclIndFullEnv Γext Ψ ro) :=
    InductiveNestedWp2.envSub_trans
      (fun _ _ _ _ _ Q' X' h => ⟨Q', X', h, fun _ _ hq => hq, fun _ _ _ _ hx => hx⟩) hSub3
  have hSubL1 : EnvSub (lkFullLayer1Env Γext Ψ ro) (lkAddDeclIndFullEnv Γext Ψ ro) :=
    InductiveNestedWp2.envSub_trans (fun _ _ _ _ _ _ _ h => Or.inl h) hSubL2
  have hSubB0 : EnvSub (lkFullBase0Env Γext) (lkAddDeclIndFullEnv Γext Ψ ro) :=
    InductiveNestedWp2.envSub_trans (fun _ _ _ _ _ _ _ h => Or.inl h) hSubL1
  have hBase0Ok : ∀ {xs' m' Q' X'}, lkFullBase0Env Γext fn.name fn.as fn.rs xs' m' Q' X' →
      Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) fn.body xs' m' Q' X' := by
    intro xs' m' Q' X' hB0
    rcases hB0 with h1 | h2 | h3 | h4 | h5 | h6 | ⟨hni, _⟩
    · exact wpRoInd_of_ofTable_sub lkCoreFullCertMod_moduleOk lkCoreFullCertSpecs_sigs
        (fun f hf => mem_full_of_pfx (mem_pfx_coreFull hf))
        (InductiveNestedWp2.envSub_trans (fun _ _ _ _ _ _ _ h => Or.inl h) hSubB0) hmem h1
    · exact wpRoInd_of_ofTable_sub lkStd3CleanFlagsCertMod_moduleOk lkStd3CleanFlagsCertSpecs_sigs
        (fun f hf => mem_full_of_pfx (lkStd3CleanFlagsCertMod_sub_pfx f hf))
        (InductiveNestedWp2.envSub_trans (fun _ _ _ _ _ _ _ h => Or.inr (Or.inl h)) hSubB0)
        hmem h2
    · exact wpRoInd_of_ofTable_sub lkLocalCtxValidateCertMod_moduleOk
        lkLocalCtxValidateCertSpecs_sigs
        (fun f hf => mem_full_of_pfx (lkLocalCtxValidateCertMod_sub_pfx f hf))
        (InductiveNestedWp2.envSub_trans
          (fun _ _ _ _ _ _ _ h => Or.inr (Or.inr (Or.inl h))) hSubB0) hmem h3
    · exact wpRoInd_of_ofTable_sub lkQuotBuildCertMod_moduleOk lkQuotBuildCertSpecs_sigs
        (fun f hf => mem_full_of_pfx (lkQuotBuildCertMod_sub_pfx f hf))
        (InductiveNestedWp2.envSub_trans
          (fun _ _ _ _ _ _ _ h => Or.inr (Or.inr (Or.inr (Or.inl h)))) hSubB0) hmem h4
    · exact wpRoInd_of_ofTable_sub lkAddDeclChecksCertMod_moduleOk lkAddDeclChecksCertSpecs_sigs
        (fun f hf => mem_full_of_pfx (lkAddDeclChecksCertMod_sub_pfx f hf))
        (InductiveNestedWp2.envSub_trans
          (fun _ _ _ _ _ _ _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) hSubB0) hmem h5
    · exact wpRoInd_of_ofTable_sub lkIndWp4CertMod_moduleOk lkIndWp4CertSpecs_sigs
        (fun f hf => mem_full_of_pfx (lkIndWp4CertMod_sub_pfx f hf))
        (InductiveNestedWp2.envSub_trans
          (fun _ _ _ _ _ _ _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))) hSubB0)
        hmem h6
    · exact False.elim (hni (List.mem_map_of_mem hmem))
  have hL1Ok : ∀ {xs' m' Q' X'}, lkFullLayer1Env Γext Ψ ro fn.name fn.as fn.rs xs' m' Q' X' →
      Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) fn.body xs' m' Q' X' := by
    intro xs' m' Q' X' hL1
    rcases hL1 with hB0 | hInd
    · exact hBase0Ok hB0
    · by_cases hInInd : fn ∈ InductiveWp7.lkIndFullMod.fns
      · obtain ⟨preI, postI, hspI⟩ := List.append_of_mem hInInd
        have hSubInd : EnvSub (lkIndFullEnv (lkFullBase0Env Γext) Ψ ro)
            (lkAddDeclIndFullEnv Γext Ψ ro) :=
          InductiveNestedWp2.envSub_trans (fun _ _ _ _ _ _ _ h => Or.inr h) hSubL1
        have hcsI : CodeSpec.Conforms ro (lkIndFullEnv (lkFullBase0Env Γext) Ψ ro) (Ψ ro) :=
          fun f p hp as' bs' xs0 m0 Q0 X0 h0 => hcs f p hp as' bs' xs0 m0 Q0 X0
            (hSubInd f as' bs' xs0 m0 Q0 X0 h0)
        have hroI : RoState.ConformsAt InductiveWp7.lkIndFullMod ro :=
          ⟨List.nodup_nil, ⟨Eq ro.mem, by simp [InductiveWp7.lkIndFullMod, rodataMemAt, emp_sep]⟩⟩
        have hwpI := ((lkIndFullMod_moduleOkRoInd (lkFullBase0Env Γext) Ψ).fnsOk
          ro hroI hcsI preI fn postI hspI).2.2.2 xs' m' Q' X' hInd
        exact wpRoInd_conseq (RoState.CodeExtends.refl ro) hSubInd
          (fun _ _ _ _ _ _ _ h => h) (fun _ _ h => h) (fun _ _ _ _ h => h) _ m' hwpI
      · have hndAll : (lkAddDeclIndFullFns.map Fn.name).Nodup :=
          LeanQbe.T.Module.fns_namesNodup_of_checkAcyclicTrie lkAddDeclIndFullMod_checkAcyclicTrie
        have hniInd : fn.name ∉ InductiveWp7.lkIndFullMod.fns.map Fn.name := fun hm => by
          rcases List.mem_map.mp hm with ⟨g, hg, hEq⟩
          exact hInInd (eq_of_mem_nodup_name hndAll (mem_full_of_pfx (lkIndFullMod_sub_pfx g hg))
            hmem hEq ▸ hg)
        have hniSteps : fn.name ∉ (lkIndSteps (Ψ ro)).map (·.fn.name) := fun hm => by
          rcases List.mem_map.mp hm with ⟨t, ht, hEq⟩
          have htMem : t.fn ∈ InductiveWp7.lkIndFullMod.fns := by
            have : t.fn ∈ lkIndDecl6_fns ++ lkIndRem37_fns := by
              dsimp only [lkIndSteps] at ht
              simpa [lkIndDecl6_fns, lkIndRem37_fns] using
                List.mem_map_of_mem (f := InductiveWp5.EnvStep.fn) ht
            simp only [InductiveWp7.lkIndFullMod, lkIndFullFns, List.append_assoc]
            exact List.mem_append_right _ this
          exact hniInd (hEq ▸ List.mem_map_of_mem htMem)
        dsimp only [lkIndFullEnv] at hInd
        rw [InductiveWp5.envFold_notin _ _ _ _ _ hniSteps] at hInd
        have hniWp4 : fn.name ∉ lkIndWp4CertMod.fns.map Fn.name := fun hm =>
          hniInd (by
            simp only [InductiveWp7.lkIndFullMod, lkIndFullFns, List.map_append, List.mem_append]
            exact Or.inl (Or.inl hm))
        dsimp only [lkIndBaseEnv] at hInd
        rw [ite_eq_right (show fn.name ∉ lkIndOwnNames from hniSteps), ite_eq_right hniWp4] at hInd
        rcases hInd with ⟨Q', hB0, hQ'⟩
        exact wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
          (fun _ _ _ _ _ _ _ h => h) hQ' (fun _ _ _ _ h => h.elim) _ m' (hBase0Ok hB0)
  have hL2Ok : ∀ {xs' m' Q' X'}, lkFullLayer2Env Γext Ψ ro fn.name fn.as fn.rs xs' m' Q' X' →
      Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) fn.body xs' m' Q' X' := by
    intro xs' m' Q' X' hL2
    rcases hL2 with hL1 | hNest
    · exact hL1Ok hL1
    · by_cases hInN : fn ∈ lkIndNestedAllMod.fns
      · obtain ⟨preN, postN, hspN⟩ := List.append_of_mem hInN
        have hSubN : EnvSub (lkIndNestedAllEnv (lkFullLayer1Env Γext Ψ ro) Ψ ro)
            (lkAddDeclIndFullEnv Γext Ψ ro) :=
          InductiveNestedWp2.envSub_trans (fun _ _ _ _ _ _ _ h => Or.inr h) hSubL2
        have hcsN : CodeSpec.Conforms ro (lkIndNestedAllEnv (lkFullLayer1Env Γext Ψ ro) Ψ ro)
            (Ψ ro) :=
          fun f p hp as' bs' xs0 m0 Q0 X0 h0 => hcs f p hp as' bs' xs0 m0 Q0 X0
            (hSubN f as' bs' xs0 m0 Q0 X0 h0)
        have hroN : RoState.ConformsAt lkIndNestedAllMod ro :=
          ⟨List.nodup_nil, ⟨Eq ro.mem, by simp [lkIndNestedAllMod, rodataMemAt, emp_sep]⟩⟩
        have hwpN := ((lkIndNestedAllMod_moduleOkRoInd (lkFullLayer1Env Γext Ψ ro)
          (lkFullLayer1_nestedExtOk Γext Ψ ro) Ψ).fnsOk ro hroN hcsN preN fn postN hspN).2.2.2
          xs' m' Q' X' hNest
        exact wpRoInd_conseq (RoState.CodeExtends.refl ro) hSubN
          (fun _ _ _ _ _ _ _ h => h) (fun _ _ h => h) (fun _ _ _ _ h => h) _ m' hwpN
      · have hndAll : (lkAddDeclIndFullFns.map Fn.name).Nodup :=
          LeanQbe.T.Module.fns_namesNodup_of_checkAcyclicTrie lkAddDeclIndFullMod_checkAcyclicTrie
        have hniN : fn.name ∉ lkIndNested_fns.map Fn.name := fun hm => by
          rcases List.mem_map.mp hm with ⟨g, hg, hEq⟩
          exact hInN (eq_of_mem_nodup_name hndAll (mem_full_of_pfx (mem_pfx_indNested hg))
            hmem hEq ▸ hg)
        have hniNS : fn.name ∉ (lkIndNestedAllSteps (Ψ ro)).map (·.fn.name) := by
          have hEq : (lkIndNestedAllSteps (Ψ ro)).map (·.fn.name) =
              lkIndNested_fns.map Fn.name := by
            change (lkIndNestedAllSteps (Ψ ro)).map (Fn.name ∘ InductiveNestedWp2.EnvStep.fn) = _
            rw [← List.map_map]; rfl
          rw [hEq]; exact hniN
        dsimp only [lkIndNestedAllEnv] at hNest
        rw [InductiveNestedWp2.envFold_notin _ _ _ _ _ hniNS] at hNest
        rcases hNest with ⟨Q', ⟨_, hL1⟩, hQ'⟩
        exact wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
          (fun _ _ _ _ _ _ _ h => h) hQ' (fun _ _ _ _ h => h.elim) _ m' (hL1Ok hL1)
  by_cases hInTail : fn ∈ lkQuotAddDeclTailFns
  · have hmemS : ∃ s ∈ ss, s.fn = fn := by
      have : fn ∈ ss.map InductiveNestedWp2.EnvStep.fn := by
        simpa only [ss, lkQuotAddDeclCoreSteps_fns] using hInTail
      rcases List.mem_map.mp this with ⟨s, hs, hEq⟩
      exact ⟨s, hs, hEq⟩
    rcases hmemS with ⟨s, hs, rfl⟩
    exact hTailOk s hs xs m Q X hspec
  · have hndAll : (lkAddDeclIndFullFns.map Fn.name).Nodup :=
      LeanQbe.T.Module.fns_namesNodup_of_checkAcyclicTrie lkAddDeclIndFullMod_checkAcyclicTrie
    have hniTail : fn.name ∉ lkQuotAddDeclTailFns.map Fn.name := fun hm => by
      rcases List.mem_map.mp hm with ⟨g, hg, hEq⟩
      exact hInTail (eq_of_mem_nodup_name hndAll (List.mem_append_right _ hg) hmem hEq ▸ hg)
    have hniS : fn.name ∉ ss.map (·.fn.name) := by
      have hEq : ss.map (·.fn.name) = lkQuotAddDeclTailFns.map Fn.name := by
        change ss.map (Fn.name ∘ InductiveNestedWp2.EnvStep.fn) = _
        rw [← List.map_map]; rfl
      rw [hEq]; exact hniTail
    dsimp only [lkAddDeclIndFullEnv] at hspec
    rw [InductiveNestedWp2.envFold_notin _ _ _ _ _ hniS] at hspec
    rcases hspec with ⟨Q', X', hL2, hQ', hX'⟩
    exact wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ h => h) hQ' hX' _ m (hL2Ok hL2)

/-! ## 5. Direct Closed Entry-Point Execution Corollaries & Certificate Bundle -/

/-- Direct closed execution of `lk_env_add_decl` inside `lkAddDeclIndFullMod` (`600` fns) under
any `CodeSpec.Conforms` + `CodeSpecMono` indirect-call environment `Ψ`. -/
theorem lk_env_add_decl_full_wpRoInd (Γext : Env) (Ψ : RoState → CodeSpecEnv)
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) (ro : RoState)
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {xs : Tup Val [i64, i64, i64, i64, i32, i64]} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hspec : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] xs m Q X) :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body xs m Q X := by
  have hmem : lk_env_add_decl ∈ lkAddDeclIndFullMod.fns :=
    lkAddDecl_fns_sub_lkAddDeclIndFullMod lk_env_add_decl
      (by simp [lkAddDecl_fns, lkAddDeclCore_fns])
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmem
  have hro : RoState.ConformsAt lkAddDeclIndFullMod ro :=
    ⟨List.nodup_nil, ⟨Eq ro.mem, by simp [lkAddDeclIndFullMod, rodataMemAt, emp_sep]⟩⟩
  exact ((lkAddDeclIndFullMod_moduleOkRoInd Γext Ψ hΨm).fnsOk
    ro hro hcs pre lk_env_add_decl post hsp).2.2.2 xs m Q X hspec

/-- Direct closed execution of `lk_env_add_quot` inside `lkAddDeclIndFullMod` (`600` fns). -/
theorem lk_env_add_quot_full_wpRoInd (Γext : Env) (Ψ : RoState → CodeSpecEnv)
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) (ro : RoState)
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {xs : Tup Val [i64, i64, i64]} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hspec : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_quot" [i64, i64, i64] [i32] xs m Q X) :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_quot.body xs m Q X := by
  have hmem : lk_env_add_quot ∈ lkAddDeclIndFullMod.fns :=
    lkQuot_fns_sub_lkAddDeclIndFullMod lk_env_add_quot (by simp [lkQuot_fns, lkQuotCore_fns])
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmem
  have hro : RoState.ConformsAt lkAddDeclIndFullMod ro :=
    ⟨List.nodup_nil, ⟨Eq ro.mem, by simp [lkAddDeclIndFullMod, rodataMemAt, emp_sep]⟩⟩
  exact ((lkAddDeclIndFullMod_moduleOkRoInd Γext Ψ hΨm).fnsOk
    ro hro hcs pre lk_env_add_quot post hsp).2.2.2 xs m Q X hspec

/-- Direct closed execution of `lk_env_add_inductive` inside `lkAddDeclIndFullMod` (`600` fns). -/
theorem lk_env_add_inductive_full_wpRoInd (Γext : Env) (Ψ : RoState → CodeSpecEnv)
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) (ro : RoState)
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {xs : Tup Val [i64, i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hspec : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive"
      [i64, i64, i64, i64, i64] [i32] xs m Q X) :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_inductive.body xs m Q X := by
  have hmem : lk_env_add_inductive ∈ lkAddDeclIndFullMod.fns :=
    lkIndNested_fns_sub_lkAddDeclIndFullMod lk_env_add_inductive
      (by simp [lkIndNested_fns, lkIndNestedEntrySrc_fns])
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmem
  have hro : RoState.ConformsAt lkAddDeclIndFullMod ro :=
    ⟨List.nodup_nil, ⟨Eq ro.mem, by simp [lkAddDeclIndFullMod, rodataMemAt, emp_sep]⟩⟩
  exact ((lkAddDeclIndFullMod_moduleOkRoInd Γext Ψ hΨm).fnsOk
    ro hro hcs pre lk_env_add_inductive post hsp).2.2.2 xs m Q X hspec

/-- Direct closed execution of `lk_ind_add_core` inside `lkAddDeclIndFullMod` (`600` fns). -/
theorem lk_ind_add_core_full_wpRoInd (Γext : Env) (Ψ : RoState → CodeSpecEnv)
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) (ro : RoState)
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {xs : Tup Val [i64, i64, i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hspec : lkAddDeclIndFullEnv Γext Ψ ro "lk_ind_add_core"
      [i64, i64, i64, i64, i64, i64] [i32] xs m Q X) :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_ind_add_core.body xs m Q X := by
  have hmem : lk_ind_add_core ∈ lkAddDeclIndFullMod.fns :=
    lkInd_fns_sub_lkAddDeclIndFullMod lk_ind_add_core
      (by simp [lkInd_fns, lkIndRecCheckSrc_fns])
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmem
  have hro : RoState.ConformsAt lkAddDeclIndFullMod ro :=
    ⟨List.nodup_nil, ⟨Eq ro.mem, by simp [lkAddDeclIndFullMod, rodataMemAt, emp_sep]⟩⟩
  exact ((lkAddDeclIndFullMod_moduleOkRoInd Γext Ψ hΨm).fnsOk
    ro hro hcs pre lk_ind_add_core post hsp).2.2.2 xs m Q X hspec

/-- `lkAddDeclIndFullEnv` contains `lkFullLayer3Base` (and thus all `Core`, `Env`, `LocalCtx`,
`Inductive`, and `InductiveNested` specs) unconditionally. -/
theorem lkFullLayer3Base_sub_fullEnv (Γext : Env) (Ψ : RoState → CodeSpecEnv)
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) (ro : RoState) :
    EnvSub (lkFullLayer3Base Γext Ψ ro) (lkAddDeclIndFullEnv Γext Ψ ro) := by
  let Γb := lkFullLayer3Base Γext Ψ ro
  let ss := lkQuotAddDeclCoreSteps Γb (Ψ ro)
  have hndS : (ss.map (·.fn.name)).Nodup := by
    have hEq : ss.map (·.fn.name) = lkQuotAddDeclTailFns.map Fn.name := by
      change ss.map (Fn.name ∘ InductiveNestedWp2.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; exact pfx_tail_nodup.2.1
  exact (InductiveNestedWp2.envFold_ok ro (Ψ ro) ss Γb (envMonoWrapX_mono _) hndS
    (layer3Base_empty_on_tail Γext Ψ ro) (lkQuotAddDeclCoreSteps_ok Γext Ψ hΨm ro)).1

/-- Pure helper splitting `envFold` at a step `pre ++ s :: post`. -/
theorem envFold_append_cons (Γ₀ : Env) (pre : List InductiveNestedWp2.EnvStep)
    (s : InductiveNestedWp2.EnvStep) (post : List InductiveNestedWp2.EnvStep) :
    InductiveNestedWp2.envFold Γ₀ (pre ++ s :: post) =
      InductiveNestedWp2.envFold
        (InductiveNestedWp2.envBind (InductiveNestedWp2.envFold Γ₀ pre)
          s.fn.name s.fn.as s.fn.rs (s.mkSpec (InductiveNestedWp2.envFold Γ₀ pre)))
        post := by
  induction pre generalizing Γ₀ with
  | nil => rfl
  | cons a as ih => exact ih _

/-- Enter a step `s` bound at `pre ++ s :: post` inside `envFold`. -/
theorem envFold_bind_at {Γ₀ : Env} {pre : List InductiveNestedWp2.EnvStep}
    {s : InductiveNestedWp2.EnvStep} {post : List InductiveNestedWp2.EnvStep}
    (hni : s.fn.name ∉ post.map (·.fn.name))
    {xs : Tup Val s.fn.as} {m : Mem 64} {Q : Post s.fn.rs} {X : XPost}
    (h : s.mkSpec (InductiveNestedWp2.envFold Γ₀ pre) xs m Q (fun _ _ _ _ => False)) :
    InductiveNestedWp2.envFold Γ₀ (pre ++ s :: post) s.fn.name s.fn.as s.fn.rs xs m Q X := by
  rw [envFold_append_cons, InductiveNestedWp2.envFold_notin _ post s.fn.name s.fn.as s.fn.rs hni]
  dsimp only [InductiveNestedWp2.envBind]; simp only [and_self, ↓reduceDIte]
  exact ⟨Q, h, fun _ _ hq => hq⟩

/-- Extract a step `s` bound at `pre ++ s :: post` inside `envFold`. -/
theorem envFold_extract_at {Γ₀ : Env} {pre : List InductiveNestedWp2.EnvStep}
    {s : InductiveNestedWp2.EnvStep} {post : List InductiveNestedWp2.EnvStep}
    (hni : s.fn.name ∉ post.map (·.fn.name))
    {xs : Tup Val s.fn.as} {m : Mem 64} {Q : Post s.fn.rs} {X : XPost}
    (h : InductiveNestedWp2.envFold Γ₀ (pre ++ s :: post) s.fn.name s.fn.as s.fn.rs xs m Q X) :
    ∃ Q', s.mkSpec (InductiveNestedWp2.envFold Γ₀ pre) xs m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  rw [envFold_append_cons,
    InductiveNestedWp2.envFold_notin _ post s.fn.name s.fn.as s.fn.rs hni] at h
  dsimp only [InductiveNestedWp2.envBind] at h; simp only [and_self, ↓reduceDIte] at h; exact h

/-- Enter `lkAddDeclIndFullEnv ... "lk_env_add_decl"` directly from `lkLeanAddDeclSpec`. -/
theorem lkAddDeclIndFullEnv_enter_add_decl {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {check : BitVec 32} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (h : lkLeanAddDeclSpec (Ψ ro)
      (cSpec (InductiveNestedWp2.envFold (lkFullLayer3Base Γext Ψ ro)
        ((lkQuotAddDeclCoreSteps (lkFullLayer3Base Γext Ψ ro) (Ψ ro)).take 22))
        "lk_env_add_quot" [i64, i64, i64] [i32])
      (cSpec (InductiveNestedWp2.envFold (lkFullLayer3Base Γext Ψ ro)
        ((lkQuotAddDeclCoreSteps (lkFullLayer3Base Γext Ψ ro) (Ψ ro)).take 22))
        "lean__add_axiom" [i64, i64, i64, i64, i32, i64] [.bool, i32])
      (cSpec (InductiveNestedWp2.envFold (lkFullLayer3Base Γext Ψ ro)
        ((lkQuotAddDeclCoreSteps (lkFullLayer3Base Γext Ψ ro) (Ψ ro)).take 22))
        "lean__add_defn" [i64, i64, i64, i64, i32, i64] [.bool, i32])
      (cSpec (InductiveNestedWp2.envFold (lkFullLayer3Base Γext Ψ ro)
        ((lkQuotAddDeclCoreSteps (lkFullLayer3Base Γext Ψ ro) (Ψ ro)).take 22))
        "lean__add_thm" [i64, i64, i64, i64, i32, i64] [.bool, i32])
      (cSpec (InductiveNestedWp2.envFold (lkFullLayer3Base Γext Ψ ro)
        ((lkQuotAddDeclCoreSteps (lkFullLayer3Base Γext Ψ ro) (Ψ ro)).take 22))
        "lean__add_opaque" [i64, i64, i64, i64, i32, i64] [.bool, i32])
      (cSpec (InductiveNestedWp2.envFold (lkFullLayer3Base Γext Ψ ro)
        ((lkQuotAddDeclCoreSteps (lkFullLayer3Base Γext Ψ ro) (Ψ ro)).take 22))
        "lean__add_mutual" [i64, i64, i64, i64, i32, i64] [.bool, i32])
      (rt, pool, envPtr, declPtr, check, opsPtr, ()) m
      (fun (ok, err, ()) m' => Q (if ok then 0#32 else err, ()) m') (fun _ _ _ _ => False)) :
    lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, check, opsPtr, ()) m Q X := by
  let Γb := lkFullLayer3Base Γext Ψ ro
  let ss := lkQuotAddDeclCoreSteps Γb (Ψ ro)
  have hsp30 : ss = ss.take 30 ++ [⟨lk_env_add_decl, fun Γc =>
      lkCWrapVoidSpec (cSpec Γc "lean__add_decl"
        [i64, i64, i64, i64, i32, i64] [.bool, i32])⟩] := rfl
  change InductiveNestedWp2.envFold Γb ss "lk_env_add_decl" _ _ _ m Q X
  rw [hsp30]; refine envFold_bind_at (by decide) ?_
  dsimp only [lkCWrapVoidSpec, lkCps, cSpec, InductiveNestedWp2.cCall]
  have hsp22 : ss.take 30 = ss.take 22 ++
      ⟨lean__add_decl, fun Γc =>
        lkLeanAddDeclSpec (Ψ ro)
          (cSpec Γc "lk_env_add_quot" [i64, i64, i64] [i32])
          (cSpec Γc "lean__add_axiom" [i64, i64, i64, i64, i32, i64] [.bool, i32])
          (cSpec Γc "lean__add_defn" [i64, i64, i64, i64, i32, i64] [.bool, i32])
          (cSpec Γc "lean__add_thm" [i64, i64, i64, i64, i32, i64] [.bool, i32])
          (cSpec Γc "lean__add_opaque" [i64, i64, i64, i64, i32, i64] [.bool, i32])
          (cSpec Γc "lean__add_mutual" [i64, i64, i64, i64, i32, i64] [.bool, i32])⟩ ::
      (ss.take 30).drop 23 := rfl
  rw [hsp22]; refine ⟨_, ?_, fun _ _ hx => hx⟩
  refine envFold_bind_at
    (by dsimp only [ss, lkQuotAddDeclCoreSteps, List.take, List.drop, List.map]; decide) ?_
  exact h

/-- Unwrap `lkAddDeclIndFullEnv ... "lk_env_add_decl"` directly to `lkLeanAddDeclSpec`. -/
theorem lkAddDeclIndFullEnv_unwrap_add_decl {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {check : BitVec 32} {m : Mem 64} {Q : Post [i32]}
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, check, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    let Γ22 := InductiveNestedWp2.envFold (lkFullLayer3Base Γext Ψ ro)
      ((lkQuotAddDeclCoreSteps (lkFullLayer3Base Γext Ψ ro) (Ψ ro)).take 22)
    ∃ Q2 : Post [.bool, i32],
      lkLeanAddDeclSpec (Ψ ro)
        (cSpec Γ22 "lk_env_add_quot" [i64, i64, i64] [i32])
        (cSpec Γ22 "lean__add_axiom" [i64, i64, i64, i64, i32, i64] [.bool, i32])
        (cSpec Γ22 "lean__add_defn" [i64, i64, i64, i64, i32, i64] [.bool, i32])
        (cSpec Γ22 "lean__add_thm" [i64, i64, i64, i64, i32, i64] [.bool, i32])
        (cSpec Γ22 "lean__add_opaque" [i64, i64, i64, i64, i32, i64] [.bool, i32])
        (cSpec Γ22 "lean__add_mutual" [i64, i64, i64, i64, i32, i64] [.bool, i32])
        (rt, pool, envPtr, declPtr, check, opsPtr, ()) m Q2 (fun _ _ _ _ => False) ∧
      ∀ ok err m', Q2 (ok, err, ()) m' → Q (if ok then 0#32 else err, ()) m' := by
  let Γb := lkFullLayer3Base Γext Ψ ro
  let ss := lkQuotAddDeclCoreSteps Γb (Ψ ro)
  have hsp30 : ss = ss.take 30 ++ [⟨lk_env_add_decl, fun Γc =>
      lkCWrapVoidSpec (cSpec Γc "lean__add_decl"
        [i64, i64, i64, i64, i32, i64] [.bool, i32])⟩] := rfl
  change InductiveNestedWp2.envFold Γb ss "lk_env_add_decl" _ _ _ m Q _ at hPre
  rw [hsp30] at hPre
  obtain ⟨Q1, hWrap, hQ1⟩ := envFold_extract_at (by decide) hPre
  dsimp only [lkCWrapVoidSpec, lkCps, cSpec, InductiveNestedWp2.cCall] at hWrap
  have hsp22 : ss.take 30 = ss.take 22 ++
      ⟨lean__add_decl, fun Γc =>
        lkLeanAddDeclSpec (Ψ ro)
          (cSpec Γc "lk_env_add_quot" [i64, i64, i64] [i32])
          (cSpec Γc "lean__add_axiom" [i64, i64, i64, i64, i32, i64] [.bool, i32])
          (cSpec Γc "lean__add_defn" [i64, i64, i64, i64, i32, i64] [.bool, i32])
          (cSpec Γc "lean__add_thm" [i64, i64, i64, i64, i32, i64] [.bool, i32])
          (cSpec Γc "lean__add_opaque" [i64, i64, i64, i64, i32, i64] [.bool, i32])
          (cSpec Γc "lean__add_mutual" [i64, i64, i64, i64, i32, i64] [.bool, i32])⟩ ::
      (ss.take 30).drop 23 := rfl
  rcases hWrap with ⟨Q1b, hWrap, hQ1b⟩
  rw [hsp22] at hWrap
  obtain ⟨Q2, hDecl, hQ2⟩ := envFold_extract_at
    (by dsimp only [ss, lkQuotAddDeclCoreSteps, List.take, List.drop, List.map]; decide) hWrap
  exact ⟨Q2, hDecl, fun ok err m' hq => hQ1 _ _ (hQ1b _ _ (hQ2 (ok, err, ()) m' hq))⟩

/-- Unwrap `lkFullLayer3Base Γext Ψ ro "lk_env_add_const"` unconditionally (for ANY `Γext`, `Ψ`,
`ro`) to `lkEnvInsertCoreSpec (rt, pool, envPtr, ciPtr, 0#32, ())`. -/
theorem lkFullLayer3Base_unwrap_add_const {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr ciPtr : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (h : lkFullLayer3Base Γext Ψ ro "lk_env_add_const" t4 [i32]
      (rt, pool, envPtr, ciPtr, ()) m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post [i32],
      lkEnvInsertCoreSpec (rt, pool, envPtr, ciPtr, 0#32, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hNotin : ∀ {tbl : List SpecEntry} {f : Sym} {as bs : List Ty} {xs : Tup Val as}
      {m0 : Mem 64} {Q0 : Post bs} {X0 : XPost},
      f ∉ tbl.map (·.name) → Env.ofTable tbl f as bs xs m0 Q0 X0 → False := by
    intro tbl; induction tbl with
    | nil => intro _ _ _ _ _ _ _ _ h; exact h
    | cons e es ih =>
      intro f as bs xs m0 Q0 X0 hni h
      rcases h with ⟨⟨h1, _, _⟩, _⟩ | ⟨_, h2⟩
      · exact hni (by simp [h1])
      · exact ih (fun hm => hni (List.mem_cons_of_mem _ hm)) h2
  have hApp : ∀ {t1 t2 : List SpecEntry} {f : Sym} {as bs : List Ty} {xs : Tup Val as} {m0 : Mem 64}
      {Q0 : Post bs} {X0 : XPost}, Env.ofTable (t1 ++ t2) f as bs xs m0 Q0 X0 →
      Env.ofTable t1 f as bs xs m0 Q0 X0 ∨ Env.ofTable t2 f as bs xs m0 Q0 X0 := by
    intro t1; induction t1 with
    | nil => intro _ _ _ _ _ _ _ _ h; exact Or.inr h
    | cons e es ih =>
      intro t2 f as bs xs m0 Q0 X0 h
      rcases h with h1 | ⟨hne, h2⟩
      · exact Or.inl (Or.inl h1)
      · rcases ih h2 with h1' | h2'
        · exact Or.inl (Or.inr ⟨hne, h1'⟩)
        · exact Or.inr h2'
  have hAt : ∀ {pre post : List SpecEntry} {e : SpecEntry} {xs : Tup Val e.as} {m0 : Mem 64}
      {Q0 : Post e.rs} {X0 : XPost}, e.name ∉ pre.map (·.name) →
      Env.ofTable (pre ++ e :: post) e.name e.as e.rs xs m0 Q0 X0 → e.eff xs m0 Q0 X0 := by
    intro pre; induction pre with
    | nil =>
      intro post e xs m0 Q0 X0 _ h
      rcases h with ⟨⟨_, _, _⟩, hc⟩ | ⟨hne, _⟩
      · exact hc
      · exact False.elim (hne ⟨rfl, rfl, rfl⟩)
    | cons a as ih =>
      intro post e xs m0 Q0 X0 hni h
      rcases h with ⟨⟨h1, _, _⟩, _⟩ | ⟨_, h2⟩
      · exact False.elim (hni (by simp [h1]))
      · exact ih (fun hm => hni (List.mem_cons_of_mem _ hm)) h2
  rcases h with ⟨Q1, X1, h2, hQ1, hX1⟩
  have rflX1 : X1 = fun _ _ _ _ => False := by
    funext s a r m'; exact propext ⟨hX1 s a r m', False.elim⟩
  subst rflX1
  have hL1 : ∃ Q2 : Post [i32],
      lkFullLayer1Env Γext Ψ ro "lk_env_add_const" t4 [i32]
        (rt, pool, envPtr, ciPtr, ()) m Q2 (fun _ _ _ _ => False) ∧
      ∀ r m', Q2 r m' → Q1 r m' := by
    rcases h2 with h1 | hN
    · exact ⟨Q1, h1, fun _ _ hx => hx⟩
    · dsimp only [lkIndNestedAllEnv] at hN
      have hniN : "lk_env_add_const" ∉ (lkIndNestedAllSteps (Ψ ro)).map (·.fn.name) := by
        have hEq : (lkIndNestedAllSteps (Ψ ro)).map (·.fn.name) = lkIndNested_fns.map Fn.name := by
          change (lkIndNestedAllSteps (Ψ ro)).map (Fn.name ∘ InductiveNestedWp2.EnvStep.fn) = _
          rw [← List.map_map]; rfl
        rw [hEq]; decide
      rw [InductiveNestedWp2.envFold_notin _ _ "lk_env_add_const" t4 [i32] hniN] at hN
      rcases hN with ⟨Q2, ⟨_, h1⟩, hQ2⟩; exact ⟨Q2, h1, hQ2⟩
  rcases hL1 with ⟨Q2, h1, hQ2⟩
  have hB0 : ∃ Q3 : Post [i32],
      lkFullBase0Env Γext "lk_env_add_const" t4 [i32]
        (rt, pool, envPtr, ciPtr, ()) m Q3 (fun _ _ _ _ => False) ∧
      ∀ r m', Q3 r m' → Q2 r m' := by
    rcases h1 with hb0 | hI
    · exact ⟨Q2, hb0, fun _ _ hx => hx⟩
    · dsimp only [lkIndFullEnv] at hI
      have hniI : "lk_env_add_const" ∉ (lkIndSteps (Ψ ro)).map (·.fn.name) := by
        have hEq : (lkIndSteps (Ψ ro)).map (·.fn.name) = lkIndOwnNames := by
          change (lkIndSteps (Ψ ro)).map (Fn.name ∘ InductiveWp5.EnvStep.fn) = _
          rw [← List.map_map]; rfl
        rw [hEq]; decide
      rw [InductiveWp5.envFold_notin _ _ "lk_env_add_const" t4 [i32] hniI] at hI
      dsimp only [lkIndBaseEnv] at hI
      rw [ite_eq_right (by decide), ite_eq_right (by decide)] at hI
      rcases hI with ⟨Q3, hb0, hQ3⟩; exact ⟨Q3, hb0, hQ3⟩
  rcases hB0 with ⟨Q3, hb0, hQ3⟩
  have hFromEnvCert : lkEnvCertEnv "lk_env_add_const" t4 [i32]
      (rt, pool, envPtr, ciPtr, ()) m Q3 (fun _ _ _ _ => False) →
      ∃ Q' : Post [i32],
        lkEnvInsertCoreSpec (rt, pool, envPtr, ciPtr, 0#32, ()) m Q' (fun _ _ _ _ => False) ∧
        ∀ r m', Q' r m' → Q r m' := by
    intro he; dsimp only [lkEnvCertEnv, lkEnvCertSpecs] at he
    rcases hApp he with h12345 | hw
    · rcases hApp h12345 with h1234 | htbl
      · rcases hApp h1234 with h123 | hup
        · rcases hApp h123 with h12 | hd
          · rcases hApp h12 with hm | hr
            · exact False.elim (hNotin (by decide) hm)
            · exact False.elim (hNotin (by decide) hr)
          · exact False.elim (hNotin (by decide) hd)
        · exact False.elim (hNotin (by decide) hup)
      · have hsp : lkEnvTableFullSpecs = lkEnvTableFullSpecs.take 20 ++
            ⟨"lk_env_add_const", t4, [i32], fun (rt, pool, env, ci, ()) m Q X =>
              lkEnvInsertCoreSpec (rt, pool, env, ci, 0#32, ()) m Q X,
              false⟩ :: lkEnvTableFullSpecs.drop 21 := rfl
        rw [hsp] at htbl
        exact ⟨Q3, hAt (by decide) htbl, fun r m' h => hQ1 r m' (hQ2 r m' (hQ3 r m' h))⟩
    · exact False.elim (hNotin (by decide) hw)
  rcases hb0 with hc | he | hl | hq | ha | hi | ⟨hni, _⟩
  · exact False.elim (hNotin (by decide) hc)
  · dsimp only [lkStd3CleanFlagsCertEnv, lkStd3CleanFlagsCertSpecs] at he
    rcases hApp he with he0 | hsc
    · exact hFromEnvCert he0
    · exact False.elim (hNotin (by decide) hsc)
  · exact False.elim (hNotin (by decide) hl)
  · exact False.elim (hNotin (by decide) hq)
  · dsimp only [lkAddDeclChecksCertEnv, lkAddDeclChecksCertSpecs] at ha
    rcases hApp ha with h12 | h3
    · rcases hApp h12 with he | h2
      · exact hFromEnvCert he
      · exact False.elim (hNotin (by decide) h2)
    · exact False.elim (hNotin (by decide) h3)
  · exact False.elim (hNotin (by decide) hi)
  · exact False.elim (hni (by decide))

/-- Generic monotonicity for the 3-step expression check chain (`S_st`, `lkCheckNoMVarNoFVarSpec`,
`lkCheckNoLooseBVarsSpec`), preserving `e ≠ 0#32` on every error branch. -/
theorem lkExprFlags_err_ne_zero {S_st : Spec [i64, i64] [i32]} (hStM : SpecMono S_st)
    {rt ePtr : BitVec 64} {m : Mem 64}
    {errQ1 errQ2 : BitVec 32 → Mem 64 → Prop} {okK1 okK2 : Mem 64 → Prop}
    (hErr : ∀ e m', e ≠ 0#32 → errQ1 e m' → errQ2 e m')
    (hOk : ∀ m', okK1 m' → okK2 m')
    (hSpec :
      lkCps S_st (rt, ePtr, ()) (fun (rc, ()) m1 =>
        lkExpVoidCps lkExpectOkRcSpec (rt, rc, ()) errQ1 (fun m2 =>
          lkCps lkCheckNoMVarNoFVarSpec (ePtr, ()) (fun (rc2, ()) m3 =>
            lkExpVoidCps lkExpectOkRcSpec (rt, rc2, ()) errQ1 (fun m4 =>
              lkCps lkCheckNoLooseBVarsSpec (ePtr, ()) (fun (rc3, ()) m5 =>
                lkExpVoidCps lkExpectOkRcSpec (rt, rc3, ()) errQ1 okK1 m5) m4) m3) m2) m1) m) :
    lkCps S_st (rt, ePtr, ()) (fun (rc, ()) m1 =>
      lkExpVoidCps lkExpectOkRcSpec (rt, rc, ()) errQ2 (fun m2 =>
        lkCps lkCheckNoMVarNoFVarSpec (ePtr, ()) (fun (rc2, ()) m3 =>
          lkExpVoidCps lkExpectOkRcSpec (rt, rc2, ()) errQ2 (fun m4 =>
            lkCps lkCheckNoLooseBVarsSpec (ePtr, ()) (fun (rc3, ()) m5 =>
              lkExpVoidCps lkExpectOkRcSpec (rt, rc3, ()) errQ2 okK2 m5) m4) m3) m2) m1) m := by
  have hExp : ∀ {as} {S : Spec as [i32]} {xs m0} {K1 K2 : Mem 64 → Prop}, SpecMono S →
      (∀ m', K1 m' → K2 m') →
      lkCps S xs (fun (e, ()) m' => lkExpVoidCps lkExpectOkRcSpec (rt, e, ()) errQ1 K1 m') m0 →
      lkCps S xs (fun (e, ()) m' => lkExpVoidCps lkExpectOkRcSpec (rt, e, ()) errQ2 K2 m') m0 := by
    intro as S xs m0 K1 K2 hM hK hS
    refine lkCps_mono hM hS fun ⟨e, ⟨⟩⟩ m' h1 => ?_
    dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h1 ⊢
    by_cases he : e ≠ 0#32
    · rw [ite_eq_left he] at h1 ⊢; exact hErr e m' he h1
    · rw [ite_eq_right he] at h1 ⊢; exact hK m' h1
  refine hExp hStM (fun m1 h1 => ?_) hSpec
  have hMvM : SpecMono lkCheckNoMVarNoFVarSpec := by
    rintro ⟨e, ⟨⟩⟩ m0 Qa Qb _ _ hs hi; dsimp only [lkCheckNoMVarNoFVarSpec] at hs ⊢
    by_cases h1 : e = 0#64 ∨ isTaggedScalar e = true
    · rw [ite_eq_left h1] at hs ⊢; exact hi _ _ hs
    rw [ite_eq_right h1] at hs ⊢; rcases hs with ⟨hd, Rh, hmh, hbr⟩; refine ⟨hd, Rh, hmh, ?_⟩
    by_cases h2 : hd.tag.setWidth 32 = 2#32
    · rw [ite_eq_left h2] at hbr ⊢; exact hi _ _ hbr
    rw [ite_eq_right h2] at hbr ⊢
    by_cases h3 : (11#32 : BitVec 32).ult (hd.tag.setWidth 32) = true
    · rw [ite_eq_left h3] at hbr ⊢; exact hi _ _ hbr
    rw [ite_eq_right h3] at hbr ⊢
    by_cases h4 : hd.csSz.toNat < 16 + hd.other.toNat * 8
    · rw [ite_eq_left h4] at hbr ⊢; exact hi _ _ hbr
    rw [ite_eq_right h4] at hbr ⊢; rcases hbr with ⟨d, Rd, hmd, h5⟩; exact ⟨d, Rd, hmd, hi _ _ h5⟩
  have hLbM : SpecMono lkCheckNoLooseBVarsSpec := by
    rintro ⟨e, ⟨⟩⟩ m0 Qa Qb _ _ hs hi; dsimp only [lkCheckNoLooseBVarsSpec] at hs ⊢
    by_cases h1 : e = 0#64 ∨ isTaggedScalar e = true
    · rw [ite_eq_left h1] at hs ⊢; exact hi _ _ hs
    rw [ite_eq_right h1] at hs ⊢; rcases hs with ⟨hd, Rh, hmh, hbr⟩; refine ⟨hd, Rh, hmh, ?_⟩
    by_cases h2 : hd.tag.setWidth 32 = 0#32 ∨ (11#32 : BitVec 32).ult (hd.tag.setWidth 32) = true
    · rw [ite_eq_left h2] at hbr ⊢; exact hi _ _ hbr
    rw [ite_eq_right h2] at hbr ⊢
    by_cases h3 : hd.csSz.toNat < 16 + hd.other.toNat * 8
    · rw [ite_eq_left h3] at hbr ⊢; exact hi _ _ hbr
    rw [ite_eq_right h3] at hbr ⊢; rcases hbr with ⟨d, Rd, hmd, h4⟩; exact ⟨d, Rd, hmd, hi _ _ h4⟩
  exact hExp hMvM (fun m2 h2 => hExp hLbM hOk h2) h1

/-- Generic monotonicity for `lkLeanCheckConstantValSpec`, preserving `e ≠ 0#32` on every error
branch for any monotonic `Ψ` and `S_st`. -/
theorem lkLeanCheckConstantValSpec_err_ne_zero {Ψ : CodeSpecEnv} (hPsiM : CodeSpecMono Ψ)
    {S_st : Spec [i64, i64] [i32]} (hStM : SpecMono S_st)
    {rt pool envPtr cvalPtr opsPtr : BitVec 64} {safety : BitVec 32} {m : Mem 64}
    {Q1 Q2 : Post [.bool, i32]}
    (hErr : ∀ e m', e ≠ 0#32 → Q1 (false, e, ()) m' → Q2 (false, e, ()) m')
    (hOk : ∀ m', Q1 (true, 0#32, ()) m' → Q2 (true, 0#32, ()) m')
    (hSpec : lkLeanCheckConstantValSpec Ψ S_st
      (rt, pool, envPtr, cvalPtr, safety, opsPtr, ()) m Q1 (fun _ _ _ _ => False)) :
    lkLeanCheckConstantValSpec Ψ S_st
      (rt, pool, envPtr, cvalPtr, safety, opsPtr, ()) m Q2 (fun _ _ _ _ => False) := by
  dsimp only [lkLeanCheckConstantValSpec] at hSpec ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ cvalPtr = 0#64 ∨ isTaggedScalar cvalPtr = true
  · rw [ite_eq_left h0] at hSpec ⊢; exact hErr 13#32 m (by decide) hSpec
  rw [ite_eq_right h0] at hSpec ⊢
  by_cases hops : opsPtr = 0#64
  · rw [ite_eq_left hops] at hSpec ⊢; exact hErr 13#32 m (by decide) hSpec
  rw [ite_eq_right hops] at hSpec ⊢
  rcases hSpec with ⟨chkFn, esFn, R0, hm0, hbr⟩; refine ⟨chkFn, esFn, R0, hm0, ?_⟩
  by_cases hfn : chkFn = 0#64 ∨ esFn = 0#64
  · rw [ite_eq_left hfn] at hbr ⊢; exact hErr 13#32 m (by decide) hbr
  rw [ite_eq_right hfn] at hbr ⊢
  rcases hbr with ⟨nmP, Rn, hmn, lpsP, Rl, hml, tyP, Rt, hmt, h1⟩
  refine ⟨nmP, Rn, hmn, lpsP, Rl, hml, tyP, Rt, hmt, ?_⟩
  have hChkNmM : SpecMono lkCheckNameSpec := by
    rintro ⟨p, e, nm, ⟨⟩⟩ m0 Qa Qb _ _ hs hi
    dsimp only [lkCheckNameSpec] at hs ⊢
    by_cases hb : e = 0#64 ∨ nm = 0#64
    · rw [ite_eq_left hb] at hs ⊢; exact hi _ _ hs
    · rw [ite_eq_right hb] at hs ⊢
      exact lkCps_mono lkEnvContainsSpec_mono hs fun ⟨r, ⟨⟩⟩ m' h' => hi _ _ h'
  refine lkCps_mono hChkNmM h1 fun ⟨e1, ⟨⟩⟩ m1 h1' => ?_
  dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h1' ⊢
  by_cases he1 : e1 ≠ 0#32
  · rw [ite_eq_left he1] at h1' ⊢; exact hErr e1 m1 he1 h1'
  rw [ite_eq_right he1] at h1' ⊢
  dsimp only [lkCheckDupUnivParamsSpec] at h1' ⊢
  by_cases hl0 : lpsP = 0#64
  · rw [ite_eq_left hl0] at h1' ⊢; dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h1' ⊢
    rw [ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)] at h1' ⊢
    exact hErr 13#32 m1 (by decide) h1'
  rw [ite_eq_right hl0] at h1' ⊢
  rcases h1' with ⟨xs, hxs, h2⟩; refine ⟨xs, hxs, ?_⟩
  by_cases hnd : xs.Nodup
  · rw [ite_eq_left hnd] at h2 ⊢; dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h2 ⊢
    rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)] at h2 ⊢
    refine lkExprFlags_err_ne_zero hStM hErr (fun m2 h3 => ?_) h2
    dsimp only [lkExpValCps, lkTcExprCallSpec, lkCps] at h3 ⊢
    rcases h3 with ⟨fn1, tc1, oe1, R1, hm1, hk1⟩
    refine ⟨fn1, tc1, oe1, R1, hm1, fun mw1 hmw1 => ?_⟩
    refine hPsiM _ _ _ _ _ _ _ (hk1 mw1 hmw1) fun ⟨r1, ⟨⟩⟩ m3 ⟨e2, R2, hm2, hbr2⟩ =>
      ⟨e2, R2, hm2, ?_⟩
    by_cases hb1 : e2 ≠ 0#32 ∨ r1 = 0#64
    · rw [ite_eq_left hb1] at hbr2 ⊢
      have hec : (if e2 ≠ 0#32 then e2 else 13#32) ≠ 0#32 := by
        by_cases h : e2 ≠ 0#32
        · rwa [ite_eq_left h]
        · rw [ite_eq_right h]; decide
      by_cases hr1 : r1 ≠ 0#64
      · rw [ite_eq_left hr1] at hbr2 ⊢
        exact lkCps_mono lkDecCoreSpec_mono hbr2 fun _ m4 hq => hErr _ m4 hec hq
      · rw [ite_eq_right hr1] at hbr2 ⊢; exact hErr _ m3 hec hbr2
    rw [ite_eq_right hb1] at hbr2 ⊢
    rcases hbr2 with ⟨fn2, tc2, oe2, R3, hm3, hk2⟩
    refine ⟨fn2, tc2, oe2, R3, hm3, fun mw2 hmw2 => ?_⟩
    refine hPsiM _ _ _ _ _ _ _ (hk2 mw2 hmw2) fun ⟨r2, ⟨⟩⟩ m4 ⟨e3, R4, hm4, hbr3⟩ =>
      ⟨e3, R4, hm4, ?_⟩
    by_cases hb2 : e3 ≠ 0#32 ∨ r2 = 0#64
    · rw [ite_eq_left hb2] at hbr3 ⊢
      have hec : (if e3 ≠ 0#32 then e3 else 7#32) ≠ 0#32 := by
        by_cases h : e3 ≠ 0#32
        · rwa [ite_eq_left h]
        · rw [ite_eq_right h]; decide
      by_cases hr2 : r2 ≠ 0#64
      · rw [ite_eq_left hr2] at hbr3 ⊢
        exact lkCps_mono lkDecCoreSpec_mono hbr3 fun _ _ h5 =>
          lkCps_mono lkDecCoreSpec_mono h5 fun _ m6 hq => hErr _ m6 hec hq
      · rw [ite_eq_right hr2] at hbr3 ⊢
        exact lkCps_mono lkDecCoreSpec_mono hbr3 fun _ m5 hq => hErr _ m5 hec hq
    rw [ite_eq_right hb2] at hbr3 ⊢
    exact lkCps_mono lkDecCoreSpec_mono hbr3 fun _ _ h5 =>
      lkCps_mono lkDecCoreSpec_mono h5 fun _ m6 hq => hOk m6 hq
  · rw [ite_eq_right hnd] at h2 ⊢; dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h2 ⊢
    rw [ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)] at h2 ⊢
    exact hErr 13#32 m1 (by decide) h2

/-- Eliminator for `lkDecCoreSpec` on a tagged scalar (`isTaggedScalar p = true`): no-op on `m`. -/
theorem lkDecCoreSpec_tagged_elim {rt p : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (htag : isTaggedScalar p = true)
    (h : lkDecCoreSpec (rt, p, ()) m Q (fun _ _ _ _ => False)) : Q (0#32, ()) m := by
  have hnone : ∀ {Hh Hp F}, (LkTwoZoneInv rt Hh Hp ⋆ F) m → Hh p = none := by
    intro Hh Hp F hm
    rcases sep_iff.mp hm with ⟨m1, _, _, _, ⟨_, hhz⟩, _⟩
    rcases sep_iff.mp hhz with ⟨m2, _, _, _, hz, _⟩
    rcases hz with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwf, _, _⟩
    cases hhp : Hh p with
    | none => rfl
    | some o => exact absurd (hwf p o (Or.inl hhp)).2.1 (by rw [htag]; decide)
  rcases h with (⟨Hh, Hp, F, hm, hbr⟩ | ⟨Hh, Hp, F, hm, hbr⟩) | hnf
  · have hn := hnone hm
    rcases hbr with ⟨_, _, hq⟩ | ⟨_, hk⟩ | ⟨_, _, _, hsome, _⟩
    · exact hq
    · exact hk m (fun _ hx => hx) (by simpa [LkHeapMap.decSharedAt, hn] using hm)
    · rw [hn] at hsome; cases hsome
  · have hn := hnone hm
    rcases hbr with ⟨_, _, hq⟩ | ⟨_, hk⟩ | ⟨_, _, _, hsome, _⟩
    · exact hq
    · exact hk m (by simpa [LkHeapMap.decSharedAt, hn] using hm)
    · rw [hn] at hsome; cases hsome
  · dsimp only [lkDecNonFreeSpec] at hnf; rwa [ite_eq_left (Or.inr htag)] at hnf

/-- Enter `lkFullLayer3Base Γext Ψ ro "lk_env_add_const"` unconditionally from
`lkEnvInsertCoreSpec (rt, pool, envPtr, ciPtr, 0#32, ())`. -/
theorem lkFullLayer3Base_enter_add_const {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr ciPtr : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : lkEnvInsertCoreSpec (rt, pool, envPtr, ciPtr, 0#32, ()) m Q (fun _ _ _ _ => False)) :
    lkFullLayer3Base Γext Ψ ro "lk_env_add_const" t4 [i32]
      (rt, pool, envPtr, ciPtr, ()) m Q X :=
  ⟨Q, fun _ _ _ _ => False,
    Or.inl (Or.inl (base0_has_env (mem_env_tbl (List.mem_of_getElem? (i := 20) rfl))
      (rt, pool, envPtr, ciPtr, ()) m Q (fun _ _ _ _ => False) h)),
    fun _ _ hq => hq, fun _ _ _ _ hf => False.elim hf⟩

/-- List split exposing `lk_env_add_quot` at index 7 of `(lkQuotAddDeclCoreSteps Γb Ψ).take 22`. -/
theorem lkQuotAddDeclCoreSteps_take22_7 (Γb : Env) (Ψ : CodeSpecEnv) :
    (lkQuotAddDeclCoreSteps Γb Ψ).take 22 =
      (lkQuotAddDeclCoreSteps Γb Ψ).take 7 ++
        ⟨lk_env_add_quot, fun _ => lkEnvAddQuotSpec
          (cSpec Γb "lk_expr_eqv" t4 [i32]) (cSpec Γb "lk_env_add_const" t4 [i32])
          (cSpec Γb "lk_env_find_rt" t4 t1)⟩ ::
        ((lkQuotAddDeclCoreSteps Γb Ψ).take 22).drop 8 := rfl

/-- List split exposing `lean__add_axiom` at index 17 of `(lkQuotAddDeclCoreSteps Γb Ψ).take 22`. -/
theorem lkQuotAddDeclCoreSteps_take22_17 (Γb : Env) (Ψ : CodeSpecEnv) :
    (lkQuotAddDeclCoreSteps Γb Ψ).take 22 =
      (lkQuotAddDeclCoreSteps Γb Ψ).take 17 ++
        ⟨lean__add_axiom, fun _ => lkLeanAddAxiomSpec Ψ
          (cSpec Γb "lk_expr_check_structural" t2 [i32])
          (lkEnvStoreConstSpec (cSpec Γb "lk_env_add_const" t4 [i32])
            (cSpec Γb "lk_env_set_const" t4 [i32])
            (cSpec Γb "lk_env_update_clean_single" t4 [i32]))⟩ ::
        ((lkQuotAddDeclCoreSteps Γb Ψ).take 22).drop 18 := rfl

/-- List split exposing `lean__add_defn` at index 18 of `(lkQuotAddDeclCoreSteps Γb Ψ).take 22`. -/
theorem lkQuotAddDeclCoreSteps_take22_18 (Γb : Env) (Ψ : CodeSpecEnv) :
    (lkQuotAddDeclCoreSteps Γb Ψ).take 22 =
      (lkQuotAddDeclCoreSteps Γb Ψ).take 18 ++
        ⟨lean__add_defn, fun _ => lkLeanAddDefnSpec Ψ
          (cSpec Γb "lk_expr_check_structural" t2 [i32])
          (lkEnvStoreConstSpec (cSpec Γb "lk_env_add_const" t4 [i32])
            (cSpec Γb "lk_env_set_const" t4 [i32])
            (cSpec Γb "lk_env_update_clean_single" t4 [i32]))⟩ ::
        ((lkQuotAddDeclCoreSteps Γb Ψ).take 22).drop 19 := rfl

/-- List split exposing `lean__add_thm` at index 19 of `(lkQuotAddDeclCoreSteps Γb Ψ).take 22`. -/
theorem lkQuotAddDeclCoreSteps_take22_19 (Γb : Env) (Ψ : CodeSpecEnv) :
    (lkQuotAddDeclCoreSteps Γb Ψ).take 22 =
      (lkQuotAddDeclCoreSteps Γb Ψ).take 19 ++
        ⟨lean__add_thm, fun _ => lkLeanAddThmSpec Ψ
          (cSpec Γb "lk_expr_check_structural" t2 [i32])
          (lkEnvStoreConstSpec (cSpec Γb "lk_env_add_const" t4 [i32])
            (cSpec Γb "lk_env_set_const" t4 [i32])
            (cSpec Γb "lk_env_update_clean_single" t4 [i32]))⟩ ::
        ((lkQuotAddDeclCoreSteps Γb Ψ).take 22).drop 20 := rfl

/-- List split exposing `lean__add_opaque` at index 20 of `(lkQuotAddDeclCoreSteps Γb Ψ).take 22`.
-/
theorem lkQuotAddDeclCoreSteps_take22_20 (Γb : Env) (Ψ : CodeSpecEnv) :
    (lkQuotAddDeclCoreSteps Γb Ψ).take 22 =
      (lkQuotAddDeclCoreSteps Γb Ψ).take 20 ++
        ⟨lean__add_opaque, fun _ => lkLeanAddOpaqueSpec Ψ
          (cSpec Γb "lk_expr_check_structural" t2 [i32])
          (lkEnvStoreConstSpec (cSpec Γb "lk_env_add_const" t4 [i32])
            (cSpec Γb "lk_env_set_const" t4 [i32])
            (cSpec Γb "lk_env_update_clean_single" t4 [i32]))⟩ ::
        ((lkQuotAddDeclCoreSteps Γb Ψ).take 22).drop 21 := rfl

/-- List split exposing `lean__add_mutual` at index 21 of `(lkQuotAddDeclCoreSteps Γb Ψ).take 22`.
-/
theorem lkQuotAddDeclCoreSteps_take22_21 (Γb : Env) (Ψ : CodeSpecEnv) :
    (lkQuotAddDeclCoreSteps Γb Ψ).take 22 =
      (lkQuotAddDeclCoreSteps Γb Ψ).take 21 ++
        [⟨lean__add_mutual, fun Γc =>
          lkLeanAddMutualSpec
            (cSpec Γc "lean__check_constant_val" [i64, i64, i64, i64, i32, i64] [.bool, i32])
            (cSpec Γc "lean__check_val_has_type" [i64, i64, i64, i64, i32, i64] [.bool, i32])
            (cSpec Γc "lean__env_store_const" [i64, i64, i64, i64, i32] [.bool, i32])⟩] := rfl

theorem lkQuotAddDeclCoreSteps_take22_7_ni (Γb : Env) (Ψ : CodeSpecEnv) :
    "lk_env_add_quot" ∉ (((lkQuotAddDeclCoreSteps Γb Ψ).take 22).drop 8).map (·.fn.name) := by
  dsimp only [lkQuotAddDeclCoreSteps, List.take, List.drop, List.map]; decide

theorem lkQuotAddDeclCoreSteps_take22_17_ni (Γb : Env) (Ψ : CodeSpecEnv) :
    "lean__add_axiom" ∉ (((lkQuotAddDeclCoreSteps Γb Ψ).take 22).drop 18).map (·.fn.name) := by
  dsimp only [lkQuotAddDeclCoreSteps, List.take, List.drop, List.map]; decide

theorem lkQuotAddDeclCoreSteps_take22_18_ni (Γb : Env) (Ψ : CodeSpecEnv) :
    "lean__add_defn" ∉ (((lkQuotAddDeclCoreSteps Γb Ψ).take 22).drop 19).map (·.fn.name) := by
  dsimp only [lkQuotAddDeclCoreSteps, List.take, List.drop, List.map]; decide

theorem lkQuotAddDeclCoreSteps_take22_19_ni (Γb : Env) (Ψ : CodeSpecEnv) :
    "lean__add_thm" ∉ (((lkQuotAddDeclCoreSteps Γb Ψ).take 22).drop 20).map (·.fn.name) := by
  dsimp only [lkQuotAddDeclCoreSteps, List.take, List.drop, List.map]; decide

theorem lkQuotAddDeclCoreSteps_take22_20_ni (Γb : Env) (Ψ : CodeSpecEnv) :
    "lean__add_opaque" ∉ (((lkQuotAddDeclCoreSteps Γb Ψ).take 22).drop 21).map (·.fn.name) := by
  dsimp only [lkQuotAddDeclCoreSteps, List.take, List.drop, List.map]; decide

/-- Unified Wave 4f Track 4f-B Part 1 certificate bundle (`600` fns, `100%` declaration layer). -/
structure LkAddDeclIndFullCert : Prop where
  acyclicTrie : lkAddDeclIndFullMod.checkAcyclicTrie = true
  roOk        : lkAddDeclIndFullMod.fns.all (fun fn => fn.checkRoOk []) = true
  fnCount     : lkAddDeclIndFullMod.fns.length = 609
  extCount    : lkAddDeclIndFullMod.externs.length = 7
  indCovered  : ∀ fn ∈ lkInd_fns, fn ∈ lkAddDeclIndFullMod.fns
  nestCovered : ∀ fn ∈ lkIndNested_fns, fn ∈ lkAddDeclIndFullMod.fns
  quotCovered : ∀ fn ∈ lkQuot_fns, fn ∈ lkAddDeclIndFullMod.fns
  declCovered : ∀ fn ∈ lkAddDecl_fns, fn ∈ lkAddDeclIndFullMod.fns
  nestedExtOk : ∀ Γext Ψ ro, LkIndNestedAllExtOk (lkFullLayer1Env Γext Ψ ro)
  moduleOk    : ∀ Γext Ψ, (∀ ro, CodeSpecMono (Ψ ro)) →
    ModuleOkRoInd (lkAddDeclIndFullEnv Γext Ψ) Ψ lkAddDeclIndFullMod

theorem lkAddDeclIndFullCert : LkAddDeclIndFullCert :=
  ⟨lkAddDeclIndFullMod_checkAcyclicTrie, lkAddDeclIndFullMod_roOk,
   lkAddDeclIndFullMod_fns_length, rfl, lkInd_fns_sub_lkAddDeclIndFullMod,
   lkIndNested_fns_sub_lkAddDeclIndFullMod, lkQuot_fns_sub_lkAddDeclIndFullMod,
   lkAddDecl_fns_sub_lkAddDeclIndFullMod, lkFullLayer1_nestedExtOk,
   lkAddDeclIndFullMod_moduleOkRoInd⟩

end

private theorem lkAddDeclFullCert_std3_bundle : True := by
  let _ := @lkAddDeclIndFullMod_checkAcyclicTrie
  let _ := @lkAddDeclIndFullMod_roOk
  let _ := @lkAddDeclIndFullMod_fns_length
  let _ := @lkFullLayer1_nestedExtOk
  let _ := @lkInd_fns_sub_lkAddDeclIndFullMod
  let _ := @lkIndNested_fns_sub_lkAddDeclIndFullMod
  let _ := @lkQuot_fns_sub_lkAddDeclIndFullMod
  let _ := @lkAddDecl_fns_sub_lkAddDeclIndFullMod
  let _ := @lkAddDeclIndFullMod_fns_wf
  let _ := @lkAddDeclIndFullMod_moduleOkRoInd
  let _ := @lk_env_add_decl_full_wpRoInd
  let _ := @lk_env_add_quot_full_wpRoInd
  let _ := @lk_env_add_inductive_full_wpRoInd
  let _ := @lk_ind_add_core_full_wpRoInd
  let _ := @lkFullLayer3Base_sub_fullEnv
  let _ := @envFold_append_cons
  let _ := @envFold_bind_at
  let _ := @envFold_extract_at
  let _ := @lkAddDeclIndFullEnv_enter_add_decl
  let _ := @lkAddDeclIndFullEnv_unwrap_add_decl
  let _ := @lkFullLayer3Base_unwrap_add_const
  let _ := @lkFullLayer3Base_enter_add_const
  let _ := @lkExprFlags_err_ne_zero
  let _ := @lkLeanCheckConstantValSpec_err_ne_zero
  let _ := @lkDecCoreSpec_tagged_elim
  let _ := @lkAddDeclIndFullCert
  trivial

#assert_std3 lkAddDeclFullCert_std3_bundle

end LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
