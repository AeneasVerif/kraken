/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.Cert
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpEmbed
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Fast Layer-1 Runtime, HashMap/PSet, Core (`Name`/`Level`/`Expr`), & `Env/Decl` Capabilities
(`SingleFile/FullWpL1Env`)

Architecture-free (`0` ISA imports, `0` `Core.Cert` imports, `0` `lkHashStrBlocks` in `#assert_std3`
closure, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`):

1. **`sfCanonΓL1_embeds_rtCore`:** embeds all core `LeanObj` RC/ctor/string fns +
`lk_nat_to_u64_sat`
   + `lk_nat_beq` + all `12` live `HashMap`/`PtrPairSet` fns directly from `Runtime/Cert.lean` into
   `sfCanonΓL1 lkSfRtLiveMod ro` (auto-lifted to Arm64 SWAR via `foldFnEnv_rtLive_le_swar`!).
2. **Region/Core Bridge Specs:** `lk_alloc_ctor` (`lkAllocCtorRegionSpec`), `lk_alloc_string`
   (`lkAllocStringRegionSpec`), `lk_dec` (`lkDecCoreSpec`), `lk_expr_data` (`lkExprDataSpec`),
   `lk_ctor_{get,set}_uint32`.
3. **Core `Name`/`Level`/`Expr` Constructors & Accessors:**
   `lk_mix_hash`, `lk_mix_hash32`, `lk_name_anon`, `lk_name_hash`, `lk_string_eq`, `lk_list_nil`,
   `lk_level_{zero,mk_data,data,hash,has_mvar,has_param,mk_succ}`,
   `lk_expr_{mk_data,mk_sort,hash,approx_depth,has_fvar,has_expr_mvar,has_level_mvar,
   has_level_param,has_mvar,has_loose_bvars}`.
4. **Core `Env/Decl` Constructors & Accessors:**
   `lk_rh_opaque`, `lk_cval_{mk,name,lparams,type}`, `lk_defn_val_{mk,value,hints,safety}`,
   `lk_cinfo_{mk_tag,mk_defn,kind,val,to_cval,name,lparams,type}`,
   `lk_decl_{mk_wrap,mk_defn,kind,val}`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env

open LeanQbe.T
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.Cert
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.ExprEq
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpEmbed
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.FullWpL1Env leaked arch imports: {arch.toList}"

public section

attribute [local irreducible] sfCanonΓL1

private theorem list_sublist_of_filter_eq {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : ys.filter p = xs) : List.Sublist xs ys :=
  h ▸ List.filter_sublist

private theorem allFns_of_mem_wf {fs : List Fn} (h : ∀ f ∈ fs, f.Wf) : AllFns Fn.Wf fs := by
  induction fs with
  | nil => trivial
  | cons g gs ih => exact ⟨h g List.mem_cons_self, ih fun f hf => h f (List.mem_cons_of_mem _ hf)⟩

private theorem mem_wf_of_allFns {fs : List Fn} (h : AllFns Fn.Wf fs) : ∀ f ∈ fs, f.Wf := by
  induction fs with
  | nil => intro _ hf; cases hf
  | cons g gs ih =>
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf'
    · exact h.1
    · exact ih h.2 f hf'

private theorem lkCoreDecl_sublist_rtCoreEnv :
    List.Sublist (lkCoreFullMod.fns ++ lkDecl_fns) lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  exact List.sublist_append_left _ _ |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)

/-! ## 1. Embedding Core `LeanObj` + `Mpz` + `HashMap`/`PSet` Functions from `Runtime/Cert.lean` -/

/-- Exact 25 core `LeanObj` + `Mpz` functions in `lkObj_fns ++ lkMpz_fns` order. -/
@[expose] def sfRtObjLive_fns : List Fn :=
  [ lk_box, lk_unbox, lk_is_scalar, lk_obj_tag
  , lk_inc_n, lk_inc, lk_del_push, lk_dec_child, lk_drop_children, lk_dec
  , lk_alloc_ctor, lk_ctor_get, lk_ctor_set
  , lk_ctor_get_uint8, lk_ctor_set_uint8
  , lk_ctor_get_uint32, lk_ctor_set_uint32
  , lk_ctor_get_uint64, lk_ctor_set_uint64
  , lk_expr_data, lk_alloc_string, lk_string_size, lk_string_len, lk_string_byte_at
  , lk_nat_to_u64_sat, lk_nat_beq ]

/-- Exact 12 live `HashMap` / `PtrPairSet` functions in `lkHashMap_fns` order. -/
@[expose] def sfHmapPsetLive_fns : List Fn :=
  [ lk_hash_u64, lk_hash_pair, lk_hmap_init, lk_hmap_destroy, lk_hmap_rehash
  , lk_hmap_get_or, lk_hmap_insert, lk_pset_init, lk_pset_destroy, lk_pset_rehash
  , lk_pset_contains, lk_pset_insert ]

/-- **All `26` core `LeanObj`/`Mpz` + `12` `HashMap`/`PSet` functions embed directly from
`Runtime/Cert.lean` into `sfCanonΓL1 lkSfRtLiveMod ro` (`0` `lkHashStrBlocks`, `< 1s`)!** -/
theorem sfCanonΓL1_embeds_rtCore (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    ∀ f ∈ sfRtObjLive_fns ++ sfHmapPsetLive_fns,
      ∀ xs m Q E E', lkRuntimeCertEnv f.name f.as f.rs xs m Q E →
        sfCanonΓL1 lkSfRtLiveMod ro f.name f.as f.rs xs m Q E' := by
  let keep := fun f : Fn => sfIsLiveName f.name
  let mhLive := c0MultiHeapMod.fns.filter keep
  let objPart : List Fn :=
    [ lk_box, lk_unbox, lk_is_scalar, lk_obj_tag
    , lk_inc_n, lk_inc, lk_del_push, lk_dec_child, lk_drop_children, lk_dec
    , lk_alloc_ctor, lk_ctor_get, lk_ctor_set
    , lk_ctor_get_uint8, lk_ctor_set_uint8
    , lk_ctor_get_uint32, lk_ctor_set_uint32
    , lk_ctor_get_uint64, lk_ctor_set_uint64
    , lk_expr_data, lk_alloc_string, lk_string_size, lk_string_len, lk_string_byte_at ]
  let mpzPart : List Fn := [lk_nat_to_u64_sat, lk_nat_beq]
  have hSubObj : List.Sublist objPart lkObj_fns :=
    list_sublist_of_filter_eq (fun f => (objPart.map Fn.name).contains f.name) rfl
  have hSubMpz : List.Sublist mpzPart lkMpz_fns :=
    list_sublist_of_filter_eq (fun f => (mpzPart.map Fn.name).contains f.name) rfl
  have hSubBridge : List.Sublist (c0MultiHeapMod.fns ++ sfRtObjLive_fns) lkMpzBridgeMod.fns := by
    dsimp only [lkMpzBridgeMod, sfRtObjLive_fns]
    have h0 :=
      (List.Sublist.refl c0MultiHeapMod.fns).trans (List.sublist_append_left _ lkMpzLimbPrims)
    simpa [objPart, mpzPart, List.append_assoc] using (h0.append hSubObj).append hSubMpz
  have hSubExpr : List.Sublist (c0MultiHeapMod.fns ++ sfRtObjLive_fns) lkExprMod.fns := by
    dsimp only [lkExprMod, lkLevelMod, lkNameMod]
    exact hSubBridge.trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))
  have hSubHm : List.Sublist sfHmapPsetLive_fns lkHashMap_fns :=
    list_sublist_of_filter_eq (fun f => (sfHmapPsetLive_fns.map Fn.name).contains f.name) rfl
  have hSubCore : List.Sublist (c0MultiHeapMod.fns ++ sfRtObjLive_fns ++ sfHmapPsetLive_fns)
      lkCoreFullMod.fns := by
    have hEq : List.Sublist ((c0MultiHeapMod.fns ++ sfRtObjLive_fns) ++ sfHmapPsetLive_fns)
        lkExprEqMod.fns := by
      dsimp only [lkExprEqMod]
      exact (hSubExpr.append hSubHm).trans (List.sublist_append_left _ _)
    dsimp only [lkCoreFullMod]
    exact hEq.trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))
  have hSub0 := sublist_rtLive_filter_split
    (hSubCore.trans ((List.sublist_append_left _ lkDecl_fns).trans lkCoreDecl_sublist_rtCoreEnv))
  have hLiveTail : (sfRtObjLive_fns ++ sfHmapPsetLive_fns).filter keep =
      sfRtObjLive_fns ++ sfHmapPsetLive_fns := by
    have hall : ((sfRtObjLive_fns ++ sfHmapPsetLive_fns).map Fn.name).all sfIsLiveName = true := by
      t_kernel_rfl
    exact List.filter_eq_self.mpr fun f hf =>
      List.all_eq_true.mp hall f.name (List.mem_map_of_mem hf)
  have hSub : List.Sublist (mhLive ++ (sfRtObjLive_fns ++ sfHmapPsetLive_fns))
      lkSfRtLiveMod.fns := by
    rw [List.append_assoc, List.filter_append, hLiveTail] at hSub0; exact hSub0
  let Mlive : Module :=
    { fns := mhLive ++ (sfRtObjLive_fns ++ sfHmapPsetLive_fns), externs := [], exits := [] }
  have hchk : Mlive.checkAcyclicTrie = true := by t_kernel_rfl
  have hSubObjCert : List.Sublist objPart lkLeanObjCert_fns :=
    list_sublist_of_filter_eq (fun f => (objPart.map Fn.name).contains f.name) rfl
  have hSubMpzCert : List.Sublist mpzPart lkMpzCert_fns :=
    list_sublist_of_filter_eq (fun f => (mpzPart.map Fn.name).contains f.name) rfl
  have hSubContCert : List.Sublist sfHmapPsetLive_fns lkContainersCert_fns :=
    list_sublist_of_filter_eq (fun f => (sfHmapPsetLive_fns.map Fn.name).contains f.name) rfl
  have hInRt : ∀ f ∈ Mlive.fns, f ∈ lkRuntimeCertMod.fns := by
    intro f hf
    dsimp only [Mlive] at hf
    rcases List.mem_append.mp hf with h1 | h2
    · dsimp only [lkRuntimeCertMod]
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mp h1).1)))
    · rcases List.mem_append.mp h2 with hobj | hcont
      · have hsp : sfRtObjLive_fns = objPart ++ mpzPart := rfl
        rw [hsp] at hobj
        rcases List.mem_append.mp hobj with ho | hm
        · dsimp only [lkRuntimeCertMod]
          exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (hSubObjCert.subset ho)))
        · dsimp only [lkRuntimeCertMod]
          exact List.mem_append_left _ (List.mem_append_right _ (hSubMpzCert.subset hm))
      · dsimp only [lkRuntimeCertMod]
        exact List.mem_append_right _ (hSubContCert.subset hcont)
  have hwfLive : AllFns Fn.Wf Mlive.fns :=
    allFns_of_mem_wf fun f hf => mem_wf_of_allFns lkRuntimeCertMod_allFns_wf f (hInRt f hf)
  have hndLive : (Mlive.fns.map Fn.name).Nodup := hnd.sublist (hSub.map Fn.name)
  have hOk : ModuleOk lkRuntimeCertEnv Mlive := by
    refine ⟨by simpa [Module.namesNodup, Module.names, Mlive] using hndLive,
      fun pre f post hsp => ?_⟩
    have hfRt : f ∈ lkRuntimeCertMod.fns :=
      hInRt f (hsp ▸ List.mem_append_right _ List.mem_cons_self)
    obtain ⟨preR, postR, hspR⟩ := List.append_of_mem hfRt
    have hMf := lkRuntimeCertMod_moduleOk.fnsOk preR f postR hspR
    have hc := (module_callsOk_of_checkAcyclicTrie hchk hwfLive pre f post hsp).2
    exact ⟨hMf.1, by simpa [Mlive] using hc, hMf.2.2⟩
  intro f hf xs m Q E E' hΓ
  unfold sfCanonΓL1
  generalize lkSfRtLiveMod.fns = fnsL at hnd hSub ⊢
  exact foldFnEnv_embeds_moduleOk_sublist (Ψ := sfBotCodeSpec)
    (fun _ _ _ _ _ _ _ _ h => False.elim h) hnd hSub hOk rfl rfl f
    (List.mem_append_right _ hf) xs m Q E E' hΓ

/-- Helper extracting `Γ.Has` for any `f ∈ sfRtObjLive_fns ++ sfHmapPsetLive_fns` directly from
`lkRuntimeCertEnv_sat`. -/
theorem sfCanonΓL1_has_rtCore (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {f : Fn} (hf : f ∈ sfRtObjLive_fns ++ sfHmapPsetLive_fns)
    {nm : Sym} {as rs : List Ty} {S : Spec as rs}
    (hnm : f.name = nm) (has : f.as = as) (hrs : f.rs = rs)
    (he : ⟨nm, as, rs, S, false⟩ ∈ lkRuntimeCertSpecs) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S := by
  subst hnm; subst has; subst hrs
  exact fun xs m Q X hs =>
    sfCanonΓL1_embeds_rtCore ro hnd f hf xs m Q X X
      (Env.Sat.has_of_noExit_false lkRuntimeCertEnv_sat he rfl xs m Q X hs)

/-! ## 2. Fast Single-Function Core & Decl Lifters (`0` `lkHashStrBlocks`) -/

private theorem lkCorePrim_has (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {callees : List Fn} {f : Fn} {S : Spec f.as f.rs}
    (hSub : List.Sublist (callees ++ [f]) lkCoreFullMod.fns)
    (hLive : ((callees ++ [f]).map Fn.name).all sfIsLiveName = true)
    (hwf : f.Wf)
    (hchk : Module.checkFnsCallsOk [] (callees.map Fn.sig) [] [f] = true)
    (hnoInd : fnNoCallInd f = true)
    (hxf : S.XFree)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp (sfCanonΓL1 lkSfRtLiveMod ro) f.body xs m Q (fun _ _ _ _ => False)) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := by
  have hSub0 := sublist_rtLive_filter_split
    (hSub.trans ((List.sublist_append_left _ lkDecl_fns).trans lkCoreDecl_sublist_rtCoreEnv))
  have hfLive : (callees ++ [f]).filter (fun g => sfIsLiveName g.name) = callees ++ [f] :=
    List.filter_eq_self.mpr fun g hg => List.all_eq_true.mp hLive g.name (List.mem_map_of_mem hg)
  rw [hfLive] at hSub0
  have hcalls : f.callsOk (callees.map Fn.sig ++ []) [] := by
    have hc := Module.checkFnsCallsOk_ok [] (callees.map Fn.sig) [] [f] [] f [] hchk rfl
    simpa using hc
  unfold sfCanonΓL1 at hwp ⊢
  generalize lkSfRtLiveMod.fns = fnsL at hnd hSub0 hwp ⊢
  exact foldFnEnv_has_of_sublist_prefix (Ψ := sfBotCodeSpec) (extSigs := [])
    (fun _ _ _ _ _ _ _ _ h => False.elim h) hnd hSub0 (fun _ h => nomatch h)
    hwf hcalls hnoInd hxf hwp

private theorem lkDeclPrim_has (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {coreCallees declCallees : List Fn} {f : Fn} {S : Spec f.as f.rs}
    (hCore : List.Sublist coreCallees lkCoreFullMod.fns)
    (hDecl : List.Sublist (declCallees ++ [f]) lkDecl_fns)
    (hLive : ((coreCallees ++ declCallees ++ [f]).map Fn.name).all sfIsLiveName = true)
    (hwf : f.Wf)
    (hchk : Module.checkFnsCallsOk [] ((coreCallees ++ declCallees).map Fn.sig) [] [f] = true)
    (hnoInd : fnNoCallInd f = true)
    (hxf : S.XFree)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp (sfCanonΓL1 lkSfRtLiveMod ro) f.body xs m Q (fun _ _ _ _ => False)) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := by
  have hSubBoth : List.Sublist ((coreCallees ++ declCallees) ++ [f])
      (lkCoreFullMod.fns ++ lkDecl_fns) := by
    simpa [List.append_assoc] using hCore.append hDecl
  have hSub0 := sublist_rtLive_filter_split (hSubBoth.trans lkCoreDecl_sublist_rtCoreEnv)
  have hfLive : ((coreCallees ++ declCallees) ++ [f]).filter (fun g => sfIsLiveName g.name) =
      (coreCallees ++ declCallees) ++ [f] :=
    List.filter_eq_self.mpr fun g hg => List.all_eq_true.mp hLive g.name (List.mem_map_of_mem hg)
  rw [hfLive] at hSub0
  have hcalls : f.callsOk ((coreCallees ++ declCallees).map Fn.sig ++ []) [] := by
    have hc := Module.checkFnsCallsOk_ok [] ((coreCallees ++ declCallees).map Fn.sig) [] [f]
      [] f [] hchk rfl
    simpa using hc
  unfold sfCanonΓL1 at hwp ⊢
  generalize lkSfRtLiveMod.fns = fnsL at hnd hSub0 hwp ⊢
  exact foldFnEnv_has_of_sublist_prefix (Ψ := sfBotCodeSpec) (extSigs := [])
    (fun _ _ _ _ _ _ _ _ h => False.elim h) hnd hSub0 (fun _ h => nomatch h)
    hwf hcalls hnoInd hxf hwp

/-! ### 2a. Region/Core Runtime Bridge Specs (`lkAllocCtorRegionSpec`, `lkDecCoreSpec`, etc.) -/

theorem sfCanonΓL1_has_obj_tag (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_obj_tag" lkObjTagSpec :=
  sfCanonΓL1_has_rtCore ro hnd (f := lk_obj_tag) (by simp [sfRtObjLive_fns]) rfl rfl rfl
    (by simp [lkRuntimeCertSpecs, lkLeanObjCertSpecs])

theorem sfCanonΓL1_has_inc (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_inc" lkIncSpec :=
  sfCanonΓL1_has_rtCore ro hnd (f := lk_inc) (by simp [sfRtObjLive_fns]) rfl rfl rfl
    (by simp [lkRuntimeCertSpecs, lkLeanObjCertSpecs])

theorem sfCanonΓL1_has_ctor_get (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ctor_get" lkCtorGetSpec :=
  sfCanonΓL1_has_rtCore ro hnd (f := lk_ctor_get) (by simp [sfRtObjLive_fns]) rfl rfl rfl
    (by simp [lkRuntimeCertSpecs, lkLeanObjCertSpecs])

theorem sfCanonΓL1_has_ctor_set (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ctor_set" lkCtorSetSpec :=
  sfCanonΓL1_has_rtCore ro hnd (f := lk_ctor_set) (by simp [sfRtObjLive_fns]) rfl rfl rfl
    (by simp [lkRuntimeCertSpecs, lkLeanObjCertSpecs])

theorem sfCanonΓL1_has_ctor_get_u8 (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ctor_get_uint8" lkCtorGetU8Spec :=
  sfCanonΓL1_has_rtCore ro hnd (f := lk_ctor_get_uint8) (by simp [sfRtObjLive_fns]) rfl rfl rfl
    (by simp [lkRuntimeCertSpecs, lkLeanObjCertSpecs])

theorem sfCanonΓL1_has_ctor_set_u8 (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ctor_set_uint8" lkCtorSetU8Spec :=
  sfCanonΓL1_has_rtCore ro hnd (f := lk_ctor_set_uint8) (by simp [sfRtObjLive_fns]) rfl rfl rfl
    (by simp [lkRuntimeCertSpecs, lkLeanObjCertSpecs])

theorem sfCanonΓL1_has_ctor_get_u64 (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ctor_get_uint64" lkCtorGetU64Spec :=
  sfCanonΓL1_has_rtCore ro hnd (f := lk_ctor_get_uint64) (by simp [sfRtObjLive_fns]) rfl rfl rfl
    (by simp [lkRuntimeCertSpecs, lkLeanObjCertSpecs])

theorem sfCanonΓL1_has_ctor_set_u64 (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ctor_set_uint64" lkCtorSetU64Spec :=
  sfCanonΓL1_has_rtCore ro hnd (f := lk_ctor_set_uint64) (by simp [sfRtObjLive_fns]) rfl rfl rfl
    (by simp [lkRuntimeCertSpecs, lkLeanObjCertSpecs])

theorem sfCanonΓL1_has_string_size (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_string_size" lkStringSizeSpec :=
  sfCanonΓL1_has_rtCore ro hnd (f := lk_string_size) (by simp [sfRtObjLive_fns]) rfl rfl rfl
    (by simp [lkRuntimeCertSpecs, lkLeanObjCertSpecs])

theorem sfCanonΓL1_has_string_byte_at (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_string_byte_at" lkStringByteAtSpec :=
  sfCanonΓL1_has_rtCore ro hnd (f := lk_string_byte_at) (by simp [sfRtObjLive_fns]) rfl rfl rfl
    (by simp [lkRuntimeCertSpecs, lkLeanObjCertSpecs])

theorem sfCanonΓL1_has_dec_cert (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_dec" lkDecCertSpec :=
  sfCanonΓL1_has_rtCore ro hnd (f := lk_dec) (by simp [sfRtObjLive_fns]) rfl rfl rfl
    (by simp [lkRuntimeCertSpecs, lkLeanObjCertSpecs])

theorem sfCanonΓL1_has_dec_core (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_dec" lkDecCoreSpec := by
  have hDrop : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_drop_children" lkDropChildrenFullSpec :=
    fun xs m Q X hs =>
      sfCanonΓL1_has_rtCore ro hnd (f := lk_drop_children) (nm := "lk_drop_children")
        (S := lkDropChildrenCertSpec) (by simp [sfRtObjLive_fns]) rfl rfl rfl
        (by simp [lkRuntimeCertSpecs, lkLeanObjCertSpecs]) xs m Q X (Or.inl hs)
  have hFr := sfCanonΓL1_has_mheap_free ro hnd
  refine lkCorePrim_has (callees := [c0_mheap_free, lk_drop_children]) (f := lk_dec)
    ro hnd ?_ (by t_kernel_rfl) lk_dec_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_dec_core_wp _ hDrop hFr xs m Q _ hs)
  have h1 : List.Sublist [c0_mheap_free] c0MultiHeapMod.fns :=
    list_sublist_of_filter_eq (fun f => f.name == "c0_mheap_free") rfl
  have h2 : List.Sublist [lk_drop_children, lk_dec] lkObj_fns :=
    list_sublist_of_filter_eq
      (fun f => f.name == "lk_drop_children" || f.name == "lk_dec") rfl
  have hB : List.Sublist ([c0_mheap_free] ++ [lk_drop_children, lk_dec]) lkMpzBridgeMod.fns := by
    dsimp only [lkMpzBridgeMod]
    exact ((h1.trans (List.sublist_append_left _ lkMpzLimbPrims)).append h2).trans
      (List.sublist_append_left _ _)
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod]
  exact hB.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))))

theorem sfCanonΓL1_has_alloc_ctor_region (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_alloc_ctor" lkAllocCtorRegionSpec := by
  have hMal := sfCanonΓL1_has_mheap_malloc ro hnd
  refine lkCorePrim_has (callees := [c0_mheap_malloc]) (f := lk_alloc_ctor)
    ro hnd ?_ (by t_kernel_rfl) lk_alloc_ctor_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => env_lk_alloc_ctor_wp _ hMal xs m Q _ hs)
  have h1 : List.Sublist [c0_mheap_malloc] c0MultiHeapMod.fns :=
    list_sublist_of_filter_eq (fun f => f.name == "c0_mheap_malloc") rfl
  have h2 : List.Sublist [lk_alloc_ctor] lkObj_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_alloc_ctor") rfl
  have hB : List.Sublist ([c0_mheap_malloc] ++ [lk_alloc_ctor]) lkMpzBridgeMod.fns := by
    dsimp only [lkMpzBridgeMod]
    exact ((h1.trans (List.sublist_append_left _ lkMpzLimbPrims)).append h2).trans
      (List.sublist_append_left _ _)
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod]
  exact hB.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))))

theorem sfCanonΓL1_has_alloc_string_region (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_alloc_string" lkAllocStringRegionSpec := by
  have hMal := sfCanonΓL1_has_mheap_malloc ro hnd
  refine lkCorePrim_has (callees := [c0_mheap_malloc]) (f := lk_alloc_string)
    ro hnd ?_ (by t_kernel_rfl) lk_alloc_string_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_alloc_string_region_wp _ hMal xs m Q _ hs)
  have h1 : List.Sublist [c0_mheap_malloc] c0MultiHeapMod.fns :=
    list_sublist_of_filter_eq (fun f => f.name == "c0_mheap_malloc") rfl
  have h2 : List.Sublist [lk_alloc_string] lkObj_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_alloc_string") rfl
  have hB : List.Sublist ([c0_mheap_malloc] ++ [lk_alloc_string]) lkMpzBridgeMod.fns := by
    dsimp only [lkMpzBridgeMod]
    exact ((h1.trans (List.sublist_append_left _ lkMpzLimbPrims)).append h2).trans
      (List.sublist_append_left _ _)
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod]
  exact hB.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))))

theorem sfCanonΓL1_has_expr_data (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_data" lkExprDataSpec := by
  refine lkCorePrim_has (callees := []) (f := lk_expr_data)
    ro hnd ?_ (by t_kernel_rfl) lk_expr_data_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => env_lk_expr_data_wp _ xs m Q _ hs)
  have h2 : List.Sublist [lk_expr_data] lkObj_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_expr_data") rfl
  dsimp only [List.nil_append, lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod,
    lkMpzBridgeMod]
  exact h2.trans ((List.sublist_append_right _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))))))

/-! ### 2b. Core `Name`/`Level`/`Expr` Constructors & Accessors (`0` `lkHashStrBlocks`) -/

theorem sfCanonΓL1_has_mix_hash (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_mix_hash" lkMixHashSpec := by
  refine lkCorePrim_has (callees := []) (f := lk_mix_hash) ro hnd ?_ (by t_kernel_rfl)
    lk_mix_hash_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_mix_hash_wp _ xs m Q _ hs)
  have h1 : List.Sublist [lk_mix_hash] lkName_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_mix_hash") rfl
  dsimp only [List.nil_append, lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod]
  exact h1.trans ((List.sublist_append_right _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    (List.sublist_append_left _ _))))))))

theorem sfCanonΓL1_has_name_anon (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_anon" lkNameAnonSpec := by
  refine lkCorePrim_has (callees := []) (f := lk_name_anon) ro hnd ?_ (by t_kernel_rfl)
    lk_name_anon_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_name_anon_wp _ xs m Q _ hs)
  have h1 : List.Sublist [lk_name_anon] lkName_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_name_anon") rfl
  dsimp only [List.nil_append, lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod]
  exact h1.trans ((List.sublist_append_right _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    (List.sublist_append_left _ _))))))))

theorem sfCanonΓL1_has_name_hash (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_hash" lkNameHashSpec := by
  have hGet := sfCanonΓL1_has_ctor_get_u64 ro hnd
  refine lkCorePrim_has (callees := [lk_ctor_get_uint64]) (f := lk_name_hash) ro hnd ?_
    (by t_kernel_rfl) lk_name_hash_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_name_hash_wp _ hGet xs m Q _ hs)
  have hL : List.Sublist [lk_ctor_get_uint64] lkMpzBridgeMod.fns := by
    have hObj : List.Sublist [lk_ctor_get_uint64] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_ctor_get_uint64") rfl
    dsimp only [lkMpzBridgeMod]
    exact hObj.trans ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _))
  have hR : List.Sublist [lk_name_hash] lkName_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_name_hash") rfl
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod]
  exact (hL.append hR).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    (List.sublist_append_left _ _)))))))

theorem sfCanonΓL1_has_string_eq (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_string_eq" lkStringEqSpec := by
  have hSz := sfCanonΓL1_has_string_size ro hnd
  have hAt := sfCanonΓL1_has_string_byte_at ro hnd
  refine lkCorePrim_has (callees := [lk_string_size, lk_string_byte_at]) (f := lk_string_eq)
    ro hnd ?_ (by t_kernel_rfl) lk_string_eq_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_string_eq_wp _ hSz hAt xs m Q _ hs)
  have hL : List.Sublist [lk_string_size, lk_string_byte_at] lkMpzBridgeMod.fns := by
    have hObj : List.Sublist [lk_string_size, lk_string_byte_at] lkObj_fns :=
      list_sublist_of_filter_eq
        (fun f => f.name == "lk_string_size" || f.name == "lk_string_byte_at") rfl
    dsimp only [lkMpzBridgeMod]
    exact hObj.trans ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _))
  have hR : List.Sublist [lk_string_eq] lkName_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_string_eq") rfl
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod]
  exact (hL.append hR).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    (List.sublist_append_left _ _)))))))

theorem sfCanonΓL1_has_list_nil (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_list_nil" lkListNilSpec := by
  refine lkCorePrim_has (callees := []) (f := lk_list_nil) ro hnd ?_ (by t_kernel_rfl)
    lk_list_nil_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_list_nil_wp _ xs m Q _ hs)
  have h1 : List.Sublist [lk_list_nil] lkLevel_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_list_nil") rfl
  dsimp only [List.nil_append, lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod]
  exact h1.trans ((List.sublist_append_right _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))))))

theorem sfCanonΓL1_has_level_zero (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_zero" lkLevelZeroSpec := by
  refine lkCorePrim_has (callees := []) (f := lk_level_zero) ro hnd ?_ (by t_kernel_rfl)
    lk_level_zero_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_level_zero_wp _ xs m Q _ hs)
  have h1 : List.Sublist [lk_level_zero] lkLevel_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_level_zero") rfl
  dsimp only [List.nil_append, lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod]
  exact h1.trans ((List.sublist_append_right _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))))))

theorem sfCanonΓL1_has_level_mk_data (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_mk_data" lkLevelMkDataSpec := by
  refine lkCorePrim_has (callees := []) (f := lk_level_mk_data) ro hnd ?_ (by t_kernel_rfl)
    lk_level_mk_data_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_level_mk_data_wp _ xs m Q _ hs)
  have h1 : List.Sublist [lk_level_mk_data] lkLevel_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_level_mk_data") rfl
  dsimp only [List.nil_append, lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod]
  exact h1.trans ((List.sublist_append_right _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))))))

theorem sfCanonΓL1_has_level_data (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_data" lkLevelDataSpec := by
  have hED := sfCanonΓL1_has_expr_data ro hnd
  refine lkCorePrim_has (callees := [lk_expr_data]) (f := lk_level_data) ro hnd ?_ (by t_kernel_rfl)
    lk_level_data_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_level_data_wp _ hED xs m Q _ hs)
  have hL : List.Sublist [lk_expr_data] lkNameMod.fns := by
    have hObj : List.Sublist [lk_expr_data] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_expr_data") rfl
    dsimp only [lkNameMod, lkMpzBridgeMod]
    exact hObj.trans ((List.sublist_append_right _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))
  have hR : List.Sublist [lk_level_data] lkLevel_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_level_data") rfl
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod]
  exact (hL.append hR).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))

theorem sfCanonΓL1_has_level_hash (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_hash" lkLevelHashSpec := by
  have hLD := sfCanonΓL1_has_level_data ro hnd
  refine lkCorePrim_has (callees := [lk_level_data]) (f := lk_level_hash) ro hnd ?_
    (by t_kernel_rfl) lk_level_hash_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_level_hash_wp _ hLD xs m Q _ hs)
  have h1 : List.Sublist [lk_level_data, lk_level_hash] lkLevel_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_level_data" || f.name == "lk_level_hash") rfl
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod]
  exact h1.trans ((List.sublist_append_right _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))))))

theorem sfCanonΓL1_has_level_has_mvar (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_has_mvar" lkLevelHasMVarSpec := by
  have hLD := sfCanonΓL1_has_level_data ro hnd
  refine lkCorePrim_has (callees := [lk_level_data]) (f := lk_level_has_mvar) ro hnd ?_
    (by t_kernel_rfl) lk_level_has_mvar_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_level_has_mvar_wp _ hLD xs m Q _ hs)
  have h1 : List.Sublist [lk_level_data, lk_level_has_mvar] lkLevel_fns :=
    list_sublist_of_filter_eq
      (fun f => f.name == "lk_level_data" || f.name == "lk_level_has_mvar") rfl
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod]
  exact h1.trans ((List.sublist_append_right _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))))))

theorem sfCanonΓL1_has_level_has_param (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_has_param" lkLevelHasParamSpec := by
  have hLD := sfCanonΓL1_has_level_data ro hnd
  refine lkCorePrim_has (callees := [lk_level_data]) (f := lk_level_has_param) ro hnd ?_
    (by t_kernel_rfl) lk_level_has_param_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_level_has_param_wp _ hLD xs m Q _ hs)
  have h1 : List.Sublist [lk_level_data, lk_level_has_param] lkLevel_fns :=
    list_sublist_of_filter_eq
      (fun f => f.name == "lk_level_data" || f.name == "lk_level_has_param") rfl
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod]
  exact h1.trans ((List.sublist_append_right _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))))))

theorem sfCanonΓL1_has_level_mk_succ (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_mk_succ" lkLevelMkSuccSpec := by
  have hLD := sfCanonΓL1_has_level_data ro hnd
  have hDec := sfCanonΓL1_has_dec_core ro hnd
  have hMix := sfCanonΓL1_has_mix_hash ro hnd
  have hMkD := sfCanonΓL1_has_level_mk_data ro hnd
  have hAlloc := sfCanonΓL1_has_alloc_ctor_region ro hnd
  have hSet := sfCanonΓL1_has_ctor_set ro hnd
  have hSetU64 := sfCanonΓL1_has_ctor_set_u64 ro hnd
  refine lkCorePrim_has
    (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64,
      lk_mix_hash, lk_level_mk_data, lk_level_data])
    (f := lk_level_mk_succ) ro hnd ?_ (by t_kernel_rfl) lk_level_mk_succ_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_level_mk_succ_wp _ hLD hDec hMix hMkD hAlloc hSet hSetU64 xs m Q _ hs)
  have hObj : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64] lkObj_fns :=
    list_sublist_of_filter_eq (fun f =>
      (["lk_dec", "lk_alloc_ctor", "lk_ctor_set", "lk_ctor_set_uint64"] : List Sym).contains f.name)
      rfl
  have hMixSub : List.Sublist [lk_mix_hash] lkName_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_mix_hash") rfl
  have hNm : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64, lk_mix_hash]
      lkNameMod.fns := by
    dsimp only [lkNameMod, lkMpzBridgeMod]
    exact (hObj.trans ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _))).append
      hMixSub
  have hLev : List.Sublist [lk_level_mk_data, lk_level_data, lk_level_mk_succ] lkLevel_fns :=
    list_sublist_of_filter_eq (fun f =>
      (["lk_level_mk_data", "lk_level_data", "lk_level_mk_succ"] : List Sym).contains f.name) rfl
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod]
  exact (hNm.append hLev).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))

theorem sfCanonΓL1_has_expr_mk_data (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_data" lkExprMkDataSpec := by
  refine lkCorePrim_has (callees := []) (f := lk_expr_mk_data) ro hnd ?_ (by t_kernel_rfl)
    lk_expr_mk_data_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_expr_mk_data_wp _ xs m Q _ hs)
  have h1 : List.Sublist [lk_expr_mk_data] lkExpr_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_expr_mk_data") rfl
  dsimp only [List.nil_append, lkCoreFullMod, lkExprEqMod, lkExprMod]
  exact h1.trans ((List.sublist_append_right _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    (List.sublist_append_left _ _))))))

theorem sfCanonΓL1_has_expr_mk_sort (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_sort" lkExprMkSortSpec := by
  have hDec := sfCanonΓL1_has_dec_core ro hnd
  have hAlloc := sfCanonΓL1_has_alloc_ctor_region ro hnd
  have hSet := sfCanonΓL1_has_ctor_set ro hnd
  have hSetU64 := sfCanonΓL1_has_ctor_set_u64 ro hnd
  have hMix := sfCanonΓL1_has_mix_hash ro hnd
  have hLH := sfCanonΓL1_has_level_hash ro hnd
  have hHM := sfCanonΓL1_has_level_has_mvar ro hnd
  have hHP := sfCanonΓL1_has_level_has_param ro hnd
  have hMkD := sfCanonΓL1_has_expr_mk_data ro hnd
  refine lkCorePrim_has
    (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64,
      lk_mix_hash, lk_level_hash, lk_level_has_mvar, lk_level_has_param, lk_expr_mk_data])
    (f := lk_expr_mk_sort) ro hnd ?_ (by t_kernel_rfl) lk_expr_mk_sort_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs =>
      lk_expr_mk_sort_wp _ hDec hAlloc hSet hSetU64 hMix hLH hHM hHP hMkD xs m Q _ hs)
  have hObj : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64] lkObj_fns :=
    list_sublist_of_filter_eq (fun f =>
      (["lk_dec", "lk_alloc_ctor", "lk_ctor_set", "lk_ctor_set_uint64"] : List Sym).contains f.name)
      rfl
  have hMixSub : List.Sublist [lk_mix_hash] lkName_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_mix_hash") rfl
  have hNm : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64, lk_mix_hash]
      lkNameMod.fns := by
    dsimp only [lkNameMod, lkMpzBridgeMod]
    exact (hObj.trans ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _))).append
      hMixSub
  have hLev : List.Sublist [lk_level_hash, lk_level_has_mvar, lk_level_has_param] lkLevel_fns :=
    list_sublist_of_filter_eq (fun f =>
      (["lk_level_hash", "lk_level_has_mvar", "lk_level_has_param"] : List Sym).contains f.name) rfl
  have hExp : List.Sublist [lk_expr_mk_data, lk_expr_mk_sort] lkExpr_fns :=
    list_sublist_of_filter_eq
      (fun f => f.name == "lk_expr_mk_data" || f.name == "lk_expr_mk_sort") rfl
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod]
  exact ((hNm.append hLev).append hExp).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    (List.sublist_append_left _ _)))))

private theorem lkExprData_sublist_core : List.Sublist [lk_expr_data] lkCoreFullMod.fns := by
  have hObj : List.Sublist [lk_expr_data] lkObj_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_expr_data") rfl
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod, lkMpzBridgeMod]
  exact hObj.trans ((List.sublist_append_right _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))))))

theorem sfCanonΓL1_has_expr_hash (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_hash" lkExprHashSpec := by
  have hED := sfCanonΓL1_has_expr_data ro hnd
  refine lkCorePrim_has (callees := [lk_expr_data]) (f := lk_expr_hash) ro hnd ?_
    (by t_kernel_rfl) lk_expr_hash_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_expr_hash_wp _ hED xs m Q _ hs)
  have hL : List.Sublist [lk_expr_data] lkLevelMod.fns := by
    have hObj : List.Sublist [lk_expr_data] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_expr_data") rfl
    dsimp only [lkLevelMod, lkNameMod, lkMpzBridgeMod]
    exact hObj.trans ((List.sublist_append_right _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))
  have hR : List.Sublist [lk_expr_hash] lkExpr_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_expr_hash") rfl
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod]
  exact (hL.append hR).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))))

theorem sfCanonΓL1_has_expr_has_fvar (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_has_fvar" lkExprHasFVarSpec := by
  have hED := sfCanonΓL1_has_expr_data ro hnd
  refine lkCorePrim_has (callees := [lk_expr_data]) (f := lk_expr_has_fvar) ro hnd ?_
    (by t_kernel_rfl) lk_expr_has_fvar_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_expr_has_fvar_wp _ hED xs m Q _ hs)
  have hL : List.Sublist [lk_expr_data] lkLevelMod.fns := by
    have hObj : List.Sublist [lk_expr_data] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_expr_data") rfl
    dsimp only [lkLevelMod, lkNameMod, lkMpzBridgeMod]
    exact hObj.trans ((List.sublist_append_right _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))
  have hR : List.Sublist [lk_expr_has_fvar] lkExpr_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_expr_has_fvar") rfl
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod]
  exact (hL.append hR).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))))

theorem sfCanonΓL1_has_expr_has_mvar (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_has_mvar" lkExprHasMVarSpec := by
  have hED := sfCanonΓL1_has_expr_data ro hnd
  refine lkCorePrim_has (callees := [lk_expr_data]) (f := lk_expr_has_mvar) ro hnd ?_
    (by t_kernel_rfl) lk_expr_has_mvar_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_expr_has_mvar_wp _ hED xs m Q _ hs)
  have hL : List.Sublist [lk_expr_data] lkLevelMod.fns := by
    have hObj : List.Sublist [lk_expr_data] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_expr_data") rfl
    dsimp only [lkLevelMod, lkNameMod, lkMpzBridgeMod]
    exact hObj.trans ((List.sublist_append_right _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))
  have hR : List.Sublist [lk_expr_has_mvar] lkExpr_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_expr_has_mvar") rfl
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod]
  exact (hL.append hR).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))))

theorem sfCanonΓL1_has_expr_has_loose_bvars (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_has_loose_bvars" lkExprHasLooseBVarsSpec := by
  have hED := sfCanonΓL1_has_expr_data ro hnd
  refine lkCorePrim_has (callees := [lk_expr_data]) (f := lk_expr_has_loose_bvars) ro hnd ?_
    (by t_kernel_rfl) lk_expr_has_loose_bvars_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_expr_has_loose_bvars_wp _ hED xs m Q _ hs)
  have hL : List.Sublist [lk_expr_data] lkLevelMod.fns := by
    have hObj : List.Sublist [lk_expr_data] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_expr_data") rfl
    dsimp only [lkLevelMod, lkNameMod, lkMpzBridgeMod]
    exact hObj.trans ((List.sublist_append_right _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))
  have hR : List.Sublist [lk_expr_has_loose_bvars] lkExpr_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_expr_has_loose_bvars") rfl
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod]
  exact (hL.append hR).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))))

/-! ### 2c. Core `Env/Decl` Constructors & Accessors (`0` `lkHashStrBlocks`) -/

private theorem lkObjPart_sublist_core {fs : List Fn} (h : List.Sublist fs lkObj_fns) :
    List.Sublist fs lkCoreFullMod.fns := by
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod, lkMpzBridgeMod]
  exact h.trans ((List.sublist_append_right _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))))))

theorem sfCanonΓL1_has_rh_opaque (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_rh_opaque" lkRhOpaqueSpec :=
  lkDeclPrim_has (coreCallees := []) (declCallees := []) (f := lk_rh_opaque) ro hnd
    (List.nil_sublist _) (list_sublist_of_filter_eq (fun f => f.name == "lk_rh_opaque") rfl)
    (by t_kernel_rfl) lk_rh_opaque_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_rh_opaque_wp _ xs m Q _ hs)

theorem sfCanonΓL1_has_cval_mk (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cval_mk" lkCvalMkSpec := by
  have hDec := sfCanonΓL1_has_dec_core ro hnd
  have hAlloc := sfCanonΓL1_has_alloc_ctor_region ro hnd
  have hSet := sfCanonΓL1_has_ctor_set ro hnd
  exact lkDeclPrim_has (coreCallees := [lk_dec, lk_alloc_ctor, lk_ctor_set]) (declCallees := [])
    (f := lk_cval_mk) ro hnd
    (lkObjPart_sublist_core (list_sublist_of_filter_eq (fun f =>
      (["lk_dec", "lk_alloc_ctor", "lk_ctor_set"] : List Sym).contains f.name) rfl))
    (list_sublist_of_filter_eq (fun f => f.name == "lk_cval_mk") rfl)
    (by t_kernel_rfl) lk_cval_mk_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_cval_mk_wp _ hDec hAlloc hSet xs m Q _ hs)

theorem sfCanonΓL1_has_defn_val_mk (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_defn_val_mk" lkDefnValMkSpec := by
  have hDec := sfCanonΓL1_has_dec_core ro hnd
  have hAlloc := sfCanonΓL1_has_alloc_ctor_region ro hnd
  have hSet := sfCanonΓL1_has_ctor_set ro hnd
  have hSetU8 := sfCanonΓL1_has_ctor_set_u8 ro hnd
  exact lkDeclPrim_has
    (coreCallees := [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint8]) (declCallees := [])
    (f := lk_defn_val_mk) ro hnd
    (lkObjPart_sublist_core (list_sublist_of_filter_eq (fun f =>
      (["lk_dec", "lk_alloc_ctor", "lk_ctor_set", "lk_ctor_set_uint8"] : List Sym).contains f.name)
      rfl))
    (list_sublist_of_filter_eq (fun f => f.name == "lk_defn_val_mk") rfl)
    (by t_kernel_rfl) lk_defn_val_mk_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_defn_val_mk_wp _ hDec hAlloc hSet hSetU8 xs m Q _ hs)

theorem sfCanonΓL1_has_cinfo_mk_tag (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_mk_tag" lkCinfoMkTagSpec := by
  have hDec := sfCanonΓL1_has_dec_core ro hnd
  have hAlloc := sfCanonΓL1_has_alloc_ctor_region ro hnd
  have hSet := sfCanonΓL1_has_ctor_set ro hnd
  exact lkDeclPrim_has (coreCallees := [lk_dec, lk_alloc_ctor, lk_ctor_set]) (declCallees := [])
    (f := lk_cinfo_mk_tag) ro hnd
    (lkObjPart_sublist_core (list_sublist_of_filter_eq (fun f =>
      (["lk_dec", "lk_alloc_ctor", "lk_ctor_set"] : List Sym).contains f.name) rfl))
    (list_sublist_of_filter_eq (fun f => f.name == "lk_cinfo_mk_tag") rfl)
    (by t_kernel_rfl) lk_cinfo_mk_tag_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_cinfo_mk_tag_wp _ hDec hAlloc hSet xs m Q _ hs)

theorem sfCanonΓL1_has_cinfo_mk_defn (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_mk_defn" (lkWrap1Spec 1) := by
  have hTag := sfCanonΓL1_has_cinfo_mk_tag ro hnd
  exact lkDeclPrim_has (coreCallees := []) (declCallees := [lk_cinfo_mk_tag])
    (f := lk_cinfo_mk_defn) ro hnd (List.nil_sublist _)
    (list_sublist_of_filter_eq
      (fun f => f.name == "lk_cinfo_mk_tag" || f.name == "lk_cinfo_mk_defn") rfl)
    (by t_kernel_rfl) lk_cinfo_mk_defn_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_cinfo_mk_defn_wp _ hTag xs m Q _ hs)

theorem sfCanonΓL1_has_decl_mk_wrap (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_decl_mk_wrap" lkDeclMkWrapSpec := by
  have hDec := sfCanonΓL1_has_dec_core ro hnd
  have hAlloc := sfCanonΓL1_has_alloc_ctor_region ro hnd
  have hSet := sfCanonΓL1_has_ctor_set ro hnd
  exact lkDeclPrim_has (coreCallees := [lk_dec, lk_alloc_ctor, lk_ctor_set]) (declCallees := [])
    (f := lk_decl_mk_wrap) ro hnd
    (lkObjPart_sublist_core (list_sublist_of_filter_eq (fun f =>
      (["lk_dec", "lk_alloc_ctor", "lk_ctor_set"] : List Sym).contains f.name) rfl))
    (list_sublist_of_filter_eq (fun f => f.name == "lk_decl_mk_wrap") rfl)
    (by t_kernel_rfl) lk_decl_mk_wrap_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_decl_mk_wrap_wp _ hDec hAlloc hSet xs m Q _ hs)

theorem sfCanonΓL1_has_decl_mk_defn (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_decl_mk_defn" (lkWrap1Spec 1) := by
  have hW := sfCanonΓL1_has_decl_mk_wrap ro hnd
  exact lkDeclPrim_has (coreCallees := []) (declCallees := [lk_decl_mk_wrap])
    (f := lk_decl_mk_defn) ro hnd (List.nil_sublist _)
    (list_sublist_of_filter_eq
      (fun f => f.name == "lk_decl_mk_wrap" || f.name == "lk_decl_mk_defn") rfl)
    (by t_kernel_rfl) lk_decl_mk_defn_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_decl_mk_defn_wp _ hW xs m Q _ hs)

theorem sfCanonΓL1_has_cval_name (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cval_name" (lkFieldGetSpec 0) := by
  have hGet := sfCanonΓL1_has_ctor_get ro hnd
  exact lkDeclPrim_has (coreCallees := [lk_ctor_get]) (declCallees := [])
    (f := lk_cval_name) ro hnd
    (lkObjPart_sublist_core (list_sublist_of_filter_eq (fun f => f.name == "lk_ctor_get") rfl))
    (list_sublist_of_filter_eq (fun f => f.name == "lk_cval_name") rfl)
    (by t_kernel_rfl) lk_cval_name_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_cval_name_wp _ hGet xs m Q _ hs)

theorem sfCanonΓL1_has_cval_lparams (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cval_lparams" (lkFieldGetSpec 1) := by
  have hGet := sfCanonΓL1_has_ctor_get ro hnd
  exact lkDeclPrim_has (coreCallees := [lk_ctor_get]) (declCallees := [])
    (f := lk_cval_lparams) ro hnd
    (lkObjPart_sublist_core (list_sublist_of_filter_eq (fun f => f.name == "lk_ctor_get") rfl))
    (list_sublist_of_filter_eq (fun f => f.name == "lk_cval_lparams") rfl)
    (by t_kernel_rfl) lk_cval_lparams_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_cval_lparams_wp _ hGet xs m Q _ hs)

theorem sfCanonΓL1_has_cval_type (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cval_type" (lkFieldGetSpec 2) := by
  have hGet := sfCanonΓL1_has_ctor_get ro hnd
  exact lkDeclPrim_has (coreCallees := [lk_ctor_get]) (declCallees := [])
    (f := lk_cval_type) ro hnd
    (lkObjPart_sublist_core (list_sublist_of_filter_eq (fun f => f.name == "lk_ctor_get") rfl))
    (list_sublist_of_filter_eq (fun f => f.name == "lk_cval_type") rfl)
    (by t_kernel_rfl) lk_cval_type_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_cval_type_wp _ hGet xs m Q _ hs)

theorem sfCanonΓL1_has_defn_val_value (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_defn_val_value" (lkFieldGetSpec 1) := by
  have hGet := sfCanonΓL1_has_ctor_get ro hnd
  exact lkDeclPrim_has (coreCallees := [lk_ctor_get]) (declCallees := [])
    (f := lk_defn_val_value) ro hnd
    (lkObjPart_sublist_core (list_sublist_of_filter_eq (fun f => f.name == "lk_ctor_get") rfl))
    (list_sublist_of_filter_eq (fun f => f.name == "lk_defn_val_value") rfl)
    (by t_kernel_rfl) lk_defn_val_value_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_defn_val_value_wp _ hGet xs m Q _ hs)

theorem sfCanonΓL1_has_defn_val_safety (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_defn_val_safety" (lkScalarU8GetSpec 32) := by
  have hGetU8 := sfCanonΓL1_has_ctor_get_u8 ro hnd
  exact lkDeclPrim_has (coreCallees := [lk_ctor_get_uint8]) (declCallees := [])
    (f := lk_defn_val_safety) ro hnd
    (lkObjPart_sublist_core (list_sublist_of_filter_eq (fun f =>
      f.name == "lk_ctor_get_uint8") rfl))
    (list_sublist_of_filter_eq (fun f => f.name == "lk_defn_val_safety") rfl)
    (by t_kernel_rfl) lk_defn_val_safety_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_defn_val_safety_wp _ hGetU8 xs m Q _ hs)

theorem sfCanonΓL1_has_decl_kind (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_decl_kind" lkObjTagSpec := by
  have hTag := sfCanonΓL1_has_obj_tag ro hnd
  exact lkDeclPrim_has (coreCallees := [lk_obj_tag]) (declCallees := [])
    (f := lk_decl_kind) ro hnd
    (lkObjPart_sublist_core (list_sublist_of_filter_eq (fun f => f.name == "lk_obj_tag") rfl))
    (list_sublist_of_filter_eq (fun f => f.name == "lk_decl_kind") rfl)
    (by t_kernel_rfl) lk_decl_kind_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_decl_kind_wp _ hTag xs m Q _ hs)

theorem sfCanonΓL1_has_decl_val (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_decl_val" (lkFieldGetSpec 0) := by
  have hGet := sfCanonΓL1_has_ctor_get ro hnd
  exact lkDeclPrim_has (coreCallees := [lk_ctor_get]) (declCallees := [])
    (f := lk_decl_val) ro hnd
    (lkObjPart_sublist_core (list_sublist_of_filter_eq (fun f => f.name == "lk_ctor_get") rfl))
    (list_sublist_of_filter_eq (fun f => f.name == "lk_decl_val") rfl)
    (by t_kernel_rfl) lk_decl_val_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_decl_val_wp _ hGet xs m Q _ hs)

theorem sfCanonΓL1_has_cinfo_kind (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_kind" lkCinfoKindSpec := by
  have hTag := sfCanonΓL1_has_obj_tag ro hnd
  exact lkDeclPrim_has (coreCallees := [lk_obj_tag]) (declCallees := [])
    (f := lk_cinfo_kind) ro hnd
    (lkObjPart_sublist_core (list_sublist_of_filter_eq (fun f => f.name == "lk_obj_tag") rfl))
    (list_sublist_of_filter_eq (fun f => f.name == "lk_cinfo_kind") rfl)
    (by t_kernel_rfl) lk_cinfo_kind_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_cinfo_kind_wp _ hTag xs m Q _ hs)

theorem sfCanonΓL1_has_cinfo_to_cval (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_to_cval" lkCinfoToCValSpec := by
  have hGet := sfCanonΓL1_has_ctor_get ro hnd
  exact lkDeclPrim_has (coreCallees := [lk_ctor_get]) (declCallees := [])
    (f := lk_cinfo_to_cval) ro hnd
    (lkObjPart_sublist_core (list_sublist_of_filter_eq (fun f => f.name == "lk_ctor_get") rfl))
    (list_sublist_of_filter_eq (fun f => f.name == "lk_cinfo_to_cval") rfl)
    (by t_kernel_rfl) lk_cinfo_to_cval_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_cinfo_to_cval_wp _ hGet xs m Q _ hs)

theorem sfCanonΓL1_has_cinfo_name (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_name" (lkCinfoCValFieldSpec 0) := by
  have hCv := sfCanonΓL1_has_cinfo_to_cval ro hnd
  have hNm := sfCanonΓL1_has_cval_name ro hnd
  exact lkDeclPrim_has (coreCallees := []) (declCallees := [lk_cval_name, lk_cinfo_to_cval])
    (f := lk_cinfo_name) ro hnd (List.nil_sublist _)
    (list_sublist_of_filter_eq (fun f =>
      (["lk_cval_name", "lk_cinfo_to_cval", "lk_cinfo_name"] : List Sym).contains f.name) rfl)
    (by t_kernel_rfl) lk_cinfo_name_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_cinfo_name_wp _ hCv hNm xs m Q _ hs)

end

private theorem lkSfFullWpL1Env_std3_bundle : True := by
  let _ := @sfCanonΓL1_embeds_rtCore
  let _ := @sfCanonΓL1_has_rtCore
  let _ := @sfCanonΓL1_has_dec_core
  let _ := @sfCanonΓL1_has_alloc_ctor_region
  let _ := @sfCanonΓL1_has_alloc_string_region
  let _ := @sfCanonΓL1_has_expr_data
  let _ := @sfCanonΓL1_has_mix_hash
  let _ := @sfCanonΓL1_has_name_anon
  let _ := @sfCanonΓL1_has_name_hash
  let _ := @sfCanonΓL1_has_string_eq
  let _ := @sfCanonΓL1_has_list_nil
  let _ := @sfCanonΓL1_has_level_zero
  let _ := @sfCanonΓL1_has_level_mk_succ
  let _ := @sfCanonΓL1_has_expr_mk_sort
  let _ := @sfCanonΓL1_has_expr_hash
  let _ := @sfCanonΓL1_has_expr_has_fvar
  let _ := @sfCanonΓL1_has_expr_has_mvar
  let _ := @sfCanonΓL1_has_expr_has_loose_bvars
  let _ := @sfCanonΓL1_has_rh_opaque
  let _ := @sfCanonΓL1_has_cval_mk
  let _ := @sfCanonΓL1_has_defn_val_mk
  let _ := @sfCanonΓL1_has_cinfo_mk_defn
  let _ := @sfCanonΓL1_has_decl_mk_defn
  let _ := @sfCanonΓL1_has_decl_kind
  let _ := @sfCanonΓL1_has_decl_val
  let _ := @sfCanonΓL1_has_cinfo_name
  trivial

#assert_std3 lkSfFullWpL1Env_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
