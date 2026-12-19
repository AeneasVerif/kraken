/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpExpr
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsWhnf
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Snapped Wave-E SingleFile Lifters: `L1` Quot/LkEnv, `L3b` AddDecl & `SF-4a` Pass-2 `L1b`
(`SingleFile/UnivArenaSnapWpLift`)

100% architecture-free (`0` ISA imports, `XPost := False`, `0` `sorry`/`axiom`/`unsafe`/
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`) Wave-E Track `SF-E2a` master assembly:

1. **Conjunctive Layer-1 `Quot` / Local-`LkEnv` / `Std3CleanFlags` Lifting (`0` `lk_up_*`):**
   lifts all `lkSfEnvLocal*`, `lkStd3CleanFlags`, `lkQuotCore_fns`, and `lk_expr_is_ground` into
   `sfQuotWpEnv` & `sfCanonΓL1 lkSfRtLiveMod ro`.
2. **Layer-3b `lkAddDecl_fns` Lifting & `SF-4a` Pass-2 `L1b` Wiring:**
   lifts `lkAddDecl_fns` into `sf3bEnvAt ... sf3bPreDeclHooks`
   (`sf3bEnvAt_has_add_decl_real_dispatch` & `sf3bEnvAt_has_env_add_decl_local`, `0`
   `CodeSpec.Conforms`, `0` `lk_up_*`!), wires `SF-4a`'s `sfNativeBinPlainΓ_has_native_bin_cb`
   into `sfModeVAndNbCodeSpec`, and lifts LIVE `lk_tc_accel_dispatch` into Pass-2 `L1b`
   (`sfCanonΓ1bWithNb_has_accel_dispatch`).
3. **Real `7/7`-Decl `SF-3a`+`SF-3b`+`SF-C2`+`SF-D2` Step Soundness (`0` `CodeSpec.Conforms`):**
   `0`-upstream spec converters, `c0MheapFreeCap64Spec`, `SfDeclStepWfAt`, `sfCheckDeclHooksInSpec`
   (`≤ S_declOut`), unconditional `sfKeepMetaOnFrame_ctxSt`, `addDeclStep_castB_sound_sf`,
   `lkSfCheckDeclHooksSpec_castB_sound_snap`, and `sfLoopStepSoundCastB_of_snap`.
4. **Reduced-Assumption Arch-Free Mode-V & Plain `hbodySpec` Bridges:**
   `SfSnapTcIndHyp` (`SF-E1`), `SfSnapModeVSafePre` / `SfSnapPlainSafePre` (`SF-E2b`),
   `sfUnivModeV_reduced_hbodySpec_withNb`, and `sfUnivPlain_reduced_hbodySpec`.
5. **Positive Concrete Finite-`Mem 64` Non-Vacuity Witnesses & `100%` `#assert_std3`.**
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpLift

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.HashMap Runtime.Spec Runtime.ProofsLeanObj
open Core.Name Core.Level Core.Expr Core.ExprEq Core.Replace Core.Instantiate Core.Spec
open Core.ProofsNameLevelCtors Core.ProofsCoreAlgExprEq2 Core.Abstract Core.Cert Core.FullCert
open Env.Decl Env.Environment Env.Quot Env.AddDecl Env.Spec Env.WhnfCore Env.ProofsDecl
open Env.ProofsUpstreamBase
open Env.ProofsEnv Env.ProofsEnvMut Env.ProofsWhnf Env.CertSegs Env.Cert Env.Std3CleanCacheC0
open Env.Std3CleanCacheWp Env.QuotProofs Env.AddDeclProofs Env.AddDeclFullCert
open Env.InductiveCicBridge Env.DeclCicBridge
open LeanKernel.Spec Spec.Model Spec.Consistency Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open TypeChecker.Spec TypeChecker.State TypeChecker.AccelHook TypeChecker.Proofs
open TypeChecker.EngineProofs TypeChecker.LiveAccelWp
open Kernel Wp Wp2 ByteSemBridge ConcreteWitnesses KissatWitness FullWpEmbed FullWpBadHdr
open FullWpPlain
open FullWpCanon hiding sfCanonΓ_of_L1
open FullWpL1Env FullWpL1Check FullWpL1Clean UnivDecodeSpec UnivDecodeHelpersWp
open UnivHeapDen hiding LkHeapDen
open UnivAddDeclOwned UnivAddDeclIndWpBase UnivAddDeclIndWp UnivAddDeclCoreWpBase
open UnivAddDeclCoreWp UnivAddDeclCoreWpWitness UnivTcFullCicBase UnivTcFullCicCastEnv
open UnivSingleFileDeclLoop UnivSingleFileTopWp
open NativeBinCb NativeBinWpCore NativeBinWp UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaDriverWpPlain UnivArenaDriverWpModeV UnivArenaSnapWpExprBase UnivArenaSnapWpExpr
open UnivArenaSnapWpCleanCore UnivArenaSnapWpBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivArenaSnapWpLift leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain sfCanonΓ1bWithNb sfCanonΓWithNb sfNativeBinPlainΓ
  sfQuotWpEnv

/-! ## 1. Syntactic List-Membership Tactic & Conjunctive Layer-1 `Quot` / `LkEnv` Lifters -/

private meta def elemMatches (h target : Lean.Expr) : Lean.MetaM Bool := do
  let h' := h.consumeMData; let t' := target.consumeMData
  if h' == t' then return true
  if t'.isAppOfArity ``SpecEntry.mk 5 then
    let tNm := (t'.getArg! 0).consumeMData
    let hU ← if h'.isConst then do
        match ← Lean.Meta.unfoldDefinition? h' with
        | some e => pure e.consumeMData
        | none => pure h'
      else pure h'
    if hU.isAppOfArity ``SpecEntry.mk 5 && (hU.getArg! 0).consumeMData == tNm then return true
  return false

private meta def findMemProof (u : Lean.Level) (elTy target : Lean.Expr) :
    Nat → Lean.Expr → Lean.MetaM (Option Lean.Expr)
  | 0, _ => return none
  | fuel + 1, l0 => do
    let l := l0.consumeMData
    if let .letE _ _ val body _ := l then
      return ← findMemProof u elTy target fuel (body.instantiate1 val)
    else if l.isAppOfArity ``HAppend.hAppend 6 then
      let a := l.getArg! 4; let b := l.getArg! 5
      if let some p ← findMemProof u elTy target fuel a then
        return some (Lean.mkApp5 (.const ``List.mem_append_left [u]) elTy target a b p)
      if let some p ← findMemProof u elTy target fuel b then
        return some (Lean.mkApp5 (.const ``List.mem_append_right [u]) elTy target a b p)
      return none
    else if l.isAppOfArity ``List.append 3 then
      let a := l.getArg! 1; let b := l.getArg! 2
      if let some p ← findMemProof u elTy target fuel a then
        return some (Lean.mkApp5 (.const ``List.mem_append_left [u]) elTy target a b p)
      if let some p ← findMemProof u elTy target fuel b then
        return some (Lean.mkApp5 (.const ``List.mem_append_right [u]) elTy target a b p)
      return none
    else if l.isAppOfArity ``List.cons 3 then
      let h := l.getArg! 1; let t := l.getArg! 2
      if ← elemMatches h target then
        return some (Lean.mkApp3 (.const ``List.mem_cons_self [u]) elTy target t)
      if let some p ← findMemProof u elTy target fuel t then
        return some (Lean.mkApp5 (.const ``List.mem_cons_of_mem [u]) elTy h target t p)
      return none
    else if l.isAppOf ``List.nil then return none
    else if l.isAppOfArity ``LeanQbe.T.Module.fns 1 then
      if let some m' ← Lean.Meta.unfoldDefinition? (l.getArg! 0) then
        if m'.isAppOf ``LeanQbe.T.Module.mk then
          return ← findMemProof u elTy target fuel (m'.getAppArgs[0]!)
      return none
    else if let .proj _ 0 m := l then
      if let some m' ← Lean.Meta.unfoldDefinition? m then
        if m'.isAppOf ``LeanQbe.T.Module.mk then
          return ← findMemProof u elTy target fuel (m'.getAppArgs[0]!)
      return none
    else if l.isConst then
      if let some l' ← Lean.Meta.unfoldDefinition? l then
        return ← findMemProof u elTy target fuel l'
      return none
    else return none

local elab "tbl_mem" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← g.getType
  if !ty.isAppOfArity ``Membership.mem 5 then
    throwError "tbl_mem: expected membership goal, got {ty}"
  let elTy := ty.getArg! 0; let listExpr := ty.getArg! 3; let target := ty.getArg! 4
  let u ← Lean.Meta.getLevel elTy
  let u' := match u with | .succ v => v | _ => .zero
  let some proof ← findMemProof u' elTy target 500 listExpr
    | throwError "tbl_mem: could not find {target} in {listExpr}"
  g.assign proof

private theorem list_sub_filt {α : Type _} (p : α → Bool) (xs : List α) {ys : List α}
    (h : ys.filter p = xs) : List.Sublist xs ys := h ▸ List.filter_sublist

private theorem lkQuotBuildCertEnv_sat_a : lkQuotBuildCertEnv.Sat lkQuotBuildCertSpecs :=
  Env.Sat.ofTable
    (nodup_of_checkAcyclicTrie lkQuotBuildCertMod_checkAcyclicTrie
      (by have h := congrArg (List.map Prod.fst) lkQuotBuildCertSpecs_sigs
          simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h))
    fun _ h => h

private theorem qHasCore (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (f : Fn)
    (hf1 : f ∈ sfCoreNoEmFns) (hf2 : !sfCoreDead25.contains f.name = true)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hn : f.name = nm) (ha : f.as = as) (hb : f.rs = bs)
    (hs : (⟨nm, as, bs, S, false⟩ : SpecEntry) ∈ lkCoreFullCertSpecs) :
    sfQuotWpEnv.Has nm S := by
  subst hn; subst ha; subst hb
  exact fun xs m Q X h => sfQuotWpEnv_embeds_coreFullCert hnd f (List.mem_filter.mpr ⟨hf1, hf2⟩)
    xs m Q X X (Env.Sat.has_of_noExit_false lkCoreFullCertEnv_sat hs rfl xs m Q X h)

private theorem qHasDecl (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (f : Fn)
    (hf1 : f ∈ sfEnvDeclPrefixFns) (hf2 : !sfEnvDeclDead26.contains f.name = true)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hn : f.name = nm) (ha : f.as = as) (hb : f.rs = bs)
    (hs : (⟨nm, as, bs, S, false⟩ : SpecEntry) ∈ lkEnvCertSpecs) :
    sfQuotWpEnv.Has nm S := by
  subst hn; subst ha; subst hb
  exact fun xs m Q X h => sfQuotWpEnv_embeds_envDeclCert hnd f (List.mem_filter.mpr ⟨hf1, hf2⟩)
    xs m Q X X (Env.Sat.has_of_noExit_false lkEnvCertEnv_sat hs rfl xs m Q X h)

private theorem qHasQb (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (f : Fn)
    (hf1 : f ∈ lkQuotBuildCertMod.fns) (hf2 : !sfCoreDead25.contains f.name = true)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hn : f.name = nm) (ha : f.as = as) (hb : f.rs = bs)
    (hs : (⟨nm, as, bs, S, false⟩ : SpecEntry) ∈ lkQuotBuildCertSpecs) :
    sfQuotWpEnv.Has nm S := by
  subst hn; subst ha; subst hb
  exact fun xs m Q X h => sfQuotWpEnv_embeds_quotBuildCert hnd f (List.mem_filter.mpr ⟨hf1, hf2⟩)
    xs m Q X X (Env.Sat.has_of_noExit_false lkQuotBuildCertEnv_sat_a hs rfl xs m Q X h)

local macro "qC" nm:ident s:str sp:term:max fn:ident : command =>
  `(private theorem $nm (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) : sfQuotWpEnv.Has $s $sp :=
      qHasCore hnd $fn (by tbl_mem) (by decide) rfl rfl rfl (by tbl_mem))
local macro "qD" nm:ident s:str sp:term:max fn:ident : command =>
  `(private theorem $nm (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) : sfQuotWpEnv.Has $s $sp :=
      qHasDecl hnd $fn (by tbl_mem) (by decide) rfl rfl rfl (by tbl_mem))
local macro "qQ" nm:ident s:str sp:term:max fn:ident : command =>
  `(private theorem $nm (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) : sfQuotWpEnv.Has $s $sp :=
      qHasQb hnd $fn (by tbl_mem) (by decide) rfl rfl rfl (by tbl_mem))

qC q_is_scalar "lk_is_scalar" lkIsScalarSpec lk_is_scalar
qC q_obj_tag "lk_obj_tag" lkObjTagSpec lk_obj_tag
qC q_string_eq "lk_string_eq" lkStringEqSpec lk_string_eq
qC q_malloc "c0_mheap_malloc" c0MheapMallocSpec c0_mheap_malloc
qC q_free "c0_mheap_free" c0MheapFreeSpec c0_mheap_free
qC q_inc "lk_inc" lkIncSpec lk_inc
qC q_dec "lk_dec" lkDecCoreSpec lk_dec
qC q_ctor_get "lk_ctor_get" lkCtorGetSpec lk_ctor_get
qC q_name_hash "lk_name_hash" lkNameHashSpec lk_name_hash
qC q_list_head "lk_list_head" lkListHeadSpec lk_list_head
qC q_list_tail "lk_list_tail" lkListTailSpec lk_list_tail
qC q_list_cons "lk_list_cons" lkListConsSpec lk_list_cons
qC q_lvl_param "lk_level_mk_param" lkLevelMkParamSpec lk_level_mk_param
qC q_has_fvar "lk_expr_has_fvar" lkExprHasFVarSpec lk_expr_has_fvar
qC q_has_mvar "lk_expr_has_mvar" lkExprHasMVarSpec lk_expr_has_mvar
qC q_has_lbvar "lk_expr_has_loose_bvars" lkExprHasLooseBVarsSpec lk_expr_has_loose_bvars
qC q_expr_eqv "lk_expr_eqv" lkExprEqvSpec lk_expr_eqv
qD q_ci_kind "lk_cinfo_kind" lkCinfoKindSpec lk_cinfo_kind
qD q_ci_val "lk_cinfo_val" lkCinfoValSpec lk_cinfo_val
qD q_ci_name "lk_cinfo_name" (lkCinfoCValFieldSpec 0) lk_cinfo_name
qD q_ci_lps "lk_cinfo_lparams" (lkCinfoCValFieldSpec 1) lk_cinfo_lparams
qD q_ci_type "lk_cinfo_type" (lkCinfoCValFieldSpec 2) lk_cinfo_type
qD q_ci_isInd "lk_cinfo_is_induct" (lkCinfoIsKindSpec 5#32) lk_cinfo_is_induct
qD q_ci_mkDef "lk_cinfo_mk_defn" (Env.ProofsDeclCtors.lkWrap1Spec 1) lk_cinfo_mk_defn
qD q_cv_name "lk_cval_name" (lkFieldGetSpec 0) lk_cval_name
qD q_cv_lps "lk_cval_lparams" (lkFieldGetSpec 1) lk_cval_lparams
qD q_cv_type "lk_cval_type" (lkFieldGetSpec 2) lk_cval_type
qD q_ax_uns "lk_ax_val_is_unsafe" (lkScalarU8GetSpec 8) lk_ax_val_is_unsafe
qD q_def_val "lk_defn_val_value" (lkFieldGetSpec 1) lk_defn_val_value
qD q_def_saf "lk_defn_val_safety" (lkScalarU8GetSpec 32) lk_defn_val_safety
qD q_thm_val "lk_thm_val_value" (lkFieldGetSpec 1) lk_thm_val_value
qD q_opq_val "lk_opaque_val_value" (lkFieldGetSpec 1) lk_opaque_val_value
qD q_ind_cts "lk_induct_val_ctors" (lkFieldGetSpec 4) lk_induct_val_ctors
qD q_d_kind "lk_decl_kind" lkObjTagSpec lk_decl_kind
qD q_d_val "lk_decl_val" (lkFieldGetSpec 0) lk_decl_val
qD q_list_len "lk_list_length" lkListLengthSpec lk_list_length
qQ q_qb_err "lk_quot_err_of_env_rc" lkQuotErrOfEnvRcSpec lk_quot_err_of_env_rc
qQ q_qb_mkNm "lk_quot_mk_name" lkQuotMkNameSpec lk_quot_mk_name
qQ q_qb_lpsUV "lk_quot_mk_lps_uv" lkQuotMkLpsUVSpec lk_quot_mk_lps_uv
qQ q_qb_mkTy "lk_quot_mk_type" lkQuotMkTypeSpec lk_quot_mk_type
qQ q_qb_mkMk "lk_quot_mk_mk_type" lkQuotMkMkTypeSpec lk_quot_mk_mk_type
qQ q_qb_mkLf "lk_quot_mk_lift_type" lkQuotMkLiftTypeSpec lk_quot_mk_lift_type
qQ q_qb_mkIn "lk_quot_mk_ind_type" lkQuotMkIndTypeSpec lk_quot_mk_ind_type
qQ q_qb_mkCi "lk_quot_mk_cinfo" lkQuotMkCinfoSpec lk_quot_mk_cinfo
qQ q_qb_expEq "lk_quot_mk_expected_eq_type" lkQuotMkExpectedEqTypeSpec lk_quot_mk_expected_eq_type
qQ q_qb_expR "lk_quot_mk_expected_eq_refl_type" lkQuotMkExpectedEqReflTypeSpec
  lk_quot_mk_expected_eq_refl_type

-- Local-only `LkEnv`, `Std3CleanFlags`, and `QuotCore` lifters into `sfQuotWpEnv`
private def sfEnvIsQuotInitFn : Fn := { lk_sf_env_is_quot_init with name := "lk_env_is_quot_init" }
private def sfEnvFindRawFn : Fn := { lk_sf_env_find_local with name := "lk_env_find_raw" }
private def sfEnvInsertCoreFn : Fn :=
  { lk_sf_env_insert_core_local with name := "lk_env_insert_core" }
private def sfEnvFindRtFn : Fn := { lk_sf_env_find_rt_local with name := "lk_env_find_rt" }

private theorem quotPre_sub6 {c d ec er sc q : List Fn}
    (hC : List.Sublist c lkCoreFullMod.fns) (hD : List.Sublist d lkDecl_fns)
    (hEC : List.Sublist ec lkSfEnvLocalCore_fns) (hER : List.Sublist er lkSfEnvLocalRt_fns)
    (hS : List.Sublist sc lkStd3CleanCache_fns) (hQ : List.Sublist q lkQuot_fns) :
    List.Sublist (c ++ d ++ ec ++ er ++ sc ++ q) sfQuotPrefixRawFns :=
  ((((hC.append hD).append hEC).append hER).append hS).append hQ

private theorem core_sub3 {mh obj nm : List Fn} (h1 : List.Sublist mh c0MultiHeapMod.fns)
    (h2 : List.Sublist obj lkObj_fns) (h3 : List.Sublist nm lkName_fns) :
    List.Sublist (mh ++ obj ++ nm) lkCoreFullMod.fns := by
  have hM : List.Sublist (mh ++ obj) lkMpzBridgeMod.fns := by
    dsimp only [lkMpzBridgeMod]
    have hL := (h1.append (List.nil_sublist lkMpzLimbPrims)).append h2
    rw [List.append_nil] at hL; exact hL.trans (List.sublist_append_left _ _)
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod]
  refine List.Sublist.trans (hM.append h3) ?_
  iterate 7 refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
  exact List.Sublist.refl _

private theorem sc_flag_sub_a {fs : List Fn} (h : List.Sublist fs lkStd3CleanFlags_fns) :
    List.Sublist fs lkStd3CleanCache_fns :=
  (h.trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)

private theorem core_sub5 {mh obj mpz nm lvl exprEq : List Fn}
    (h1 : List.Sublist mh c0MultiHeapMod.fns) (h2 : List.Sublist obj lkObj_fns)
    (h3 : List.Sublist mpz lkMpz_fns) (h4 : List.Sublist nm lkName_fns)
    (h5 : List.Sublist lvl lkLevel_fns) (h6 : List.Sublist exprEq lkExprEq_fns) :
    List.Sublist (mh ++ obj ++ mpz ++ nm ++ lvl ++ exprEq) lkCoreFullMod.fns := by
  have hM : List.Sublist (mh ++ obj ++ mpz) lkMpzBridgeMod.fns := by
    dsimp only [lkMpzBridgeMod]
    have hL := (h1.append (List.nil_sublist lkMpzLimbPrims)).append h2
    rw [List.append_nil] at hL; exact hL.append h3
  have hL : List.Sublist (mh ++ obj ++ mpz ++ nm ++ lvl) lkLevelMod.fns := by
    dsimp only [lkLevelMod, lkNameMod]; exact (hM.append h4).append h5
  have hE : List.Sublist (mh ++ obj ++ mpz ++ nm ++ lvl) lkExprMod.fns := by
    dsimp only [lkExprMod]; exact hL.trans (List.sublist_append_left _ _)
  have hEq : List.Sublist (mh ++ obj ++ mpz ++ nm ++ lvl ++ exprEq) lkExprEqMod.fns := by
    dsimp only [lkExprEqMod]; exact (hE.trans (List.sublist_append_left _ _)).append h6
  dsimp only [lkCoreFullMod]
  refine List.Sublist.trans hEq ?_
  iterate 3 refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
  exact List.Sublist.refl _

local macro "qn" : term => `(List.nil_sublist _)
local macro "qsf" p:term:max l:term:max : term => `(list_sub_filt $p $l rfl)
local macro "qsub6" c:term:max d:term:max ec:term:max er:term:max sc:term:max q:term:max : term =>
  `(by simpa only [List.nil_append, List.append_nil, List.cons_append] using
    quotPre_sub6 $c $d $ec $er $sc $q)

private theorem q_nat_beq (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lk_nat_beq" lkNatBeqRoSpec :=
  sfQuotWp_has_of_sub hnd (callees := []) (f := lk_nat_beq)
    (qsub6 (core_sub5 qn qn (qsf (·.name == "lk_nat_beq") [lk_nat_beq]) qn qn qn)
      qn qn qn qn qn)
    (by t_kernel_rfl) lk_nat_beq_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_nat_beq_ro_wp _ xs m Q _ hs)

private theorem q_name_eq (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec :=
  sfQuotWp_has_of_sub hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_nat_beq, lk_string_eq, lk_name_hash]) (f := lk_name_eq)
    (qsub6 (core_sub5 qn
        (qsf (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") [lk_obj_tag, lk_ctor_get])
        (qsf (·.name == "lk_nat_beq") [lk_nat_beq])
        (qsf (fun f => f.name == "lk_string_eq" || f.name == "lk_name_hash" ||
          f.name == "lk_name_eq") [lk_string_eq, lk_name_hash, lk_name_eq]) qn qn)
      qn qn qn qn qn)
    (by t_kernel_rfl) lk_name_eq_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => Env.ProofsUpstreamBase.lk_name_eq_wp _ (q_name_hash hnd) (q_obj_tag hnd)
      (q_ctor_get hnd) (q_string_eq hnd) (q_nat_beq hnd) xs m Q _ hs)

private theorem q_mark_qi (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lk_env_mark_quot_init" lkEnvMarkQuotInitSpec :=
  sfQuotWp_has_of_sub hnd (callees := []) (f := lk_env_mark_quot_init)
    (qsub6 qn qn (qsf (·.name == "lk_env_mark_quot_init") [lk_env_mark_quot_init]) qn qn qn)
    (by t_kernel_rfl) lk_env_mark_quot_init_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_env_mark_quot_init_wp _ xs m Q _ hs)

private theorem q_is_qi (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lk_env_is_quot_init" lkSfEnvIsQuotInitSpec :=
  sfQuotWp_has_of_sub hnd (callees := []) (f := sfEnvIsQuotInitFn)
    (qsub6 qn qn (qsf (·.name == "lk_env_is_quot_init") [sfEnvIsQuotInitFn]) qn qn qn)
    (by t_kernel_rfl) lk_sf_env_is_quot_init_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sf_env_is_quot_init_wp _ xs m Q _ hs)

private theorem q_rehash (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lk_env_rehash" lkEnvRehashSpec :=
  sfQuotWp_has_of_sub hnd (callees := [c0_mheap_malloc, c0_mheap_free]) (f := lk_env_rehash)
    (qsub6 (core_sub3 (qsf (fun f => f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free")
      [c0_mheap_malloc, c0_mheap_free]) qn qn) qn (qsf (·.name == "lk_env_rehash") [lk_env_rehash])
      qn qn qn)
    (by t_kernel_rfl) lk_env_rehash_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_env_rehash_wp _ (q_malloc hnd) (q_free hnd) xs m Q _ hs)

private theorem q_find_raw (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lk_env_find_raw" lkSfEnvFindLocalSpec :=
  sfQuotWp_has_of_sub hnd (callees := [lk_name_hash, lk_name_eq]) (f := sfEnvFindRawFn)
    (qsub6 (core_sub3 qn qn (qsf (fun f => f.name == "lk_name_hash" || f.name == "lk_name_eq")
      [lk_name_hash, lk_name_eq])) qn (qsf (·.name == "lk_env_find_raw") [sfEnvFindRawFn]) qn qn qn)
    (by t_kernel_rfl) lk_sf_env_find_local_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sf_env_find_local_wp _ (q_name_hash hnd) (q_name_eq hnd) xs m Q _ hs)

private theorem q_contains (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lk_env_contains" lkSfEnvContainsLocalSpec :=
  sfQuotWp_has_of_sub hnd (callees := [sfEnvFindRawFn]) (f := lk_env_contains)
    (qsub6 qn qn (qsf (fun f => f.name == "lk_env_find_raw" || f.name == "lk_env_contains")
      [sfEnvFindRawFn, lk_env_contains]) qn qn qn)
    (by t_kernel_rfl) lk_env_contains_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => sf_lk_env_contains_local_wp _ (q_find_raw hnd) xs m Q _ hs)

private theorem q_ins_slot (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lk_env_insert_slot" lkEnvInsertSlotSpec :=
  sfQuotWp_has_of_sub hnd (callees := [lk_inc]) (f := lk_env_insert_slot)
    (qsub6 (core_sub3 qn (qsf (·.name == "lk_inc") [lk_inc]) qn) qn
      (qsf (·.name == "lk_env_insert_slot") [lk_env_insert_slot]) qn qn qn)
    (by t_kernel_rfl) lk_env_insert_slot_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_env_insert_slot_wp _ (q_inc hnd) xs m Q _ hs)

private theorem q_ins_core (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lk_env_insert_core" lkSfEnvInsertCoreLocalSpec :=
  sfQuotWp_has_of_sub hnd
    (callees := [lk_inc, lk_dec, lk_name_hash, lk_name_eq, lk_cinfo_kind, lk_cinfo_name,
      lk_env_rehash, lk_env_insert_slot]) (f := sfEnvInsertCoreFn)
    (qsub6 (core_sub3 qn (qsf (fun f => f.name == "lk_inc" || f.name == "lk_dec") [lk_inc, lk_dec])
        (qsf (fun f => f.name == "lk_name_hash" || f.name == "lk_name_eq")
          [lk_name_hash, lk_name_eq]))
      (qsf (fun f => f.name == "lk_cinfo_kind" || f.name == "lk_cinfo_name")
        [lk_cinfo_kind, lk_cinfo_name])
      (qsf (fun f => f.name == "lk_env_rehash" || f.name == "lk_env_insert_slot" ||
        f.name == "lk_env_insert_core") [lk_env_rehash, lk_env_insert_slot, sfEnvInsertCoreFn])
      qn qn qn)
    (by t_kernel_rfl) lk_sf_env_insert_core_local_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sf_env_insert_core_local_wp _ (q_ci_kind hnd) (q_ci_name hnd)
      (q_name_hash hnd) (q_name_eq hnd) (q_inc hnd) (q_dec hnd) (q_rehash hnd) (q_ins_slot hnd)
      xs m Q _ hs)

private theorem q_add_const (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lk_env_add_const" sfEnvAddConstLocalSpec :=
  sfQuotWp_has_of_sub hnd (callees := [sfEnvInsertCoreFn]) (f := lk_env_add_const)
    (qsub6 qn qn (qsf (fun f => f.name == "lk_env_insert_core" || f.name == "lk_env_add_const")
      [sfEnvInsertCoreFn, lk_env_add_const]) qn qn qn)
    (by t_kernel_rfl) lk_env_add_const_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun ⟨_, _, _, _, ⟨⟩⟩ _ _ hs => by
      dsimp [lk_env_add_const]; unfold Func.wp lk_env_add_const_body
      apply wp_call_of_spec; apply q_ins_core hnd; exact hs)

private theorem q_set_const (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lk_env_set_const" sfEnvSetConstLocalSpec :=
  sfQuotWp_has_of_sub hnd (callees := [sfEnvInsertCoreFn]) (f := lk_env_set_const)
    (qsub6 qn qn (qsf (fun f => f.name == "lk_env_insert_core" || f.name == "lk_env_set_const")
      [sfEnvInsertCoreFn, lk_env_set_const]) qn qn qn)
    (by t_kernel_rfl) lk_env_set_const_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun ⟨_, _, _, _, ⟨⟩⟩ _ _ hs => by
      dsimp [lk_env_set_const]; unfold Func.wp lk_env_set_const_body
      apply wp_call_of_spec; apply q_ins_core hnd; exact hs)

private theorem q_erase (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lk_env_erase" lkEnvEraseSpec :=
  sfQuotWp_has_of_sub hnd (callees := [lk_dec, lk_name_hash, lk_name_eq]) (f := lk_env_erase)
    (qsub6 (core_sub3 qn (qsf (·.name == "lk_dec") [lk_dec])
        (qsf (fun f => f.name == "lk_name_hash" || f.name == "lk_name_eq")
          [lk_name_hash, lk_name_eq]))
      qn (qsf (·.name == "lk_env_erase") [lk_env_erase]) qn qn qn)
    (by t_kernel_rfl) lk_env_erase_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_env_erase_wp _ (q_name_hash hnd) (q_name_eq hnd) (q_dec hnd) xs m Q _ hs)

private theorem q_sf_find (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lk_sf_env_find_local" lkSfEnvFindLocalSpec :=
  sfQuotWp_has_of_sub hnd (callees := [lk_name_hash, lk_name_eq]) (f := lk_sf_env_find_local)
    (qsub6 (core_sub3 qn qn (qsf (fun f => f.name == "lk_name_hash" || f.name == "lk_name_eq")
      [lk_name_hash, lk_name_eq])) qn
      (qsf (·.name == "lk_sf_env_find_local") [lk_sf_env_find_local]) qn qn qn)
    (by t_kernel_rfl) lk_sf_env_find_local_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sf_env_find_local_wp _ (q_name_hash hnd) (q_name_eq hnd) xs m Q _ hs)

private theorem q_find_rt (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lk_env_find_rt" sfEnvFindRtLocalSpec :=
  sfQuotWp_has_of_sub hnd (callees := [lk_sf_env_find_local]) (f := sfEnvFindRtFn)
    (qsub6 qn qn (qsf (·.name == "lk_sf_env_find_local") [lk_sf_env_find_local])
      (qsf (·.name == "lk_env_find_rt") [sfEnvFindRtFn]) qn qn)
    (by t_kernel_rfl) lk_sf_env_find_rt_local_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun ⟨rt, pool, env, nm, ⟨⟩⟩ m Q hs =>
      lk_sf_env_find_rt_local_wp _ (q_sf_find hnd) rt pool env nm m Q _ hs)

private theorem q_clean_valid (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lk_env_clean_valid" lkEnvCleanValidSpec :=
  sfQuotWp_has_of_sub hnd (callees := []) (f := lk_env_clean_valid)
    (qsub6 qn qn qn qn (sc_flag_sub_a (qsf (·.name == "lk_env_clean_valid")
      [lk_env_clean_valid])) qn)
    (by t_kernel_rfl) lk_env_clean_valid_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_env_clean_valid_wp _ xs m Q _ hs)

private theorem q_inv_clean (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lk_env_invalidate_clean" lkEnvInvalidateCleanSpec :=
  sfQuotWp_has_of_sub hnd (callees := []) (f := lk_env_invalidate_clean)
    (qsub6 qn qn qn qn (sc_flag_sub_a (qsf (·.name == "lk_env_invalidate_clean")
      [lk_env_invalidate_clean])) qn)
    (by t_kernel_rfl) lk_env_invalidate_clean_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_env_invalidate_clean_wp _ xs m Q _ hs)

private theorem q_find_es (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lk_env_find_entry_state" lkEnvFindEntryStateSpec :=
  sfQuotWp_has_of_sub hnd (callees := [lk_name_hash, lk_name_eq]) (f := lk_env_find_entry_state)
    (qsub6 (core_sub3 qn qn (qsf (fun f => f.name == "lk_name_hash" || f.name == "lk_name_eq")
      [lk_name_hash, lk_name_eq])) qn qn qn
      (sc_flag_sub_a (qsf (·.name == "lk_env_find_entry_state") [lk_env_find_entry_state])) qn)
    (by t_kernel_rfl) lk_env_find_entry_state_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_env_find_entry_state_wp _ (q_name_hash hnd) (q_name_eq hnd) xs m Q _ hs)

private theorem q_is_clean (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lk_env_is_entry_clean" lkEnvIsEntryCleanSpec :=
  sfQuotWp_has_of_sub hnd (callees := [lk_env_clean_valid, lk_env_find_entry_state])
    (f := lk_env_is_entry_clean)
    (qsub6 qn qn qn qn (sc_flag_sub_a (qsf (fun f => f.name == "lk_env_clean_valid" ||
      f.name == "lk_env_find_entry_state" || f.name == "lk_env_is_entry_clean")
      [lk_env_clean_valid, lk_env_find_entry_state, lk_env_is_entry_clean])) qn)
    (by t_kernel_rfl) lk_env_is_entry_clean_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_env_is_entry_clean_wp _ (q_clean_valid hnd) (q_find_es hnd) xs m Q _ hs)

private theorem q_set_clean (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lk_env_set_entry_clean" lkEnvSetEntryCleanSpec :=
  sfQuotWp_has_of_sub hnd (callees := [lk_name_hash, lk_name_eq, lk_env_clean_valid])
    (f := lk_env_set_entry_clean)
    (qsub6 (core_sub3 qn qn (qsf (fun f => f.name == "lk_name_hash" || f.name == "lk_name_eq")
      [lk_name_hash, lk_name_eq])) qn qn qn (sc_flag_sub_a (qsf (fun f =>
        f.name == "lk_env_clean_valid" || f.name == "lk_env_set_entry_clean")
      [lk_env_clean_valid, lk_env_set_entry_clean])) qn)
    (by t_kernel_rfl) lk_env_set_entry_clean_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_env_set_entry_clean_wp _ (q_clean_valid hnd) (q_name_hash hnd)
      (q_name_eq hnd) xs m Q _ hs)

private theorem q_mark_c4 (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lk_env_mark_quot_clean4" lkEnvMarkQuotClean4Spec :=
  sfQuotWp_has_of_sub hnd (callees := [lk_env_set_entry_clean]) (f := lk_env_mark_quot_clean4)
    (qsub6 qn qn qn qn (sc_flag_sub_a (qsf (fun f => f.name == "lk_env_set_entry_clean" ||
      f.name == "lk_env_mark_quot_clean4") [lk_env_set_entry_clean, lk_env_mark_quot_clean4])) qn)
    (by t_kernel_rfl) lk_env_mark_quot_clean4_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_env_mark_quot_clean4_wp _ (q_set_clean hnd) xs m Q _ hs)

private theorem q_q_fresh (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lean__quot_check_fresh" sfQuotCheckFreshLocalSpec :=
  sfQuotWp_has_of_sub hnd (callees := [lk_env_contains]) (f := lean__quot_check_fresh)
    (qsub6 qn qn (qsf (·.name == "lk_env_contains") [lk_env_contains]) qn qn
      ((qsf (·.name == "lean__quot_check_fresh") [lean__quot_check_fresh]).trans
        (List.sublist_append_right _ _)))
    (by t_kernel_rfl) lean__quot_check_fresh_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => sf_lean__quot_check_fresh_local_wp _ (q_contains hnd) xs m Q _ hs)

private theorem q_q_addC (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lean__quot_add_const" (lkQuotAddConstExpSpec sfEnvAddConstLocalSpec) :=
  sfQuotWp_has_of_sub hnd (callees := [lk_env_add_const, lk_quot_err_of_env_rc])
    (f := lean__quot_add_const)
    (qsub6 qn qn (qsf (·.name == "lk_env_add_const") [lk_env_add_const]) qn qn
      ((qsf (·.name == "lk_quot_err_of_env_rc") [lk_quot_err_of_env_rc]).append
        (qsf (·.name == "lean__quot_add_const") [lean__quot_add_const])))
    (by t_kernel_rfl) lean__quot_add_const_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lean__quot_add_const_wp _ sfEnvAddConstLocalSpec sfEnvAddConstLocalSpec_mono
      (q_add_const hnd) (q_qb_err hnd) xs m Q _ hs)

private theorem q_q_mkNmE (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lean__quot_mk_name_exp" lkQuotMkNameExpSpec :=
  sfQuotWp_has_of_sub hnd (callees := [lk_quot_mk_name]) (f := lean__quot_mk_name_exp)
    (qsub6 qn qn qn qn qn ((qsf (·.name == "lk_quot_mk_name") [lk_quot_mk_name]).append
      (qsf (·.name == "lean__quot_mk_name_exp") [lean__quot_mk_name_exp])))
    (by t_kernel_rfl) lean__quot_mk_name_exp_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lean__quot_mk_name_exp_wp _ (q_qb_mkNm hnd) xs m Q _ hs)

private theorem q_q_mkCiE (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lean__quot_mk_cinfo_exp" lkQuotMkCinfoExpSpec :=
  sfQuotWp_has_of_sub hnd (callees := [lk_quot_mk_cinfo]) (f := lean__quot_mk_cinfo_exp)
    (qsub6 qn qn qn qn qn ((qsf (·.name == "lk_quot_mk_cinfo") [lk_quot_mk_cinfo]).append
      (qsf (·.name == "lean__quot_mk_cinfo_exp") [lean__quot_mk_cinfo_exp])))
    (by t_kernel_rfl) lean__quot_mk_cinfo_exp_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lean__quot_mk_cinfo_exp_wp _ (q_qb_mkCi hnd) xs m Q _ hs)

private theorem q_chk_eq_gen (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {S_eqv : Spec [i64, i64, i64, i64] [i32]} {S_find : Spec [i64, i64, i64, i64] [i64]}
    (hEqM : SpecMono S_eqv) (hFdM : SpecMono S_find)
    (hEq : sfQuotWpEnv.Has "lk_expr_eqv" S_eqv) (hFd : sfQuotWpEnv.Has "lk_env_find_rt" S_find) :
    sfQuotWpEnv.Has "lean__check_eq_type" (lkLeanCheckEqTypeSpec S_eqv S_find) :=
  sfQuotWp_has_of_sub hnd
    (callees := [lk_dec, lk_list_head, lk_expr_eqv, lk_induct_val_ctors,
      lk_cinfo_val, lk_cinfo_lparams, lk_cinfo_type, lk_list_length, lk_cinfo_is_induct,
      sfEnvFindRtFn, lk_quot_mk_expected_eq_type, lk_quot_mk_expected_eq_refl_type,
      lean__quot_mk_name_exp])
    (f := lean__check_eq_type)
    (qsub6 (core_sub5 qn (qsf (·.name == "lk_dec") [lk_dec]) qn qn
        (qsf (·.name == "lk_list_head") [lk_list_head])
        (qsf (·.name == "lk_expr_eqv") [lk_expr_eqv]))
      (qsf (fun f => f.name == "lk_induct_val_ctors" || f.name == "lk_cinfo_val" ||
        f.name == "lk_cinfo_lparams" || f.name == "lk_cinfo_type" ||
        f.name == "lk_list_length" || f.name == "lk_cinfo_is_induct")
        [lk_induct_val_ctors, lk_cinfo_val, lk_cinfo_lparams, lk_cinfo_type, lk_list_length,
          lk_cinfo_is_induct])
      qn (qsf (·.name == "lk_env_find_rt") [sfEnvFindRtFn]) qn
      ((qsf (fun f => f.name == "lk_quot_mk_expected_eq_type" ||
        f.name == "lk_quot_mk_expected_eq_refl_type")
        [lk_quot_mk_expected_eq_type, lk_quot_mk_expected_eq_refl_type]).append
        (qsf (fun f => f.name == "lean__quot_mk_name_exp" || f.name == "lean__check_eq_type")
          [lean__quot_mk_name_exp, lean__check_eq_type])))
    (by t_kernel_rfl) lean__check_eq_type_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lean__check_eq_type_wp _ S_eqv S_find hEqM hFdM (q_dec hnd) (q_list_head hnd)
      (q_list_len hnd) hEq (q_ci_isInd hnd) (q_ci_val hnd) (q_ci_lps hnd) (q_ci_type hnd)
      (q_ind_cts hnd) hFd (q_q_mkNmE hnd) (q_qb_expEq hnd) (q_qb_expR hnd) xs m Q _ hs)

private theorem q_chk_eq (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lean__check_eq_type"
      (lkLeanCheckEqTypeSpec lkExprEqvSpec sfEnvFindRtLocalSpec) :=
  q_chk_eq_gen hnd lkExprEqvSpec_mono_s sfEnvFindRtLocalSpec_mono (q_expr_eqv hnd) (q_find_rt hnd)

private theorem q_lean_add_quot_of_wp (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {S : Spec [i64, i64, i64] [.bool, i32]} (hxf : S.XFree)
    (hWp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp sfQuotWpEnv lean__env_add_quot.body xs m Q (fun _ _ _ _ => False)) :
    sfQuotWpEnv.Has "lean__env_add_quot" S :=
  sfQuotWp_has_of_sub hnd
    (callees := [lk_inc, lk_dec, lk_list_cons, lk_level_mk_param, lk_env_mark_quot_init,
      sfEnvIsQuotInitFn, lk_env_erase, lk_env_is_entry_clean, lk_env_mark_quot_clean4,
      lk_quot_mk_lps_uv, lk_quot_mk_type, lk_quot_mk_mk_type, lk_quot_mk_lift_type,
      lk_quot_mk_ind_type, lean__quot_check_fresh, lean__quot_add_const, lean__quot_mk_name_exp,
      lean__quot_mk_cinfo_exp, lean__check_eq_type])
    (f := lean__env_add_quot)
    (qsub6 (core_sub5 qn (qsf (fun f => f.name == "lk_inc" || f.name == "lk_dec") [lk_inc, lk_dec])
        qn qn (qsf (fun f => f.name == "lk_list_cons" || f.name == "lk_level_mk_param")
          [lk_list_cons, lk_level_mk_param]) qn)
      qn (qsf (fun f => f.name == "lk_env_mark_quot_init" ||
        f.name == "lk_env_is_quot_init" || f.name == "lk_env_erase")
        [lk_env_mark_quot_init, sfEnvIsQuotInitFn, lk_env_erase])
      qn (sc_flag_sub_a (qsf (fun f => f.name == "lk_env_is_entry_clean" ||
        f.name == "lk_env_mark_quot_clean4") [lk_env_is_entry_clean, lk_env_mark_quot_clean4]))
      ((qsf (fun f => f.name == "lk_quot_mk_lps_uv" || f.name == "lk_quot_mk_type" ||
        f.name == "lk_quot_mk_mk_type" || f.name == "lk_quot_mk_lift_type" ||
        f.name == "lk_quot_mk_ind_type")
        [lk_quot_mk_lps_uv, lk_quot_mk_type, lk_quot_mk_mk_type, lk_quot_mk_lift_type,
          lk_quot_mk_ind_type]).append
        (qsf (fun f => f.name == "lean__quot_check_fresh" || f.name == "lean__quot_add_const" ||
          f.name == "lean__quot_mk_name_exp" || f.name == "lean__quot_mk_cinfo_exp" ||
          f.name == "lean__check_eq_type" || f.name == "lean__env_add_quot")
          [lean__quot_check_fresh, lean__quot_add_const, lean__quot_mk_name_exp,
            lean__quot_mk_cinfo_exp, lean__check_eq_type, lean__env_add_quot])))
    (by t_kernel_rfl) lean__env_add_quot_wf (by t_kernel_rfl) hxf hWp

private theorem q_env_add_quot_of_lean (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt pool env : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : sfQuotWpEnv "lean__env_add_quot" [i64, i64, i64] [.bool, i32] (rt, pool, env, ()) m
      (fun (ok, err, ()) m' => Q (if ok then 0#32 else err, ()) m') (fun _ _ _ _ => False)) :
    sfQuotWpEnv "lk_env_add_quot" [i64, i64, i64] [i32] (rt, pool, env, ()) m Q X :=
  sfQuotWp_has_of_sub hnd (callees := [lean__env_add_quot]) (f := lk_env_add_quot)
    (S := fun (r, p, e, ()) m' Q' _ =>
      sfQuotWpEnv "lean__env_add_quot" [i64, i64, i64] [.bool, i32] (r, p, e, ()) m'
        (fun (ok, err, ()) m'' => Q' (if ok then 0#32 else err, ()) m'') (fun _ _ _ _ => False))
    (qsub6 qn qn qn qn qn ((qsf (fun f => f.name == "lean__env_add_quot" ||
      f.name == "lk_env_add_quot") [lean__env_add_quot, lk_env_add_quot]).trans
        (List.sublist_append_right _ _)))
    (by t_kernel_rfl) lk_env_add_quot_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m' Q' hs' => sf_lk_env_add_quot_local_wp_gen _
      (sfQuotWpEnv "lean__env_add_quot" [i64, i64, i64] [.bool, i32])
      (fun _ _ _ _ _ _ h0 hi => sfQuotWpEnv_xFree _ _ _ _ _ _ _ _ (sfQuotWpEnv_postMono _ _ _ _ _
        _ _ _ hi h0))
      (fun _ _ _ _ h0 => h0) xs m' Q' _ (sfQuotWpEnv_xFree _ _ _ _ _ _ _ _ hs'))
    (rt, pool, env, ()) m Q X h

public section

theorem sfQuotWp_has_env_add_quot (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lk_env_add_quot" sfEnvAddQuotLocalSpec :=
  fun ⟨_, _, _, ⟨⟩⟩ _ _ _ hs => q_env_add_quot_of_lean hnd
    (q_lean_add_quot_of_wp hnd (fun _ _ _ _ _ h => h) (fun xs m' Q' h' =>
      sf_lean__env_add_quot_local_wp _ sfQuotWpEnv_postMono sfQuotWpEnv_xFree
        (q_inc hnd) (q_dec hnd) (q_list_cons hnd) (q_lvl_param hnd) (q_is_qi hnd) (q_mark_qi hnd)
        (q_is_clean hnd) (q_mark_c4 hnd) (q_erase hnd) (q_qb_lpsUV hnd) (q_qb_mkTy hnd)
        (q_qb_mkMk hnd) (q_qb_mkLf hnd) (q_qb_mkIn hnd) (q_q_fresh hnd) (q_q_addC hnd)
        (q_q_mkNmE hnd) (q_q_mkCiE hnd) (q_chk_eq hnd) xs m' Q' _ h') _ _ _ _ hs)

theorem sfCanonΓL1_has_env_add_quot_local (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_add_quot" sfEnvAddQuotLocalSpec :=
  fun xs m Q X hs => sfQuotWpEnv_le_sfCanonΓL1 ro hnd _ _ _ _ _ _ _
    (sfQuotWp_has_env_add_quot hnd xs m Q X hs)

theorem sfCanonΓL1_has_expr_is_ground (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_is_ground" lkExprIsGroundSpec := by
  have hC : List.Sublist [lk_expr_data] lkCoreFullMod.fns :=
    core_sub3 (List.nil_sublist _) (list_sub_filt (·.name == "lk_expr_data") [lk_expr_data] rfl)
      (List.nil_sublist _)
  have hW : List.Sublist [lk_expr_is_ground] Env.WhnfCore.lkWhnfCore_fns :=
    list_sub_filt (·.name == "lk_expr_is_ground") [lk_expr_is_ground] rfl
  have hSub : List.Sublist ([lk_expr_data] ++ [lk_expr_is_ground]) lkSfRtCoreEnv_fns := by
    dsimp only [lkSfRtCoreEnv_fns]
    have hL : List.Sublist [lk_expr_data]
        (lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns ++ lkSfEnvLocalRt_fns ++
          lkStd3CleanCache_fns) := by
      refine List.Sublist.trans hC ?_
      iterate 4 refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
      exact List.Sublist.refl _
    refine List.Sublist.trans (hL.append hW) ?_
    iterate 8 refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
    exact List.Sublist.refl _
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_expr_data]) (f := lk_expr_is_ground) hSub
    (by t_kernel_rfl) lk_expr_is_ground_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_expr_is_ground_wp _ (FullWpL1Env.sfCanonΓL1_has_expr_data ro hnd)
      xs m Q _ hs)

end

/-! ## 2. Layer-3b `lkAddDecl_fns` Lifting & `SF-4a` Pass-2 `L1b` Wiring -/

private def sfAdPre6 : List Fn := lkAddDeclChecks_fns
private def sfAdPre11 : List Fn :=
  sfAdPre6 ++ [lean__add_decl_tc_check, lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop,
    lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive]
private def sfAdPre12 : List Fn := sfAdPre11 ++ [lean__expect_ok_rc]
private def sfAdPre13 : List Fn := sfAdPre12 ++ [lean__env_store_const]
private def sfAdPre14 : List Fn := sfAdPre13 ++ [lean__check_constant_val]
private def sfAdPre15 : List Fn := sfAdPre14 ++ [lean__check_val_has_type]
public section
@[expose] def sfAdPre20 : List Fn :=
  lkAddDeclChecks_fns ++
  [lean__add_decl_tc_check, lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop,
    lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive, lean__expect_ok_rc,
    lean__env_store_const, lean__check_constant_val, lean__check_val_has_type,
    lean__add_axiom, lean__add_defn, lean__add_thm, lean__add_opaque, lean__add_mutual]
end
private def sfAdPre21 : List Fn := sfAdPre20 ++ [lean__add_decl]
private def sfAdPre28 : List Fn :=
  sfAdPre21 ++ [lk_check_constant_val, lk_check_val_has_type, lk_env_add_axiom, lk_env_add_defn,
    lk_env_add_thm, lk_env_add_opaque, lk_env_add_mutual]

section Sf3bAddDeclLift
variable {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
  (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
  (hSP : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2Plain Γ₀))
  (hS : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2 Γ₀))
  (modeV : Bool) (ro : RoState)
  (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
  (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)

local notation "A3b" => sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
local notation "Ψ3b" => sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro

private theorem s3b_sp {pre post : List Fn} {f : Fn} {S : Spec f.as f.rs}
    (hn : f.name ∉ post.map Fn.name) (hxf : S.XFree)
    (hWp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wpRoInd ro (A3b pre) Ψ3b f.body xs m Q (fun _ _ _ _ => False)) :
    (A3b (pre ++ f :: post)).Has f.name S :=
  foldFnEnv_has_of_wpRoInd_split (by unfold sfCanonΓ3bPre; exact foldFnEnv_xFree _ _ _ _)
    hn hWp hxf

include deps hL1Le hndRt in
private theorem s3b_q {pre : List Fn} {g : Sym} {a b : List Ty} {S : Spec a b}
    (hq : sfQuotWpEnv.Has g S)
    (h1 : g ∉ lkSfIndHelperSrc_fns.map Fn.name) (h2 : g ∉ sf3aPostFns.map Fn.name)
    (h3 : g ∉ lkSfAdCbSrc_fns.map Fn.name) (h4 : g ∉ pre.map Fn.name) : (A3b pre).Has g S :=
  sf3b_prefix_of_L1 deps modeV ro hL1Le
    (fun xs m Q X hs => sfQuotWpEnv_le_sfCanonΓL1 ro hndRt _ _ _ _ _ _ _ (hq xs m Q X hs))
    h1 h2 h3 h4

include hS in
private theorem s3b_mono (pre : List Fn) (g : Sym) (as bs : List Ty) :
    SpecMono (A3b pre g as bs) := by
  have hpm := foldFnEnv_postMono ro Ψ3b pre
    (sfCanonΓ3bPre_postMono (L1Mod := L1Mod) (L2PlainMod := L2PlainMod) (L2Mod := L2Mod)
      (semL2Plain := semL2Plain) hS modeV ro)
  have hxf := foldFnEnv_xFree ro Ψ3b
    (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre
  intro xs m Q1 Q2 X1 X2 h hi; exact hxf _ _ _ _ _ _ X1 X2 (hpm _ _ _ _ _ _ _ _ hi h)

private theorem has_of_list_eq {Γ : List Fn → Env} {l1 l2 : List Fn} {f : Sym} {a b : List Ty}
    {S : Spec a b} (hEq : l1 = l2) (h : (Γ l2).Has f S) : (Γ l1).Has f S := hEq ▸ h

local macro "sq3b" q:ident : term =>
  `(s3b_q deps modeV ro hL1Le hndRt ($q hndRt) (by decide) (by decide) (by decide) (by decide))
local macro "s3bm" fn:ident : term =>
  `(has_of_list_eq (Γ := A3b) rfl ($fn modeV ro (by decide)))
local macro "s3bhd" fn:ident : term =>
  `(has_of_list_eq (Γ := A3b) rfl ($fn deps modeV ro hL1Le hndRt (by decide)))
local macro "s3bha" fn:ident : term =>
  `(has_of_list_eq (Γ := A3b) rfl ($fn deps hSP hS modeV ro hL1Le hndRt (by decide)))

include deps hL1Le hndRt in
private theorem s3b_chkNm {r : List Fn} (hn : "lk_check_name" ∉ r.map Fn.name) :
    (A3b ([] ++ lk_check_name :: r)).Has "lk_check_name" sfCheckNameLocalSpec :=
  s3b_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs =>
    FullWpCanon.func_wp_to_wpRoInd (sf_lk_check_name_local_wp _ (sq3b q_contains) xs m Q _ hs)

include deps hL1Le hndRt in
private theorem s3b_dup {r : List Fn} (hn : "lk_check_dup_univ_params" ∉ r.map Fn.name) :
    (A3b ([lk_check_name] ++ lk_check_dup_univ_params :: r)).Has "lk_check_dup_univ_params"
      lkCheckDupUnivParamsSpec :=
  s3b_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs => FullWpCanon.func_wp_to_wpRoInd
    (lk_check_dup_univ_params_wp _ (sq3b q_list_head) (sq3b q_list_tail) (sq3b q_name_eq)
      xs m Q _ hs)

include deps hL1Le hndRt in
private theorem s3b_noMv {r : List Fn} (hn : "lk_check_no_mvar_no_fvar" ∉ r.map Fn.name) :
    (A3b ([lk_check_name, lk_check_dup_univ_params] ++ lk_check_no_mvar_no_fvar :: r)).Has
      "lk_check_no_mvar_no_fvar" lkCheckNoMVarNoFVarSpec :=
  s3b_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs => FullWpCanon.func_wp_to_wpRoInd
    (lk_check_no_mvar_no_fvar_wp _ (sq3b q_has_mvar) (sq3b q_has_fvar) xs m Q _ hs)

include deps hL1Le hndRt in
private theorem s3b_noLb {r : List Fn} (hn : "lk_check_no_loose_bvars" ∉ r.map Fn.name) :
    (A3b ([lk_check_name, lk_check_dup_univ_params, lk_check_no_mvar_no_fvar] ++
      lk_check_no_loose_bvars :: r)).Has "lk_check_no_loose_bvars" lkCheckNoLooseBVarsSpec :=
  s3b_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs =>
    FullWpCanon.func_wp_to_wpRoInd (lk_check_no_loose_bvars_wp _ (sq3b q_has_lbvar) xs m Q _ hs)

include deps hL1Le hndRt in
private theorem s3b_nmEq {r : List Fn} (hn : "lk_name_list_eq" ∉ r.map Fn.name) :
    (A3b ([lk_check_name, lk_check_dup_univ_params, lk_check_no_mvar_no_fvar,
      lk_check_no_loose_bvars] ++ lk_name_list_eq :: r)).Has "lk_name_list_eq" lkNameListEqSpec :=
  s3b_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs => FullWpCanon.func_wp_to_wpRoInd
    (lk_name_list_eq_wp _ (sq3b q_list_head) (sq3b q_list_tail) (sq3b q_name_eq) xs m Q _ hs)

include deps hL1Le hndRt in
private theorem s3b_rbMut {r : List Fn} (hn : "lk_env_rollback_mutual" ∉ r.map Fn.name) :
    (A3b ([lk_check_name, lk_check_dup_univ_params, lk_check_no_mvar_no_fvar,
      lk_check_no_loose_bvars, lk_name_list_eq] ++ lk_env_rollback_mutual :: r)).Has
      "lk_env_rollback_mutual" lkEnvRollbackMutualSpec :=
  s3b_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs => FullWpCanon.func_wp_to_wpRoInd
    (lk_env_rollback_mutual_wp _ (sq3b q_list_head) (sq3b q_list_tail) (sq3b q_ctor_get)
      (sq3b q_cv_name) (sq3b q_erase) xs m Q _ hs)

include deps hL1Le hndRt in
private theorem s3b_tcChk {r : List Fn} (hn : "lean__add_decl_tc_check" ∉ r.map Fn.name) :
    (A3b (sfAdPre6 ++ lean__add_decl_tc_check :: r)).Has "lean__add_decl_tc_check"
      (lkTcExprCallSpec Ψ3b 0#64 13#32) :=
  s3b_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs =>
    lean__add_decl_tc_check_wp ro _ _ (sq3b q_dec) xs m Q _ hs

include deps hL1Le hndRt in
private theorem s3b_tcEs {r : List Fn} (hn : "lean__add_decl_tc_ensure_sort" ∉ r.map Fn.name) :
    (A3b ((sfAdPre6 ++ [lean__add_decl_tc_check]) ++ lean__add_decl_tc_ensure_sort :: r)).Has
      "lean__add_decl_tc_ensure_sort" (lkTcExprCallSpec Ψ3b 8#64 7#32) :=
  s3b_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs =>
    lean__add_decl_tc_ensure_sort_wp ro _ _ (sq3b q_dec) xs m Q _ hs

private theorem s3b_tcIp {r : List Fn} (hn : "lean__add_decl_tc_is_prop" ∉ r.map Fn.name) :
    (A3b ((sfAdPre6 ++ [lean__add_decl_tc_check, lean__add_decl_tc_ensure_sort]) ++
      lean__add_decl_tc_is_prop :: r)).Has "lean__add_decl_tc_is_prop" (lkTcIsPropSpec Ψ3b) :=
  s3b_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs =>
    lean__add_decl_tc_is_prop_wp ro _ _ xs m Q _ hs

private theorem s3b_tcDe {r : List Fn} (hn : "lean__add_decl_tc_is_def_eq" ∉ r.map Fn.name) :
    (A3b ((sfAdPre6 ++ [lean__add_decl_tc_check, lean__add_decl_tc_ensure_sort,
      lean__add_decl_tc_is_prop]) ++ lean__add_decl_tc_is_def_eq :: r)).Has
      "lean__add_decl_tc_is_def_eq" (lkTcIsDefEqSpec Ψ3b) :=
  s3b_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs =>
    lean__add_decl_tc_is_def_eq_wp ro _ _ xs m Q _ hs

private theorem s3b_tcInd {r : List Fn} (hn : "lean__add_decl_tc_add_inductive" ∉ r.map Fn.name) :
    (A3b ((sfAdPre6 ++ [lean__add_decl_tc_check, lean__add_decl_tc_ensure_sort,
      lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq]) ++
      lean__add_decl_tc_add_inductive :: r)).Has "lean__add_decl_tc_add_inductive"
      (lkTcAddInductiveSpec Ψ3b) :=
  s3b_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs =>
    lean__add_decl_tc_add_inductive_wp ro _ _ xs m Q _ hs

private theorem s3b_okRc {r : List Fn} (hn : "lean__expect_ok_rc" ∉ r.map Fn.name) :
    (A3b (sfAdPre11 ++ lean__expect_ok_rc :: r)).Has "lean__expect_ok_rc" lkExpectOkRcSpec :=
  s3b_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs =>
    lean__expect_ok_rc_wp ro _ _ xs m Q _ hs

include deps hL1Le hndRt in
private theorem s3b_store {r : List Fn} (hn : "lean__env_store_const" ∉ r.map Fn.name) :
    (A3b (sfAdPre12 ++ lean__env_store_const :: r)).Has "lean__env_store_const"
      sfEnvStoreConstLocalSpec :=
  s3b_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs =>
    lean__env_store_const_wp ro _ _ sfEnvAddConstLocalSpec sfEnvSetConstLocalSpec
      sfEnvUpdateCleanSingleGenSpec sfEnvAddConstLocalSpec_mono sfEnvSetConstLocalSpec_mono
      sfEnvUpdateCleanSingleGenSpec_mono (sq3b q_add_const) (sq3b q_set_const)
      (sf3b_prefix_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_env_update_clean_single_gen ro
        hndRt) (by decide) (by decide) (by decide) (by decide))
      (sq3b q_inv_clean) (sq3b q_qb_err) xs m Q _ hs

include deps hSP hS hL1Le hndRt in
private theorem s3b_chkCv {r : List Fn} (hn : "lean__check_constant_val" ∉ r.map Fn.name) :
    (A3b (sfAdPre13 ++ lean__check_constant_val :: r)).Has "lean__check_constant_val"
      (sfLeanCheckConstantValLocalSpec Ψ3b) :=
  s3b_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs =>
    sf_lean__check_constant_val_local_wp ro _ _ (sf3bAdCode_codeSpecMono hSP hS modeV ro)
      (sq3b q_dec) (sq3b q_cv_name) (sq3b q_cv_lps) (sq3b q_cv_type)
      (s3bhd s3b_chkNm) (s3bhd s3b_dup) (s3bhd s3b_noMv)
      (sf3b_prefix_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_expr_check_structural_gen ro hndRt)
        (by decide) (by decide) (by decide) (by decide))
      (s3bhd s3b_noLb) (s3bm s3b_okRc) (s3bhd s3b_tcChk) (s3bhd s3b_tcEs) xs m Q _ hs

include deps hSP hS hL1Le hndRt in
private theorem s3b_chkVal {r : List Fn} (hn : "lean__check_val_has_type" ∉ r.map Fn.name) :
    (A3b (sfAdPre14 ++ lean__check_val_has_type :: r)).Has "lean__check_val_has_type"
      (lkLeanCheckValHasTypeSpec Ψ3b sfExprCheckStructuralGenSpec) :=
  s3b_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs =>
    lean__check_val_has_type_wp ro _ _ sfExprCheckStructuralGenSpec
      (sf3bAdCode_codeSpecMono hSP hS modeV ro) sfExprCheckStructuralGenSpec_mono
      (sq3b q_dec) (sq3b q_cv_lps) (sq3b q_cv_type) (s3bhd s3b_noMv)
      (sf3b_prefix_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_expr_check_structural_gen ro hndRt)
        (by decide) (by decide) (by decide) (by decide))
      (s3bhd s3b_noLb) (s3bm s3b_okRc) (s3bhd s3b_tcChk) (s3bm s3b_tcDe) xs m Q _ hs

include deps hSP hS hL1Le hndRt in
private theorem s3b_addAx {r : List Fn} (hn : "lean__add_axiom" ∉ r.map Fn.name) :
    (A3b (sfAdPre15 ++ lean__add_axiom :: r)).Has "lean__add_axiom" (sfLeanAddAxiomLocalSpec Ψ3b) :=
  s3b_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs =>
    sf_lean__add_axiom_local_wp ro _ _ (sf3bAdCode_codeSpecMono hSP hS modeV ro)
      (sq3b q_ctor_get) (sq3b q_ax_uns) (sq3b q_d_kind) (sq3b q_d_val)
      (s3bhd s3b_store) (s3bha s3b_chkCv) xs m Q _ hs

include deps hSP hS hL1Le hndRt in
private theorem s3b_addDef {r : List Fn} (hn : "lean__add_defn" ∉ r.map Fn.name) :
    (A3b ((sfAdPre15 ++ [lean__add_axiom]) ++ lean__add_defn :: r)).Has "lean__add_defn"
      (sfLeanAddDefnLocalSpec Ψ3b) :=
  s3b_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs =>
    sf_lean__add_defn_local_wp ro _ _ (sf3bAdCode_codeSpecMono hSP hS modeV ro)
      (sq3b q_ctor_get) (sq3b q_cv_name) (sq3b q_def_val) (sq3b q_def_saf)
      (sq3b q_d_kind) (sq3b q_d_val) (s3bhd s3b_store) (sq3b q_erase)
      (s3bha s3b_chkCv) (s3bha s3b_chkVal) xs m Q _ hs

include deps hSP hS hL1Le hndRt in
private theorem s3b_addThm {r : List Fn} (hn : "lean__add_thm" ∉ r.map Fn.name) :
    (A3b ((sfAdPre15 ++ [lean__add_axiom, lean__add_defn]) ++ lean__add_thm :: r)).Has
      "lean__add_thm" (sfLeanAddThmLocalSpec Ψ3b) :=
  s3b_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs =>
    sf_lean__add_thm_local_wp ro _ _ (sf3bAdCode_codeSpecMono hSP hS modeV ro)
      (sq3b q_ctor_get) (sq3b q_cv_type) (sq3b q_thm_val) (sq3b q_d_kind) (sq3b q_d_val)
      (s3bhd s3b_store) (s3bm s3b_tcIp) (s3bha s3b_chkCv) (s3bha s3b_chkVal) xs m Q _ hs

include deps hSP hS hL1Le hndRt in
private theorem s3b_addOpq {r : List Fn} (hn : "lean__add_opaque" ∉ r.map Fn.name) :
    (A3b ((sfAdPre15 ++ [lean__add_axiom, lean__add_defn, lean__add_thm]) ++
      lean__add_opaque :: r)).Has "lean__add_opaque" (sfLeanAddOpaqueLocalSpec Ψ3b) :=
  s3b_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs =>
    sf_lean__add_opaque_local_wp ro _ _ (sf3bAdCode_codeSpecMono hSP hS modeV ro)
      (sq3b q_ctor_get) (sq3b q_opq_val) (sq3b q_d_kind) (sq3b q_d_val)
      (s3bhd s3b_store) (s3bha s3b_chkCv) (s3bha s3b_chkVal) xs m Q _ hs

include deps hSP hS hL1Le hndRt in
private theorem s3b_addMut {r : List Fn} (hn : "lean__add_mutual" ∉ r.map Fn.name) :
    (A3b ((sfAdPre15 ++ [lean__add_axiom, lean__add_defn, lean__add_thm, lean__add_opaque]) ++
      lean__add_mutual :: r)).Has "lean__add_mutual" (sfLeanAddMutualLocalSpec Ψ3b) := by
  have hΨm := sf3bAdCode_codeSpecMono (L1Mod := L1Mod) (L2PlainMod := L2PlainMod) (L2Mod := L2Mod)
    hSP hS modeV ro
  exact s3b_sp modeV ro hn (fun _ _ _ _ _ h => h) fun xs m Q hs =>
    lean__add_mutual_wp ro _ _ (sfLeanCheckConstantValLocalSpec _)
      (lkLeanCheckValHasTypeSpec _ sfExprCheckStructuralGenSpec) sfEnvStoreConstLocalSpec
      (sfLeanCheckConstantValLocalSpec_mono hΨm) (lkLeanCheckValHasTypeSpec_mono_s hΨm)
      sfEnvStoreConstLocalSpec_mono (sq3b q_inc) (sq3b q_dec) (sq3b q_ctor_get) (sq3b q_name_eq)
      (sq3b q_list_head) (sq3b q_list_tail) (sq3b q_cv_name) (sq3b q_cv_lps) (sq3b q_def_val)
      (sq3b q_def_saf) (sq3b q_ci_mkDef) (sq3b q_d_kind) (sq3b q_d_val) (s3bhd s3b_store)
      (s3bhd s3b_nmEq) (s3bhd s3b_rbMut) (s3bha s3b_chkCv) (s3bha s3b_chkVal) xs m Q _ hs

public section

include deps hSP hS hL1Le hndRt in
/-- Parametric real `lk_env_add_decl` lifter into `sf3bEnvAt ... sf3bPreDeclHooks` accepting ANY
postconditions realized by `sf3bEnvAt ... sfAdPre20` (`0` `CodeSpec.Conforms`, `0` `lk_up_*`)! -/
theorem sf3bEnvAt_has_add_decl_real_dispatch :
    let Γ20 := sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sfAdPre20
    let Ψ3 := sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
    (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclHooks).Has
      "lk_env_add_decl"
      (lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ3
        (Γ20 "lk_env_add_quot" [i64, i64, i64] [i32])
        (Γ20 "lean__add_axiom" [i64, i64, i64, i64, i32, i64] [.bool, i32])
        (Γ20 "lean__add_defn" [i64, i64, i64, i64, i32, i64] [.bool, i32])
        (Γ20 "lean__add_thm" [i64, i64, i64, i64, i32, i64] [.bool, i32])
        (Γ20 "lean__add_opaque" [i64, i64, i64, i64, i32, i64] [.bool, i32])
        (Γ20 "lean__add_mutual" [i64, i64, i64, i64, i32, i64] [.bool, i32]))) := by
  intro Γ20 Ψ3
  have hΨm := sf3bAdCode_codeSpecMono (L1Mod := L1Mod) (L2PlainMod := L2PlainMod) (L2Mod := L2Mod)
    hSP hS modeV ro
  have hM := s3b_mono (L1Mod := L1Mod) (L2PlainMod := L2PlainMod) (L2Mod := L2Mod)
    (semL2Plain := semL2Plain) hS modeV ro sfAdPre20
  have hLeanDecl : (A3b sfAdPre28).Has "lean__add_decl"
      (lkLeanAddDeclSpec Ψ3
        (Γ20 "lk_env_add_quot" [i64, i64, i64] [i32])
        (Γ20 "lean__add_axiom" [i64, i64, i64, i64, i32, i64] [.bool, i32])
        (Γ20 "lean__add_defn" [i64, i64, i64, i64, i32, i64] [.bool, i32])
        (Γ20 "lean__add_thm" [i64, i64, i64, i64, i32, i64] [.bool, i32])
        (Γ20 "lean__add_opaque" [i64, i64, i64, i64, i32, i64] [.bool, i32])
        (Γ20 "lean__add_mutual" [i64, i64, i64, i64, i32, i64] [.bool, i32])) := by
    have hEq28 : sfAdPre28 = sfAdPre20 ++ lean__add_decl ::
        [lk_check_constant_val, lk_check_val_has_type, lk_env_add_axiom, lk_env_add_defn,
          lk_env_add_thm, lk_env_add_opaque, lk_env_add_mutual] := rfl
    rw [hEq28]
    exact s3b_sp modeV ro (by decide) (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lean__add_decl_wp ro _ _ hΨm _ _ _ _ _ _
        (hM "lk_env_add_quot" _ _) (hM "lean__add_axiom" _ _) (hM "lean__add_defn" _ _)
        (hM "lean__add_thm" _ _) (hM "lean__add_opaque" _ _) (hM "lean__add_mutual" _ _)
        (sq3b q_d_kind) (s3bm s3b_okRc)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (s3bm s3b_tcInd) xs m Q _ hs
  have hLeanDeclM := s3b_mono (L1Mod := L1Mod) (L2PlainMod := L2PlainMod) (L2Mod := L2Mod)
    (semL2Plain := semL2Plain) hS modeV ro sfAdPre28
    "lean__add_decl" [i64, i64, i64, i64, i32, i64] [.bool, i32]
  have hEqPD : sf3bPreDeclHooks = sfAdPre28 ++ lk_env_add_decl :: lkSfModeVSrc_fns := rfl
  rw [hEqPD]
  have hWrap : (A3b (sfAdPre28 ++ lk_env_add_decl :: lkSfModeVSrc_fns)).Has "lk_env_add_decl"
      (lkCWrapVoidSpec (A3b sfAdPre28 "lean__add_decl"
        [i64, i64, i64, i64, i32, i64] [.bool, i32])) :=
    s3b_sp modeV ro (by decide) (fun _ _ _ _ _ h => h) fun xs' m' Q' hs' =>
      lk_env_add_decl_wp ro _ _ _ hLeanDeclM (fun _ _ _ _ h => h) xs' m' Q' _ hs'
  exact fun xs m Q X hs => hWrap xs m Q X (hLeanDecl xs m _ (fun _ _ _ _ => False) hs)

include deps hSP hS hL1Le hndRt in
/-- Direct local-only realization: `sfEnvAddDeclLocalSpec (sf3bAdCode ... ro)` is satisfied by
real compiled `lk_env_add_decl` in `sf3bEnvAt ... sf3bPreDeclHooks` (`0` `lk_up_*`)! -/
theorem sf3bEnvAt_has_env_add_decl_local :
    (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclHooks).Has
      "lk_env_add_decl"
      (sfEnvAddDeclLocalSpec (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)) := by
  have hD := sf3bEnvAt_has_add_decl_real_dispatch deps hSP hS modeV ro hL1Le hndRt
  rintro ⟨rt, pool, env, decl, chk, ops, ⟨⟩⟩ m Q X hs; refine hD _ m Q X ?_
  dsimp only [sfEnvAddDeclLocalSpec, lkCWrapVoidSpec, lkLeanAddDeclSpec,
    lkLeanAddDeclDispatchSpec, lkCps] at hs ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64; · rw [ite_eq_left h0] at hs ⊢; exact hs
  rw [ite_eq_right h0] at hs ⊢
  have hTag : ∀ {P1 P2 : Post [i32]},
      (∀ r, P1 r m → P2 r m) → lkObjTagSpec (decl, ()) m P1 (fun _ _ _ _ => False) →
      lkObjTagSpec (decl, ()) m P2 (fun _ _ _ _ => False) := fun hi ho => by
    dsimp only [lkObjTagSpec] at ho ⊢; by_cases hsc : isTaggedScalar decl = true
    · rw [ite_eq_left hsc] at ho ⊢; exact hi _ ho
    · rw [ite_eq_right hsc] at ho ⊢; rcases ho with ⟨hd, Rh, hm, hq⟩; exact ⟨hd, Rh, hm, hi _ hq⟩
  refine hTag (fun ⟨k, ⟨⟩⟩ h1 => ?_) hs; dsimp only at h1 ⊢
  by_cases hk4 : k = 4#32
  · rw [ite_eq_left hk4] at h1 ⊢
    by_cases hd9 : decl ≠ 9#64; · rw [ite_eq_left hd9] at h1 ⊢; exact h1
    rw [ite_eq_right hd9] at h1 ⊢
    exact s3b_q deps modeV ro hL1Le hndRt (sfQuotWp_has_env_add_quot hndRt)
      (by decide) (by decide) (by decide) (by decide) _ _ _ _ h1
  rw [ite_eq_right hk4] at h1 ⊢; by_cases hsc : isTaggedScalar decl = true
  · rw [ite_eq_left hsc] at h1 ⊢; exact h1
  rw [ite_eq_right hsc] at h1 ⊢
  by_cases hk0 : k = 0#32
  · rw [ite_eq_left hk0] at h1 ⊢
    exact has_of_list_eq (Γ := A3b) (l1 := sfAdPre20) rfl
      (s3b_addAx deps hSP hS modeV ro hL1Le hndRt (by decide)) _ _ _ _ h1
  rw [ite_eq_right hk0] at h1 ⊢; by_cases hk1 : k = 1#32
  · rw [ite_eq_left hk1] at h1 ⊢
    exact has_of_list_eq (Γ := A3b) (l1 := sfAdPre20) rfl
      (s3b_addDef deps hSP hS modeV ro hL1Le hndRt (by decide)) _ _ _ _ h1
  rw [ite_eq_right hk1] at h1 ⊢; by_cases hk2 : k = 2#32
  · rw [ite_eq_left hk2] at h1 ⊢
    exact has_of_list_eq (Γ := A3b) (l1 := sfAdPre20) rfl
      (s3b_addThm deps hSP hS modeV ro hL1Le hndRt (by decide)) _ _ _ _ h1
  rw [ite_eq_right hk2] at h1 ⊢; by_cases hk3 : k = 3#32
  · rw [ite_eq_left hk3] at h1 ⊢
    exact has_of_list_eq (Γ := A3b) (l1 := sfAdPre20) rfl
      (s3b_addOpq deps hSP hS modeV ro hL1Le hndRt (by decide)) _ _ _ _ h1
  rw [ite_eq_right hk3] at h1 ⊢; by_cases hk5 : k = 5#32
  · rw [ite_eq_left hk5] at h1 ⊢
    exact has_of_list_eq (Γ := A3b) (l1 := sfAdPre20) rfl
      (s3b_addMut deps hSP hS modeV ro hL1Le hndRt (by decide)) _ _ _ _ h1
  rw [ite_eq_right hk5] at h1 ⊢; exact h1

end
end Sf3bAddDeclLift

public section

/-- **`SF-4a` → Pass-2 `L1b` CodeSpec Wiring (`sfModeVAndNbCodeSpec_has_native_bin_cb`):**
wires `SF-4a`'s `sfNativeBinPlainΓ_has_native_bin_cb` directly into Pass-2 `L1b`'s
`sfModeVAndNbCodeSpec` dispatch table used by `sfCanonΓWithNb`! -/
theorem sfModeVAndNbCodeSpec_has_native_bin_cb {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    (bins : List VerifiedNativeBin) {p : BitVec 64}
    (hAddr : ro.codeAddr "lk_sf_native_bin_cb" = some p)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {S_recog : Spec [i64, i64, i64, i64] [i32]} {S_std3 : Spec [i64, i64, i64] [i32]}
    {S_chkPrf : Spec [i64, i64, i64] [i32]}
    {S_allocCp : Spec [i64, i64, i64] [i64]} {S_mkU64 : Spec [i64, i64, i64] [i64]}
    (hRcM : SpecMono S_recog) (hStM : SpecMono S_std3) (hCpM : SpecMono S_chkPrf)
    (hAcM : SpecMono S_allocCp) (hU6M : SpecMono S_mkU64)
    (hRecog : (foldFnEnv ro (lkSfNativeBinsCodeSpec ro bins)
      (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) nbPreNativeBinCb).Has
      "lk_sf_nb_recognize_trigger" S_recog)
    (hStd3 : (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro).Has "lk_sf_check_expr_std3" S_std3)
    (hChkPrf : (foldFnEnv ro (lkSfNativeBinsCodeSpec ro bins)
      (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) nbPreCbGates).Has
      "lk_sf_nb_check_proof" S_chkPrf)
    (hAllocCp : (foldFnEnv ro (lkSfNativeBinsCodeSpec ro bins)
      (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) nbPreRunBin).Has
      "lk_sf_nb_alloc_copy_buf" S_allocCp)
    (hMkU64 : (foldFnEnv ro (lkSfNativeBinsCodeSpec ro bins)
      (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) nbPreRunBin).Has
      "lk_sf_nb_mk_u64_expr" S_mkU64) :
    ∀ xs m Q X,
      lkSfNativeBinCbSpec S_recog
        (lkSfNbCbGatesSpec S_std3 lkSfVerifyEnvPinnedRealSpec S_chkPrf
          (lkSfNbRunBinSpec ro (lkSfNativeBinsCodeSpec ro bins)
            S_allocCp (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec)
            c0MheapFreeSpec S_mkU64)) xs m Q X →
      sfModeVAndNbCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (fun r => sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain r bins) ro
        p [i64, i64, i64, i64] [i64] xs m Q X :=
  fun xs m Q X hs => Or.inr ⟨hAddr, rfl, rfl, sfNativeBinPlainΓ_has_native_bin_cb deps ro bins
    hL1Le hndRt hRcM hStM hCpM hAcM hU6M hRecog hStd3 hChkPrf hAllocCp hMkU64 xs m Q X hs⟩

/-- **`SF-4a` Live Pass-2 `L1b` `lk_tc_accel_dispatch` Lifter
(`sfCanonΓ1bWithNb_has_accel_dispatch`):**
lifts LIVE `lk_tc_accel_dispatch` directly into `sfCanonΓ1bWithNb` parameterized by
`sfModeVAndNbCodeSpec` (dispatching BOTH `lk_sf_mode_v_cb` AND `SF-4a`'s `lk_sf_native_bin_cb`)! -/
theorem sfCanonΓ1bWithNb_has_accel_dispatch {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    (ro : RoState) (bins : List VerifiedNativeBin)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓ1bWithNb L1Mod L2PlainMod semL2Plain bins ro).Has "lk_tc_accel_dispatch"
      (lkTcAccelDispatchSpec (sfModeVAndNbCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (fun r => sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain r bins) ro)) := by
  let Ψ1b := sfModeVAndNbCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
    (fun r => sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain r bins) ro
  have hxb : EnvXFree (sfCanonΓL1 L1Mod ro) := by unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
  have pL1 : ∀ {pre : List Fn} {g : Sym} {a b : List Ty} {S : Spec a b},
      (sfCanonΓL1 lkSfRtLiveMod ro).Has g S → g ∉ pre.map Fn.name →
      (foldFnEnv ro Ψ1b (sfCanonΓL1 L1Mod ro) pre).Has g S := fun h hnin xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem hnin]
    exact hxb _ _ _ _ _ _ _ _ (hL1Le _ _ _ _ _ _ _ (h xs m Q X hs))
  have hSetErr : ∀ {post : List Fn}, "lk_tc_set_err" ∉ post.map Fn.name →
      (foldFnEnv ro Ψ1b (sfCanonΓL1 L1Mod ro) ([] ++ lk_tc_set_err :: post)).Has
        "lk_tc_set_err" lkTcSetErrSpec := fun hn =>
    foldFnEnv_has_of_wpRoInd_split hxb hn (fun xs m Q hs =>
      FullWpCanon.func_wp_to_wpRoInd (lk_tc_set_err_wp _
        (pL1 (FullWpL1Env.sfCanonΓL1_has_inc ro hndRt) (by decide)) xs m Q _ hs))
      (fun _ _ _ _ _ h => h)
  let pre5 : List Fn :=
    [lk_tc_set_err, lk_cpp0_accel_hooks_init, lk_cpp0_whnf_ctx_is_synced,
     lk_cpp0_whnf_cache_put_ground, lk_cpp0_whnf_cache_put_ground_alloc]
  have hIsSc : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_is_scalar" lkIsScalarSpec :=
    fun xs m Q X hs => sfQuotWpEnv_le_sfCanonΓL1 ro hndRt _ _ _ _ _ _ _
      (q_is_scalar hndRt xs m Q X hs)
  have hTry : ∀ {post : List Fn}, "lk_cpp0_try_reduce_accel" ∉ post.map Fn.name →
      (foldFnEnv ro Ψ1b (sfCanonΓL1 L1Mod ro) (pre5 ++ lk_cpp0_try_reduce_accel :: post)).Has
        "lk_cpp0_try_reduce_accel" (lkCpp0TryReduceAccelSpec Ψ1b) := fun hn =>
    foldFnEnv_has_of_wpRoInd_split hxb hn (fun xs m Q hs =>
      lk_cpp0_try_reduce_accel_wp ro _ _
        (pL1 hIsSc (by decide))
        (pL1 (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hndRt) (by decide))
        (pL1 (sfCanonΓL1_has_expr_is_ground ro hndRt) (by decide))
        (pL1 (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hndRt) (by decide))
        (pL1 (FullWpL1Env.sfCanonΓL1_has_dec_core ro hndRt) (by decide)) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hTryG : ∀ {post : List Fn}, "lk_cpp0_try_reduce_accel_gated" ∉ post.map Fn.name →
      (foldFnEnv ro Ψ1b (sfCanonΓL1 L1Mod ro)
        ((pre5 ++ [lk_cpp0_try_reduce_accel]) ++ lk_cpp0_try_reduce_accel_gated :: post)).Has
        "lk_cpp0_try_reduce_accel_gated" (lkCpp0TryReduceAccelGatedSpec Ψ1b) := fun hn =>
    foldFnEnv_has_of_wpRoInd_split hxb hn (fun xs m Q hs =>
      lk_cpp0_try_reduce_accel_gated_wp ro _ _ (hTry (post := []) (by decide)) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  let pre12 : List Fn :=
    pre5 ++ [lk_cpp0_try_reduce_accel, lk_cpp0_try_reduce_accel_gated, lk_cpp0_whnf_core_accel,
      lk_cpp0_whnf_accel, lk_cpp0_mk_nat_lit_expr, lk_cpp0_mk_prod_nat_nat_expr,
      lk_cpp0_mk_res_ok_pair_expr]
  have hEq12 : lkSfAccHookMod.fns = pre12 ++ lk_tc_accel_dispatch :: [] := rfl
  unfold sfCanonΓ1bWithNb; rw [hEq12]
  exact foldFnEnv_has_of_wpRoInd_split hxb (by decide) (fun xs m Q hs =>
    lk_tc_accel_dispatch_wpRoInd ro _ _
      (pL1 hIsSc (by decide))
      (pL1 (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hndRt) (by decide))
      (pL1 (sfCanonΓL1_has_expr_is_ground ro hndRt) (by decide))
      (pL1 (sfCanonΓL1_has_mheap_malloc ro hndRt) (by decide))
      (pL1 (sfCanonΓL1_has_mheap_free ro hndRt) (by decide))
      (by simpa [pre12, pre5, List.append_assoc] using hSetErr (by decide))
      (pL1 (FullWpL1Env.sfCanonΓL1_has_dec_core ro hndRt) (by decide))
      (by simpa [pre12, pre5, List.append_assoc] using hTryG (by decide)) xs m Q _ hs)
    (lkTcAccelDispatchSpec_xfree Ψ1b)

end


public section

/-- Bundled `sfQuotWpEnv` capabilities needed for `0`-upstream `lean__env_add_quot` conjunction. -/
theorem sfQuotWp_quot_deps_bundle (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lk_inc" lkIncSpec ∧
    sfQuotWpEnv.Has "lk_dec" lkDecCoreSpec ∧
    sfQuotWpEnv.Has "lk_list_cons" lkListConsSpec ∧
    sfQuotWpEnv.Has "lk_level_mk_param" lkLevelMkParamSpec ∧
    sfQuotWpEnv.Has "lk_env_is_quot_init" lkSfEnvIsQuotInitSpec ∧
    sfQuotWpEnv.Has "lk_env_mark_quot_init" lkEnvMarkQuotInitSpec ∧
    sfQuotWpEnv.Has "lk_env_is_entry_clean" lkEnvIsEntryCleanSpec ∧
    sfQuotWpEnv.Has "lk_env_mark_quot_clean4" lkEnvMarkQuotClean4Spec ∧
    sfQuotWpEnv.Has "lk_env_erase" lkEnvEraseSpec ∧
    sfQuotWpEnv.Has "lk_quot_mk_lps_uv" lkQuotMkLpsUVSpec ∧
    sfQuotWpEnv.Has "lk_quot_mk_type" lkQuotMkTypeSpec ∧
    sfQuotWpEnv.Has "lk_quot_mk_mk_type" lkQuotMkMkTypeSpec ∧
    sfQuotWpEnv.Has "lk_quot_mk_lift_type" lkQuotMkLiftTypeSpec ∧
    sfQuotWpEnv.Has "lk_quot_mk_ind_type" lkQuotMkIndTypeSpec ∧
    sfQuotWpEnv.Has "lean__quot_check_fresh" sfQuotCheckFreshLocalSpec ∧
    sfQuotWpEnv.Has "lean__quot_add_const" (lkQuotAddConstExpSpec sfEnvAddConstLocalSpec) ∧
    sfQuotWpEnv.Has "lean__quot_mk_name_exp" lkQuotMkNameExpSpec ∧
    sfQuotWpEnv.Has "lean__quot_mk_cinfo_exp" lkQuotMkCinfoExpSpec ∧
    sfQuotWpEnv.Has "lean__check_eq_type"
      (lkLeanCheckEqTypeSpec lkExprEqvSpec sfEnvFindRtLocalSpec) ∧
    sfQuotWpEnv.Has "lk_expr_eqv" lkExprEqvSpec ∧
    sfQuotWpEnv.Has "lk_env_find_rt" sfEnvFindRtLocalSpec :=
  ⟨q_inc hnd, q_dec hnd, q_list_cons hnd, q_lvl_param hnd, q_is_qi hnd, q_mark_qi hnd,
   q_is_clean hnd, q_mark_c4 hnd, q_erase hnd, q_qb_lpsUV hnd, q_qb_mkTy hnd, q_qb_mkMk hnd,
   q_qb_mkLf hnd, q_qb_mkIn hnd, q_q_fresh hnd, q_q_addC hnd, q_q_mkNmE hnd, q_q_mkCiE hnd,
   q_chk_eq hnd, q_expr_eqv hnd, q_find_rt hnd⟩

theorem sfQuotWp_has_chk_eq_gen (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {S_eqv : Spec [i64, i64, i64, i64] [i32]} {S_find : Spec [i64, i64, i64, i64] [i64]}
    (hEqM : SpecMono S_eqv) (hFdM : SpecMono S_find)
    (hEq : sfQuotWpEnv.Has "lk_expr_eqv" S_eqv) (hFd : sfQuotWpEnv.Has "lk_env_find_rt" S_find) :
    sfQuotWpEnv.Has "lean__check_eq_type" (lkLeanCheckEqTypeSpec S_eqv S_find) :=
  q_chk_eq_gen hnd hEqM hFdM hEq hFd

theorem sfQuotWp_has_lean_add_quot_of_wp (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {S : Spec [i64, i64, i64] [.bool, i32]} (hxf : S.XFree)
    (hWp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp sfQuotWpEnv lean__env_add_quot.body xs m Q (fun _ _ _ _ => False)) :
    sfQuotWpEnv.Has "lean__env_add_quot" S :=
  q_lean_add_quot_of_wp hnd hxf hWp

theorem sfQuotWp_has_env_add_quot_of_lean (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt pool env : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : sfQuotWpEnv "lean__env_add_quot" [i64, i64, i64] [.bool, i32] (rt, pool, env, ()) m
      (fun (ok, err, ()) m' => Q (if ok then 0#32 else err, ()) m') (fun _ _ _ _ => False)) :
    sfQuotWpEnv "lk_env_add_quot" [i64, i64, i64] [i32] (rt, pool, env, ()) m Q X :=
  q_env_add_quot_of_lean hnd h

/-- Bundled `sf3bEnvAt ... sfAdPre20` local AddDecl capabilities (`ax`/`defn`/`thm`/`opaque`/
`mutual` + `sfQuotWpEnv` lifting) for `UnivArenaSnapWpAll`. -/
theorem sf3bEnvAt_add20_local_bundle {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (hSP : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2Plain Γ₀))
    (hS : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2 Γ₀)) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    let Γ20 := sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sfAdPre20
    let Ψ3 := sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
    Γ20.Has "lean__add_axiom" (sfLeanAddAxiomLocalSpec Ψ3) ∧
    Γ20.Has "lean__add_defn" (sfLeanAddDefnLocalSpec Ψ3) ∧
    Γ20.Has "lean__add_thm" (sfLeanAddThmLocalSpec Ψ3) ∧
    Γ20.Has "lean__add_opaque" (sfLeanAddOpaqueLocalSpec Ψ3) ∧
    Γ20.Has "lean__add_mutual" (sfLeanAddMutualLocalSpec Ψ3) ∧
    (∀ {S : Spec [i64, i64, i64] [i32]}, sfQuotWpEnv.Has "lk_env_add_quot" S →
      Γ20.Has "lk_env_add_quot" S) :=
  ⟨has_of_list_eq (Γ := sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) rfl
     (s3b_addAx deps hSP hS modeV ro hL1Le hndRt (by decide)),
   has_of_list_eq (Γ := sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) rfl
     (s3b_addDef deps hSP hS modeV ro hL1Le hndRt (by decide)),
   has_of_list_eq (Γ := sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) rfl
     (s3b_addThm deps hSP hS modeV ro hL1Le hndRt (by decide)),
   has_of_list_eq (Γ := sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) rfl
     (s3b_addOpq deps hSP hS modeV ro hL1Le hndRt (by decide)),
   has_of_list_eq (Γ := sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) rfl
     (s3b_addMut deps hSP hS modeV ro hL1Le hndRt (by decide)),
   fun hQ => s3b_q deps modeV ro hL1Le hndRt hQ (by decide) (by decide) (by decide)
     (by decide)⟩

end

/-! ## Direct `#assert_std3` Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfQuotWp_has_env_add_quot
#assert_std3 sfCanonΓL1_has_env_add_quot_local
#assert_std3 sfCanonΓL1_has_expr_is_ground
#assert_std3 sfAdPre20
#assert_std3 sf3bEnvAt_has_add_decl_real_dispatch
#assert_std3 sf3bEnvAt_has_env_add_decl_local
#assert_std3 sfModeVAndNbCodeSpec_has_native_bin_cb
#assert_std3 sfCanonΓ1bWithNb_has_accel_dispatch
#assert_std3 sfQuotWp_quot_deps_bundle
#assert_std3 sfQuotWp_has_chk_eq_gen
#assert_std3 sfQuotWp_has_lean_add_quot_of_wp
#assert_std3 sfQuotWp_has_env_add_quot_of_lean
#assert_std3 sf3bEnvAt_add20_local_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpLift
