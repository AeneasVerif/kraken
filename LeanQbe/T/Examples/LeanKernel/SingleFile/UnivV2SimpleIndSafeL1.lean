/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeEnvBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedTailCloseLevel
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Layer-1 Exact-RC `DecodeSt` Lifts for Option-B `SimpleInductV2`
(`SingleFile/UnivV2SimpleIndSafeL1`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**) Layer-1 `.Has` lifts into
`sfCanonΓL1 lkSfRtLiveMod ro` for all constructors, getters, and lifecycle primitives called by
`SimpleInductV2`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeL1

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.RbMap Runtime.Spec Runtime.ProofsLeanObj
open Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ExprEq Core.ExprMap Core.Abstract Core.Name Core.Level
open Core.ProofsData Core.ProofsReplaceUpdaters Core.ProofsTwoZone Core.ProofsCoreAlgLevel
open Env.Decl Env.Spec Env.WhnfCore Env.C0pp1Prelude Env.ProofsDecl Env.ProofsDeclCtors
open Env.ProofsDeclExtra
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.EngineProofs
open TypeChecker.EngineWpState TypeChecker.EngineWpFullCic
open Kernel FullWpCanon FullWpEmbed FullWpBadHdr FullWpL1Env FullWpL1Env2 FullWpL1Dec
open FullWpL1Check FullWpL2Api
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivDecodeBridgeWpEnv UnivDecodeBridgeWpSpecs
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeEnvBase
open UnivLeafQuotSafeBase UnivIndNestedTailCloseBase UnivIndNestedTailCloseLevel
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SimpleIndSafeL1 leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

/-! ## 0. Zero-Reduction Spine Tactics & Liveness Helpers -/

private theorem lkDecodeBridgeExtraFns_len_v2 : lkDecodeBridgeExtraFns.length = 141 := by
  t_kernel_rfl

private theorem lkDecodeBridgeExtraSpecs_len_v2 : lkDecodeBridgeExtraSpecs.length = 141 := by
  t_kernel_rfl

private meta def flattenConsV2 (fuel : Nat) (e0 : Lean.Expr) :
    Lean.MetaM (Option (List Lean.Expr)) := do
  match fuel with
  | 0 => return none
  | fuel + 1 =>
    let e := e0.consumeMData
    if e.isAppOf ``List.nil then return some []
    else if e.isAppOfArity ``List.cons 3 then
      let some tl ← flattenConsV2 fuel (e.getArg! 2) | return none
      return some (e.getArg! 1 :: tl)
    else if e.isAppOfArity ``HAppend.hAppend 6 then
      let some a ← flattenConsV2 fuel (e.getArg! 4) | return none
      let some b ← flattenConsV2 fuel (e.getArg! 5) | return none
      return some (a ++ b)
    else if e.isAppOfArity ``List.append 3 then
      let some a ← flattenConsV2 fuel (e.getArg! 1) | return none
      let some b ← flattenConsV2 fuel (e.getArg! 2) | return none
      return some (a ++ b)
    else if e.isAppOfArity ``LeanQbe.T.Module.fns 1 then
      if let some m' ← Lean.Meta.unfoldDefinition? (e.getArg! 0) then
        if m'.isAppOf ``LeanQbe.T.Module.mk then
          return ← flattenConsV2 fuel (m'.getAppArgs[0]!)
      return none
    else if let .proj _ 0 m := e then
      if let some m' ← Lean.Meta.unfoldDefinition? m then
        if m'.isAppOf ``LeanQbe.T.Module.mk then
          return ← flattenConsV2 fuel (m'.getAppArgs[0]!)
      return none
    else if e.isConst then
      if let some e' ← Lean.Meta.unfoldDefinition? e then
        return ← flattenConsV2 fuel e'
      return none
    else return none

private meta def mkListExprV2 (u : Lean.Level) (elTy : Lean.Expr) : List Lean.Expr → Lean.Expr
  | [] => Lean.mkApp (.const ``List.nil [u]) elTy
  | x :: xs => Lean.mkApp3 (.const ``List.cons [u]) elTy x (mkListExprV2 u elTy xs)

private meta def proveSublistLinearV2 (u : Lean.Level) (elTy : Lean.Expr) :
    List Lean.Expr → List Lean.Expr → Option Lean.Expr
  | [], [] => some (Lean.mkApp (.const ``List.Sublist.slnil [u]) elTy)
  | [], y :: ys => do
    let p ← proveSublistLinearV2 u elTy [] ys
    return Lean.mkApp5 (.const ``List.Sublist.cons [u]) elTy
      (mkListExprV2 u elTy []) (mkListExprV2 u elTy ys) y p
  | _ :: _, [] => none
  | x :: xs, y :: ys =>
    if x.consumeMData == y.consumeMData then do
      let p ← proveSublistLinearV2 u elTy xs ys
      return Lean.mkApp5 (.const ``List.Sublist.cons_cons [u]) elTy
        (mkListExprV2 u elTy xs) (mkListExprV2 u elTy ys) y p
    else do
      let p ← proveSublistLinearV2 u elTy (x :: xs) ys
      return Lean.mkApp5 (.const ``List.Sublist.cons [u]) elTy
        (mkListExprV2 u elTy (x :: xs)) (mkListExprV2 u elTy ys) y p

local elab "sub_spine_v2" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← g.getType
  if !ty.isAppOfArity ``List.Sublist 3 then
    throwError "sub_spine_v2: expected List.Sublist, got {ty}"
  let elTy := ty.getArg! 0; let lhs := ty.getArg! 1; let rhs := ty.getArg! 2
  let u ← Lean.Meta.getLevel elTy
  let u' := match u with | .succ v => v | _ => .zero
  let some xs ← flattenConsV2 200 lhs | throwError "sub_spine_v2: cannot flatten lhs"
  let some ys ← flattenConsV2 200 rhs | throwError "sub_spine_v2: cannot flatten rhs"
  let some pf ← pure (proveSublistLinearV2 u' elTy xs ys)
    | throwError "sub_spine_v2: lhs is not an ordered sublist of rhs"
  g.assign pf

private def v2L1LiveNames : List Sym :=
  [ "c0_mheap_malloc", "c0_mheap_free"
  , "lk_is_scalar", "lk_obj_tag", "lk_inc", "lk_dec", "lk_alloc_ctor", "lk_ctor_get"
  , "lk_ctor_set", "lk_ctor_get_uint8", "lk_ctor_set_uint8", "lk_ctor_get_uint64"
  , "lk_ctor_set_uint64", "lk_alloc_string"
  , "lk_mix_hash", "lk_name_hash", "lk_string_hash", "lk_name_eq", "lk_name_mk_str",
    "lk_name_mk_num"
  , "lk_list_cons", "lk_list_len", "lk_level_mk_data", "lk_level_mk_param"
  , "lk_level_lparams_to_levels"
  , "lk_expr_mk_sort", "lk_expr_mk_const", "lk_expr_mk_app", "lk_expr_mk_lam", "lk_expr_mk_forall"
  , "lk_cval_mk", "lk_ax_val_mk", "lk_induct_val_mk", "lk_induct_val_finish"
  , "lk_ctor_val_mk", "lk_ctor_val_set_unsafe", "lk_rec_rule_mk", "lk_rec_val_mk"
  , "lk_rec_val_finish", "lk_cinfo_mk_tag", "lk_cinfo_mk_ax", "lk_cinfo_mk_induct"
  , "lk_cinfo_mk_ctor", "lk_cinfo_mk_rec", "lk_ctor_decl_name", "lk_ctor_decl_type"
  , "lk_indtype_name", "lk_indtype_type", "lk_indtype_ctors", "lk_indtype_is_impredicative"
  , "lk_indtype_is_k", "lk_indtype_has_projections", "lk_indtype_has_eta"
  , "lk_indtype_has_large_elim", "lk_decl_induct_lparams", "lk_decl_induct_nparams"
  , "lk_decl_induct_types", "lk_decl_is_unsafe_induct", "lk_mk_rec_name"
  , "lk_ldecl_user_name", "lk_lctx_destroy", "lk_lctx_find_decl", "lk_lctx_get_type" ]

private theorem v2L1LiveNames_all_live : v2L1LiveNames.all sfIsLiveName = true := by
  t_kernel_rfl

private theorem v2_isLive_of_mem {nm : Sym} (h : v2L1LiveNames.contains nm = true) :
    sfIsLiveName nm = true :=
  List.all_eq_true.mp v2L1LiveNames_all_live nm (List.contains_iff_mem.mp h)

private theorem v2_allLive_of_sub {fs : List Fn}
    (h : (fs.map Fn.name).all (fun nm => v2L1LiveNames.contains nm) = true) :
    (fs.map Fn.name).all sfIsLiveName = true :=
  List.all_eq_true.mpr fun nm hnm => v2_isLive_of_mem (List.all_eq_true.mp h nm hnm)

private theorem v2_has_db_extra (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (k : Nat) (hk0 : k < 141) (f : Fn)
    (hf : lkDecodeBridgeExtraFns[k]'(lkDecodeBridgeExtraFns_len_v2.symm ▸ hk0) = f)
    (hlive : v2L1LiveNames.contains f.name = true) {S : Spec f.as f.rs}
    (hspec : lkDecodeBridgeExtraSpecs[k]'(lkDecodeBridgeExtraSpecs_len_v2.symm ▸ hk0) =
      ⟨f.name, f.as, f.rs, S, false⟩) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := fun xs m Q X hs =>
  sfCanonΓL1_embeds_decodeBridge ro hnd f
    (List.mem_append_right _ (hf ▸ List.getElem_mem (lkDecodeBridgeExtraFns_len_v2.symm ▸ hk0)))
    (v2_isLive_of_mem hlive) xs m Q X X
    (Env.Sat.has_of_noExit_false lkDecodeBridgeEnv_sat
      (List.mem_append_right _
        (hspec ▸ List.getElem_mem (lkDecodeBridgeExtraSpecs_len_v2.symm ▸ hk0)))
      rfl xs m Q X hs)

private theorem v2_obj_sub_core {os : List Fn} (h : List.Sublist os lkObj_fns) :
    List.Sublist os lkCoreFullMod.fns := by
  have h1 : List.Sublist os lkMpzBridgeMod.fns := by
    dsimp only [lkMpzBridgeMod]
    exact (h.trans (List.sublist_append_right _ _)).trans (List.sublist_append_left _ _)
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod]
  exact h1.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))))

private theorem v2_core_decl_sub_rt {cs ds : List Fn}
    (hc : List.Sublist cs lkCoreFullMod.fns) (hd : List.Sublist ds lkDecl_fns) :
    List.Sublist (cs ++ ds) lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  exact (hc.append hd).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    (List.sublist_append_left _ _))))))))))))

private theorem v2_core_lctx_sub_rt {cs ls : List Fn}
    (hc : List.Sublist cs lkCoreFullMod.fns) (hl : List.Sublist ls lkLocalCtx_fns) :
    List.Sublist (cs ++ ls) lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  have hL : List.Sublist cs
      (lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns ++ lkSfEnvLocalRt_fns ++
       Env.Std3CleanCacheC0.lkStd3CleanCache_fns ++ lkWhnfCore_fns ++ lkC0pp1Util_fns ++
       lkRbMap_fns ++ lkSfBufferCore_fns ++ lkExprMap_fns) :=
    hc.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      (List.sublist_append_left _ _)))))))))
  exact (hL.append hl).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))

public section

/-- Exact `lk_lctx_destroy` spec on `lkDecExtOrDecodeSpec` (general `DecodeSt` or `TwoZone`). -/
@[expose] def lkLctxDestroyExtSpec : Spec [i64, i64] [] :=
  fun (rt, lctx, ()) m Q _ =>
    ∃ (head numIdx pool : BitVec 64) (R : Mem 64 → Prop),
      (sfLocalCtxMem lctx head numIdx pool ⋆ R) m ∧
      ∀ m1, (sfLocalCtxMem lctx 1#64 0#64 pool ⋆ R) m1 →
        lkDecExtOrDecodeSpec (rt, head, ()) m1 (fun _ m2 => Q () m2) (fun _ _ _ _ => False)

/-- Read-only WP specification of `lk_lctx_get_type(lctx, fvar_name)`. -/
@[expose] def lkLctxGetTypeSpec : Spec [i64, i64] [i64] :=
  fun (lctx, fvarName, ()) m Q _ =>
    lkLctxFindDeclSpec (lctx, fvarName, ()) m
      (fun (d, ()) m1 =>
        if d = 0#64 then Q (0#64, ()) m1
        else lkCtorGetSpec (d, 3#32, ()) m1 Q (fun _ _ _ _ => False))
      (fun _ _ _ _ => False)

end


/-! ## 1. Direct `lkDecodeBridgeEnv` Constructor Lifts into `sfCanonΓL1` -/

private theorem sfCanonΓL1_has_dec_obj (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map
  Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_dec" (lkDecObjSpec lkDecodeModel) :=
  v2_has_db_extra ro hnd 8 (by decide) lk_dec rfl (by decide) rfl

private theorem sfCanonΓL1_has_list_cons_obj (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map
  Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_list_cons"
      (lkCtor2ObjSpec lkDecodeModel LkDecListConsStep) :=
  v2_has_db_extra ro hnd 46 (by decide) lk_list_cons rfl (by decide) rfl

private theorem sfCanonΓL1_has_name_mk_str_obj (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_mk_str"
      (lkCtor2ObjSpec lkDecodeModel (fun a b c =>
        ∃ pre s, a = .name pre ∧ b = .str s ∧ c = .name (.str pre s))) :=
  v2_has_db_extra ro hnd 47 (by decide) lk_name_mk_str rfl (by decide) rfl

private theorem sfCanonΓL1_has_name_mk_num_obj (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_mk_num"
      (lkCtor2ObjSpec lkDecodeModel (fun a b c =>
        ∃ pre n, a = .name pre ∧ b = .nat n ∧ c = .name (.num pre n))) :=
  v2_has_db_extra ro hnd 48 (by decide) lk_name_mk_num rfl (by decide) rfl

private theorem sfCanonΓL1_has_level_mk_param_obj (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_mk_param"
      (lkCtor1ObjSpec lkDecodeModel (fun a b =>
        ∃ nm, a = .name nm ∧ b = .level (.param nm))) :=
  v2_has_db_extra ro hnd 52 (by decide) lk_level_mk_param rfl (by decide) rfl

private theorem sfCanonΓL1_has_expr_mk_sort_obj (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_sort"
      (lkCtor1ObjSpec lkDecodeModel (fun a b =>
        ∃ u, a = .level u ∧ b = .expr (.sort u))) :=
  v2_has_db_extra ro hnd 56 (by decide) lk_expr_mk_sort rfl (by decide) rfl

private theorem sfCanonΓL1_has_expr_mk_const_obj (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_const"
      (lkCtor2ObjSpec lkDecodeModel (fun a b c =>
        ∃ nm us, a = .name nm ∧ b = .levelList us ∧ c = .expr (.const nm us))) :=
  v2_has_db_extra ro hnd 57 (by decide) lk_expr_mk_const rfl (by decide) rfl

private theorem sfCanonΓL1_has_expr_mk_app_obj (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_app"
      (lkCtor2ObjSpec lkDecodeModel (fun a b c =>
        ∃ f x, a = .expr f ∧ b = .expr x ∧ c = .expr (.app f x))) :=
  v2_has_db_extra ro hnd 58 (by decide) lk_expr_mk_app rfl (by decide) rfl

private theorem sfCanonΓL1_has_expr_mk_lam_obj (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_lam"
      (lkCtor3U32ObjSpec lkDecodeModel (fun a b c bi out =>
        ∃ nm ty bd, a = .name nm ∧ b = .expr ty ∧ c = .expr bd ∧
          out = .expr (.lam nm ty bd (univDecBinderInfo (bi.toNat % 4))))) :=
  v2_has_db_extra ro hnd 59 (by decide) lk_expr_mk_lam rfl (by decide) rfl

private theorem sfCanonΓL1_has_expr_mk_forall_obj (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_forall"
      (lkCtor3U32ObjSpec lkDecodeModel (fun a b c bi out =>
        ∃ nm ty bd, a = .name nm ∧ b = .expr ty ∧ c = .expr bd ∧
          out = .expr (.forallE nm ty bd (univDecBinderInfo (bi.toNat % 4))))) :=
  v2_has_db_extra ro hnd 60 (by decide) lk_expr_mk_forall rfl (by decide) rfl

private theorem sfCanonΓL1_has_cval_mk_obj (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map
  Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cval_mk"
      (lkCtor3ObjSpec lkDecodeModel (fun a b c out =>
        ∃ nm lps ty, a = .name nm ∧ b = .nameList lps ∧ c = .expr ty ∧
          out = .cval ⟨nm, lps, ty⟩)) :=
  v2_has_db_extra ro hnd 69 (by decide) lk_cval_mk rfl (by decide) rfl

private theorem sfCanonΓL1_has_ax_val_mk_obj (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map
  Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ax_val_mk"
      (lkCtor1U32ObjSpec lkDecodeModel (fun a iu out =>
        ∃ cv, a = .cval cv ∧ out = .axVal ⟨cv, iu ≠ 0#32⟩)) :=
  v2_has_db_extra ro hnd 70 (by decide) lk_ax_val_mk rfl (by decide) rfl

private theorem sfCanonΓL1_has_induct_val_mk_live (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_induct_val_mk" lkInductValMkLiveSpec :=
  v2_has_db_extra ro hnd 81 (by decide) lk_induct_val_mk rfl (by decide) rfl

private theorem sfCanonΓL1_has_induct_val_finish_live (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_induct_val_finish" lkInductValFinishLiveSpec :=
  v2_has_db_extra ro hnd 82 (by decide) lk_induct_val_finish rfl (by decide) rfl

private theorem sfCanonΓL1_has_ctor_val_mk_live (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ctor_val_mk" lkCtorValMkLiveSpec :=
  v2_has_db_extra ro hnd 83 (by decide) lk_ctor_val_mk rfl (by decide) rfl

private theorem sfCanonΓL1_has_ctor_val_set_unsafe_live (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ctor_val_set_unsafe" lkCtorValSetUnsafeLiveSpec :=
  v2_has_db_extra ro hnd 84 (by decide) lk_ctor_val_set_unsafe rfl (by decide) rfl

private theorem sfCanonΓL1_has_cinfo_mk_tag_obj (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_mk_tag" lkCinfoMkTagObjSpec :=
  v2_has_db_extra ro hnd 85 (by decide) lk_cinfo_mk_tag rfl (by decide) rfl

private theorem sfCanonΓL1_has_cinfo_mk_induct_obj (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_mk_induct"
      (lkCtor1ObjSpec lkDecodeModel (fun a out =>
        ∃ v, a = .inductVal v ∧ out = .cinfo (.inductInfo v))) :=
  v2_has_db_extra ro hnd 89 (by decide) lk_cinfo_mk_induct rfl (by decide) rfl

private theorem sfCanonΓL1_has_cinfo_mk_ctor_obj (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_mk_ctor"
      (lkCtor1ObjSpec lkDecodeModel (fun a out =>
        ∃ v, a = .ctorVal v ∧ out = .cinfo (.ctorInfo v))) :=
  v2_has_db_extra ro hnd 90 (by decide) lk_cinfo_mk_ctor rfl (by decide) rfl

/-! ## 2. Direct `sfCanonΓL1` Lifts for Getters, Flags, `lk_is_scalar`, & `lk_list_len` -/

private theorem sfCanonΓL1_has_is_scalar (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map
  Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_is_scalar" lkIsScalarSpec :=
  sfL1_has_of_sub_d2 ro hnd (callees := []) (f := lk_is_scalar)
    (lkCore_sub_rtCoreEnv_d2 (v2_obj_sub_core (by sub_spine_v2)))
    (v2_allLive_of_sub (by decide)) lk_is_scalar_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_is_scalar_wp _ xs m Q _ hs)

private theorem sfCanonΓL1_has_list_len (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map
  Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_list_len" lkListLenSpec := by
  have hGet : List.Sublist [lk_ctor_get] lkObj_fns := by sub_spine_v2
  have hLen : List.Sublist [lk_list_len] lkLevelCore_fns := by sub_spine_v2
  have hCore : List.Sublist ([lk_ctor_get] ++ [lk_list_len]) lkCoreFullMod.fns := by
    have h1 : List.Sublist [lk_ctor_get] lkNameMod.fns := by
      dsimp only [lkNameMod, lkMpzBridgeMod]
      exact (((hGet.trans (List.sublist_append_right _ _)).trans
        (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _))
    have h2 : List.Sublist [lk_list_len] lkLevel_fns := by
      dsimp only [lkLevel_fns]
      exact (hLen.trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)
    have h3 : List.Sublist ([lk_ctor_get] ++ [lk_list_len]) lkLevelMod.fns := h1.append h2
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod]
    exact h3.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get]) (f := lk_list_len)
    (lkCore_sub_rtCoreEnv_d2 hCore) (v2_allLive_of_sub (by decide)) lk_list_len_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_list_len_wp _ (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) xs m Q _ hs)

private theorem sfCanonΓL1_has_decl_induct_lparams (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_decl_induct_lparams" (lkFieldGetSpec 0) :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get]) (f := lk_decl_induct_lparams)
    (v2_core_decl_sub_rt (v2_obj_sub_core (by sub_spine_v2)) (by sub_spine_v2))
    (v2_allLive_of_sub (by decide)) lk_decl_induct_lparams_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_decl_induct_lparams_wp _
      (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) xs m Q _ hs)

private theorem sfCanonΓL1_has_decl_induct_nparams (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_decl_induct_nparams" (lkFieldGetSpec 1) :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get]) (f := lk_decl_induct_nparams)
    (v2_core_decl_sub_rt (v2_obj_sub_core (by sub_spine_v2)) (by sub_spine_v2))
    (v2_allLive_of_sub (by decide)) lk_decl_induct_nparams_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_decl_induct_nparams_wp _
      (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) xs m Q _ hs)

private theorem sfCanonΓL1_has_decl_induct_types (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_decl_induct_types" (lkFieldGetSpec 2) :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get]) (f := lk_decl_induct_types)
    (v2_core_decl_sub_rt (v2_obj_sub_core (by sub_spine_v2)) (by sub_spine_v2))
    (v2_allLive_of_sub (by decide)) lk_decl_induct_types_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_decl_induct_types_wp _
      (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) xs m Q _ hs)

private theorem sfCanonΓL1_has_decl_is_unsafe_induct (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_decl_is_unsafe_induct" lkDeclIsUnsafeInductSpec :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_obj_tag, lk_ctor_get_uint8])
    (f := lk_decl_is_unsafe_induct)
    (v2_core_decl_sub_rt (v2_obj_sub_core (by sub_spine_v2)) (by sub_spine_v2))
    (v2_allLive_of_sub (by decide)) lk_decl_is_unsafe_induct_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_decl_is_unsafe_induct_wp _
      (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_ctor_get_u8 ro hnd) xs m Q _ hs)

private theorem sfCanonΓL1_has_indtype_name (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_indtype_name" (lkFieldGetSpec 0) :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get]) (f := lk_indtype_name)
    (v2_core_decl_sub_rt (v2_obj_sub_core (by sub_spine_v2)) (by sub_spine_v2))
    (v2_allLive_of_sub (by decide)) lk_indtype_name_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_indtype_name_wp _
      (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) xs m Q _ hs)

private theorem sfCanonΓL1_has_indtype_type (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_indtype_type" (lkFieldGetSpec 1) :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get]) (f := lk_indtype_type)
    (v2_core_decl_sub_rt (v2_obj_sub_core (by sub_spine_v2)) (by sub_spine_v2))
    (v2_allLive_of_sub (by decide)) lk_indtype_type_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_indtype_type_wp _
      (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) xs m Q _ hs)

private theorem sfCanonΓL1_has_indtype_ctors (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_indtype_ctors" (lkFieldGetSpec 2) :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get]) (f := lk_indtype_ctors)
    (v2_core_decl_sub_rt (v2_obj_sub_core (by sub_spine_v2)) (by sub_spine_v2))
    (v2_allLive_of_sub (by decide)) lk_indtype_ctors_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_indtype_ctors_wp _
      (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) xs m Q _ hs)

private theorem sfCanonΓL1_has_indtype_is_impredicative (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_indtype_is_impredicative" (lkScalarU8GetSpec 24) :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get_uint8]) (f := lk_indtype_is_impredicative)
    (v2_core_decl_sub_rt (v2_obj_sub_core (by sub_spine_v2)) (by sub_spine_v2))
    (v2_allLive_of_sub (by decide)) lk_indtype_is_impredicative_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_indtype_is_impredicative_wp _
      (FullWpL1Env.sfCanonΓL1_has_ctor_get_u8 ro hnd) xs m Q _ hs)

private theorem sfCanonΓL1_has_indtype_is_k (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_indtype_is_k" (lkScalarU8GetSpec 25) :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get_uint8]) (f := lk_indtype_is_k)
    (v2_core_decl_sub_rt (v2_obj_sub_core (by sub_spine_v2)) (by sub_spine_v2))
    (v2_allLive_of_sub (by decide)) lk_indtype_is_k_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_indtype_is_k_wp _
      (FullWpL1Env.sfCanonΓL1_has_ctor_get_u8 ro hnd) xs m Q _ hs)

private theorem sfCanonΓL1_has_indtype_has_projections (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_indtype_has_projections" (lkScalarU8GetSpec 26) :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get_uint8]) (f := lk_indtype_has_projections)
    (v2_core_decl_sub_rt (v2_obj_sub_core (by sub_spine_v2)) (by sub_spine_v2))
    (v2_allLive_of_sub (by decide)) lk_indtype_has_projections_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_indtype_has_projections_wp _
      (FullWpL1Env.sfCanonΓL1_has_ctor_get_u8 ro hnd) xs m Q _ hs)

private theorem sfCanonΓL1_has_indtype_has_eta (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_indtype_has_eta" (lkScalarU8GetSpec 27) :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get_uint8]) (f := lk_indtype_has_eta)
    (v2_core_decl_sub_rt (v2_obj_sub_core (by sub_spine_v2)) (by sub_spine_v2))
    (v2_allLive_of_sub (by decide)) lk_indtype_has_eta_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_indtype_has_eta_wp _
      (FullWpL1Env.sfCanonΓL1_has_ctor_get_u8 ro hnd) xs m Q _ hs)

private theorem sfCanonΓL1_has_indtype_has_large_elim (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_indtype_has_large_elim" (lkScalarU8GetSpec 28) :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get_uint8]) (f := lk_indtype_has_large_elim)
    (v2_core_decl_sub_rt (v2_obj_sub_core (by sub_spine_v2)) (by sub_spine_v2))
    (v2_allLive_of_sub (by decide)) lk_indtype_has_large_elim_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_indtype_has_large_elim_wp _
      (FullWpL1Env.sfCanonΓL1_has_ctor_get_u8 ro hnd) xs m Q _ hs)

private theorem sfCanonΓL1_has_ctor_decl_name (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ctor_decl_name" (lkFieldGetSpec 0) :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get]) (f := lk_ctor_decl_name)
    (v2_core_decl_sub_rt (v2_obj_sub_core (by sub_spine_v2)) (by sub_spine_v2))
    (v2_allLive_of_sub (by decide)) lk_ctor_decl_name_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_ctor_decl_name_wp _
      (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) xs m Q _ hs)

private theorem sfCanonΓL1_has_ctor_decl_type (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ctor_decl_type" (lkFieldGetSpec 1) :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get]) (f := lk_ctor_decl_type)
    (v2_core_decl_sub_rt (v2_obj_sub_core (by sub_spine_v2)) (by sub_spine_v2))
    (v2_allLive_of_sub (by decide)) lk_ctor_decl_type_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_ctor_decl_type_wp _
      (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) xs m Q _ hs)

private theorem sfCanonΓL1_has_ldecl_user_name (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ldecl_user_name" (lkLdeclFieldSpec 2#32) :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get]) (f := lk_ldecl_user_name)
    (v2_core_lctx_sub_rt (v2_obj_sub_core (by sub_spine_v2)) (by sub_spine_v2))
    (v2_allLive_of_sub (by decide)) lk_ldecl_user_name_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_ldecl_user_name_wp _
      (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) xs m Q _ hs)

/-! ## 3. Exact-RC `DecodeSt` Lifts for `lk_cinfo_mk_{ax,rec}`, `lk_rec_*`, `lk_mk_rec_name`,
`lk_lctx_destroy`, `lk_lctx_find_decl`, `lk_lctx_get_type`, & `lk_level_lparams_to_levels` -/

private theorem sfCanonΓL1_has_cinfo_mk_tag_core (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_mk_tag" lkCinfoMkTagSpec :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set])
    (f := lk_cinfo_mk_tag)
    (v2_core_decl_sub_rt (v2_obj_sub_core (by sub_spine_v2)) (by sub_spine_v2))
    (v2_allLive_of_sub (by decide)) lk_cinfo_mk_tag_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_cinfo_mk_tag_wp _ (FullWpL1Env.sfCanonΓL1_has_dec_core ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_alloc_ctor_region ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_set ro hnd) xs m Q _ hs

private theorem sfCanonΓL1_has_cinfo_mk_ax_core (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_mk_ax" (lkWrap1Spec 0) :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_cinfo_mk_tag]) (f := lk_cinfo_mk_ax)
    (v2_core_decl_sub_rt (cs := []) (List.nil_sublist _) (by sub_spine_v2))
    (v2_allLive_of_sub (by decide)) lk_cinfo_mk_ax_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_cinfo_mk_ax_wp _ (sfCanonΓL1_has_cinfo_mk_tag_core ro hnd) xs m Q _ hs

private theorem sfCanonΓL1_has_rec_rule_mk_core (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_rec_rule_mk" lkRecRuleMkSpec :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set])
    (f := lk_rec_rule_mk)
    (v2_core_decl_sub_rt (v2_obj_sub_core (by sub_spine_v2)) (by sub_spine_v2))
    (v2_allLive_of_sub (by decide)) lk_rec_rule_mk_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_rec_rule_mk_wp _ (FullWpL1Env.sfCanonΓL1_has_dec_core ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_alloc_ctor_region ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_set ro hnd) xs m Q _ hs

private theorem sfCanonΓL1_has_rec_val_mk_core (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_rec_val_mk" lkRecValMkSpec :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint8])
    (f := lk_rec_val_mk)
    (v2_core_decl_sub_rt (v2_obj_sub_core (by sub_spine_v2)) (by sub_spine_v2))
    (v2_allLive_of_sub (by decide)) lk_rec_val_mk_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_rec_val_mk_wp _ (FullWpL1Env.sfCanonΓL1_has_dec_core ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_alloc_ctor_region ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_set ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_set_u8 ro hnd) xs m Q _ hs

private theorem sfCanonΓL1_has_rec_val_finish_core (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_rec_val_finish" lkRecValFinishSpec :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec, lk_ctor_set, lk_ctor_set_uint8])
    (f := lk_rec_val_finish)
    (v2_core_decl_sub_rt (v2_obj_sub_core (by sub_spine_v2)) (by sub_spine_v2))
    (v2_allLive_of_sub (by decide)) lk_rec_val_finish_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_rec_val_finish_wp _ (FullWpL1Env.sfCanonΓL1_has_dec_core ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_set ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_set_u8 ro hnd) xs m Q _ hs

private theorem sfCanonΓL1_has_cinfo_mk_rec_core (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_mk_rec" (lkWrap1Spec 7) :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_cinfo_mk_tag]) (f := lk_cinfo_mk_rec)
    (v2_core_decl_sub_rt (cs := []) (List.nil_sublist _) (by sub_spine_v2))
    (v2_allLive_of_sub (by decide)) lk_cinfo_mk_rec_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_cinfo_mk_rec_wp _ (sfCanonΓL1_has_cinfo_mk_tag_core ro hnd) xs m Q _ hs

private theorem sfCanonΓL1_has_name_hash_db (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_hash" lkNameHashSpec :=
  v2_has_db_extra ro hnd 29 (by decide) lk_name_hash rfl (by decide) rfl

private theorem sfCanonΓL1_has_name_mk_str_core (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_mk_str" lkNameMkStrSpec := by
  have hO : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64] lkObj_fns := by
    sub_spine_v2
  have hN : List.Sublist [lk_mix_hash, lk_string_hash, lk_name_hash, lk_name_mk_str]
      lkNameCore_fns := by sub_spine_v2
  have hCore : List.Sublist
      ([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64, lk_mix_hash, lk_string_hash,
        lk_name_hash] ++ [lk_name_mk_str]) lkCoreFullMod.fns := by
    have hMb : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64]
        lkMpzBridgeMod.fns := by
      dsimp only [lkMpzBridgeMod]
      exact (hO.trans (List.sublist_append_right _ _)).trans (List.sublist_append_left _ _)
    have hNm : List.Sublist
        ([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64] ++
          [lk_mix_hash, lk_string_hash, lk_name_hash, lk_name_mk_str]) lkNameMod.fns :=
      hMb.append hN
    have hEq :
        ([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64] ++
          [lk_mix_hash, lk_string_hash, lk_name_hash, lk_name_mk_str]) =
        ([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64, lk_mix_hash, lk_string_hash,
          lk_name_hash] ++ [lk_name_mk_str]) := rfl
    rw [hEq] at hNm
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod]
    exact hNm.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      (List.sublist_append_left _ _)))))))
  have hMix : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_mix_hash" lkMixHashSpec :=
    v2_has_db_extra ro hnd 24 (by decide) lk_mix_hash rfl (by decide) rfl
  have hSH : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_string_hash" lkStringHashSpec :=
    v2_has_db_extra ro hnd 44 (by decide) lk_string_hash rfl (by decide) rfl
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64, lk_mix_hash,
      lk_string_hash, lk_name_hash])
    (f := lk_name_mk_str) (lkCore_sub_rtCoreEnv_d2 hCore) (v2_allLive_of_sub (by decide))
    lk_name_mk_str_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    fun xs m Q hs => lk_name_mk_str_wp _
      (FullWpL1Env.sfCanonΓL1_has_dec_core ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_alloc_ctor_region ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_ctor_set ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_ctor_set_u64 ro hnd)
      hMix (sfCanonΓL1_has_name_hash_db ro hnd) hSH xs m Q _ hs

private theorem sfCanonΓL1_has_mk_rec_name_core (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_mk_rec_name" lkMkRecNameSpec := by
  have h1 : List.Sublist [lk_inc, lk_alloc_string] lkObj_fns := by sub_spine_v2
  have h2 : List.Sublist [lk_name_mk_str] lkNameCore_fns := by sub_spine_v2
  have hCore : List.Sublist ([lk_inc, lk_alloc_string] ++ [lk_name_mk_str]) lkCoreFullMod.fns := by
    have ha : List.Sublist [lk_inc, lk_alloc_string] lkMpzBridgeMod.fns := by
      dsimp only [lkMpzBridgeMod]
      exact (h1.trans (List.sublist_append_right _ _)).trans (List.sublist_append_left _ _)
    have hb : List.Sublist ([lk_inc, lk_alloc_string] ++ [lk_name_mk_str]) lkNameMod.fns :=
      ha.append h2
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod]
    exact hb.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      (List.sublist_append_left _ _)))))))
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_inc, lk_alloc_string, lk_name_mk_str])
    (f := lk_mk_rec_name) (v2_core_decl_sub_rt hCore (by sub_spine_v2))
    (v2_allLive_of_sub (by decide)) lk_mk_rec_name_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_mk_rec_name_wp _ (FullWpL1Env.sfCanonΓL1_has_alloc_string_region ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_inc ro hnd)
        (sfCanonΓL1_has_name_mk_str_core ro hnd) xs m Q _ hs

private theorem sfCanonΓL1_has_lctx_destroy_ext (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_lctx_destroy" lkLctxDestroyExtSpec :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec]) (f := lk_lctx_destroy)
    (v2_core_lctx_sub_rt (v2_obj_sub_core (by sub_spine_v2)) (by sub_spine_v2))
    (v2_allLive_of_sub (by decide)) lk_lctx_destroy_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun xs m Q hs => by
      dsimp [lk_lctx_destroy]; rcases xs with ⟨rt, lctx, ⟨⟩⟩
      rcases hs with ⟨head, numIdx, pool, R, hm, hCont⟩
      unfold Func.wp lk_lctx_destroy_body; unfold sfLocalCtxMem at hm
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply sfCanonΓL1_has_dec_ext_or_decode ro hnd
        dsimp only [vals, Arg.val]
        rename_i m1 hm1; exact lkDecExtOrDecodeSpec_mono _ _ _ _ _ _ (hCont m1 (by
          unfold sfLocalCtxMem; framecalc using hm1)) (fun _ _ hq => hq)

private theorem sfCanonΓL1_has_lctx_find_decl (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_lctx_find_decl" lkLctxFindDeclSpec := by
  have h1 : List.Sublist [lk_is_scalar, lk_ctor_get, lk_ctor_get_uint64] lkObj_fns := by
    sub_spine_v2
  have h2 : List.Sublist [lk_name_hash, lk_name_eq] lkNameCore_fns := by sub_spine_v2
  have hCore : List.Sublist
      ([lk_is_scalar, lk_ctor_get, lk_ctor_get_uint64] ++ [lk_name_hash, lk_name_eq])
      lkCoreFullMod.fns := by
    have ha : List.Sublist [lk_is_scalar, lk_ctor_get, lk_ctor_get_uint64] lkMpzBridgeMod.fns := by
      dsimp only [lkMpzBridgeMod]
      exact (h1.trans (List.sublist_append_right _ _)).trans (List.sublist_append_left _ _)
    have hb : List.Sublist
        ([lk_is_scalar, lk_ctor_get, lk_ctor_get_uint64] ++ [lk_name_hash, lk_name_eq])
        lkNameMod.fns := ha.append h2
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod]
    exact hb.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      (List.sublist_append_left _ _)))))))
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_is_scalar, lk_ctor_get, lk_ctor_get_uint64, lk_name_hash, lk_name_eq])
    (f := lk_lctx_find_decl) (v2_core_lctx_sub_rt hCore (by sub_spine_v2))
    (v2_allLive_of_sub (by decide)) lk_lctx_find_decl_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_lctx_find_decl_wp _ (sfCanonΓL1_has_is_scalar ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_get_u64 ro hnd)
        (sfCanonΓL1_has_name_hash_db ro hnd)
        (sfCanonΓL1_has_name_eq_alg ro hnd) xs m Q _ hs

private theorem sfCanonΓL1_has_lctx_get_type (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_lctx_get_type" lkLctxGetTypeSpec :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get, lk_lctx_find_decl]) (f := lk_lctx_get_type)
    (by exact v2_core_lctx_sub_rt (cs := [lk_ctor_get]) (ls := [lk_lctx_find_decl,
      lk_lctx_get_type]) (v2_obj_sub_core (by sub_spine_v2)) (by sub_spine_v2))
    (v2_allLive_of_sub (by decide)) lk_lctx_get_type_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun xs m Q hs => by
      dsimp [lk_lctx_get_type]; rcases xs with ⟨lctx, fvarName, ⟨⟩⟩
      unfold Func.wp lk_lctx_get_type_body; dsimp only [lkLctxGetTypeSpec] at hs
      apply wp_call_of_spec; apply sfCanonΓL1_has_lctx_find_decl ro hnd
      dsimp only [vals, Arg.val]
      have hMono : ∀ {P1 P2 : Post [i64]},
          lkLctxFindDeclSpec (lctx, fvarName, ()) m P1 (fun _ _ _ _ => False) →
          (∀ r m1, P1 r m1 → P2 r m1) →
          lkLctxFindDeclSpec (lctx, fvarName, ()) m P2 (fun _ _ _ _ => False) := by
        intro P1 P2 h1 imp; dsimp only [lkLctxFindDeclSpec] at h1 ⊢
        by_cases h0 : lctx = 0#64 ∨ fvarName = 0#64
        · rw [ite_eq_left h0] at h1 ⊢; exact imp _ _ h1
        · rw [ite_eq_right h0] at h1 ⊢
          rcases h1 with ⟨NA, tg, hd, ni, pl, ns, Rctx, h1, h2, h3, h4, h5, h6⟩
          exact ⟨NA, tg, hd, ni, pl, ns, Rctx, h1, h2, h3, h4, h5, imp _ _ h6⟩
      refine hMono hs fun ⟨d, ⟨⟩⟩ m1 hd => ?_
      by_cases hd0 : d = 0#64
      · subst hd0; rw [ite_eq_left rfl] at hd; sym => fsteps
      · rw [ite_eq_right hd0] at hd
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
            dsimp only [vals, Arg.val]; exact hd

private theorem sfCanonΓL1_has_list_cons_gen (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_list_cons" lkListConsGenSpec := by
  have hO : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set] lkObj_fns := by sub_spine_v2
  have hL : List.Sublist [lk_list_cons] lkLevelCore_fns := by sub_spine_v2
  have hCore : List.Sublist ([lk_dec, lk_alloc_ctor, lk_ctor_set] ++ [lk_list_cons])
      lkCoreFullMod.fns := by
    have hNm : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set] lkNameMod.fns := by
      dsimp only [lkNameMod, lkMpzBridgeMod]
      exact (((hO.trans (List.sublist_append_right _ _)).trans
        (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _))
    have hLf : List.Sublist [lk_list_cons] lkLevel_fns := by
      dsimp only [lkLevel_fns]
      exact (hL.trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)
    have hLv : List.Sublist ([lk_dec, lk_alloc_ctor, lk_ctor_set] ++ [lk_list_cons])
        lkLevelMod.fns := hNm.append hLf
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod]
    exact hLv.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set])
    (f := lk_list_cons) (lkCore_sub_rtCoreEnv_d2 hCore) (v2_allLive_of_sub (by decide))
    lk_list_cons_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_list_cons_gen_wp _ (FullWpL1Env.sfCanonΓL1_has_alloc_ctor_region ro hnd)
        (FullWpL1Dec.sfCanonΓL1_has_dec_gen ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_set ro hnd) xs m Q _ hs

private theorem sfCanonΓL1_has_level_mk_param_gen (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_mk_param" lkLevelMkParamGenSpec := by
  have hO : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64] lkObj_fns := by
    sub_spine_v2
  have hN : List.Sublist [lk_mix_hash, lk_name_hash] lkNameCore_fns := by sub_spine_v2
  have hL : List.Sublist [lk_level_mk_data, lk_level_mk_param] lkLevelCore_fns := by sub_spine_v2
  have hCore : List.Sublist
      ([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64, lk_mix_hash, lk_name_hash,
        lk_level_mk_data] ++ [lk_level_mk_param]) lkCoreFullMod.fns := by
    have hMb : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64]
        lkMpzBridgeMod.fns := by
      dsimp only [lkMpzBridgeMod]
      exact (hO.trans (List.sublist_append_right _ _)).trans (List.sublist_append_left _ _)
    have hLf : List.Sublist [lk_level_mk_data, lk_level_mk_param] lkLevel_fns := by
      dsimp only [lkLevel_fns]
      exact (hL.trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)
    have hLv : List.Sublist
        (([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64] ++
          [lk_mix_hash, lk_name_hash]) ++ [lk_level_mk_data, lk_level_mk_param])
        lkLevelMod.fns := (hMb.append hN).append hLf
    have hEq :
        (([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64] ++
          [lk_mix_hash, lk_name_hash]) ++ [lk_level_mk_data, lk_level_mk_param]) =
        ([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64, lk_mix_hash, lk_name_hash,
          lk_level_mk_data] ++ [lk_level_mk_param]) := rfl
    rw [hEq] at hLv
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod]
    exact hLv.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))
  have hMix : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_mix_hash" lkMixHashSpec :=
    v2_has_db_extra ro hnd 24 (by decide) lk_mix_hash rfl (by decide) rfl
  have hMkD : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_mk_data" lkLevelMkDataSpec :=
    v2_has_db_extra ro hnd 33 (by decide) lk_level_mk_data rfl (by decide) rfl
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64, lk_mix_hash,
      lk_name_hash, lk_level_mk_data])
    (f := lk_level_mk_param) (lkCore_sub_rtCoreEnv_d2 hCore) (v2_allLive_of_sub (by decide))
    lk_level_mk_param_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    fun xs m Q hs => lk_level_mk_param_gen_wp _
      (sfCanonΓL1_has_name_hash_db ro hnd) hMix hMkD
      (FullWpL1Env.sfCanonΓL1_has_alloc_ctor_region ro hnd)
      (FullWpL1Dec.sfCanonΓL1_has_dec_gen ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_ctor_set ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_ctor_set_u64 ro hnd) xs m Q _ hs

private theorem sfCanonΓL1_has_level_lparams_to_levels_gen (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_lparams_to_levels"
      sfLevelLparamsToLevelsGenSpec := by
  have hM0 : List.Sublist [c0_mheap_malloc, c0_mheap_free] c0_mheap_fns := by sub_spine_v2
  have hM : List.Sublist [c0_mheap_malloc, c0_mheap_free] c0MultiHeapMod.fns := by
    rw [c0MultiHeapMod_fns]; exact hM0.trans (List.sublist_append_right _ _)
  have hO : List.Sublist [lk_inc, lk_dec, lk_ctor_get] lkObj_fns := by sub_spine_v2
  have hLc : List.Sublist [lk_list_cons, lk_level_mk_param] lkLevelCore_fns := by sub_spine_v2
  have hLg : List.Sublist [lk_level_lparams_to_levels] lkLevelNormGeq_fns := by sub_spine_v2
  have hCore : List.Sublist
      ([c0_mheap_malloc, c0_mheap_free, lk_inc, lk_dec, lk_ctor_get, lk_list_cons,
        lk_level_mk_param] ++ [lk_level_lparams_to_levels]) lkCoreFullMod.fns := by
    have hMb : List.Sublist ([c0_mheap_malloc, c0_mheap_free] ++ [lk_inc, lk_dec, lk_ctor_get])
        lkNameMod.fns := by
      dsimp only [lkNameMod, lkMpzBridgeMod]
      exact ((((hM.trans (List.sublist_append_left _ lkMpzLimbPrims)).append hO).trans
        (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _))
    have hLf : List.Sublist ([lk_list_cons, lk_level_mk_param] ++ [lk_level_lparams_to_levels])
        lkLevel_fns := by
      dsimp only [lkLevel_fns]
      exact (hLc.trans (List.sublist_append_left _ _)).append hLg
    have hLv : List.Sublist
        (([c0_mheap_malloc, c0_mheap_free] ++ [lk_inc, lk_dec, lk_ctor_get]) ++
          ([lk_list_cons, lk_level_mk_param] ++ [lk_level_lparams_to_levels]))
        lkLevelMod.fns := hMb.append hLf
    have hEq :
        (([c0_mheap_malloc, c0_mheap_free] ++ [lk_inc, lk_dec, lk_ctor_get]) ++
          ([lk_list_cons, lk_level_mk_param] ++ [lk_level_lparams_to_levels])) =
        ([c0_mheap_malloc, c0_mheap_free, lk_inc, lk_dec, lk_ctor_get, lk_list_cons,
          lk_level_mk_param] ++ [lk_level_lparams_to_levels]) := rfl
    rw [hEq] at hLv
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod]
    exact hLv.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, lk_inc, lk_dec, lk_ctor_get,
      lk_list_cons, lk_level_mk_param])
    (f := lk_level_lparams_to_levels) (lkCore_sub_rtCoreEnv_d2 hCore)
    (v2_allLive_of_sub (by decide)) lk_level_lparams_to_levels_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_level_lparams_to_levels_gen_wp _
        (FullWpBadHdr.sfCanonΓL1_has_mheap_malloc ro hnd)
        (FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_inc ro hnd)
        (FullWpL1Dec.sfCanonΓL1_has_dec_gen ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd)
        (sfCanonΓL1_has_level_mk_param_gen ro hnd)
        (sfCanonΓL1_has_list_cons_gen ro hnd) xs m Q _ hs


public section

/-- All `19` `lkDecodeBridgeEnv` constructor `.Has` lifts in `sfCanonΓL1 lkSfRtLiveMod ro`. -/
theorem sfCanonΓL1_has_v2_db_ctors (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_dec" (lkDecObjSpec lkDecodeModel)) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_list_cons"
      (lkCtor2ObjSpec lkDecodeModel LkDecListConsStep)) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_mk_str"
      (lkCtor2ObjSpec lkDecodeModel (fun a b c =>
        ∃ pre s, a = .name pre ∧ b = .str s ∧ c = .name (.str pre s)))) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_mk_num"
      (lkCtor2ObjSpec lkDecodeModel (fun a b c =>
        ∃ pre n, a = .name pre ∧ b = .nat n ∧ c = .name (.num pre n)))) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_mk_param"
      (lkCtor1ObjSpec lkDecodeModel (fun a b =>
        ∃ nm, a = .name nm ∧ b = .level (.param nm)))) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_sort"
      (lkCtor1ObjSpec lkDecodeModel (fun a b =>
        ∃ u, a = .level u ∧ b = .expr (.sort u)))) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_const"
      (lkCtor2ObjSpec lkDecodeModel (fun a b c =>
        ∃ nm us, a = .name nm ∧ b = .levelList us ∧ c = .expr (.const nm us)))) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_app"
      (lkCtor2ObjSpec lkDecodeModel (fun a b c =>
        ∃ f x, a = .expr f ∧ b = .expr x ∧ c = .expr (.app f x)))) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_lam"
      (lkCtor3U32ObjSpec lkDecodeModel (fun a b c bi out =>
        ∃ nm ty bd, a = .name nm ∧ b = .expr ty ∧ c = .expr bd ∧
          out = .expr (.lam nm ty bd (univDecBinderInfo (bi.toNat % 4)))))) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_forall"
      (lkCtor3U32ObjSpec lkDecodeModel (fun a b c bi out =>
        ∃ nm ty bd, a = .name nm ∧ b = .expr ty ∧ c = .expr bd ∧
          out = .expr (.forallE nm ty bd (univDecBinderInfo (bi.toNat % 4)))))) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cval_mk"
      (lkCtor3ObjSpec lkDecodeModel (fun a b c out =>
        ∃ nm lps ty, a = .name nm ∧ b = .nameList lps ∧ c = .expr ty ∧
          out = .cval ⟨nm, lps, ty⟩))) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ax_val_mk"
      (lkCtor1U32ObjSpec lkDecodeModel (fun a iu out =>
        ∃ cv, a = .cval cv ∧ out = .axVal ⟨cv, iu ≠ 0#32⟩))) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_induct_val_mk" lkInductValMkLiveSpec) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_induct_val_finish" lkInductValFinishLiveSpec) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ctor_val_mk" lkCtorValMkLiveSpec) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ctor_val_set_unsafe" lkCtorValSetUnsafeLiveSpec) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_mk_tag" lkCinfoMkTagObjSpec) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_mk_induct"
      (lkCtor1ObjSpec lkDecodeModel (fun a out =>
        ∃ v, a = .inductVal v ∧ out = .cinfo (.inductInfo v)))) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_mk_ctor"
      (lkCtor1ObjSpec lkDecodeModel (fun a out =>
        ∃ v, a = .ctorVal v ∧ out = .cinfo (.ctorInfo v)))) :=
  ⟨sfCanonΓL1_has_dec_obj ro hnd,
    sfCanonΓL1_has_list_cons_obj ro hnd,
    sfCanonΓL1_has_name_mk_str_obj ro hnd,
    sfCanonΓL1_has_name_mk_num_obj ro hnd,
    sfCanonΓL1_has_level_mk_param_obj ro hnd,
    sfCanonΓL1_has_expr_mk_sort_obj ro hnd,
    sfCanonΓL1_has_expr_mk_const_obj ro hnd,
    sfCanonΓL1_has_expr_mk_app_obj ro hnd,
    sfCanonΓL1_has_expr_mk_lam_obj ro hnd,
    sfCanonΓL1_has_expr_mk_forall_obj ro hnd,
    sfCanonΓL1_has_cval_mk_obj ro hnd,
    sfCanonΓL1_has_ax_val_mk_obj ro hnd,
    sfCanonΓL1_has_induct_val_mk_live ro hnd,
    sfCanonΓL1_has_induct_val_finish_live ro hnd,
    sfCanonΓL1_has_ctor_val_mk_live ro hnd,
    sfCanonΓL1_has_ctor_val_set_unsafe_live ro hnd,
    sfCanonΓL1_has_cinfo_mk_tag_obj ro hnd,
    sfCanonΓL1_has_cinfo_mk_induct_obj ro hnd,
    sfCanonΓL1_has_cinfo_mk_ctor_obj ro hnd⟩

/-- All `17` getter/flag/`lk_is_scalar`/`lk_list_len` `.Has` lifts in `sfCanonΓL1 lkSfRtLiveMod ro`.
-/
theorem sfCanonΓL1_has_v2_getters (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_is_scalar" lkIsScalarSpec) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_list_len" lkListLenSpec) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_decl_induct_lparams" (lkFieldGetSpec 0)) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_decl_induct_nparams" (lkFieldGetSpec 1)) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_decl_induct_types" (lkFieldGetSpec 2)) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_decl_is_unsafe_induct" lkDeclIsUnsafeInductSpec) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_indtype_name" (lkFieldGetSpec 0)) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_indtype_type" (lkFieldGetSpec 1)) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_indtype_ctors" (lkFieldGetSpec 2)) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_indtype_is_impredicative" (lkScalarU8GetSpec 24)) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_indtype_is_k" (lkScalarU8GetSpec 25)) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_indtype_has_projections" (lkScalarU8GetSpec 26)) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_indtype_has_eta" (lkScalarU8GetSpec 27)) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_indtype_has_large_elim" (lkScalarU8GetSpec 28)) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ctor_decl_name" (lkFieldGetSpec 0)) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ctor_decl_type" (lkFieldGetSpec 1)) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ldecl_user_name" (lkLdeclFieldSpec 2#32)) :=
  ⟨sfCanonΓL1_has_is_scalar ro hnd,
    sfCanonΓL1_has_list_len ro hnd,
    sfCanonΓL1_has_decl_induct_lparams ro hnd,
    sfCanonΓL1_has_decl_induct_nparams ro hnd,
    sfCanonΓL1_has_decl_induct_types ro hnd,
    sfCanonΓL1_has_decl_is_unsafe_induct ro hnd,
    sfCanonΓL1_has_indtype_name ro hnd,
    sfCanonΓL1_has_indtype_type ro hnd,
    sfCanonΓL1_has_indtype_ctors ro hnd,
    sfCanonΓL1_has_indtype_is_impredicative ro hnd,
    sfCanonΓL1_has_indtype_is_k ro hnd,
    sfCanonΓL1_has_indtype_has_projections ro hnd,
    sfCanonΓL1_has_indtype_has_eta ro hnd,
    sfCanonΓL1_has_indtype_has_large_elim ro hnd,
    sfCanonΓL1_has_ctor_decl_name ro hnd,
    sfCanonΓL1_has_ctor_decl_type ro hnd,
    sfCanonΓL1_has_ldecl_user_name ro hnd⟩

/-- All `15` rec/cinfo/mk_rec_name/lctx/lparams_to_levels `.Has` lifts in `sfCanonΓL1 lkSfRtLiveMod
ro`. -/
theorem sfCanonΓL1_has_v2_rec_lctx_lvl (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map
  Fn.name).Nodup) :
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_mk_tag" lkCinfoMkTagSpec) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_mk_ax" (lkWrap1Spec 0)) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_rec_rule_mk" lkRecRuleMkSpec) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_rec_val_mk" lkRecValMkSpec) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_rec_val_finish" lkRecValFinishSpec) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_mk_rec" (lkWrap1Spec 7)) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_hash" lkNameHashSpec) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_mk_str" lkNameMkStrSpec) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_mk_rec_name" lkMkRecNameSpec) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_lctx_destroy" lkLctxDestroyExtSpec) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_lctx_find_decl" lkLctxFindDeclSpec) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_lctx_get_type" lkLctxGetTypeSpec) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_list_cons" lkListConsGenSpec) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_mk_param" lkLevelMkParamGenSpec) ∧
    ((sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_lparams_to_levels"
      sfLevelLparamsToLevelsGenSpec) :=
  ⟨sfCanonΓL1_has_cinfo_mk_tag_core ro hnd,
    sfCanonΓL1_has_cinfo_mk_ax_core ro hnd,
    sfCanonΓL1_has_rec_rule_mk_core ro hnd,
    sfCanonΓL1_has_rec_val_mk_core ro hnd,
    sfCanonΓL1_has_rec_val_finish_core ro hnd,
    sfCanonΓL1_has_cinfo_mk_rec_core ro hnd,
    sfCanonΓL1_has_name_hash_db ro hnd,
    sfCanonΓL1_has_name_mk_str_core ro hnd,
    sfCanonΓL1_has_mk_rec_name_core ro hnd,
    sfCanonΓL1_has_lctx_destroy_ext ro hnd,
    sfCanonΓL1_has_lctx_find_decl ro hnd,
    sfCanonΓL1_has_lctx_get_type ro hnd,
    sfCanonΓL1_has_list_cons_gen ro hnd,
    sfCanonΓL1_has_level_mk_param_gen ro hnd,
    sfCanonΓL1_has_level_lparams_to_levels_gen ro hnd⟩

end

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lkLctxDestroyExtSpec
#assert_std3 lkLctxGetTypeSpec
#assert_std3 sfCanonΓL1_has_v2_db_ctors
#assert_std3 sfCanonΓL1_has_v2_getters
#assert_std3 sfCanonΓL1_has_v2_rec_lctx_lvl

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeL1
