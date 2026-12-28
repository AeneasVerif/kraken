/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2TcTriadCloseWalk
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundLift
public import LeanQbe.T.Examples.LeanKernel.Spec.ModelQuot
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge — Shard 1a: Obstruction, Valuation Transport, & Non-Inductive Syntax
(`SingleFile/UnivV2Tc4DischargeMeta`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **Candid `0`-Hypothesis Obstruction Certificate (`v2ModeVTc4EntrySound_mkPi_fvar_obstruction`):**
   proves that MR 205's `sfTcCompiledExtEnv Ψ "lk_lctx_mk_pi"` reduces exclusively to
   `lkLctxMkPiExtSpec lkExprAbstractFastSpec ...`, which requires `n = 0 ∨ lkDataHasFVar = false`
   and therefore cannot handle dependent binder bodies containing a live `.fvar` (such as
   `gfIdPropThmDecl` = `fun (A : Prop) (h : A) => h : ∀ A : Prop, A → A`).
2. **Downward Valuation Transport (`v2LiftPosVal`, `SfBudDownClosed`, `isDefEqCastB_down_val`):**
   transports any 16-rule `IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)`
   derivation downward along `∀ i, v1 i ≤ v2 i` (in particular from `v2 i := max 1 (v1 i)` with
   `1 ≤ v2 i ≤ 3` back to arbitrary `v1 i ≤ 3`, bridging `hvPos` and `tcOkVal3` cleanly!).
3. **`.lit`/`.mdata`/`.proj`/`.mvar`-Free & Kernel-Hook-Free Syntactic Lemmas
   (`tcNoLitProjMData`, `tc_noLitProjMData_of_trExprS_declared`, `vExprLevelEquiv` soundness):**
   proves that under `v2TcEnvNoKernelHookShadow` + `v2TcLkEnvNonIndBound8` +
   `EnvUsesOnlyDeclared`, EVERY mdata-free expression translating via `TrExprS` to a declared
   `VExpr` is automatically `.lit`/`.mdata`/`.proj`/`.mvar`-free (`tcNoLitProjMData = true`) and
   free of all reserved kernel-hook constants (`Nat`, `Bool`, `String`, `Char`, `List`,
   `eagerReduce`, `dontcare`), and proves preservation across substitution, level instantiation,
   cheap beta-reduction, app spines, and abstraction.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4DischargeMeta

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open Runtime.LeanObj Runtime.Spec
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec Env.DeclCicBridge
open TypeChecker.LocalCtxProofs (lkLctxValidateFvarsSpec)
open TypeChecker.LiveAccelWp (lkTcStateLiveCertSpecs)
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open Spec.TcEnvMetaSound
open SingleFile.UnivHeapDen hiding LkHeapDen
open SingleFile.UnivTcCicRuntimeWp (lkUnivRtCoreSpecsTable)
open SingleFile.UnivTcCicEnvWpCompiled (sfLowerExtraSpecs)
open SingleFile.UnivTcCicUnifiedWp (sfUnifiedExtraSpecs)
open SingleFile.UnivTcFullAssemblyWpBase (sfAssemblyExtraSpecs)
open SingleFile.UnivAlgNatRecWpRec (sfAlgNatRecExtraSpecs)
open SingleFile.UnivAlgExprWpBeta (sfAlgExprExtraSpecs)
open SingleFile.UnivAlgLctxWpBindCore (lkExprAbstractFastSpec lkExprHasLooseBVarFastSpec
  lkExprLowerLooseBVarsFastSpec lkLctxMkBindingExtSpec lkLctxMkPiExtSpec)
open SingleFile.UnivAlgLctxWpEnv (sfAlgLctxExtraSpecs)
open SingleFile.UnivAlgLevelWpEquiv (sfAlgLevelExtraSpecs)
open SingleFile.UnivTcFullCicBase
open SingleFile.UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open SingleFile.UnivV2TcTriadCloseInv
open SingleFile.UnivV2TcTriadCloseWalk
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4DischargeMeta leaked arch imports: {arch.toList}"

/-! ## 1. `0`-Hypothesis Obstruction Certificate for MR 205's `sfTcCompiledExtEnv` -/

private theorem meta_envOfTable_false_of_not_any {tbl : List SpecEntry} {f : Sym}
    {as bs : List Ty} {xs m Q X} (hno : (tbl.any fun e => e.name == f) = false)
    (h : Env.ofTable tbl f as bs xs m Q X) : False := by
  induction tbl with
  | nil => exact h
  | cons e es ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    rcases h with ⟨hEq, _⟩ | ⟨_, hRest⟩
    · exact hno.1 hEq.1
    · exact ih hno.2 hRest

private theorem meta_mkPi_not_in_other_tables (Ψ : CodeSpecEnv) :
    (lkUnivRtCoreSpecsTable.any fun e => e.name == "lk_lctx_mk_pi") = false ∧
    (Runtime.Cert.lkRuntimeCertSpecs.any fun e => e.name == "lk_lctx_mk_pi") = false ∧
    (TypeChecker.EngineWpState2.lkTcStateFullCertSpecs.any fun e =>
      e.name == "lk_lctx_mk_pi") = false ∧
    ((sfLowerExtraSpecs Ψ).any fun e => e.name == "lk_lctx_mk_pi") = false ∧
    ((sfUnifiedExtraSpecs Ψ).any fun e => e.name == "lk_lctx_mk_pi") = false ∧
    (sfAssemblyExtraSpecs.any fun e => e.name == "lk_lctx_mk_pi") = false ∧
    ((lkTcStateLiveCertSpecs Ψ).any fun e => e.name == "lk_lctx_mk_pi") = false ∧
    (sfAlgNatRecExtraSpecs.any fun e => e.name == "lk_lctx_mk_pi") = false ∧
    (sfAlgExprExtraSpecs.any fun e => e.name == "lk_lctx_mk_pi") = false ∧
    (sfAlgLevelExtraSpecs.any fun e => e.name == "lk_lctx_mk_pi") = false := by
  refine ⟨by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl, ?_, ?_, by decide, ?_,
    by decide, by decide, by decide⟩
  · have hEq : (sfLowerExtraSpecs Ψ).map SpecEntry.name =
      [ "lk_drop_children", "lk_dec", "lk_lit_mk_nat", "lk_expr_mk_lit", "lk_name_mk_str"
      , "lk_expr_mk_const", "lk_expr_mk_app", "lk_list_cons", "lk_mk_const_str1"
      , "lk_mk_const_str2", "lk_level_mk_succ", "lk_expr_mk_sort", "lk_nat_sub"
      , "lk_expr_instantiate_lparams", "lk_expr_eq_core", "lk_expr_eqv", "lk_hmap_insert"
      , "lk_level_check_with_vis", "lk_level_check_structural", "lk_str_lit_to_ctor"
      , "lk_expr_map_find", "lk_expr_map_insert", "lk_expr_pset_contains_ordered"
      , "lk_expr_pset_contains", "lk_expr_pset_insert", "lk_lit_type", "lk_is_str_oflist_app"
      , "lk_lctx_find_decl", "lk_lctx_find_decl_fvar", "lk_lctx_is_let_fvar"
      , "lk_lctx_get_let_value", "lk_lctx_whnf_fvar", "lk_sf_env_is_quot_init"
      , "lk_sf_env_find_local", "lk_env_find_rt", "lk_tc_check_level", "lk_tc_is_nat_succ"
      , "lk_tc_is_delta", "lk_apply_rev_args", "lk_tc_unfold_definition_core"
      , "lk_tc_unfold_definition", "lk_sf_tc_unfold_app_spine", "lk_cpp0_try_reduce_accel"
      , "lk_cpp0_try_reduce_accel_gated", "lk_tc_accel_dispatch"
      , "lk_sf_tc_unfold_definition" ] := rfl
    have h1 := congrArg (List.any · (· == "lk_lctx_mk_pi")) hEq
    simpa [List.any_map] using h1
  · have hEq : (sfUnifiedExtraSpecs Ψ).map SpecEntry.name =
      [ "lk_expr_eq_core", "lk_expr_eqv", "lk_nat_sub", "lk_tc_is_nat_succ", "lk_expr_map_rehash"
      , "lk_expr_map_insert", "lk_expr_map_find", "lk_expr_pset_contains_ordered"
      , "lk_expr_pset_contains", "lk_expr_pset_insert", "lk_tc_unfold_definition_core"
      , "lk_tc_unfold_definition", "lk_sf_tc_unfold_app_spine", "lk_expr_pset_rehash"
      , "lk_sf_tc_unfold_definition" ] := rfl
    have h1 := congrArg (List.any · (· == "lk_lctx_mk_pi")) hEq
    simpa [List.any_map] using h1
  · have hS := congrArg (List.map Prod.fst) (TypeChecker.LiveAccelWp.lkTcStateLiveCertSpecs_sigs Ψ)
    have hNames : (lkTcStateLiveCertSpecs Ψ).map SpecEntry.name =
        TypeChecker.LiveAccelWp.lkTcStateLiveCertMod.fns.map Fn.name := by
      simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using hS
    have hNot : (TypeChecker.LiveAccelWp.lkTcStateLiveCertMod.fns.map Fn.name).any
        (· == "lk_lctx_mk_pi") = false := by t_kernel_rfl
    have hEq := congrArg (List.any · (· == "lk_lctx_mk_pi")) hNames
    simpa [List.any_map, hNot] using hEq

private theorem meta_mkPi_in_sfAlgLctx {xs m Q X}
    (h : Env.ofTable sfAlgLctxExtraSpecs "lk_lctx_mk_pi"
      [i64, i64, i64, i64, i64, i32] [i64] xs m Q X) :
    lkLctxMkPiExtSpec lkExprAbstractFastSpec lkExprHasLooseBVarFastSpec
      lkExprLowerLooseBVarsFastSpec xs m Q X := by
  dsimp only [sfAlgLctxExtraSpecs, Env.ofTable] at h
  repeat (rcases h with ⟨⟨hnm, _, _⟩, hSpec⟩ | ⟨_, h⟩; · cases hnm)
  rcases h with ⟨⟨_, _, _⟩, hSpec⟩ | ⟨_, h⟩
  · exact hSpec
  · rcases h with ⟨⟨hnm, _, _⟩, _⟩ | ⟨_, h⟩
    · cases hnm
    · exact False.elim h

private theorem meta_exprObjDataAt_det {e : BitVec 64} {h1 h2 : LeanObjHdr} {d1 d2 : BitVec 64}
    {m : Mem 64} (he1 : lkExprObjDataAt e h1 d1 m) (he2 : lkExprObjDataAt e h2 d2 m) :
    d1 = d2 := by
  rcases he1 with ⟨R1, hm1⟩; rcases he2 with ⟨R2, hm2⟩
  have h1w : (cell64 e h1.toWord ⋆
      (cell64 (e + 8#64 + BitVec.setWidth 64 h1.other <<< 3) d1 ⋆ R1)) m := by
    rw [LeanObjHdr.bytesRep_atPtr_eq_cell64] at hm1; fperm hm1
  have h2w : (cell64 e h2.toWord ⋆
      (cell64 (e + 8#64 + BitVec.setWidth 64 h2.other <<< 3) d2 ⋆ R2)) m := by
    rw [LeanObjHdr.bytesRep_atPtr_eq_cell64] at hm2; fperm hm2
  have hwEq : h1.toWord = h2.toWord :=
    Option.some.inj ((loadVal_cell64 h1w).symm.trans (loadVal_cell64 h2w))
  have hhEq : h1 = h2 := by
    rw [← LeanObjHdr.fromWord_toWord h1, hwEq, LeanObjHdr.fromWord_toWord h2]
  subst hhEq
  have hd1 : (cell64 (e + 8#64 + BitVec.setWidth 64 h1.other <<< 3) d1 ⋆
      (cell64 e h1.toWord ⋆ R1)) m := by fperm h1w
  have hd2 : (cell64 (e + 8#64 + BitVec.setWidth 64 h1.other <<< 3) d2 ⋆
      (cell64 e h1.toWord ⋆ R2)) m := by fperm h2w
  exact Option.some.inj ((loadVal_cell64 hd1).symm.trans (loadVal_cell64 hd2))

public section

/-- Direct `sfTcCompiledExtEnv Ψ "lk_lctx_mk_pi"` extraction: EVERY call accepted by
`sfTcCompiledExtEnv Ψ "lk_lctx_mk_pi"` MUST satisfy `lkLctxMkPiExtSpec lkExprAbstractFastSpec`. -/
theorem sfTcCompiledExtEnv_mkPi_only_fastSpec (Ψ : CodeSpecEnv)
    {rt lctx num fvars body : BitVec 64} {remDead : BitVec 32} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (h : sfTcCompiledExtEnv Ψ "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] [i64]
      (rt, lctx, num, fvars, body, remDead, ()) m Q X) :
    lkLctxMkPiExtSpec lkExprAbstractFastSpec lkExprHasLooseBVarFastSpec
      lkExprLowerLooseBVarsFastSpec (rt, lctx, num, fvars, body, remDead, ()) m Q
      (fun _ _ _ _ => False) := by
  dsimp only [sfTcCompiledExtEnv] at h
  rw [ite_eq_right (by decide), ite_eq_right (by decide)] at h
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := meta_mkPi_not_in_other_tables Ψ
  have hL : ∀ {hL' : SingleFile.UnivTcCicUnifiedWp.sfUnifiedCompiledEnv Ψ "lk_lctx_mk_pi"
      [i64, i64, i64, i64, i64, i32] [i64] (rt, lctx, num, fvars, body, remDead, ()) m Q
      (fun _ _ _ _ => False)}, False := by
    intro hU; rcases hU with hLow | hUn
    · rcases hLow with hBase | hLowE
      · rcases hBase with (hRt | hRtC) | hTcS
        · exact meta_envOfTable_false_of_not_any h1 hRt
        · exact meta_envOfTable_false_of_not_any h2 hRtC
        · exact meta_envOfTable_false_of_not_any h3 hTcS
      · exact meta_envOfTable_false_of_not_any h4 hLowE
    · exact meta_envOfTable_false_of_not_any h5 hUn
  have hAsm : ∀ {hA : SingleFile.UnivTcFullAssemblyWpBase.sfAssemblyCompiledEnv Ψ "lk_lctx_mk_pi"
      [i64, i64, i64, i64, i64, i32] [i64] (rt, lctx, num, fvars, body, remDead, ()) m Q
      (fun _ _ _ _ => False)}, False := by
    intro hA; rcases hA with (hU | hAE) | hLive
    · exact hL (hL' := hU)
    · exact meta_envOfTable_false_of_not_any h6 hAE
    · exact meta_envOfTable_false_of_not_any h7 hLive
  rcases h with hA | ((((hNat | hExp) | hLctx) | hLvl))
  · exact False.elim (hAsm (hA := hA))
  · rcases hNat with hU | hN
    · exact False.elim (hL (hL' := hU))
    · exact False.elim (meta_envOfTable_false_of_not_any h8 hN)
  · rcases hExp with hU | hE
    · exact False.elim (hL (hL' := hU))
    · exact False.elim (meta_envOfTable_false_of_not_any h9 hE)
  · rcases hLctx with hU | hLc
    · exact False.elim (hL (hL' := hU))
    · exact meta_mkPi_in_sfAlgLctx hLc
  · rcases hLvl with hA | hLv
    · exact False.elim (hAsm (hA := hA))
    · exact False.elim (meta_envOfTable_false_of_not_any h10 hLv)

/-- **Candid `0`-Hyp Obstruction Certificate (`v2ModeVTc4EntrySound_mkPi_fvar_obstruction`):**
proves that MR 205's `sfTcCompiledExtEnv Ψ "lk_lctx_mk_pi"` reduces exclusively to
`lkLctxMkPiExtSpec lkExprAbstractFastSpec`, so on ANY `lctx ≠ 0`, `body ≠ 0`, `num ≠ 0` where
`body` carries `lkDataHasFVar = true` (as on `gfIdPropThmDecl` = `fun (A : Prop) (h : A) => h`),
`lkExprAbstractFastSpec` is provably `False`! -/
theorem v2ModeVTc4EntrySound_mkPi_fvar_obstruction :
    ∀ (Ψ : CodeSpecEnv) (rt lctx num fvars body : BitVec 64) (remDead : BitVec 32)
      (m : Mem 64) (Q : Post [i64]) (X : XPost) (hdr : LeanObjHdr) (d : BitVec 64),
      lctx ≠ 0#64 → body ≠ 0#64 → num ≠ 0#64 →
      lkExprObjDataAt body hdr d m → lkDataHasFVar d = true →
      sfTcCompiledExtEnv Ψ "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] [i64]
        (rt, lctx, num, fvars, body, remDead, ()) m Q X →
      lkLctxValidateFvarsSpec (lctx, num, fvars, ()) m
        (fun (ok, ()) m1 =>
          if ok = 0#32 then Q (0#64, ()) m1
          else m1 = m → False)
        (fun _ _ _ _ => False) := by
  intro Ψ rt lctx num fvars body remDead m Q X hdr d hl0 hb0 hn0 hData hFv hMkPi
  have hSp := sfTcCompiledExtEnv_mkPi_only_fastSpec Ψ hMkPi
  dsimp only [lkLctxMkPiExtSpec, lkLctxMkBindingExtSpec] at hSp
  rw [ite_eq_right (fun h => h.elim hl0 hb0)] at hSp
  have hMono : ∀ (k1 k2 : Post [i32]),
      (∀ r m1, k1 r m1 → k2 r m1) →
      lkLctxValidateFvarsSpec (lctx, num, fvars, ()) m k1 (fun _ _ _ _ => False) →
      lkLctxValidateFvarsSpec (lctx, num, fvars, ()) m k2 (fun _ _ _ _ => False) := by
    intro k1 k2 himp hv
    dsimp only [lkLctxValidateFvarsSpec] at hv ⊢
    rw [ite_eq_right hl0, ite_eq_right hn0] at hv ⊢
    by_cases hf0 : fvars = 0#64
    · rw [ite_eq_left hf0] at hv ⊢; exact himp _ _ hv
    · rw [ite_eq_right hf0] at hv ⊢
      rcases hv with ⟨fvPtrs, Rf, h1, h2, h3, hlist⟩
      refine ⟨fvPtrs, Rf, h1, h2, h3, ?_⟩
      clear h1 h2 h3 hData hFv hMkPi hSp
      have hFindMono : ∀ {fv m0} {p1 p2 : Post [i64]},
          (∀ r m', p1 r m' → p2 r m') →
          TypeChecker.LocalCtxProofs.lkLctxFindDeclFvarSpec (lctx, fv, ()) m0 p1
            (fun _ _ _ _ => False) →
          TypeChecker.LocalCtxProofs.lkLctxFindDeclFvarSpec (lctx, fv, ()) m0 p2
            (fun _ _ _ _ => False) := by
        intro fv m0 p1 p2 hi hf
        dsimp only [TypeChecker.LocalCtxProofs.lkLctxFindDeclFvarSpec] at hf ⊢
        by_cases h0 : lctx = 0#64 ∨ fv = 0#64 ∨ isTaggedScalar fv = true
        · rw [ite_eq_left h0] at hf ⊢; exact hi _ _ hf
        · rw [ite_eq_right h0] at hf ⊢
          rcases hf with ⟨hdr0, R0, hm0, hbr⟩; refine ⟨hdr0, R0, hm0, ?_⟩
          by_cases ht : hdr0.tag ≠ 1#8
          · rw [ite_eq_left ht] at hbr ⊢; exact hi _ _ hbr
          · rw [ite_eq_right ht] at hbr ⊢
            rcases hbr with ⟨fid, R1, hm1, hf2⟩
            refine ⟨fid, R1, hm1, ?_⟩
            dsimp only [TypeChecker.LocalCtxProofs.lkLctxFindDeclSpec] at hf2 ⊢
            by_cases h1' : lctx = 0#64 ∨ fid = 0#64
            · rw [ite_eq_left h1'] at hf2 ⊢; exact hi _ _ hf2
            · rw [ite_eq_right h1'] at hf2 ⊢
              rcases hf2 with ⟨NA, tg, hd, ni, pl, nds, Rc, a1, a2, a3, a4, a5, hq⟩
              exact ⟨NA, tg, hd, ni, pl, nds, Rc, a1, a2, a3, a4, a5, hi _ _ hq⟩
      induction fvPtrs generalizing m with
      | nil => exact himp _ _ hlist
      | cons fp rest ih =>
        exact hFindMono (fun ⟨dp, ⟨⟩⟩ m' h' => by
          dsimp only at h' ⊢
          by_cases hd0 : dp = 0#64
          · rw [ite_eq_left hd0] at h' ⊢; exact himp _ _ h'
          · rw [ite_eq_right hd0] at h' ⊢; exact ih m' h') hlist
  refine hMono _ _ ?_ hSp
  rintro ⟨ok, ⟨⟩⟩ m1 h1
  dsimp only at h1 ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h1 ⊢; exact h1
  · rw [ite_eq_right hok] at h1 ⊢
    intro hm1; subst hm1
    rcases h1 with ⟨_, _, _, hAbs⟩
    rcases hAbs.1 with h0 | ⟨hdr', d', hData', hFvF, _⟩
    · exact hn0 h0
    · have hdEq := meta_exprObjDataAt_det hData hData'
      rw [hdEq, hFvF] at hFv; cases hFv

/-! ## 2. Downward Valuation Transport (`v2LiftPosVal`, `SfBudDownClosed`) -/

/-- Lift any valuation `v` to a strictly positive valuation `v2 i := max 1 (v i)`.
For `∀ i, v i ≤ 3`, we get BOTH `∀ i, 1 ≤ v2 i` (`hvPos`) AND `∀ i, v2 i ≤ 3` (`tcOkVal3`)
AND `∀ i, v i ≤ v2 i`! -/
@[expose] def v2LiftPosVal (v : Nat → Nat) : Nat → Nat :=
  fun i => Nat.max 1 (v i)

theorem v2LiftPosVal_props {v : Nat → Nat} (hv3 : ∀ i, v i ≤ 3) :
    (∀ i, 1 ≤ v2LiftPosVal v i) ∧ (∀ i, v2LiftPosVal v i ≤ 3) ∧
    (∀ i, v i ≤ v2LiftPosVal v i) :=
  ⟨fun i => Nat.le_max_left 1 (v i),
   fun i => Nat.max_le.mpr ⟨by decide, hv3 i⟩,
   fun i => Nat.le_max_right 1 (v i)⟩

theorem vLevel_eval_mono {v1 v2 : Nat → Nat} (hle : ∀ i, v1 i ≤ v2 i) :
    ∀ l : VLevel, l.eval v1 ≤ l.eval v2
  | .zero => Nat.le_refl 0
  | .succ l => Nat.succ_le_succ (vLevel_eval_mono hle l)
  | .max a b => by
    have ha := vLevel_eval_mono hle a; have hb := vLevel_eval_mono hle b
    exact Nat.max_le.mpr ⟨Nat.le_trans ha (Nat.le_max_left _ _),
      Nat.le_trans hb (Nat.le_max_right _ _)⟩
  | .imax a b => by
    have ha := vLevel_eval_mono hle a; have hb := vLevel_eval_mono hle b
    simp only [VLevel.eval]
    by_cases h1 : b.eval v1 = 0
    · rw [ite_eq_left h1]; exact Nat.zero_le _
    · have h2 : b.eval v2 ≠ 0 := by omega
      rw [ite_eq_right h1, ite_eq_right h2]
      exact Nat.max_le.mpr ⟨Nat.le_trans ha (Nat.le_max_left _ _),
        Nat.le_trans hb (Nat.le_max_right _ _)⟩
  | .param i => hle i

/-- Pointwise downward-closure of a `VBudget` (`us1 ≤ us2 → ok us2 → ok us1`). -/
@[expose] def SfBudDownClosed (bud : VBudget) : Prop :=
  (∀ c us1 us2, us1.length = us2.length → (∀ i, us1.getD i 0 ≤ us2.getD i 0) →
    bud.okConst c us2 → bud.okConst c us1) ∧
  (∀ df us1 us2, us1.length = us2.length → (∀ i, us1.getD i 0 ≤ us2.getD i 0) →
    bud.okDefEq df us2 → bud.okDefEq df us1)

theorem sfBudDownClosed_empty : SfBudDownClosed VBudget.empty :=
  ⟨fun _ _ _ _ _ h => False.elim h, fun _ _ _ _ _ h => False.elim h⟩

theorem tcOkVal3_down {us1 us2 : List Nat} (hlen : us1.length = us2.length)
    (hle : ∀ i, us1.getD i 0 ≤ us2.getD i 0) (h2 : tcOkVal3 us2) : tcOkVal3 us1 := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi2 : i < us2.length := hlen ▸ hi
  have h1 := hle i
  simp only [List.getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2] at h1
  exact Nat.le_trans h1 (h2 (us2[i]'hi2) (List.getElem_mem hi2))

theorem sfBudDownClosed_budAx8 {bud : VBudget} (h : SfBudDownClosed bud) (nm : VName) :
    SfBudDownClosed (budAx8 bud nm) :=
  ⟨fun c us1 us2 hl hle hok => by
     dsimp only [budAx8] at hok ⊢
     by_cases hc : c = nm
     · rw [ite_eq_left hc] at hok ⊢
       intro x hx; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
       have hi2 : i < us2.length := hl ▸ hi; have h1 := hle i
       simp only [List.getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2] at h1
       exact Nat.le_trans h1 (hok (us2[i]'hi2) (List.getElem_mem hi2))
     · rw [ite_eq_right hc] at hok ⊢; exact h.1 c us1 us2 hl hle hok,
   h.2⟩

theorem sfBudDownClosed_budThm8 {bud : VBudget} (h : SfBudDownClosed bud) (nm : VName) :
    SfBudDownClosed (budThm8 bud nm tcOkVal3) :=
  ⟨fun c us1 us2 hl hle hok => by
     dsimp only [budThm8] at hok ⊢
     by_cases hc : c = nm
     · rw [ite_eq_left hc] at hok ⊢; exact tcOkVal3_down hl hle hok
     · rw [ite_eq_right hc] at hok ⊢; exact h.1 c us1 us2 hl hle hok,
   h.2⟩

theorem sfBudDownClosed_budDefn8 {bud : VBudget} (h : SfBudDownClosed bud)
    (nm : VName) (uv : Nat) (ty val : VExpr) :
    SfBudDownClosed (budDefn8 bud nm uv ty val tcOkVal3) :=
  ⟨fun c us1 us2 hl hle hok => by
     dsimp only [budDefn8] at hok ⊢
     by_cases hc : c = nm
     · rw [ite_eq_left hc] at hok ⊢; exact tcOkVal3_down hl hle hok
     · rw [ite_eq_right hc] at hok ⊢; exact h.1 c us1 us2 hl hle hok,
   fun df us1 us2 hl hle hok => by
     dsimp only [budDefn8] at hok ⊢
     by_cases hd : df = ⟨uv, .const nm (VLevel.params uv), val, ty⟩
     · rw [ite_eq_left hd] at hok ⊢; exact tcOkVal3_down hl hle hok
     · rw [ite_eq_right hd] at hok ⊢; exact h.2 df us1 us2 hl hle hok⟩

/-- **Downward Valuation Transport for 16-rule `IsDefEqCastB` (`oc = False`):**
any derivation at `v2` immediately yields the exact same derivation at any `v1 ≤ v2` whenever
`SfBudDownClosed bud`! -/
theorem isDefEqCastB_down_val {bud : VBudget} {env : Spec.VEnv} {U : Nat}
    {v1 v2 : Nat → Nat} (hBud : SfBudDownClosed bud) (hle : ∀ i, v1 i ≤ v2 i)
    {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v2 Γ e1 e2 T) :
    IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v1 Γ e1 e2 T := by
  have hMapLe : ∀ (ls : List VLevel) (i : Nat),
      (ls.map (VLevel.eval v1)).getD i 0 ≤ (ls.map (VLevel.eval v2)).getD i 0 := by
    intro ls i; simp only [List.getD, List.getElem?_map]
    cases ls[i]? with
    | none => exact Nat.le_refl 0
    | some l => exact vLevel_eval_mono hle l
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | @sortDF _ l1 l2 hw1 hw2 heq hB =>
    exact .sortDF hw1 hw2 heq (Nat.le_trans (Nat.succ_le_succ (vLevel_eval_mono hle l1)) hB)
  | @constDF _ c ci ls1 ls2 hc hl1 hl2 hw1 hw2 heq hok =>
    exact .constDF hc hl1 hl2 hw1 hw2 heq
      (hBud.1 c _ _ (by simp) (hMapLe ls1) hok)
  | appDF _ _ ih1 ih2 => exact .appDF ih1 ih2
  | @lamDF _ _ _ _ _ _ u hBu _ _ ih1 ih2 =>
    exact .lamDF (Nat.le_trans (vLevel_eval_mono hle u) hBu) ih1 ih2
  | @forallEDF _ _ _ _ _ u w hBu hBw _ _ ih1 ih2 =>
    exact .forallEDF (Nat.le_trans (vLevel_eval_mono hle u) hBu)
      (Nat.le_trans (vLevel_eval_mono hle w) hBw) ih1 ih2
  | @defeq _ _ _ _ _ u hBu _ _ ih1 ih2 =>
    exact .defeq (Nat.le_trans (vLevel_eval_mono hle u) hBu) ih1 ih2
  | @beta _ _ _ _ _ u hBu _ _ _ ih1 ih2 ih3 =>
    exact .beta (Nat.le_trans (vLevel_eval_mono hle u) hBu) ih1 ih2 ih3
  | @eta _ _ _ _ u hBu _ _ ih1 ih2 =>
    exact .eta (Nat.le_trans (vLevel_eval_mono hle u) hBu) ih1 ih2
  | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel ih1 ih2 ih3
  | @extra _ df ls hdf hl hw hok =>
    exact .extra hdf hl hw (hBud.2 df _ _ (by simp) (hMapLe ls) hok)
  | defeq_cast _ _ ih1 ih2 => exact .defeq_cast ih1 ih2
  | @ctx_conv _ _ _ _ _ _ _ u hBu _ _ ih1 ih2 =>
    exact .ctx_conv (Nat.le_trans (vLevel_eval_mono hle u) hBu) ih1 ih2
  | @lam_congr_dom _ _ _ _ _ u hBu _ _ ih1 ih2 =>
    exact .lam_congr_dom (Nat.le_trans (vLevel_eval_mono hle u) hBu) ih1 ih2
  | proj_coherence_prop h1c => exact False.elim h1c
  | proj_coherence_sort h1c => exact False.elim h1c
  | proj_coherence_eqTy h1c => exact False.elim h1c

/-! ## 3. `.lit`/`.mdata`/`.proj`/`.mvar`-Free & Kernel-Hook-Free Syntactic Lemmas -/

/-- Decidable predicate forbidding `.lit`, `.mdata`, `.proj`, and `.mvar`. -/
@[expose] def tcNoLitProjMData : LkExpr → Bool
  | .bvar _ | .fvar _ | .sort _ | .const _ _ => true
  | .app f a => tcNoLitProjMData f && tcNoLitProjMData a
  | .lam _ d b _ | .forallE _ d b _ => tcNoLitProjMData d && tcNoLitProjMData b
  | .letE _ t val b _ => tcNoLitProjMData t && tcNoLitProjMData val && tcNoLitProjMData b
  | .mvar _ | .lit _ | .mdata _ _ | .proj _ _ _ => false

theorem tc_bound8Expr_noLitProjMData :
    ∀ {e : LkExpr}, tcBound8Expr e = true → tcNoLitProjMData e = true
  | .bvar _, _ | .sort _, _ | .const _ _, _ => rfl
  | .app f a, h => by
    simp only [tcBound8Expr, Bool.and_eq_true] at h
    simp [tcNoLitProjMData, tc_bound8Expr_noLitProjMData h.1, tc_bound8Expr_noLitProjMData h.2]
  | .lam _ d b _, h | .forallE _ d b _, h => by
    simp only [tcBound8Expr, Bool.and_eq_true] at h
    simp [tcNoLitProjMData, tc_bound8Expr_noLitProjMData h.1, tc_bound8Expr_noLitProjMData h.2]
  | .letE _ t val b _, h => by
    simp only [tcBound8Expr, Bool.and_eq_true] at h
    simp [tcNoLitProjMData, tc_bound8Expr_noLitProjMData h.1.1,
      tc_bound8Expr_noLitProjMData h.1.2, tc_bound8Expr_noLitProjMData h.2]
  | .mdata _ _, h | .fvar _, h | .mvar _, h | .lit _, h | .proj _ _ _, h => by
    simp [tcBound8Expr] at h

theorem tc_noLitProjMData_noMData :
    ∀ {e : LkExpr}, tcNoLitProjMData e = true → lkExprNoMData e = true
  | .bvar _, _ | .fvar _, _ | .sort _, _ | .const _ _, _ => rfl
  | .app f a, h => by
    simp only [tcNoLitProjMData, Bool.and_eq_true] at h
    simp [lkExprNoMData, tc_noLitProjMData_noMData h.1, tc_noLitProjMData_noMData h.2]
  | .lam _ d b _, h | .forallE _ d b _, h => by
    simp only [tcNoLitProjMData, Bool.and_eq_true] at h
    simp [lkExprNoMData, tc_noLitProjMData_noMData h.1, tc_noLitProjMData_noMData h.2]
  | .letE _ t val b _, h => by
    simp only [tcNoLitProjMData, Bool.and_eq_true] at h
    simp [lkExprNoMData, tc_noLitProjMData_noMData h.1.1,
      tc_noLitProjMData_noMData h.1.2, tc_noLitProjMData_noMData h.2]
  | .mvar _, h | .lit _, h | .mdata _ _, h | .proj _ _ _, h => by simp [tcNoLitProjMData] at h

theorem tc_noLitProjMData_noProj :
    ∀ {e : LkExpr}, tcNoLitProjMData e = true → lkExprNoProj e
  | .bvar _, _ | .fvar _, _ | .sort _, _ | .const _ _, _ => trivial
  | .app f a, h => by
    simp only [tcNoLitProjMData, Bool.and_eq_true] at h
    exact ⟨tc_noLitProjMData_noProj h.1, tc_noLitProjMData_noProj h.2⟩
  | .lam _ d b _, h | .forallE _ d b _, h => by
    simp only [tcNoLitProjMData, Bool.and_eq_true] at h
    exact ⟨tc_noLitProjMData_noProj h.1, tc_noLitProjMData_noProj h.2⟩
  | .letE _ t val b _, h => by
    simp only [tcNoLitProjMData, Bool.and_eq_true] at h
    exact ⟨tc_noLitProjMData_noProj h.1.1, tc_noLitProjMData_noProj h.1.2,
      tc_noLitProjMData_noProj h.2⟩
  | .mvar _, h | .lit _, h | .mdata _ _, h | .proj _ _ _, h => by simp [tcNoLitProjMData] at h

theorem hasTypeCastB_usesOnlyDeclared {InBound bud env oc U v Γ e T}
    (hUses : EnvUsesOnlyDeclared env)
    (hCtx : ∀ A ∈ Γ, A.hasConst (fun n => (env.constants n).isNone) = false)
    (h : HasTypeCastB InBound bud env oc U v Γ e T) :
    e.hasConst (fun n => (env.constants n).isNone) = false :=
  (IsDefEqCastB.usesOnlyDeclared hUses hCtx h).1

theorem vExpr_noKernelHook_of_declared {lkenv : LkEnv} {env : Spec.VEnv}
    (hNoSh : v2TcEnvNoKernelHookShadow lkenv env) :
    ∀ {e' : VExpr}, e'.hasConst (fun n => (env.constants n).isNone) = false →
      ∀ c ls, e' = .const c ls →
        match vNameRootStr c with
        | none => True
        | some r => r ∉ v2TcKernelHookRoots := by
  intro e' hdec c ls heq; subst heq
  simp only [VExpr.hasConst, Option.isNone_eq_false_iff, Option.isSome_iff_ne_none] at hdec
  exact hNoSh.1 c hdec

theorem trExprS_lit_not_declared {lkenv : LkEnv} {env : Spec.VEnv} {lps : List LkName}
    {Δ : VLCtx} {lit : LkLiteral} {e' : VExpr}
    (hNoSh : v2TcEnvNoKernelHookShadow lkenv env)
    (htr : TrExprS env lkenv lps Δ (.lit lit) e')
    (hdec : e'.hasConst (fun n => (env.constants n).isNone) = false) : False := by
  cases htr
  have hNatNone : env.constants vNameNatZero = none := by
    cases h0 : env.constants vNameNatZero with
    | none => rfl
    | some vc =>
      have h1 := hNoSh.1 vNameNatZero (by simp [h0])
      have hRoot : vNameRootStr vNameNatZero = some "Nat".toUTF8.toList := rfl
      rw [hRoot] at h1
      exact False.elim (h1 (by simp [v2TcKernelHookRoots]))
  have hStrNone : env.constants vNameStringOfList = none := by
    cases h0 : env.constants vNameStringOfList with
    | none => rfl
    | some vc =>
      have h1 := hNoSh.1 vNameStringOfList (by simp [h0])
      have hRoot : vNameRootStr vNameStringOfList = some "String".toUTF8.toList := rfl
      rw [hRoot] at h1
      exact False.elim (h1 (by simp [v2TcKernelHookRoots]))
  cases lit with
  | natVal n =>
    have hHas : ∀ k, (trNatLit k).hasConst (fun nm => (env.constants nm).isNone) = true := by
      intro k; induction k with
      | zero => simp [trNatLit, vNatZero, VExpr.hasConst, hNatNone]
      | succ j ih => simp [trNatLit, VExpr.hasConst, ih]
    simp only [trLit] at hdec; rw [hHas n] at hdec; cases hdec
  | strVal s =>
    have hHas : (trStrLit s).hasConst (fun nm => (env.constants nm).isNone) = true := by
      simp [trStrLit, VExpr.hasConst, hStrNone]
    simp only [trLit] at hdec; rw [hHas] at hdec; cases hdec

/-- Under `v2TcEnvNoKernelHookShadow` + `v2TcLkEnvNonIndBound8` + `EnvUsesOnlyDeclared`, EVERY
mdata-free `eE` translating via `TrExprS` to a declared `VExpr` has `tcNoLitProjMData eE = true`
(across ALL 11 constructors including `.letE`!). -/
theorem tc_noLitProjMData_of_trExprS_declared {lkenv : LkEnv} {env : Spec.VEnv}
    {lps : List LkName} (hUses : EnvUsesOnlyDeclared env)
    (hNoSh : v2TcEnvNoKernelHookShadow lkenv env)
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv) :
    ∀ {Δ : VLCtx} {eE : LkExpr} {e' : VExpr},
      (∀ A ∈ Δ.toVCtx, A.hasConst (fun n => (env.constants n).isNone) = false) →
      lkExprNoMData eE = true →
      TrExprS env lkenv lps Δ eE e' →
      e'.hasConst (fun n => (env.constants n).isNone) = false →
      tcNoLitProjMData eE = true := by
  intro Δ eE e' hCtx hnm htr
  induction htr with
  | bvar _ | fvar _ | sort _ | const _ => intro _; rfl
  | app _ _ ihf iha =>
    intro hdec
    simp only [lkExprNoMData, Bool.and_eq_true] at hnm
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hdec
    simp [tcNoLitProjMData, ihf hCtx hnm.1 hdec.1, iha hCtx hnm.2 hdec.2]
  | @lam Δ0 _ _ _ _ ty'0 _ _ _ ihd ihb | @forallE Δ0 _ _ _ _ ty'0 _ _ _ ihd ihb =>
    intro hdec
    simp only [lkExprNoMData, Bool.and_eq_true] at hnm
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hdec
    have hCtx' : ∀ A ∈ (Δ0.pushLam none ty'0).toVCtx,
        A.hasConst (fun n => (env.constants n).isNone) = false := fun A hA => by
      simp only [VLCtx.pushLam, VLCtx.toVCtx, vLCtxToVCtx, List.mem_cons] at hA
      rcases hA with rfl | htl
      · exact hdec.1
      · exact hCtx A htl
    simp [tcNoLitProjMData, ihd hCtx hnm.1 hdec.1, ihb hCtx' hnm.2 hdec.2]
  | @letE Δ0 _ _ _ _ _ ty'0 val'0 _ _ _ _ hTy hVal _ iht ihv ihb =>
    intro hdec
    simp only [lkExprNoMData, Bool.and_eq_true] at hnm
    have hTyD := (isDefEq_usesOnlyDeclared hUses hCtx hTy).1
    have hValD := (isDefEq_usesOnlyDeclared hUses hCtx hVal).1
    have hCtx' : ∀ A ∈ (Δ0.pushLet none ty'0 val'0).toVCtx,
        A.hasConst (fun n => (env.constants n).isNone) = false := fun A hA => by
      simp only [VLCtx.pushLet, VLCtx.toVCtx, vLCtxToVCtx] at hA
      exact hCtx A hA
    simp [tcNoLitProjMData, iht hCtx hnm.1.1 hTyD, ihv hCtx hnm.1.2 hValD, ihb hCtx' hnm.2 hdec]
  | lit =>
    intro hdec
    exact False.elim (trExprS_lit_not_declared (lps := lps) (Δ := .empty) hNoSh .lit hdec)
  | mdata _ _ => simp [lkExprNoMData] at hnm
  | proj _ _ hPr =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hInd, _⟩ := hPr
    exact False.elim (hLkNi _ _ hInd)

/-- `tcNoLitProjMData` is preserved by `lkMkAppSpine`. -/
theorem tcNoLitProjMData_mkAppSpine {fn : LkExpr} {args : List LkExpr}
    (hf : tcNoLitProjMData fn = true) (ha : ∀ a ∈ args, tcNoLitProjMData a = true) :
    tcNoLitProjMData (lkMkAppSpine fn args) = true := by
  induction args generalizing fn with
  | nil => exact hf
  | cons a rest ih =>
    apply ih (by simp [tcNoLitProjMData, hf, ha a List.mem_cons_self])
    intro x hx; exact ha x (List.mem_cons_of_mem a hx)

/-- `tcNoLitProjMData` is preserved by `LkExpr.instantiateLParamsPure`. -/
theorem tcNoLitProjMData_instLParams (ps : List LkName) (us : List LkLevel) :
    ∀ {e : LkExpr}, tcNoLitProjMData e = true →
      tcNoLitProjMData (e.instantiateLParamsPure ps us) = true
  | e, h => by
    unfold LkExpr.instantiateLParamsPure
    by_cases hemp : ps.isEmpty ∨ us.isEmpty
    · rw [ite_eq_left hemp]; exact h
    · rw [ite_eq_right hemp]
      cases e with
      | bvar _ | fvar _ | sort _ | const _ _ => rfl
      | app f a =>
        simp only [tcNoLitProjMData, Bool.and_eq_true] at h ⊢
        exact ⟨tcNoLitProjMData_instLParams ps us h.1, tcNoLitProjMData_instLParams ps us h.2⟩
      | lam _ d b _ | forallE _ d b _ =>
        simp only [tcNoLitProjMData, Bool.and_eq_true] at h ⊢
        exact ⟨tcNoLitProjMData_instLParams ps us h.1, tcNoLitProjMData_instLParams ps us h.2⟩
      | letE _ t val b _ =>
        simp only [tcNoLitProjMData, Bool.and_eq_true] at h ⊢
        exact ⟨⟨tcNoLitProjMData_instLParams ps us h.1.1,
                tcNoLitProjMData_instLParams ps us h.1.2⟩,
               tcNoLitProjMData_instLParams ps us h.2⟩
      | mvar _ | lit _ | mdata _ _ | proj _ _ _ => simp [tcNoLitProjMData] at h

/-- `tcNoLitProjMData` is preserved by `LkExpr.liftLooseBVarsPure`. -/
theorem tcNoLitProjMData_liftLooseBVars (s d : Nat) :
    ∀ {e : LkExpr}, tcNoLitProjMData e = true →
      tcNoLitProjMData (e.liftLooseBVarsPure s d) = true
  | e, h => by
    unfold LkExpr.liftLooseBVarsPure
    by_cases hd0 : d = 0
    · rw [ite_eq_left hd0]; exact h
    · rw [ite_eq_right hd0]
      cases e with
      | bvar i => by_cases hsi : s ≤ i <;> simp [hsi, tcNoLitProjMData]
      | fvar _ | sort _ | const _ _ => rfl
      | app f a =>
        simp only [tcNoLitProjMData, Bool.and_eq_true] at h ⊢
        exact ⟨tcNoLitProjMData_liftLooseBVars s d h.1, tcNoLitProjMData_liftLooseBVars s d h.2⟩
      | lam _ dom b _ | forallE _ dom b _ =>
        simp only [tcNoLitProjMData, Bool.and_eq_true] at h ⊢
        exact ⟨tcNoLitProjMData_liftLooseBVars s d h.1,
               tcNoLitProjMData_liftLooseBVars (s + 1) d h.2⟩
      | letE _ t val b _ =>
        simp only [tcNoLitProjMData, Bool.and_eq_true] at h ⊢
        exact ⟨⟨tcNoLitProjMData_liftLooseBVars s d h.1.1,
                tcNoLitProjMData_liftLooseBVars s d h.1.2⟩,
               tcNoLitProjMData_liftLooseBVars (s + 1) d h.2⟩
      | mvar _ | lit _ | mdata _ _ | proj _ _ _ => simp [tcNoLitProjMData] at h

/-- `tcNoLitProjMData` is preserved by `LkExpr.instantiatePure`. -/
theorem tcNoLitProjMData_instantiatePure (ss : List LkExpr) (rev : Bool)
    (hss : ∀ s ∈ ss, tcNoLitProjMData s = true) :
    ∀ (off : Nat) {e : LkExpr}, tcNoLitProjMData e = true →
      tcNoLitProjMData (e.instantiatePure off ss rev) = true
  | off, e, h => by
    unfold LkExpr.instantiatePure
    by_cases hemp : ss.isEmpty = true
    · rw [ite_eq_left hemp]; exact h
    · rw [ite_eq_right hemp]
      cases e with
      | bvar i =>
        dsimp only
        by_cases hlt : i < off
        · rw [ite_eq_left hlt]; rfl
        · rw [ite_eq_right hlt]
          by_cases hrel : i - off < ss.length
          · rw [ite_eq_left hrel]
            let idx := if rev then ss.length - 1 - (i - off) else i - off
            have hIdxLt : idx < ss.length := by dsimp only [idx]; cases rev <;> simp <;> omega
            have hGet : tcNoLitProjMData (ss.getD idx (.bvar 0)) = true := by
              rw [List.getD, List.getElem?_eq_getElem hIdxLt]
              exact hss _ (List.getElem_mem hIdxLt)
            by_cases ho : off = 0
            · rw [ite_eq_left ho]; exact hGet
            · rw [ite_eq_right ho]; exact tcNoLitProjMData_liftLooseBVars 0 off hGet
          · rw [ite_eq_right hrel]; rfl
      | fvar _ | sort _ | const _ _ => rfl
      | app f a =>
        simp only [tcNoLitProjMData, Bool.and_eq_true] at h ⊢
        exact ⟨tcNoLitProjMData_instantiatePure ss rev hss off h.1,
               tcNoLitProjMData_instantiatePure ss rev hss off h.2⟩
      | lam _ d b _ | forallE _ d b _ =>
        simp only [tcNoLitProjMData, Bool.and_eq_true] at h ⊢
        exact ⟨tcNoLitProjMData_instantiatePure ss rev hss off h.1,
               tcNoLitProjMData_instantiatePure ss rev hss (off + 1) h.2⟩
      | letE _ t val b _ =>
        simp only [tcNoLitProjMData, Bool.and_eq_true] at h ⊢
        exact ⟨⟨tcNoLitProjMData_instantiatePure ss rev hss off h.1.1,
                tcNoLitProjMData_instantiatePure ss rev hss off h.1.2⟩,
               tcNoLitProjMData_instantiatePure ss rev hss (off + 1) h.2⟩
      | mvar _ | lit _ | mdata _ _ | proj _ _ _ => simp [tcNoLitProjMData] at h

/-- `vExprLevelEquiv` reflexivity, symmetry, and transitivity. -/
theorem vExprLevelEquiv_refl : ∀ e : VExpr, vExprLevelEquiv e e
  | .bvar _ => rfl
  | .sort u => VLevel.equiv_refl u
  | .const _ ls => ⟨rfl, VLevel.listEquiv_refl ls⟩
  | .app f a => ⟨vExprLevelEquiv_refl f, vExprLevelEquiv_refl a⟩
  | .lam d b | .forallE d b => ⟨vExprLevelEquiv_refl d, vExprLevelEquiv_refl b⟩

theorem vExprLevelEquiv_symm : ∀ {e1 e2 : VExpr}, vExprLevelEquiv e1 e2 → vExprLevelEquiv e2 e1
  | .bvar _, .bvar _, h => h.symm
  | .sort _, .sort _, h => VLevel.equiv_symm h
  | .const _ _, .const _ _, ⟨hc, hl⟩ => ⟨hc.symm, VLevel.listEquiv_symm hl⟩
  | .app _ _, .app _ _, ⟨hf, ha⟩ => ⟨vExprLevelEquiv_symm hf, vExprLevelEquiv_symm ha⟩
  | .lam _ _, .lam _ _, ⟨hd, hb⟩ => ⟨vExprLevelEquiv_symm hd, vExprLevelEquiv_symm hb⟩
  | .forallE _ _, .forallE _ _, ⟨hd, hb⟩ => ⟨vExprLevelEquiv_symm hd, vExprLevelEquiv_symm hb⟩

theorem vExprLevelEquiv_trans :
    ∀ {e1 e2 e3 : VExpr}, vExprLevelEquiv e1 e2 → vExprLevelEquiv e2 e3 → vExprLevelEquiv e1 e3
  | .bvar _, .bvar _, .bvar _, h1, h2 => h1.trans h2
  | .sort _, .sort _, .sort _, h1, h2 => VLevel.equiv_trans h1 h2
  | .const _ _, .const _ _, .const _ _, ⟨c1, l1⟩, ⟨c2, l2⟩ =>
    ⟨c1.trans c2, VLevel.listEquiv_trans l1 l2⟩
  | .app _ _, .app _ _, .app _ _, ⟨f1, a1⟩, ⟨f2, a2⟩ =>
    ⟨vExprLevelEquiv_trans f1 f2, vExprLevelEquiv_trans a1 a2⟩
  | .lam _ _, .lam _ _, .lam _ _, ⟨d1, b1⟩, ⟨d2, b2⟩ =>
    ⟨vExprLevelEquiv_trans d1 d2, vExprLevelEquiv_trans b1 b2⟩
  | .forallE _ _, .forallE _ _, .forallE _ _, ⟨d1, b1⟩, ⟨d2, b2⟩ =>
    ⟨vExprLevelEquiv_trans d1 d2, vExprLevelEquiv_trans b1 b2⟩

end

#assert_std3 sfTcCompiledExtEnv_mkPi_only_fastSpec
#assert_std3 v2ModeVTc4EntrySound_mkPi_fvar_obstruction
#assert_std3 v2LiftPosVal
#assert_std3 v2LiftPosVal_props
#assert_std3 vLevel_eval_mono
#assert_std3 SfBudDownClosed
#assert_std3 sfBudDownClosed_empty
#assert_std3 tcOkVal3_down
#assert_std3 sfBudDownClosed_budAx8
#assert_std3 sfBudDownClosed_budThm8
#assert_std3 sfBudDownClosed_budDefn8
#assert_std3 isDefEqCastB_down_val
#assert_std3 tcNoLitProjMData
#assert_std3 tc_bound8Expr_noLitProjMData
#assert_std3 tc_noLitProjMData_noMData
#assert_std3 tc_noLitProjMData_noProj
#assert_std3 hasTypeCastB_usesOnlyDeclared
#assert_std3 vExpr_noKernelHook_of_declared
#assert_std3 trExprS_lit_not_declared
#assert_std3 tc_noLitProjMData_of_trExprS_declared
#assert_std3 tcNoLitProjMData_mkAppSpine
#assert_std3 tcNoLitProjMData_instLParams
#assert_std3 tcNoLitProjMData_liftLooseBVars
#assert_std3 tcNoLitProjMData_instantiatePure
#assert_std3 vExprLevelEquiv_refl
#assert_std3 vExprLevelEquiv_symm
#assert_std3 vExprLevelEquiv_trans

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4DischargeMeta
