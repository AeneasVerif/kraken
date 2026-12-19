/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillBase2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillAbstract
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 `SfZeroAlgRemExt` Elimination Capstone & Candid Sharpness Obstructions
(`SingleFile/UnivTcRemExtKillSnap`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) capstone for Wave-E5 Worker
`SF-E5-RemExtKill`:

1. **Unified Zero-Shadowing Execution Environment (`sfRemExtKillTcExtEnv Ψ Γrem`,
   `sfRemExtKillTcEnv Ψ Γrem`):**
   - Joins ALL 614 unique compiled functions of `sfFullCompiledTcEnv Ψ` (25/25 merged Wave-E3 C0
     algebraic externs + `SF-D3` 66/66 + `SF-E1` 804 + LIVE 336 `LiveAccelWp`) PLUS all 7 general
     exact-RC DFS/binding functions (`lk_expr_has_loose_bvar`, `lk_expr_shift_loose_bvars_core`,
     `lk_expr_lower_loose_bvars`, `lk_expr_abstract`, `lk_lctx_mk_binding`, `lk_lctx_mk_pi`,
     `lk_lctx_mk_lambda`, ZERO `LkExprBindFastOk`!) strictly via **`envOr`** (`0` mocks, `0`
     `Env.override`, `0` overlap with `102`-fn cyclic `lkTcFullRecMod`!).
2. **Strictly Tightened Unmodified-`SfAssemblyInvH` Residual Structures (`0` Extra Hyps,
   `Γrem := bot`!):**
   - `SfRemExtKillWhnfRemExt` (**`13`** fields — down from `18` in `SF-E1` and `14` in `SF-E4`,
     discharging `nameIsNatOp_ok` verbatim via `sfRemExtKill_nameIsNatOp_ok` on top of the 4
     verbatim `AlgNatRec` fields!),
   - `SfRemExtKillStructRemExt` (**`13`** fields — down from `15`, discharging BOTH
     `u64VecAlloc_grow_ok` AND `lctxValidateFvars_ok` verbatim from `sfRemExtKillCompiledEnv Ψ`!),
   - `SfRemExtKillInferRemExt` (**`12`** fields — down from `14`, discharging BOTH
     `validateFvars_ok` AND `u64VecAlloc_grow_ok` verbatim from `sfRemExtKillCompiledEnv Ψ`!),
   - `SfRemExtKillRemExt` lifting cleanly to `SfZeroAlgRemExt`, `SfAssemblyWaveEBundle`, all 6
     top-level compiled TypeChecker entry points (`sfRemExtKill_lkTcFullWithLive_sound`),
     `TcSoundOpsBCast`, and `sfRemExtKill_fullStack_modeV_bounded8`!
3. **Complete Exact-RC `Γrem := bot` Discharges Inside `sfRemExtKillCompiledEnv Ψ` (`0` `Γrem`,
   `0` Mocks, `0` `LkExprBindFastOk`!):**
   - **`SF-D3` `66/66` (`SfUnifiedTcLowerCicBundle`)** lifted directly into
     `sfRemExtKillCompiledEnv Ψ` (`Γrem := bot`!),
   - **7 NEW Exact-RC `SfAssemblyCoreOwned` Discharges** (`lk_lit_mk_nat`, `lk_expr_mk_lit`,
     `lk_expr_mk_const`, `lk_expr_mk_app`, `lk_level_mk_succ`, `lk_expr_mk_sort`,
     `lk_apply_rev_args`) directly inside `sfRemExtKillCompiledEnv Ψ` (`Γrem := bot`!),
   - **General (`Dom := fun _ => True`!) `lk_lctx_mk_pi` (Lam & Let) & `lk_lctx_mk_lambda`** +
     `SF-E4-LctxScopeFix` (`LkLctxPushBagSafeH`),
   - **`haD` (`15/15` `TcDeltaLowerOpsCastH` + `5/5` `TcLowerDefEqDeltaPartCastH`) 100% CLOSED**
     on `SfAssemblyInvHExt` at `Γrem := bot`!
   - Master certificate `sfRemExtKill_allClosed_bot`!
4. **Five New Candid `0`-Hypothesis (`isForall = false` Verified at Compile Time!) Sharpness
   Obstructions (ZERO `→ False` Smuggling!):**
   - `obstruct_isBoolTrue_untyped_us`: proves `∃ A, HasTypeCastB ... e' A` in
     `sfRemExtKill_isBoolTrue_typed_ok` is mathematically necessary (compiled `lk_tc_is_bool_true`
     ignores universe args `us`, so `.const Bool.true [.zero]` gives `e' ≠ vBoolCtor true`!).
   - `obstruct_inc_freshOwned_parent_rc1`: proves `FreshOwnedH H (H.incAtN o 1) S o` is
     mathematically FALSE under `LkDecStep` + `LkHandlesSafe` when `o` is a finite-RC child of an
     unpinned `rc = 1` parent `p`!
   - `obstruct_levelMkSucc_size_ceiling`, `obstruct_exprInstLparams_offset_ceiling`, and
     `obstruct_mkAppSlice_appNumArgs_ceiling`: sharp `0`-hyp obstructions for `SfAssemblyHeapWf`'s
     fixed size/offset/arity ceilings.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillSnap

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel (lkLevelSize)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace (lkExprAppNumArgs)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
  (lkExprLevelsReduced lkExprLevelsDepthLt)
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl (lk_env_add_decl)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert hiding envOr
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelSound
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy (lkTrSpecGateB8)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (SpecMono lkTcEnvVerTag)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp (LkRuntimeCoreSpecs)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState (SfLowerCalleeEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore (sfu_extFramed)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (LkRcInv rcAdd1 rcFull rcSupp heapReach_mono_root)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase (allocMapUnion)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase
  (TcFrame u64VecFrame objVecFrame VLCtxPushFVars vLCtxFreshFVar)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpInst (LiveLevelListIn)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
  (TcFrameOps u64VecFrameF objVecFrameF ConsumingStepListH LkLctxPushBagSafeH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase (ListRel)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2 (lkExprNoFVar vLCtxOfBinders)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs
  (allocMapAdd LiveLamBindersIn LiveLetBindersIn lkMkPiLamPure lkMkPiLetPure)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase (lkExprNoLetProj)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpDefs (LctxPushOwnedC)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase (Consuming2To1H)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpAll (TcLowerDeepInferCastBPartH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeepWhnf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
  (LkAlgRcState rcAddList lkPinBase_empty lkHeapPin_empty)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors (lkAlgRc_expr_mk_app)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBeta (SfAlgExprUnifiedBundle)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBindCore
  (lkLctxMkBindingExtSpec lkLctxMkPiExtSpec lkLctxMkLambdaExtSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpEquiv (SfAssemblyInvHExt)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgWhnf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillBase2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillDfs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillHasBVar
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillAbstract
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcRemExtKillSnap leaked arch imports: {arch.toList}"

/-! ## 0. Private Environment-Lifting & `SfAssemblyCoreBodyAt` Repack Helpers -/

private theorem sfLowerExtraSpecs_nodup_s (Ψ : CodeSpecEnv) :
    ((sfLowerExtraSpecs Ψ).map SpecEntry.name).Nodup := by
  have hEq : (sfLowerExtraSpecs Ψ).map SpecEntry.name =
      [ "lk_drop_children", "lk_dec"
      , "lk_lit_mk_nat", "lk_expr_mk_lit", "lk_name_mk_str", "lk_expr_mk_const", "lk_expr_mk_app"
      , "lk_list_cons", "lk_mk_const_str1", "lk_mk_const_str2", "lk_level_mk_succ"
      , "lk_expr_mk_sort", "lk_nat_sub", "lk_expr_instantiate_lparams", "lk_expr_eq_core"
      , "lk_expr_eqv", "lk_hmap_insert", "lk_level_check_with_vis", "lk_level_check_structural"
      , "lk_str_lit_to_ctor", "lk_expr_map_find", "lk_expr_map_insert"
      , "lk_expr_pset_contains_ordered", "lk_expr_pset_contains", "lk_expr_pset_insert"
      , "lk_lit_type", "lk_is_str_oflist_app"
      , "lk_lctx_find_decl", "lk_lctx_find_decl_fvar"
      , "lk_lctx_is_let_fvar", "lk_lctx_get_let_value", "lk_lctx_whnf_fvar"
      , "lk_sf_env_is_quot_init", "lk_sf_env_find_local", "lk_env_find_rt"
      , "lk_tc_check_level", "lk_tc_is_nat_succ", "lk_tc_is_delta", "lk_apply_rev_args"
      , "lk_tc_unfold_definition_core", "lk_tc_unfold_definition"
      , "lk_sf_tc_unfold_app_spine"
      , "lk_cpp0_try_reduce_accel", "lk_cpp0_try_reduce_accel_gated", "lk_tc_accel_dispatch"
      , "lk_sf_tc_unfold_definition" ] := rfl
  rw [hEq]; decide

local macro "mem_spec_s" tbl:ident : tactic =>
  `(tactic| (dsimp only [$tbl:ident]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

private theorem sfRemExtKill_has_lowerExtra {Ψ : CodeSpecEnv} {nm : Sym} {as bs : List Ty}
    {S : Spec as bs} (hmem : ⟨nm, as, bs, S, false⟩ ∈ sfLowerExtraSpecs Ψ) :
    (sfRemExtKillCompiledEnv Ψ).Has nm S := by
  have hSat := Env.Sat.ofTable_self (sfLowerExtraSpecs_nodup_s Ψ)
  have hHas := Env.Sat.has_of_noExit_false hSat hmem rfl
  intro xs m Q X hs
  exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (hHas xs m Q X hs))))))))

private theorem lift_uni_to_remExtKill {Ψ : CodeSpecEnv} {nm : Sym} {as bs : List Ty}
    {S : Spec as bs} (h : (sfUnifiedCompiledEnv Ψ).Has nm S) :
    (sfRemExtKillCompiledEnv Ψ).Has nm S :=
  fun xs m Q X hs => Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (h xs m Q X hs))))))

private theorem lift_full_to_tcExt {Ψ : CodeSpecEnv} {Γrem : Env} {nm : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : sfFullCompiledTcEnv Ψ nm as bs xs m Q X) :
    sfFullTcExtEnv Ψ (envOr (Env.ofTable sfRemExtKillGenBindExtraSpecs) Γrem) nm as bs xs m Q X :=
  h.elim Or.inl (fun ha => Or.inr (Or.inl ha))

private theorem rcAdd1_core_eq_s (R_loc R_env R : BitVec 64 → Nat) (r : BitVec 64) :
    (if r = 0#64 then (fun p => R_loc p + rcFull R_env R p)
     else rcAdd1 (fun p => R_loc p + rcFull R_env R p) r) =
    (fun p => R_loc p + rcFull R_env (if r = 0#64 then R else rcAdd1 R r) p) := by
  by_cases hr : r = 0#64
  · rw [ite_eq_left hr, ite_eq_left hr]
  · rw [ite_eq_right hr, ite_eq_right hr]; funext p; simp only [rcAdd1, rcFull]; omega

private theorem headCell_eq_dyn_s {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H A F}
    {dyn : SfTcDyn} {cs : SfTcCaches} {ngPfx ngIdx h : BitVec 64} {m : Mem 64}
    (hmem : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
      cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ F) m)
    (hc : ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) : h = dyn.head := by
  obtain ⟨R0, hR0⟩ := hc
  have h1 : ∃ R1, (cell64 (cfg.base.tc + 8#64) dyn.head ⋆ R1) m := by
    unfold lkTypeCheckerMem lkLocalCtxMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨_, hR1⟩ := h1
  exact Option.some.inj ((loadVal_cell64 hR0).symm.trans (loadVal_cell64 hR1))

private theorem headPin_preserve_s {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Fr : SfAssemblyFrame} {m m' : Mem 64}
    (hp : ∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m)
    (hPres : ∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) →
      ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m') :
    ∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m' :=
  fun h hh => hPres h (hp h hh)

private theorem sfAssemblyCore_repack_leOn_s {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H H' R R' A F Δ lps k}
    {dyn : SfTcDyn} {cs : SfTcCaches} {R_pin : BitVec 64 → Nat}
    {ngPfx ngIdx : BitVec 64} {pfxNm : LkName} {m m' : Mem 64}
    (hdisj : ∀ p, cs.bufLive p = none ∨ A p = none) (hndH : LkHeapNoDanglingH H)
    (hRliveTot : ∀ q, rcSupp (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p +
      rcUnit ngPfx p) + rcFull cfg.R_env R p) q → LkLiveObjAtH H q)
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H R_pin cs)
    (hfl : dyn.fl.toNat ≤ k) (hcompat : SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ)
    (hndV : VLCtx.FVarsNodup Δ.entries)
    (hch : LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H dyn.head Δ.entries)
    (hlp : LiveLpsIn H dyn.lpP lps)
    (hrlp : dyn.lpP = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP)
    (hng : LiveNameIn H ngPfx pfxNm)
    (hHeadM : ∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) → h = dyn.head)
    (hleTot : LkHeapLeOn (HeapReach H (rcSupp (fun p => (rcUnit dyn.head p +
      sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) + rcFull cfg.R_env R p))) H H')
    (hSt' : LkAlgRcState cfg.base.M H' (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p +
      R_pin p + rcUnit ngPfx p) + rcFull cfg.R_env R' p))
    (hm' : (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
      cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ F) m') :
    SfAssemblyCoreBodyAt cfg Ψ fvSt H' R' A F Δ lps k m' ∧
    (∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) →
      ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m') := by
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  have hleCs : LkHeapLeOn (HeapReach H (rcSupp (fun q => sfTcCachesMapRc cs q + R_pin q))) H H' :=
    hleTot.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot, R_loc] at hq ⊢; omega)
  have hcs' := sfUnifiedCachesWf_mono_on hndH
    (fun q hq => hRliveTot q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)) hleCs hcs
  have hheadR : HeapReach H (rcSupp R_tot) dyn.head :=
    TwoZoneReach.root (by
      unfold rcSupp; dsimp only [R_tot, R_loc]; unfold rcUnit; rw [ite_eq_left rfl]; omega)
  have hch' := liveVLCtxChainWfCastB_mono_on hleTot (heapClosed_reach H _) hheadR hch
  have hngR : HeapReach H (rcSupp R_tot) ngPfx :=
    TwoZoneReach.root (by
      unfold rcSupp; dsimp only [R_tot, R_loc]; unfold rcUnit; rw [ite_eq_left rfl]; omega)
  have hng' := liveNameIn_mono_on hleTot (heapClosed_reach H _) hngR hng
  have hlePinEnv : LkHeapLeOn (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) H H' :=
    hleTot.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot, R_loc] at hq ⊢; unfold rcFull; omega)
  have hfpPinEnv : UnivTcWhnfDeepWpBase.LiveFootprint H
      (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) :=
    let h := liveFootprint_reach hndH fun q hq =>
      hRliveTot q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; unfold rcFull; omega)
    ⟨h.2, h.1⟩
  have hlp' : LiveLpsIn H' dyn.lpP lps := by
    rcases hrlp with h1 | hhr
    · cases lps with
      | nil => exact hlp
      | cons _ _ => rcases hlp with ⟨_, _, hc, _, _⟩; rw [h1] at hc; exact absurd hc.2.1 (by decide)
    · exact liveLpsIn_mono_on hlePinEnv (heapClosed_reach H _) hhr hlp
  have hrlp' :
      dyn.lpP = 1#64 ∨ HeapReach H' (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP :=
    hrlp.imp id fun hhr =>
      UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn hfpPinEnv hlePinEnv
        (fun _ hp0 => TwoZoneReach.root hp0) dyn.lpP hhr
  have hleEnv : LkHeapLeOn (HeapReach H (rcSupp cfg.R_env)) H H' :=
    hleTot.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot, R_loc] at hq ⊢; unfold rcFull; omega)
  have hmEnv : (lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
       lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
         cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
         dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
       lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
       cs.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       SfUnifiedHooksMem cfg Ψ ⋆ F)) m' :=
    sep_mono (fun _ hx => lkEnvLiveMemVerCov_mono_on hndH
      (fun q hq => hRliveTot q (by
        unfold rcSupp at hq ⊢; dsimp only [R_tot, R_loc, rcFull] at hq ⊢; omega))
      hleEnv hx) (by fperm hm')
  refine ⟨⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt', hcs', hfl, hcompat, hndV, hch',
      hlp', hrlp', hng', by fperm hmEnv⟩, fun h hc => ?_⟩
  rw [hHeadM h hc]; unfold lkTypeCheckerMem lkLocalCtxMem at hmEnv; exact ⟨_, by fperm hmEnv⟩

/-! ## 1. Unified Zero-Shadowing Wave-E5 Execution Environment -/

public section

/-- Pure `envOr` union of ALL `25/25` merged algebraic externs PLUS all 7 general exact-RC
DFS/binding functions (`0` mocks, `0` `Env.override` shadowing!). -/
abbrev sfRemExtKillAllExtraEnv (Ψ : CodeSpecEnv) : Env :=
  envOr (sfAlgAllCompiledEnv Ψ) (Env.ofTable sfRemExtKillGenBindExtraSpecs)

/-- Zero-shadowing Wave-E5 external callee environment (`sfRemExtKillTcExtEnv Ψ Γrem`),
definitionally equal to `sfFullTcExtEnv Ψ (envOr (Env.ofTable sfRemExtKillGenBindExtraSpecs)
Γrem)` so every `SF-E1` and `SF-E4` theorem applies with ZERO transport! -/
abbrev sfRemExtKillTcExtEnv (Ψ : CodeSpecEnv) (Γrem : Env) : Env :=
  sfFullTcExtEnv Ψ (envOr (Env.ofTable sfRemExtKillGenBindExtraSpecs) Γrem)

/-- **Full Wave-E5 `102 + 614`-Unique-Fn Zero-Shadowing Execution Environment
(`sfRemExtKillTcEnv Ψ Γrem`):** runs ALL `102` cyclic `lkTcFullRecMod` functions over
unshadowed `sfRemExtKillTcExtEnv Ψ Γrem`! -/
abbrev sfRemExtKillTcEnv (Ψ : CodeSpecEnv) (Γrem : Env) : Env :=
  sfFullTcEnv Ψ (envOr (Env.ofTable sfRemExtKillGenBindExtraSpecs) Γrem)

/-- Every call accepted by closed zero-mock `sfRemExtKillCompiledEnv Ψ` (`Γrem := bot`) is
accepted unshadowed by `sfRemExtKillTcExtEnv Ψ Γrem`! -/
theorem sfRemExtKillCompiled_envSub_ext (Ψ : CodeSpecEnv) (Γrem : Env) :
    ∀ nm as bs xs m Q X,
      sfRemExtKillCompiledEnv Ψ nm as bs xs m Q X →
      sfRemExtKillTcExtEnv Ψ Γrem nm as bs xs m Q X := fun _ _ _ _ _ _ _ h =>
  h.elim (fun hf => lift_full_to_tcExt hf) (fun hg => Or.inr (Or.inr (Or.inl hg)))

/-- Every target in ALL `25/25` merged algebraic externs + ALL `7/7` general DFS/binding functions
is literally a member of `lkSfFullMod.fns`! -/
theorem sfRemExtKill_allTargets_mem_lkSfFullMod :
    ∀ f ∈ sfAlgAll25TargetFns ++ sfRemExtKillGenBindExtraFns, f ∈ lkSfFullMod.fns := fun f hf =>
  (List.mem_append.mp hf).elim (sfAlgAll25Targets_mem_lkSfFullMod f)
    (sfRemExtKillGenBindExtraFns_mem_lkSfFullMod f)

/-! ## 2. Strictly Tightened Unmodified-`SfAssemblyInvH` Residual Structures Crushing
`SfZeroAlgRemExt` (`0` Extra Hyps, `Γrem := bot`!) -/

/-- **Reduced `13`-Field WHNF Residual Boundary (`SfRemExtKillWhnfRemExt`):**
Strips **`nameIsNatOp_ok`** (discharged verbatim on unmodified `SfAssemblyInvH` by
`sfRemExtKill_nameIsNatOp_ok`!) on top of the 4 verbatim `AlgNatRec` fields (`18 → 14 → 13`)! -/
structure SfRemExtKillWhnfRemExt {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γrem : Env) : Prop
    where
  reduceNatBinop_ok : ∀ H S Fr Δ lps k op v1 v2 n1 n2 m (Q : Post [i64]),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S →
    LiveNatIn H v1 n1 → LiveNatIn H v2 n2 →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ((op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
          op = 8#32 ∨ op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 14#32 ∨ op = 15#32) →
          LiveExprIn H' r (.lit (.natVal (UnivTcWhnfDeepWpBase.lkNatBinOpEval op n1 n2)))) ∧
        ((op = 9#32 ∨ op = 10#32) →
          LiveExprIn H' r (.const
            (if UnivTcWhnfDeepWpBase.lkNatPredEval op n1 n2 then lkStrName2 "Bool" "true"
             else lkStrName2 "Bool" "false") []))) → Q (r, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] [i64]
      (cfg.base.rt, cfg.base.pool, op, v1, v2, ()) m Q (fun _ _ _ _ => False)
  natSucc_ok : ∀ H S Fr Δ lps k v0 n m (Q : Post [i64]),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S → LiveNatIn H v0 n →
    (∀ v1 H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (v1 ≠ 0#64 → FreshOwnedH H H' S v1 ∧ LiveNatIn H' v1 (n + 1)) → Q (v1, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_nat_succ" [i64, i64, i64] [i64]
      (cfg.base.rt, cfg.base.pool, v0, ()) m Q (fun _ _ _ _ => False)
  litMkNat_ok : ∀ H S Fr Δ lps k val n m (Q : Post [i64]),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S → LiveNatIn H val n →
    LkDecDropSafe H S val →
    (∀ lit H' m', ConsumingStep1H S H H' val lit → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (lit ≠ 0#64 → LiveLitIn H' lit (.natVal n)) → Q (lit, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_lit_mk_nat" [i64, i64] [i64] (cfg.base.rt, val, ()) m Q
      (fun _ _ _ _ => False)
  exprMkLit_ok : ∀ H S Fr Δ lps k lit l m (Q : Post [i64]),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S → LiveLitIn H lit l →
    LkDecDropSafe H S lit →
    (∀ e H' m', ConsumingStep1H S H H' lit e → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (e ≠ 0#64 → LiveExprIn H' e (.lit l)) → Q (e, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_expr_mk_lit" [i64, i64] [i64] (cfg.base.rt, lit, ()) m Q
      (fun _ _ _ _ => False)
  natLitToCtor_ok : ∀ H S Fr Δ lps k e eE m (Q : Post [i64]), okV lps →
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S → LiveExprIn H e eE →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∀ e' Aty, TrExprS env lkenv lps Δ eE e' →
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) →
      Q (r, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_nat_lit_to_ctor" [i64, i64, i64] [i64]
      (cfg.base.rt, cfg.base.pool, e, ()) m Q (fun _ _ _ _ => False)
  exprMkConst_ok : ∀ H S Fr Δ lps k nm nmN lvls us m (Q : Post [i64]),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S →
    LiveNameIn H nm nmN → LiveLevelsIn H lvls us →
    (∀ u ∈ us, u.DepthBounded) → LkHandlesSafe H S [nm, lvls] →
    (∀ r H' m', Consuming2To1H S H H' nm lvls r → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.const nmN us)) → Q (r, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_expr_mk_const" [i64, i64, i64] [i64]
      (cfg.base.rt, nm, lvls, ()) m Q (fun _ _ _ _ => False)
  exprMkApp_ok : ∀ H S Fr Δ lps k f a fE aE m (Q : Post [i64]),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S →
    LiveExprIn H f fE → LiveExprIn H a aE → LkHandlesSafe H S [f, a] →
    (∀ r H' m', Consuming2To1H S H H' f a r → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.app fE aE)) → Q (r, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_expr_mk_app" [i64, i64, i64] [i64] (cfg.base.rt, f, a, ()) m Q
      (fun _ _ _ _ => False)
  exprMkProj_ok : ∀ H S Fr Δ lps k nm nmN idxP idx e eE m (Q : Post [i64]),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S →
    LiveNameIn H nm nmN → LiveNatIn H idxP idx → isTaggedScalar idxP = true →
    LiveExprIn H e eE → LkHandlesSafe H S [nm, e] →
    (∀ r H' m', Consuming2To1H S H H' nm e r → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.proj nmN idx eE)) → Q (r, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_expr_mk_proj" [i64, i64, i64, i64] [i64]
      (cfg.base.rt, nm, idxP, e, ()) m Q (fun _ _ _ _ => False)
  mkAppSlice_ok : ∀ H S FrBase Fr1 Δ lps k fn fnE data (ptrs : List (BitVec 64))
      (argEs : List LkExpr) start cnt m (Q : Post [i64]),
    sfVecBuf FrBase data ptrs Fr1 → SfAssemblyInvH cfg Ψ H Fr1 Δ lps k m → LiveFootprint H S →
    (data = 0#64 → argEs = []) → LiveExprIn H fn fnE → LkDecDropSafe H S fn →
    (hplen : ptrs.length = argEs.length) →
    (∀ (i : Nat) (hi : i < argEs.length), LiveExprIn H (ptrs[i]'(hplen.symm ▸ hi)) argEs[i]) →
    start.toNat + cnt.toNat ≤ argEs.length →
    (∀ r H' m', ConsumingStep1H S H H' fn r → SfAssemblyInvH cfg Ψ H' Fr1 Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (lkMkAppSpine fnE ((argEs.drop start.toNat).take cnt.toNat))) →
      Q (r, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_tc_mk_app_slice" [i64, i64, i64, i64, i64] [i64]
      (cfg.base.rt, fn, data, start, cnt, ()) m Q (fun _ _ _ _ => False)
  applyRevArgs_ok : ∀ H S FrBase Fr1 Δ lps k fn fnE data (revPtrs : List (BitVec 64))
      (argEs : List LkExpr) (cnt : BitVec 64) m (Q : Post [i64]),
    sfVecBuf FrBase data revPtrs Fr1 → SfAssemblyInvH cfg Ψ H Fr1 Δ lps k m → LiveFootprint H S →
    data ≠ 0#64 → LiveExprIn H fn fnE → LkDecDropSafe H S fn →
    (hrlen : revPtrs.length = argEs.length) →
    (∀ (i : Nat) (hi : i < argEs.length),
      LiveExprIn H (revPtrs[argEs.length - 1 - i]'(by omega)) argEs[i]) →
    cnt.toNat ≤ argEs.length →
    (∀ r H' m', ConsumingStep1H S H H' fn r → SfAssemblyInvH cfg Ψ H' Fr1 Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (lkMkAppSpine fnE (argEs.drop (argEs.length - cnt.toNat)))) →
      Q (r, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_apply_rev_args" [i64, i64, i64, i64] [i64]
      (cfg.base.rt, fn, data, cnt, ()) m Q (fun _ _ _ _ => False)
  exprInstantiate_ok : ∀ H S FrBase Fr1 Δ lps k body bodyE (doms : List VExpr) (body' : VExpr)
      (mCnt data : BitVec 64) (revPtrs : List (BitVec 64)) (argEs : List LkExpr)
      (argVs : List VExpr) m (Q : Post [i64]),
    sfVecBuf FrBase data revPtrs Fr1 → SfAssemblyInvH cfg Ψ H Fr1 Δ lps k m → LiveFootprint H S →
    data ≠ 0#64 → LiveExprIn H body bodyE → bodyE.structLooseBVarRange ≤ mCnt.toNat →
    (hrlen : revPtrs.length = argEs.length) → (hvlen : argVs.length = argEs.length) →
    doms.length = mCnt.toNat → mCnt.toNat ≤ argEs.length →
    (∀ (i : Nat) (hi : i < argEs.length),
      LiveExprIn H (revPtrs[argEs.length - 1 - i]'(by omega)) argEs[i] ∧
      UnivTcFullCicBase.lkExprLC argEs[i] ∧ TrExprCohSub InBound bud env oc lkenv lps v Δ argEs[i] ∧
      TrExprS env lkenv lps Δ argEs[i] (argVs[i]'(hvlen.symm ▸ hi))) →
    (∀ b1 b2,
      TrExprS env lkenv lps (doms.foldl (fun acc d => acc.pushLam none d) Δ) bodyE b1 →
      TrExprS env lkenv lps (doms.foldl (fun acc d => acc.pushLam none d) Δ) bodyE b2 →
      TrExprSCohB InBound bud env oc lkenv lps v
        (doms.foldl (fun acc d => acc.pushLam none d) Δ)
        (doms.foldl (fun acc d => acc.pushLam none d) Δ) bodyE b1 b2) →
    TrExprS env lkenv lps (doms.foldl (fun acc d => acc.pushLam none d) Δ) bodyE body' →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr1 Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        denVOfHC InBound bud env oc lkenv lps v H' Δ r
          (body'.instList (argVs.take mCnt.toNat))) → Q (r, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_expr_instantiate" [i64, i64, i64, i64] [i64]
      (cfg.base.rt, body, mCnt, data + BitVec.ofNat 64 ((argEs.length - mCnt.toNat) * 8), ()) m Q
      (fun _ _ _ _ => False)
  exprInstLparams_ok : ∀ H S Fr Δ lps k e eE lpsP lps0 usP us m (Q : Post [i64]),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S →
    LiveExprIn H e eE → LiveLpsIn H lpsP lps0 → LiveLevelsIn H usP us →
    lps0.length < 2 ^ 64 → us.length < 2 ^ 64 →
    lkExprLevelsReduced eE → lkExprLevelsDepthLt eE (2 ^ 63) → (∀ u ∈ us, u.DepthBounded) →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧ LiveExprIn H' r (eE.instantiateLParamsPure lps0 us)) →
      Q (r, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_expr_instantiate_lparams" [i64, i64, i64, i64, i64] [i64]
      (cfg.base.rt, cfg.base.pool, e, lpsP, usP, ()) m Q (fun _ _ _ _ => False)
  strLitToCtor_whnf_ok : ∀ H S Fr Δ lps k e eE m (Q : Post [i64]), okV lps →
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S → LiveExprIn H e eE →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∀ e' Aty, TrExprS env lkenv lps Δ eE e' →
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) →
      Q (r, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_str_lit_to_ctor" [i64, i64] [i64] (cfg.base.rt, e, ()) m Q
      (fun _ _ _ _ => False)

/-- Discharges `nameIsNatOp_ok` verbatim from `sfRemExtKillCompiledEnv Ψ` (`0` `Γrem`!), lifting
`13`-field `SfRemExtKillWhnfRemExt` to `14`-field `SfZeroAlgWhnfRemExt`! -/
theorem SfRemExtKillWhnfRemExt.to_sfZeroAlgWhnfRemExt {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ : CodeSpecEnv} {Γrem : Env}
    (haW : SfRemExtKillWhnfRemExt cfg Ψ Γrem) :
    SfZeroAlgWhnfRemExt cfg Ψ (envOr (Env.ofTable sfRemExtKillGenBindExtraSpecs) Γrem) where
  nameIsNatOp_ok := fun _ _ _ _ _ _ _ _ _ hm hnm hQ =>
    lift_full_to_tcExt (sfRemExtKill_nameIsNatOp_ok hm hnm hQ)
  reduceNatBinop_ok := haW.reduceNatBinop_ok
  natSucc_ok := haW.natSucc_ok
  litMkNat_ok := haW.litMkNat_ok
  exprMkLit_ok := haW.exprMkLit_ok
  natLitToCtor_ok := haW.natLitToCtor_ok
  exprMkConst_ok := haW.exprMkConst_ok
  exprMkApp_ok := haW.exprMkApp_ok
  exprMkProj_ok := haW.exprMkProj_ok
  mkAppSlice_ok := haW.mkAppSlice_ok
  applyRevArgs_ok := haW.applyRevArgs_ok
  exprInstantiate_ok := haW.exprInstantiate_ok
  exprInstLparams_ok := haW.exprInstLparams_ok
  strLitToCtor_whnf_ok := haW.strLitToCtor_whnf_ok

/-- **Reduced `13`-Field `DefEqStruct` Residual Boundary (`SfRemExtKillStructRemExt`):**
Strips BOTH **`u64VecAlloc_grow_ok`** AND **`lctxValidateFvars_ok`** (discharged verbatim on
unmodified `SfAssemblyInvH` from `sfRemExtKillCompiledEnv Ψ` with `0` `Γrem`!) out of `15`-field
`SfAssemblyStructAlgExt`! -/
structure SfRemExtKillStructRemExt {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γrem : Env) : Prop
    where
  mkBvar_ok : ∀ H S Fr Δ lps k bx n m (Q : Post [i64]), SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
    LiveFootprint H S → LiveNatIn H bx n → isTaggedScalar bx = true →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧ LiveExprIn H' r (.bvar n)) → Q (r, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_expr_mk_bvar" [i64, i64] [i64] (cfg.base.rt, bx, ()) m Q
      (fun _ _ _ _ => False)
  mkApp_ok : ∀ H S Fr Δ lps k f a fE aE m (Q : Post [i64]), SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H f fE → LiveExprIn H a aE → LkHandlesSafe H S [f, a] →
    (∀ r H' m', ConsumingStepListH S H H' [f, a] r → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.app fE aE)) → Q (r, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_expr_mk_app" [i64, i64, i64] [i64] (cfg.base.rt, f, a, ()) m Q
      (fun _ _ _ _ => False)
  mkLam_ok : ∀ H S Fr Δ lps k bn bd body bi nm dE bE biE m (Q : Post [i64]),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S → LiveNameIn H bn nm →
    LiveExprIn H bd dE → LiveExprIn H body bE → bi = biE.toU8.setWidth 32 →
    LkHandlesSafe H S [bn, bd, body] →
    (∀ r H' m', ConsumingStepListH S H H' [bn, bd, body] r → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.lam nm dE bE biE)) → Q (r, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_expr_mk_lam" [i64, i64, i64, i64, i32] [i64]
      (cfg.base.rt, bn, bd, body, bi, ()) m Q (fun _ _ _ _ => False)
  mkProj_ok : ∀ H S Fr Δ lps k sn bx e snN idx eE m (Q : Post [i64]),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S → LiveNameIn H sn snN →
    LiveNatIn H bx idx → isTaggedScalar bx = true → LiveExprIn H e eE →
    LkHandlesSafe H S [sn, e] →
    (∀ r H' m', ConsumingStepListH S H H' [sn, e] r → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.proj snN idx eE)) → Q (r, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_expr_mk_proj" [i64, i64, i64, i64] [i64]
      (cfg.base.rt, sn, bx, e, ()) m Q (fun _ _ _ _ => False)
  mkDontCare_ok : ∀ H S Fr Δ lps k m (Q : Post [i64]), SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
    LiveFootprint H S →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧ ∃ dcE, LiveExprIn H' r dcE ∧
        UnivTcFullCicBase.lkExprLC dcE) → Q (r, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_tc_mk_dont_care" [i64] [i64] (cfg.base.rt, ()) m Q
      (fun _ _ _ _ => False)
  objVecFree_ok : ∀ H (S : BitVec 64 → Prop) FrBase Fr Δ lps k data cap sz (xs : List (BitVec 64))
      m (Q : Post []),
    objVecFrameF sfAssemblyFrameOps FrBase data cap xs Fr → sz.toNat = xs.length →
    LiveFootprint H S → (∀ (j : Nat) (hj : j < xs.length), LkLiveObjAtH H xs[j]) →
    LkHandlesSafe H S xs → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
    (∀ H' m', ConsumingStepListH S H H' xs 0#64 → SfAssemblyInvH cfg Ψ H' FrBase Δ lps k m' →
      Q () m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_tc_obj_vec_free" [i64, i64, i64] [] (cfg.base.rt, data, sz, ())
      m Q (fun _ _ _ _ => False)
  mkCdeclFresh_ok : ∀ H S Fr Δ lps k cur bn nmN bd bi dE d' u m (Q : Post [i64]),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
    (∃ Rcur, (cell64 (cfg.base.tc + 8#64) cur ⋆ Rcur) m) →
    LiveFootprint H S → S cur → LiveNameIn H bn nmN →
    LiveExprIn H bd dE → UnivTcFullCicBase.lkExprLC dE → TrExprS env lkenv lps Δ dE d' →
    InBound (u.eval v) → HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx d' (.sort u) →
    (∀ fv H' m', BorrowStepH S H H' →
      ((fv = 0#64 ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m') ∨
       (fv ≠ 0#64 ∧ FreshOwnedH H H' S fv ∧
         ∃ cur' R' fid, (cell64 (cfg.base.tc + 8#64) cur' ⋆ R') m' ∧ LkLiveObjAtH H' cur' ∧
           HeapReach H' (fun p => p = cur') cur ∧
           (cur' = cur ∨ ¬ HeapReach H' (fun p => S p ∨ p = fv) cur') ∧
           LkLctxPushBagSafeH H' S cur cur' fv ∧
           vLCtxFreshFVar Δ fid ∧ LiveExprIn H' fv (.fvar fid) ∧
           SfAssemblyInvH cfg Ψ H' Fr (Δ.pushLam (some fid) d') lps k m')) → Q (fv, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] [i64]
      (cfg.base.rt, cfg.base.tc + 8#64, cfg.base.st + 24#64, bn, bd, bi, ()) m Q
      (fun _ _ _ _ => False)
  inst1_ok : ∀ H S Fr Δ lps k e a eE aE m (Q : Post [i64]), SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H e eE → LiveExprIn H a aE →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        LiveExprIn H' r (eE.instantiatePure 0 [aE] false)) → Q (r, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_expr_instantiate1" [i64, i64, i64] [i64]
      (cfg.base.rt, e, a, ()) m Q (fun _ _ _ _ => False)
  instRev_objVec_ok : ∀ H S FrBase Fr Δ lps k e eE sz data cap (ptrs : List (BitVec 64))
      (substEs : List LkExpr) m (Q : Post [i64]),
    objVecFrameF sfAssemblyFrameOps FrBase data cap ptrs Fr →
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S → LiveExprIn H e eE →
    sz.toNat = ptrs.length → ∀ (hlen : ptrs.length = substEs.length),
    (∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (substEs[i]'(by omega))) →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        LiveExprIn H' r (eE.instantiatePure 0 substEs true)) → Q (r, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_expr_instantiate_rev" [i64, i64, i64, i64] [i64]
      (cfg.base.rt, e, sz, data, ()) m Q (fun _ _ _ _ => False)
  instRev_u64Vec_ok : ∀ H S FrBase Fr Δ lps k e eE sz data (ptrs : List (BitVec 64))
      (substEs : List LkExpr) m (Q : Post [i64]),
    u64VecFrameF sfAssemblyFrameOps FrBase data ptrs Fr →
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S → LiveExprIn H e eE →
    sz.toNat = ptrs.length → ∀ (hlen : ptrs.length = substEs.length),
    (∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (substEs[i]'(by omega))) →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        LiveExprIn H' r (eE.instantiatePure 0 substEs true)) → Q (r, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_expr_instantiate_rev" [i64, i64, i64, i64] [i64]
      (cfg.base.rt, e, sz, data, ()) m Q (fun _ _ _ _ => False)
  mkAppSlice_ok : ∀ H S FrBase Fr Δ lps k fn fnE data cap sz (ptrs : List (BitVec 64))
      (argEs : List LkExpr) m (Q : Post [i64]),
    objVecFrameF sfAssemblyFrameOps FrBase data cap ptrs Fr →
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S → LiveExprIn H fn fnE →
    sz.toNat = ptrs.length → ∀ (hlen : ptrs.length = argEs.length),
    (∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (argEs[i]'(by omega))) →
    LkHandlesSafe H S [fn] →
    (∀ r H' m', ConsumingStepListH S H H' [fn] r → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (argEs.foldl .app fnE)) → Q (r, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_tc_mk_app_slice" [i64, i64, i64, i64, i64] [i64]
      (cfg.base.rt, fn, data, 0#64, sz, ()) m Q (fun _ _ _ _ => False)
  lctxMkLambda_ok : ∀ H S FrBase Fr Δ Δn lps k num fvars cap (ptrs : List (BitVec 64))
      (fids : List LkName) (doms : List VExpr) r rE r' m (Q : Post [i64]),
    objVecFrameF sfAssemblyFrameOps FrBase fvars cap ptrs Fr →
    SfAssemblyInvH cfg Ψ H Fr Δn lps k m → LiveFootprint H S → num.toNat = ptrs.length →
    ∀ (hlen : ptrs.length = fids.length),
    (∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (.fvar (fids[i]'(by omega)))) →
    VLCtxPushFVars Δ fids doms Δn → LiveExprIn H r rE → UnivTcFullCicBase.lkExprLC rE →
    TrExprCohSub InBound bud env oc lkenv lps v Δn rE → TrExprS env lkenv lps Δn rE r' →
    (∀ lam H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δn lps k m' →
      (lam ≠ 0#64 → FreshOwnedH H H' S lam ∧
        denVOfHC InBound bud env oc lkenv lps v H' Δ lam (VExpr.lams doms r')) → Q (lam, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_lctx_mk_lambda" [i64, i64, i64, i64, i64, i32] [i64]
      (cfg.base.rt, cfg.base.tc + 8#64, num, fvars, r, 0#32, ()) m Q (fun _ _ _ _ => False)
  instLparams_ok : ∀ H S Fr Δ lps k cTy0 cTyE cLps lpsN hLvls ls m (Q : Post [i64]),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S → LiveExprIn H cTy0 cTyE →
    lkExprLevelsReduced cTyE → LiveLpsIn H cLps lpsN → LiveLevelListIn H hLvls ls →
    (∀ u ∈ ls, u.DepthBounded) → lpsN.length < 2 ^ 64 → ls.length < 2 ^ 64 →
    (∀ ct H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (ct ≠ 0#64 → FreshOwnedH H H' S ct ∧
        LiveExprIn H' ct (cTyE.instantiateLParamsPure lpsN ls)) → Q (ct, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_expr_instantiate_lparams" [i64, i64, i64, i64, i64] [i64]
      (cfg.base.rt, cfg.base.pool, cTy0, cLps, hLvls, ()) m Q (fun _ _ _ _ => False)

/-- Discharges BOTH `u64VecAlloc_grow_ok` AND `lctxValidateFvars_ok` verbatim from
`sfRemExtKillCompiledEnv Ψ` (`0` `Γrem`!), lifting `13`-field `SfRemExtKillStructRemExt` to full
`15`-field `SfAssemblyStructAlgExt`! -/
theorem SfRemExtKillStructRemExt.to_sfAssemblyStructAlgExt {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ : CodeSpecEnv} {Γrem : Env}
    (haS : SfRemExtKillStructRemExt cfg Ψ Γrem) :
    SfAssemblyStructAlgExt cfg Ψ
      (envOr (sfAlgAllCompiledEnv Ψ)
        (envOr (Env.ofTable sfRemExtKillGenBindExtraSpecs) Γrem)) where
  mkBvar_ok := haS.mkBvar_ok
  mkApp_ok := haS.mkApp_ok
  mkLam_ok := haS.mkLam_ok
  mkProj_ok := haS.mkProj_ok
  mkDontCare_ok := haS.mkDontCare_ok
  u64VecAlloc_grow_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ hof hm hnc hxs h8 hQ =>
    lift_full_to_tcExt (sfRemExtKill_u64VecAlloc_grow_struct_ok hof hm hnc hxs h8 hQ)
  objVecFree_ok := haS.objVecFree_ok
  mkCdeclFresh_ok := haS.mkCdeclFresh_ok
  inst1_ok := haS.inst1_ok
  instRev_objVec_ok := haS.instRev_objVec_ok
  instRev_u64Vec_ok := haS.instRev_u64Vec_ok
  mkAppSlice_ok := haS.mkAppSlice_ok
  lctxMkLambda_ok := haS.lctxMkLambda_ok
  lctxValidateFvars_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ hof hnum hfvs hm hQ =>
    lift_full_to_tcExt (sfRemExtKill_lctxValidateFvars_struct_ok hof hnum hfvs hm hQ)
  instLparams_ok := haS.instLparams_ok

/-- **Reduced `12`-Field `Infer` Residual Boundary (`SfRemExtKillInferRemExt`):**
Strips BOTH **`validateFvars_ok`** AND **`u64VecAlloc_grow_ok`** (discharged verbatim on
unmodified `SfAssemblyInvH4a` from `sfRemExtKillCompiledEnv Ψ` with `0` `Γrem`!) out of `14`-field
`SfAssemblyInferAlgExt`! -/
structure SfRemExtKillInferRemExt {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γrem : Env) : Prop
    where
  checkLevel_ext_ok : ∀ H Fr Δ lps k u uE m (Q : Post [i32]),
    SfAssemblyInvH4a cfg Ψ H Fr Δ lps k m → LiveLevelIn H u uE →
    (∀ r H' m', LkHeapExt H H' → SfAssemblyInvH4a cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#32 → ∃ u', lkLevelToVLevel lps uE = some u') → Q (r, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_tc_check_level" [i64, i64] [i32] (cfg.base.tc, u, ()) m Q
      (fun _ _ _ _ => False)
  mkProj_ok : ∀ H S Fr Δ lps k snP bi peP sn idx peE m (Q : Post [i64]),
    SfAssemblyInvH4a cfg Ψ H Fr Δ lps k m → LiveNameIn H snP sn → LiveNatIn H bi idx →
    LiveExprIn H peP peE → LkHandlesSafe H S [snP, bi, peP] →
    (∀ r H' m', SfAssemblyInvH4a cfg Ψ H' Fr Δ lps k m' →
      (r = 0#64 → UnivTcInferCastBWpDefs.LkHandlesStepC S [snP, bi, peP] H H') →
      (r ≠ 0#64 → UnivTcInferCastBWpDefs.ConsumeToOwnedC H H' (HeapReach H S) [snP, bi, peP] r ∧
        LiveExprIn H' r (.proj sn idx peE)) → Q (r, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_expr_mk_proj" [i64, i64, i64, i64] [i64]
      (cfg.base.rt, snP, bi, peP, ()) m Q (fun _ _ _ _ => False)
  mkSort_ok : ∀ H S Fr Δ lps k u uE m (Q : Post [i64]),
    SfAssemblyInvH4a cfg Ψ H Fr Δ lps k m → LiveLevelIn H u uE → uE.DepthBounded →
    LkDecDropSafe H S u →
    (∀ r H' m', SfAssemblyInvH4a cfg Ψ H' Fr Δ lps k m' →
      (r = 0#64 → LkDecStep S u H H') →
      (r ≠ 0#64 → UnivTcInferCastBWpDefs.ConsumeToOwnedC H H' S [u] r ∧
        LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_expr_mk_sort" [i64, i64] [i64] (cfg.base.rt, u, ()) m Q
      (fun _ _ _ _ => False)
  levelMkIMax_ok : ∀ H S Fr Δ lps k uP vP uE vE u' v' m (Q : Post [i64]),
    LiveFootprint H S → SfAssemblyInvH4a cfg Ψ H Fr Δ lps k m →
    LiveLevelIn H uP uE → LiveLevelIn H vP vE → uE.DepthBounded → vE.DepthBounded →
    lkLevelToVLevel lps uE = some u' → lkLevelToVLevel lps vE = some v' →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH4a cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∃ wE w', LiveLevelIn H' r wE ∧ wE.DepthBounded ∧ lkLevelToVLevel lps wE = some w' ∧
          ∀ ρ, wE.eval ρ = (LkLevel.imax uE vE).eval ρ) → Q (r, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_level_mk_imax" [i64, i64, i64, i64] [i64]
      (cfg.base.rt, cfg.base.pool, uP, vP, ()) m Q (fun _ _ _ _ => False)
  instLParams_ok : ∀ H S Fr Δ lps k cty ps ls eE psN lvls us' m (Q : Post [i64]),
    LiveFootprint H S → SfAssemblyInvH4a cfg Ψ H Fr Δ lps k m →
    LiveExprIn H cty eE → LiveLpsIn H ps psN → LiveLevelsIn H ls lvls →
    lkLevelsToVLevels lps lvls = some us' → lkExprLevelsReduced eE →
    lkExprLevelsDepthLt eE (2 ^ 63) → (∀ u ∈ lvls, u.getOffset < 2 ^ 63) →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH4a cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        LiveExprIn H' r (eE.instantiateLParamsPure psN lvls)) → Q (r, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_expr_instantiate_lparams" [i64, i64, i64, i64, i64] [i64]
      (cfg.base.rt, cfg.base.pool, cty, ps, ls, ()) m Q (fun _ _ _ _ => False)
  inst1_ok : ∀ H S Fr Δ lps k bP aP bE aE m (Q : Post [i64]),
    LiveFootprint H S → SfAssemblyInvH4a cfg Ψ H Fr Δ lps k m →
    LiveExprIn H bP bE → LiveExprIn H aP aE →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH4a cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧ LiveExprIn H' r (bE.instantiatePure 0 [aE] false)) →
      Q (r, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_expr_instantiate1" [i64, i64, i64] [i64]
      (cfg.base.rt, bP, aP, ()) m Q (fun _ _ _ _ => False)
  instRev_ok : ∀ H S Fr ext head P Δ lps k eP eE data sz cap capB ptrs es (j len : BitVec 64) m
      (Q : Post [i64]), LiveFootprint H S →
    SfAssemblyInvH4a cfg Ψ H (sfFrUpd4a Fr ext head
      (UnivTcInferCoreWpDefs.u64VecMem data sz cap capB ptrs ⋆ P)) Δ lps k m →
    LiveExprIn H eP eE → ListRel (LiveExprIn H) ptrs es → j.toNat + len.toNat ≤ ptrs.length →
    (∀ r H' m', BorrowStepH S H H' →
      SfAssemblyInvH4a cfg Ψ H' (sfFrUpd4a Fr ext head
        (UnivTcInferCoreWpDefs.u64VecMem data sz cap capB ptrs ⋆ P)) Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        LiveExprIn H' r (eE.instantiatePure 0 ((es.drop j.toNat).take len.toNat) true)) →
      Q (r, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_expr_instantiate_rev" [i64, i64, i64, i64] [i64]
      (cfg.base.rt, eP, len, data + j * 8#64, ()) m Q (fun _ _ _ _ => False)
  cheapBeta_ok : ∀ H S Fr Δ lps k r0 r0E r0' uR m (Q : Post [i64]),
    LiveFootprint H S → SfAssemblyInvH4a cfg Ψ H Fr Δ lps k m →
    LiveExprIn H r0 r0E → UnivTcFullCicBase.lkExprLC r0E → lkExprAppNumArgs r0E < 2 ^ 61 →
    UnivTcInferCastBWpBase.TrExprCastB InBound bud env oc lkenv lps v Δ r0E r0' →
    InBound (uR.eval v) → HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx r0' (.sort uR) →
    (∀ r1 H' m', BorrowStepH S H H' → SfAssemblyInvH4a cfg Ψ H' Fr Δ lps k m' →
      (r1 ≠ 0#64 → FreshOwnedH H H' S r1 ∧
        ∃ r1E r1', LiveExprIn H' r1 r1E ∧ UnivTcFullCicBase.lkExprLC r1E ∧
          UnivTcInferCastBWpBase.TrExprCastB InBound bud env oc lkenv lps v Δ r1E r1' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx r0' r1' (.sort uR)) →
      Q (r1, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_expr_cheap_beta_reduce" [i64, i64] [i64] (cfg.base.rt, r0, ())
      m Q (fun _ _ _ _ => False)
  mkCdeclFresh_ok : ∀ H S Fr ext head P Δ lps k bnP dP biW nm dE (bi : LkBinderInfo) A' uA
      avoidP avoid m (Q : Post [i64]), LiveFootprint H S →
    SfAssemblyInvH4a cfg Ψ H (sfFrUpd4a Fr ext head P) Δ lps k m →
    LiveNameIn H bnP nm → LiveExprIn H dP dE → biW = bi.toU8.setWidth 32 →
    UnivTcInferCastBWpBase.TrExprCastB InBound bud env oc lkenv lps v Δ dE A' →
    InBound (uA.eval v) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx A' (.sort uA) →
    LiveExprIn H avoidP avoid →
    (∀ fv H' m',
      (fv = 0#64 → BorrowStepH S H H' ∧
        SfAssemblyInvH4a cfg Ψ H' (sfFrUpd4a Fr ext head P) Δ lps k m') →
      (fv ≠ 0#64 → ∃ fid head' dp idxp fidp unp typ idx,
        LctxPushOwnedC H H' S head fv head' ∧
        SfAssemblyInvH4a cfg Ψ H' (sfFrUpd4a Fr ext head' P) (Δ.pushLam (some fid) A') lps k m' ∧
        LkTwoZoneCtor H' LkPersistMap.empty head' 0 [dp, head] (scalarToBytes i64 fid.hash) ∧
        LkTwoZoneCtor H' LkPersistMap.empty dp 0 [idxp, fidp, unp, typ] [bi.toU8.toNat.toUInt8] ∧
        LiveNatIn H' idxp idx ∧ LiveNameIn H' fidp fid ∧ LiveNameIn H' unp nm ∧
        LiveExprIn H' typ dE ∧ LiveExprIn H' fv (.fvar fid) ∧ lkExprNoFVar fid avoid ∧
        (∀ entry ∈ Δ.entries, entry.1 ≠ some fid)) → Q (fv, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] [i64]
      (cfg.base.rt, cfg.base.tc + 8#64, cfg.base.st + 24#64, bnP, dP, biW, ()) m Q
      (fun _ _ _ _ => False)
  mkLdeclFresh_ok : ∀ H S Fr ext head P Δ lps k lnP tyP valP nm tyE valE ty' val' uTy
      avoidP avoid m (Q : Post [i64]), LiveFootprint H S →
    SfAssemblyInvH4a cfg Ψ H (sfFrUpd4a Fr ext head P) Δ lps k m →
    LiveNameIn H lnP nm → LiveExprIn H tyP tyE → LiveExprIn H valP valE →
    UnivTcInferCastBWpBase.TrExprCastB InBound bud env oc lkenv lps v Δ tyE ty' →
    UnivTcInferCastBWpBase.TrExprCastB InBound bud env oc lkenv lps v Δ valE val' →
    InBound (uTy.eval v) → HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ty' (.sort uTy) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx val' ty' → LiveExprIn H avoidP avoid →
    (∀ fv H' m',
      (fv = 0#64 → BorrowStepH S H H' ∧
        SfAssemblyInvH4a cfg Ψ H' (sfFrUpd4a Fr ext head P) Δ lps k m') →
      (fv ≠ 0#64 → ∃ fid head' dp idxp fidp unp typ valp idx,
        LctxPushOwnedC H H' S head fv head' ∧
        SfAssemblyInvH4a cfg Ψ H' (sfFrUpd4a Fr ext head' P)
          (Δ.pushLet (some fid) ty' val') lps k m' ∧
        LkTwoZoneCtor H' LkPersistMap.empty head' 0 [dp, head] (scalarToBytes i64 fid.hash) ∧
        LkTwoZoneCtor H' LkPersistMap.empty dp 1 [idxp, fidp, unp, typ, valp] [] ∧
        LiveNatIn H' idxp idx ∧ LiveNameIn H' fidp fid ∧ LiveNameIn H' unp nm ∧
        LiveExprIn H' typ tyE ∧ LiveExprIn H' valp valE ∧ LiveExprIn H' fv (.fvar fid) ∧
        lkExprNoFVar fid avoid ∧ (∀ entry ∈ Δ.entries, entry.1 ≠ some fid)) → Q (fv, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_lctx_mk_ldecl_fresh" [i64, i64, i64, i64, i64, i64] [i64]
      (cfg.base.rt, cfg.base.tc + 8#64, cfg.base.st + 24#64, lnP, tyP, valP, ()) m Q
      (fun _ _ _ _ => False)
  mkPiLam_ok : ∀ H S Fr ext head sh P (Δ0 : VLCtx) lps k fd fs fc fCapB fvPtrs r1 r1E
      (bs : List (LkName × LkName × LkExpr × LkBinderInfo × VExpr)) m (Q : Post [i64]),
    let bsV := bs.map fun x => (x.1, VLocalDecl.vlam x.2.2.2.2)
    let fvs := bs.map fun x => LkExpr.fvar x.1
    let decls := bs.map fun x => (x.2.1, x.2.2.1, x.2.2.2.1)
    let bsRec := bs.reverse.map fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1)
    LiveFootprint H S →
    SfAssemblyInvH4a cfg Ψ H (sfFrUpd4a Fr ext head
      (UnivTcInferCoreWpDefs.u64VecMem fd fs fc fCapB fvPtrs ⋆ P))
      ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ lps k m →
    LiveLamBindersIn LiveExprIn H sh bsRec head →
    (bs.map Prod.fst).Nodup → (∀ p ∈ bs, ∀ entry ∈ Δ0.entries, entry.1 ≠ some p.1) →
    LiveExprIn H r1 r1E → ListRel (LiveExprIn H) fvPtrs fvs →
    (∀ res H' m', BorrowStepH S H H' →
      SfAssemblyInvH4a cfg Ψ H' (sfFrUpd4a Fr ext head
        (UnivTcInferCoreWpDefs.u64VecMem fd fs fc fCapB fvPtrs ⋆ P))
        ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ lps k m' →
      (res ≠ 0#64 → FreshOwnedH H H' S res ∧
        LiveExprIn H' res (lkMkPiLamPure r1E fvs decls (r1E.abstractPure 0 fvs))) →
      Q (res, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] [i64]
      (cfg.base.rt, cfg.base.tc + 8#64, fs, fd, r1, 0#32, ()) m Q (fun _ _ _ _ => False)
  mkPiLet_ok : ∀ H S Fr ext head sh P (Δ0 : VLCtx) lps k fd fs fc fCapB fvPtrs r1 r1E
      (bs : List (LkName × LkName × LkExpr × LkExpr × VExpr × VExpr)) m (Q : Post [i64]),
    let bsV := bs.map fun x => (x.1, VLocalDecl.vlet x.2.2.2.2.1 x.2.2.2.2.2)
    let fvs := bs.map fun x => LkExpr.fvar x.1
    let decls := bs.map fun x => (x.2.1, x.2.2.1, x.2.2.2.1)
    let bsRec := bs.reverse.map fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1)
    LiveFootprint H S →
    SfAssemblyInvH4a cfg Ψ H (sfFrUpd4a Fr ext head
      (UnivTcInferCoreWpDefs.u64VecMem fd fs fc fCapB fvPtrs ⋆ P))
      ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ lps k m →
    LiveLetBindersIn LiveExprIn H sh bsRec head →
    (bs.map Prod.fst).Nodup → (∀ p ∈ bs, ∀ entry ∈ Δ0.entries, entry.1 ≠ some p.1) →
    LiveExprIn H r1 r1E → ListRel (LiveExprIn H) fvPtrs fvs →
    (∀ res H' m', BorrowStepH S H H' →
      SfAssemblyInvH4a cfg Ψ H' (sfFrUpd4a Fr ext head
        (UnivTcInferCoreWpDefs.u64VecMem fd fs fc fCapB fvPtrs ⋆ P))
        ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ lps k m' →
      (res ≠ 0#64 → FreshOwnedH H H' S res ∧
        LiveExprIn H' res (lkMkPiLetPure r1E fvs decls (r1E.abstractPure 0 fvs))) →
      Q (res, ()) m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] [i64]
      (cfg.base.rt, cfg.base.tc + 8#64, fs, fd, r1, 1#32, ()) m Q (fun _ _ _ _ => False)
  objVecFree_ok : ∀ H S Fr extBase head P Δ lps k data sz cap capB ptrs m (Q : Post []),
    (cap ≠ 0#64 → extBase data = none) → LkHandlesSafe H S ptrs →
    SfAssemblyInvH4a cfg Ψ H (sfFrUpd4a Fr (allocMapAdd extBase data cap capB) head
      (UnivTcInferCoreWpDefs.u64VecMem data sz cap capB ptrs ⋆ P)) Δ lps k m →
    (∀ H' m', UnivTcInferCastBWpDefs.LkHandlesStepC S ptrs H H' →
      SfAssemblyInvH4a cfg Ψ H' (sfFrUpd4a Fr extBase head P) Δ lps k m' → Q () m') →
    sfRemExtKillTcExtEnv Ψ Γrem "lk_tc_obj_vec_free" [i64, i64, i64] [] (cfg.base.rt, data, sz, ())
      m Q (fun _ _ _ _ => False)

/-- Discharges BOTH `validateFvars_ok` AND `u64VecAlloc_grow_ok` verbatim from
`sfRemExtKillCompiledEnv Ψ` (`0` `Γrem`!), lifting `12`-field `SfRemExtKillInferRemExt` to full
`14`-field `SfAssemblyInferAlgExt`! -/
theorem SfRemExtKillInferRemExt.to_sfAssemblyInferAlgExt {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ : CodeSpecEnv} {Γrem : Env}
    (haI : SfRemExtKillInferRemExt cfg Ψ Γrem) :
    SfAssemblyInferAlgExt cfg Ψ
      (envOr (sfAlgAllCompiledEnv Ψ)
        (envOr (Env.ofTable sfRemExtKillGenBindExtraSpecs) Γrem)) where
  checkLevel_ext_ok := haI.checkLevel_ext_ok
  mkProj_ok := haI.mkProj_ok
  mkSort_ok := haI.mkSort_ok
  levelMkIMax_ok := haI.levelMkIMax_ok
  instLParams_ok := haI.instLParams_ok
  inst1_ok := haI.inst1_ok
  instRev_ok := haI.instRev_ok
  cheapBeta_ok := haI.cheapBeta_ok
  mkCdeclFresh_ok := haI.mkCdeclFresh_ok
  mkLdeclFresh_ok := haI.mkLdeclFresh_ok
  mkPiLam_ok := haI.mkPiLam_ok
  mkPiLet_ok := haI.mkPiLet_ok
  validateFvars_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm hrel hQ =>
    lift_full_to_tcExt (sfRemExtKill_validateFvars_infer_ok hm hrel hQ)
  u64VecAlloc_grow_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnone hm hlt h8 hQ =>
    lift_full_to_tcExt (sfRemExtKill_u64VecAlloc_grow_infer_ok hnone hm hlt h8 hQ)
  objVecFree_ok := haI.objVecFree_ok

/-- **Wave-E5 Strictly Reduced Residual Boundary (`SfRemExtKillRemExt`):**
Strips **FIVE more verbatim unmodified-`SfAssemblyInvH` fields** (`nameIsNatOp_ok`,
`lctxValidateFvars_ok`, `u64VecAlloc_grow_ok` [Struct], `validateFvars_ok` [Infer],
`u64VecAlloc_grow_ok` [Infer]) on top of Wave-E4's 4 verbatim `AlgNatRec` fields (**9 total
verbatim unmodified-`SfAssemblyInvH` fields eliminated at `Γrem := bot`!**), running over
zero-shadowing `sfRemExtKillTcExtEnv Ψ Γrem`! -/
structure SfRemExtKillRemExt {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γrem : Env) : Prop
    where
  hrc : SfAssemblyCicRcBoundary cfg Ψ
    (envOr (sfAlgAllCompiledEnv Ψ) (envOr (Env.ofTable sfRemExtKillGenBindExtraSpecs) Γrem))
  haW : SfRemExtKillWhnfRemExt cfg Ψ Γrem
  hInfPart : TcLowerDeepInferCastBPartH SfAssemblyFrame InBound bud env oc lkenv v okV
    cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ)
    (sfRemExtKillTcExtEnv Ψ Γrem)
  haS : SfRemExtKillStructRemExt cfg Ψ Γrem
  haD : SfAssemblyDeltaAlgExt cfg Ψ
    (envOr (sfAlgAllCompiledEnv Ψ) (envOr (Env.ofTable sfRemExtKillGenBindExtraSpecs) Γrem))

/-- Direct lift of strictly reduced `SfRemExtKillRemExt` to `SfZeroAlgRemExt`! -/
theorem SfRemExtKillRemExt.to_sfZeroAlgRemExt {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ : CodeSpecEnv} {Γrem : Env}
    (R : SfRemExtKillRemExt cfg Ψ Γrem) :
    SfZeroAlgRemExt cfg Ψ (envOr (Env.ofTable sfRemExtKillGenBindExtraSpecs) Γrem) where
  hrc := R.hrc
  haW := R.haW.to_sfZeroAlgWhnfRemExt
  hInfPart := R.hInfPart
  haS := R.haS.to_sfAssemblyStructAlgExt
  haD := R.haD

/-- **Wave-E5 Master TypeChecker Soundness (`sfRemExtKill_lkTcFullWithLive_sound`):**
All 6 top-level compiled TypeChecker entry points inside zero-shadowing `sfRemExtKillTcEnv Ψ Γrem`
directly from `SfZeroAlgMetaInput` + strictly reduced `SfRemExtKillRemExt`! -/
theorem sfRemExtKill_lkTcFullWithLive_sound {ro : RoState} {InBound budSub bud env lkenv v okV
    Hsem Msem}
    {cfg : SfUnifiedTcCfg InBound bud env (fun _ _ _ _ _ _ => False) lkenv v okV}
    {Ψ : CodeSpecEnv} {Γrem : Env}
    (I : SfZeroAlgMetaInput InBound budSub bud env lkenv v Hsem Msem)
    (R : SfRemExtKillRemExt cfg Ψ Γrem) :
    (∀ {H S Fr k Δ lps e e' A m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e →
      denVOfHC InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v H Δ e e' →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e' A →
      Func.wpRoInd ro (sfRemExtKillTcEnv Ψ Γrem) Ψ lk_tc_whnf.body (cfg.base.tc, e, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            ∃ r', denVOfHC InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v H' Δ r r' ∧
              IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False)
                lps.length v Δ.toVCtx e' r' A)) X) ∧
    (∀ {H S Fr k Δ lps e eE m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → LiveExprIn H e eE → UnivTcFullCicBase.lkExprLC eE →
      TcInferPreCastB InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ true eE →
      Func.wpRoInd ro (sfRemExtKillTcEnv Ψ Γrem) Ψ lk_tc_infer.body (cfg.base.tc, e, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            TcInferPostCastB InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v H' Δ eE r))
        X) ∧
    (∀ {H S Fr k Δ lps t s tE sE t' s' A m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S t → S s → LiveExprIn H t tE → LiveExprIn H s sE →
      UnivTcFullCicBase.lkExprLC tE → UnivTcFullCicBase.lkExprLC sE →
      TrExprCohSub InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ tE →
      TrExprCohSub InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ sE →
      TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
      TcDefEqPairCastB InBound bud env (fun _ _ _ _ _ _ => False) lps v Δ tE sE t' s' A →
      Func.wpRoInd ro (sfRemExtKillTcEnv Ψ Γrem) Ψ lk_tc_is_def_eq.body (cfg.base.tc, t, s, ()) m
        (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (res = 1#32 → IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False)
            lps.length v Δ.toVCtx t' s' A)) X) ∧
    (∀ {H S Fr k Δ lpsOld lps e lp eE m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lpsOld k m →
      LiveFootprint H S → S e → LiveExprIn H e eE → LiveLpsIn H lp lps →
      lps = lpsOld → LkExprLevelsBound InBound bud env lps v eE →
      Func.wpRoInd ro (sfRemExtKillTcEnv Ψ Γrem) Ψ lk_tc_check.body (cfg.base.tc, e, lp, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lpsOld k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            TcInferPostCastB InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v H' Δ eE r))
        X) ∧
    (∀ {H S Fr k Δ lps e s x' e' w m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → (s = 0#64 ∨ S s) →
      denVOfHC InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v H Δ e e' →
      InBound (w.eval v) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx x' e' →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e' (.sort w) →
      Func.wpRoInd ro (sfRemExtKillTcEnv Ψ Γrem) Ψ lk_tc_ensure_sort_core.body
        (cfg.base.tc, e, s, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
              lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
              HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False)
                lps.length v Δ.toVCtx x' (.sort u'))) X) ∧
    (∀ {H S Fr k Δ lps e eE m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → LiveExprIn H e eE → UnivTcFullCicBase.lkExprLC eE →
      (TcInferPreCastB InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ true eE ∨
        ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
      Func.wpRoInd ro (sfRemExtKillTcEnv Ψ Γrem) Ψ lk_tc_is_prop.body (cfg.base.tc, e, ()) m
        (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (res = 1#32 →
            (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
            ∃ e', TrExprS env lkenv lps Δ eE e' ∧
              HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False)
                lps.length v Δ.toVCtx e' (.sort .zero))) X) :=
  sfZeroAlg_lkTcFullWithLive_sound I R.to_sfZeroAlgRemExt

/-! ## 3. Complete Exact-RC `Γrem := bot` Discharges Inside `sfRemExtKillCompiledEnv Ψ` -/

/-- **Direct `SF-D3` `66/66` `SfUnifiedTcLowerCicBundle` Lift into `sfRemExtKillCompiledEnv Ψ`
(`Γrem := bot`, `0` Mocks!):** covers `inc`, `dec`, `checkLevel`, `levelMkSucc`, `exprMkSort`,
`mapInsert`, `psetInsert`, `mapFind`, `litType`, `lctxWhnfFvar`, `unfoldDef`, `accel`, `isNatSucc`,
`strLitToCtor`, and `exprInstLparams` on exact-RC `SfUnifiedTcInvAt`! -/
theorem sfRemExtKill_sfD3_lowerCicBundle {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ : CodeSpecEnv}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv) :
    SfUnifiedTcLowerCicBundle cfg Ψ (sfRemExtKillCompiledEnv Ψ) := by
  have hE := sfUnifiedCompiledCalleeEnv_compiled Ψ
  refine sfUnifiedTcLowerCicBundle_of_env hMeta
    { hRtCore :=
        { inc_has := lift_uni_to_remExtKill hE.hRtCore.inc_has
          dec_has := lift_uni_to_remExtKill hE.hRtCore.dec_has
          tag_has := lift_uni_to_remExtKill hE.hRtCore.tag_has
          ctorGet_has := lift_uni_to_remExtKill hE.hRtCore.ctorGet_has
          natSizeInBytes_has := lift_uni_to_remExtKill hE.hRtCore.natSizeInBytes_has
          hasLooseBvars_has := lift_uni_to_remExtKill hE.hRtCore.hasLooseBvars_has
          hasFvar_has := lift_uni_to_remExtKill hE.hRtCore.hasFvar_has
          getAppFn_has := lift_uni_to_remExtKill hE.hRtCore.getAppFn_has
          normZero_has := lift_uni_to_remExtKill hE.hRtCore.normZero_has
          levelEquiv_has := lift_uni_to_remExtKill hE.hRtCore.levelEquiv_has
          levelEq_has := lift_uni_to_remExtKill hE.hRtCore.levelEq_has
          levelMkSucc_has := lift_uni_to_remExtKill hE.hRtCore.levelMkSucc_has
          exprMkSort_has := lift_uni_to_remExtKill hE.hRtCore.exprMkSort_has
          exprEqv_has := lift_uni_to_remExtKill hE.hRtCore.exprEqv_has
          litEq_has := lift_uni_to_remExtKill hE.hRtCore.litEq_has
          litType_has := lift_uni_to_remExtKill hE.hRtCore.litType_has
          nameEq_has := lift_uni_to_remExtKill hE.hRtCore.nameEq_has
          stringEq_has := lift_uni_to_remExtKill hE.hRtCore.stringEq_has
          natBeq_has := lift_uni_to_remExtKill hE.hRtCore.natBeq_has
          natToU64Sat_has := lift_uni_to_remExtKill hE.hRtCore.natToU64Sat_has
          exprData_has := lift_uni_to_remExtKill hE.hRtCore.exprData_has
          exprBinderInfo_has := lift_uni_to_remExtKill hE.hRtCore.exprBinderInfo_has
          exprGetAppNumArgs_has := lift_uni_to_remExtKill hE.hRtCore.exprGetAppNumArgs_has
          listHead_has := lift_uni_to_remExtKill hE.hRtCore.listHead_has
          listTail_has := lift_uni_to_remExtKill hE.hRtCore.listTail_has
          box_has := lift_uni_to_remExtKill hE.hRtCore.box_has }
      hLower :=
        { hSetErr := lift_uni_to_remExtKill hE.hLower.hSetErr
          hSyncEnv := lift_uni_to_remExtKill hE.hLower.hSyncEnv
          hIsEager := lift_uni_to_remExtKill hE.hLower.hIsEager
          hToProj := lift_uni_to_remExtKill hE.hLower.hToProj
          hChkNat := lift_uni_to_remExtKill hE.hLower.hChkNat
          hChkLvl := lift_uni_to_remExtKill hE.hLower.hChkLvl
          hBoolT := lift_uni_to_remExtKill hE.hLower.hBoolT
          hNatZ := lift_uni_to_remExtKill hE.hLower.hNatZ
          hNatS := lift_uni_to_remExtKill hE.hLower.hNatS
          hUnfold := lift_uni_to_remExtKill hE.hLower.hUnfold
          hSfUnfold := lift_uni_to_remExtKill hE.hLower.hSfUnfold
          hQuot := lift_uni_to_remExtKill hE.hLower.hQuot
          hSfQuot := lift_uni_to_remExtKill hE.hLower.hSfQuot
          hStrOfList := lift_uni_to_remExtKill hE.hLower.hStrOfList
          hStrToCtor := lift_uni_to_remExtKill hE.hLower.hStrToCtor
          hLitTy := lift_uni_to_remExtKill hE.hLower.hLitTy
          hMapIns := lift_uni_to_remExtKill hE.hLower.hMapIns
          hMapFind := lift_uni_to_remExtKill hE.hLower.hMapFind
          hPsetIns := lift_uni_to_remExtKill hE.hLower.hPsetIns
          hPsetCont := lift_uni_to_remExtKill hE.hLower.hPsetCont
          hIsLet := lift_uni_to_remExtKill hE.hLower.hIsLet
          hFindFvar := lift_uni_to_remExtKill hE.hLower.hFindFvar
          hCtorGet := lift_uni_to_remExtKill hE.hLower.hCtorGet
          hWhnfFvar := lift_uni_to_remExtKill hE.hLower.hWhnfFvar
          hAccel := lift_uni_to_remExtKill hE.hLower.hAccel }
      hDecExt := lift_uni_to_remExtKill hE.hDecExt
      hLvlMkSuccExt := lift_uni_to_remExtKill hE.hLvlMkSuccExt
      hMkSortExt := lift_uni_to_remExtKill hE.hMkSortExt
      hExprEqvHeap := lift_uni_to_remExtKill hE.hExprEqvHeap
      hNatSubRc := lift_uni_to_remExtKill hE.hNatSubRc
      hNatSuccRc := lift_uni_to_remExtKill hE.hNatSuccRc
      hMapRehRc := lift_uni_to_remExtKill hE.hMapRehRc
      hMapInsRc := lift_uni_to_remExtKill hE.hMapInsRc
      hMapFindRc := lift_uni_to_remExtKill hE.hMapFindRc
      hPsetContRc := lift_uni_to_remExtKill hE.hPsetContRc
      hPsetInsRc := lift_uni_to_remExtKill hE.hPsetInsRc
      hUnfoldPlainRc := lift_uni_to_remExtKill hE.hUnfoldPlainRc
      hSfUnfoldRc := lift_uni_to_remExtKill hE.hSfUnfoldRc }

/-- **Exact-RC `lk_lit_mk_nat` Discharge (`Γrem := bot`, `0` Mocks!)** directly on
`SfAssemblyCoreOwned [val]` inside `sfRemExtKillCompiledEnv Ψ`! -/
theorem sfRemExtKill_litMkNat_core_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H} {Fr : SfAssemblyFrame}
    {Δ lps k val n m} {Q : Post [i64]}
    (hFr : LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem)
    (hm : SfAssemblyCoreOwned cfg Ψ H Fr Δ lps k [val] m)
    (hn : LiveNatIn H val n)
    (hQ : ∀ lit H' m', SfAssemblyInvHCore cfg Ψ H' Fr Δ lps k m' →
      (lit ≠ 0#64 → H ⊆_heap H' ∧ LiveLitIn H' lit (.natVal n)) → Q (lit, ()) m') :
    sfRemExtKillCompiledEnv Ψ "lk_lit_mk_nat" [i64, i64] [i64] (cfg.base.rt, val, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat,
    hndV, hch, hlp, hrlp, hng, hmem⟩, hp⟩
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ Fr.tcFr.mem
  have hIn : (fun p => R_loc p + rcFull cfg.R_env (rcAddList R [val]) p) = rcAdd1 R_tot val := by
    funext p; simp only [R_tot, rcFull, rcAddList, rcAdd1]; omega
  have hRliveTot : ∀ q, rcSupp R_tot q → LkLiveObjAtH H q := fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by
      unfold rcSupp at hq ⊢; dsimp only [R_tot, R_loc] at hq ⊢
      simp only [rcFull, rcAddList, rcAdd1] at hq ⊢; omega)
  apply sfRemExtKill_has_lowerExtra (by mem_spec_s sfLowerExtraSpecs)
  refine lkAlgRc_lit_mk_nat (F := Frest) (sfu_extFramed hFr hcs) lkPinBase_empty (lkHeapPin_empty H)
    (fun _ => Nat.zero_le _) (hIn ▸ hSt) hn (by dsimp only [Frest]; fperm hmem)
    fun r H' m' _ hleTot hSt' hm' hReal => ?_
  obtain ⟨hb', hPres⟩ := sfAssemblyCore_repack_leOn_s hdisj hSt.2.1 hRliveTot hcs hfl hcompat hndV
    hch hlp hrlp hng (fun h => headCell_eq_dyn_s hmem) hleTot
    (rcAdd1_core_eq_s R_loc cfg.R_env R r ▸ hSt') (by dsimp only [Frest] at hm'; fperm hm')
  exact hQ r H' m' ⟨fvSt, _, hb', headPin_preserve_s hp hPres⟩ hReal

/-- **Exact-RC `lk_expr_mk_lit` Discharge (`Γrem := bot`, `0` Mocks!)** directly on
`SfAssemblyCoreOwned [lit]` inside `sfRemExtKillCompiledEnv Ψ`! -/
theorem sfRemExtKill_exprMkLit_core_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H} {Fr : SfAssemblyFrame}
    {Δ lps k lit l m} {Q : Post [i64]}
    (hFr : LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem)
    (hm : SfAssemblyCoreOwned cfg Ψ H Fr Δ lps k [lit] m)
    (hl : LiveLitIn H lit l)
    (hQ : ∀ e H' m', SfAssemblyInvHCore cfg Ψ H' Fr Δ lps k m' →
      (e ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' e (.lit l)) → Q (e, ()) m') :
    sfRemExtKillCompiledEnv Ψ "lk_expr_mk_lit" [i64, i64] [i64] (cfg.base.rt, lit, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat,
    hndV, hch, hlp, hrlp, hng, hmem⟩, hp⟩
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ Fr.tcFr.mem
  have hIn : (fun p => R_loc p + rcFull cfg.R_env (rcAddList R [lit]) p) = rcAdd1 R_tot lit := by
    funext p; simp only [R_tot, rcFull, rcAddList, rcAdd1]; omega
  have hRliveTot : ∀ q, rcSupp R_tot q → LkLiveObjAtH H q := fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by
      unfold rcSupp at hq ⊢; dsimp only [R_tot, R_loc] at hq ⊢
      simp only [rcFull, rcAddList, rcAdd1] at hq ⊢; omega)
  apply sfRemExtKill_has_lowerExtra (by mem_spec_s sfLowerExtraSpecs)
  refine lkAlgRc_expr_mk_lit (F := Frest) (sfu_extFramed hFr hcs) lkPinBase_empty
    (lkHeapPin_empty H)
    (fun _ => Nat.zero_le _) (hIn ▸ hSt) hl (by dsimp only [Frest]; fperm hmem)
    fun r H' m' _ hleTot hSt' hm' hReal => ?_
  obtain ⟨hb', hPres⟩ := sfAssemblyCore_repack_leOn_s hdisj hSt.2.1 hRliveTot hcs hfl hcompat hndV
    hch hlp hrlp hng (fun h => headCell_eq_dyn_s hmem) hleTot
    (rcAdd1_core_eq_s R_loc cfg.R_env R r ▸ hSt') (by dsimp only [Frest] at hm'; fperm hm')
  exact hQ r H' m' ⟨fvSt, _, hb', headPin_preserve_s hp hPres⟩ hReal

/-- **Exact-RC `lk_expr_mk_const` Discharge (`Γrem := bot`, `0` Mocks!)** directly on
`SfAssemblyCoreOwned [nm, us]` inside `sfRemExtKillCompiledEnv Ψ`! -/
theorem sfRemExtKill_exprMkConst_core_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H} {Fr : SfAssemblyFrame}
    {Δ lps k nm us nmN lvls m} {Q : Post [i64]}
    (hFr : LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem)
    (hm : SfAssemblyCoreOwned cfg Ψ H Fr Δ lps k [nm, us] m)
    (hnm : LiveNameIn H nm nmN) (hus : LiveLevelsIn H us lvls)
    (hdb : ∀ u ∈ lvls, u.DepthBounded)
    (hQ : ∀ r H' m', SfAssemblyInvHCore cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.const nmN lvls)) → Q (r, ()) m') :
    sfRemExtKillCompiledEnv Ψ "lk_expr_mk_const" [i64, i64, i64] [i64]
      (cfg.base.rt, nm, us, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat,
    hndV, hch, hlp, hrlp, hng, hmem⟩, hp⟩
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ Fr.tcFr.mem
  have hIn : (fun p => R_loc p + rcFull cfg.R_env (rcAddList R [nm, us]) p) =
      rcAdd1 (rcAdd1 R_tot nm) us := by
    funext p; simp only [R_tot, rcFull, rcAddList, rcAdd1]; omega
  have hRliveTot : ∀ q, rcSupp R_tot q → LkLiveObjAtH H q := fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by
      unfold rcSupp at hq ⊢; dsimp only [R_tot, R_loc] at hq ⊢
      simp only [rcFull, rcAddList, rcAdd1] at hq ⊢; omega)
  apply sfRemExtKill_has_lowerExtra (by mem_spec_s sfLowerExtraSpecs)
  refine lkAlgRc_expr_mk_const (F := Frest) (sfu_extFramed hFr hcs) lkPinBase_empty
    (lkHeapPin_empty H)
    (fun _ => Nat.zero_le _) (hIn ▸ hSt) hnm hus hdb (by dsimp only [Frest]; fperm hmem)
    fun r H' m' _ hleTot hSt' hm' hReal => ?_
  obtain ⟨hb', hPres⟩ := sfAssemblyCore_repack_leOn_s hdisj hSt.2.1 hRliveTot hcs hfl hcompat hndV
    hch hlp hrlp hng (fun h => headCell_eq_dyn_s hmem) hleTot
    (rcAdd1_core_eq_s R_loc cfg.R_env R r ▸ hSt') (by dsimp only [Frest] at hm'; fperm hm')
  exact hQ r H' m' ⟨fvSt, _, hb', headPin_preserve_s hp hPres⟩ hReal

/-- **Exact-RC `lk_expr_mk_app` Discharge (`Γrem := bot`, `0` Mocks!)** directly on
`SfAssemblyCoreOwned [f, a]` inside `sfRemExtKillCompiledEnv Ψ`! -/
theorem sfRemExtKill_exprMkApp_core_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H} {Fr : SfAssemblyFrame}
    {Δ lps k f a fE aE m} {Q : Post [i64]}
    (hFr : LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem)
    (hm : SfAssemblyCoreOwned cfg Ψ H Fr Δ lps k [f, a] m)
    (hf : LiveExprIn H f fE) (ha : LiveExprIn H a aE)
    (hQ : ∀ r H' m', SfAssemblyInvHCore cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.app fE aE)) → Q (r, ()) m') :
    sfRemExtKillCompiledEnv Ψ "lk_expr_mk_app" [i64, i64, i64] [i64] (cfg.base.rt, f, a, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat,
    hndV, hch, hlp, hrlp, hng, hmem⟩, hp⟩
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ Fr.tcFr.mem
  have hIn : (fun p => R_loc p + rcFull cfg.R_env (rcAddList R [f, a]) p) =
      rcAdd1 (rcAdd1 R_tot f) a := by
    funext p; simp only [R_tot, rcFull, rcAddList, rcAdd1]; omega
  have hRliveTot : ∀ q, rcSupp R_tot q → LkLiveObjAtH H q := fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by
      unfold rcSupp at hq ⊢; dsimp only [R_tot, R_loc] at hq ⊢
      simp only [rcFull, rcAddList, rcAdd1] at hq ⊢; omega)
  apply sfRemExtKill_has_lowerExtra (by mem_spec_s sfLowerExtraSpecs)
  refine lkAlgRc_expr_mk_app (F := Frest) (sfu_extFramed hFr hcs) lkPinBase_empty
    (lkHeapPin_empty H)
    (fun _ => Nat.zero_le _) (hIn ▸ hSt) hf ha (by dsimp only [Frest]; fperm hmem)
    fun r H' m' _ hleTot hSt' hm' hReal => ?_
  obtain ⟨hb', hPres⟩ := sfAssemblyCore_repack_leOn_s hdisj hSt.2.1 hRliveTot hcs hfl hcompat hndV
    hch hlp hrlp hng (fun h => headCell_eq_dyn_s hmem) hleTot
    (rcAdd1_core_eq_s R_loc cfg.R_env R r ▸ hSt') (by dsimp only [Frest] at hm'; fperm hm')
  exact hQ r H' m' ⟨fvSt, _, hb', headPin_preserve_s hp hPres⟩ hReal

/-- **Exact-RC `lk_level_mk_succ` Discharge (`Γrem := bot`, `0` Mocks!)** directly on
`SfAssemblyCoreOwned [u]` inside `sfRemExtKillCompiledEnv Ψ`! -/
theorem sfRemExtKill_levelMkSucc_core_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H} {Fr : SfAssemblyFrame}
    {Δ lps k u uE m} {Q : Post [i64]}
    (hFr : LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem)
    (hm : SfAssemblyCoreOwned cfg Ψ H Fr Δ lps k [u] m)
    (hu : LiveLevelIn H u uE)
    (hQ : ∀ r H' m', SfAssemblyInvHCore cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveLevelIn H' r (.succ uE)) → Q (r, ()) m') :
    sfRemExtKillCompiledEnv Ψ "lk_level_mk_succ" [i64, i64] [i64] (cfg.base.rt, u, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat,
    hndV, hch, hlp, hrlp, hng, hmem⟩, hp⟩
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ Fr.tcFr.mem
  have hIn : (fun p => R_loc p + rcFull cfg.R_env (rcAddList R [u]) p) = rcAdd1 R_tot u := by
    funext p; simp only [R_tot, rcFull, rcAddList, rcAdd1]; omega
  have hRliveTot : ∀ q, rcSupp R_tot q → LkLiveObjAtH H q := fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by
      unfold rcSupp at hq ⊢; dsimp only [R_tot, R_loc] at hq ⊢
      simp only [rcFull, rcAddList, rcAdd1] at hq ⊢; omega)
  apply sfRemExtKill_has_lowerExtra (by mem_spec_s sfLowerExtraSpecs)
  refine lkAlgRc_level_mk_succ (F := Frest) (sfu_extFramed hFr hcs) lkPinBase_empty
    (lkHeapPin_empty H)
    (fun _ => Nat.zero_le _) (hIn ▸ hSt) hu (by dsimp only [Frest]; fperm hmem)
    fun r H' m' _ hleTot hSt' hm' hReal => ?_
  obtain ⟨hb', hPres⟩ := sfAssemblyCore_repack_leOn_s hdisj hSt.2.1 hRliveTot hcs hfl hcompat hndV
    hch hlp hrlp hng (fun h => headCell_eq_dyn_s hmem) hleTot
    (rcAdd1_core_eq_s R_loc cfg.R_env R r ▸ hSt') (by dsimp only [Frest] at hm'; fperm hm')
  exact hQ r H' m' ⟨fvSt, _, hb', headPin_preserve_s hp hPres⟩ hReal

/-- **Exact-RC `lk_expr_mk_sort` Discharge (`Γrem := bot`, `0` Mocks!)** directly on
`SfAssemblyCoreOwned [u]` inside `sfRemExtKillCompiledEnv Ψ`! -/
theorem sfRemExtKill_exprMkSort_core_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H} {Fr : SfAssemblyFrame}
    {Δ lps k u uE m} {Q : Post [i64]}
    (hFr : LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem)
    (hm : SfAssemblyCoreOwned cfg Ψ H Fr Δ lps k [u] m)
    (hu : LiveLevelIn H u uE) (hdb : uE.DepthBounded)
    (hQ : ∀ r H' m', SfAssemblyInvHCore cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.sort uE)) → Q (r, ()) m') :
    sfRemExtKillCompiledEnv Ψ "lk_expr_mk_sort" [i64, i64] [i64] (cfg.base.rt, u, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat,
    hndV, hch, hlp, hrlp, hng, hmem⟩, hp⟩
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ Fr.tcFr.mem
  have hIn : (fun p => R_loc p + rcFull cfg.R_env (rcAddList R [u]) p) = rcAdd1 R_tot u := by
    funext p; simp only [R_tot, rcFull, rcAddList, rcAdd1]; omega
  have hRliveTot : ∀ q, rcSupp R_tot q → LkLiveObjAtH H q := fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by
      unfold rcSupp at hq ⊢; dsimp only [R_tot, R_loc] at hq ⊢
      simp only [rcFull, rcAddList, rcAdd1] at hq ⊢; omega)
  apply sfRemExtKill_has_lowerExtra (by mem_spec_s sfLowerExtraSpecs)
  refine lkAlgRc_expr_mk_sort (F := Frest) (sfu_extFramed hFr hcs) lkPinBase_empty
    (lkHeapPin_empty H)
    (fun _ => Nat.zero_le _) (hIn ▸ hSt) hu hdb (by dsimp only [Frest]; fperm hmem)
    fun r H' m' _ hleTot hSt' hm' hReal => ?_
  obtain ⟨hb', hPres⟩ := sfAssemblyCore_repack_leOn_s hdisj hSt.2.1 hRliveTot hcs hfl hcompat hndV
    hch hlp hrlp hng (fun h => headCell_eq_dyn_s hmem) hleTot
    (rcAdd1_core_eq_s R_loc cfg.R_env R r ▸ hSt') (by dsimp only [Frest] at hm'; fperm hm')
  exact hQ r H' m' ⟨fvSt, _, hb', headPin_preserve_s hp hPres⟩ hReal

/-- **Exact-RC `lk_apply_rev_args` Discharge (`Γrem := bot`, `0` Mocks!)** directly on
`SfAssemblyCoreOwned [fnOwned]` inside `sfRemExtKillCompiledEnv Ψ`! -/
theorem sfRemExtKill_applyRevArgs_core_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H A F0 hpPin}
    {Δ lps k} {fnOwned revArgs cnt : BitVec 64} {fnE : LkExpr}
    {revPtrs : List (BitVec 64)} {argEs : List LkExpr} {m : Mem 64} {Q : Post [i64]}
    (hFr : LkExtFramed A (array64 revArgs revPtrs ⋆ F0))
    (hm : SfAssemblyCoreOwned cfg Ψ H ⟨⟨A, array64 revArgs revPtrs ⋆ F0⟩, hpPin⟩ Δ lps k
      [fnOwned] m)
    (hfn : LiveExprIn H fnOwned fnE) (hrlen : revPtrs.length = argEs.length)
    (hcntLe : cnt.toNat ≤ argEs.length) (hcnt61 : cnt.toNat < 2 ^ 61)
    (hfit : 8 * revPtrs.length < 2 ^ 64)
    (hargs : ∀ (i : Nat) (hi : i < argEs.length),
      LiveExprIn H (revPtrs[argEs.length - 1 - i]'(by omega)) argEs[i])
    (hQ : ∀ r H' m',
      SfAssemblyInvHCore cfg Ψ H' ⟨⟨A, array64 revArgs revPtrs ⋆ F0⟩, hpPin⟩ Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧
        LiveExprIn H' r (lkMkAppSpine fnE (argEs.drop (argEs.length - cnt.toNat)))) →
      Q (r, ()) m') :
    sfRemExtKillCompiledEnv Ψ "lk_apply_rev_args" [i64, i64, i64, i64] [i64]
      (cfg.base.rt, fnOwned, revArgs, cnt, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat,
    hndV, hch, hlp, hrlp, hng, hmem⟩, hp⟩
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ F0
  have hExtFr : LkExtFramed (allocMapUnion cs.bufLive A) (array64 revArgs revPtrs ⋆ Frest) := by
    have h0 := sfu_extFramed (cfg := cfg) (G :=
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ) hFr hcs
    intro p c hpc m1 hm1; exact h0 p c hpc m1 (by dsimp only [Frest] at hm1; fperm hm1)
  have hIn : (fun p => R_loc p + rcFull cfg.R_env (rcAddList R [fnOwned]) p) =
      rcAdd1 R_tot fnOwned := by
    funext p; simp only [R_tot, rcFull, rcAddList, rcAdd1]; omega
  have hRliveTot : ∀ q, rcSupp R_tot q → LkLiveObjAtH H q := fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by
      unfold rcSupp at hq ⊢; dsimp only [R_tot, R_loc] at hq ⊢
      simp only [rcFull, rcAddList, rcAdd1] at hq ⊢; omega)
  apply sfRemExtKill_has_lowerExtra (by mem_spec_s sfLowerExtraSpecs)
  refine lkAlgRc_apply_rev_args hExtFr (hIn ▸ hSt) hfn hrlen hcntLe hcnt61 hfit hargs
    (by dsimp only [Frest]; fperm hmem) fun r H' m' hleTot hSt' hm' hReal => ?_
  obtain ⟨hb', hPres⟩ := sfAssemblyCore_repack_leOn_s hdisj hSt.2.1 hRliveTot hcs hfl hcompat hndV
    hch hlp hrlp hng (fun h => headCell_eq_dyn_s hmem) hleTot
    (rcAdd1_core_eq_s R_loc cfg.R_env R r ▸ hSt') (by dsimp only [Frest] at hm'; fperm hm')
  exact hQ r H' m' ⟨fvSt, _, hb', headPin_preserve_s hp hPres⟩ hReal

/-- **`haD` (`15/15` `TcDeltaLowerOpsCastH`) 100% CLOSED at `Γrem := bot`** directly on
`SfAssemblyInvHExt` inside `sfRemExtKillCompiledEnv Ψ` (`0` `hcic`, `0` `Γrem`, `0` mocks!)! -/
theorem sfRemExtKill_tcDeltaLowerOpsCastH_bot {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) :
    TcDeltaLowerOpsCastH SfAssemblyFrame cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc
      (SfAssemblyInvHExt cfg Ψ) (sfRemExtKillCompiledEnv Ψ) :=
  let h := sfZeroAlg_tcDeltaLowerOpsCastH_of_compiled cfg Ψ
  { inv_wf := h.inv_wf
    inv_noDangling := h.inv_noDangling
    inv_ptrs := h.inv_ptrs
    ctorGet_const0 := fun _ _ _ _ _ _ _ _ _ _ hm he hQ =>
      Or.inl (h.ctorGet_const0 _ _ _ _ _ _ _ _ _ _ hm he hQ)
    ctorGet_const1 := fun _ _ _ _ _ _ _ _ _ _ hm he hQ =>
      Or.inl (h.ctorGet_const1 _ _ _ _ _ _ _ _ _ _ hm he hQ)
    ctorGet_fvar0 := fun _ _ _ _ _ _ _ _ _ hm he hQ =>
      Or.inl (h.ctorGet_fvar0 _ _ _ _ _ _ _ _ _ hm he hQ)
    ctorGet_proj0 := fun _ _ _ _ _ _ _ _ _ _ _ hm he hQ =>
      Or.inl (h.ctorGet_proj0 _ _ _ _ _ _ _ _ _ _ _ hm he hQ)
    ctorGet_proj1 := fun _ _ _ _ _ _ _ _ _ _ _ hm he hQ =>
      Or.inl (h.ctorGet_proj1 _ _ _ _ _ _ _ _ _ _ _ hm he hQ)
    ctorGet_proj2 := fun _ _ _ _ _ _ _ _ _ _ _ hm he hQ =>
      Or.inl (h.ctorGet_proj2 _ _ _ _ _ _ _ _ _ _ _ hm he hQ)
    tag_expr_ok := fun _ _ _ _ _ _ _ _ _ hm he hQ =>
      Or.inl (h.tag_expr_ok _ _ _ _ _ _ _ _ _ hm he hQ)
    nameEq_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ hm h1 h2 hQ =>
      Or.inl (h.nameEq_ok _ _ _ _ _ _ _ _ _ _ _ _ hm h1 h2 hQ)
    natBeq_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ hm h1 h2 hQ =>
      Or.inl (h.natBeq_ok _ _ _ _ _ _ _ _ _ _ _ _ hm h1 h2 hQ)
    levelListEquiv_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm h1 h2 hQ =>
      Or.inl (h.levelListEquiv_ok _ _ _ _ _ _ _ _ _ _ _ hm h1 h2 hQ)
    getAppFn_ok := fun _ _ _ _ _ _ _ _ _ hm he hQ =>
      Or.inl (h.getAppFn_ok _ _ _ _ _ _ _ _ _ hm he hQ)
    isDelta_ok := fun _ _ _ _ _ _ _ _ _ hm he hQ => Or.inl (h.isDelta_ok _ _ _ _ _ _ _ _ _ hm he hQ)
    cinfoName_ok := fun _ _ _ _ _ _ _ _ _ hm hc hQ =>
      Or.inl (h.cinfoName_ok _ _ _ _ _ _ _ _ _ hm hc hQ)
    cinfoHints_ok := fun _ _ _ _ _ _ _ _ _ hm hc hQ =>
      Or.inl (h.cinfoHints_ok _ _ _ _ _ _ _ _ _ hm hc hQ)
    rhCompare_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm h1 h2 hQ =>
      Or.inl (h.rhCompare_ok _ _ _ _ _ _ _ _ _ _ _ hm h1 h2 hQ)
    rhIsRegular_ok := fun _ _ _ _ _ _ _ _ _ hm hr hQ =>
      Or.inl (h.rhIsRegular_ok _ _ _ _ _ _ _ _ _ hm hr hQ)
    psetContains_fail_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm hpt h1 h2 hQ =>
      Or.inl (h.psetContains_fail_ok _ _ _ _ _ _ _ _ _ _ _ hm hpt h1 h2 hQ) }

/-- **Wave-E5 Master `Γrem := bot` Certificate (`sfRemExtKill_allClosed_bot`):**
Simultaneously certifies inside ONE zero-shadowing closed environment `sfRemExtKillCompiledEnv Ψ`
(`Γrem := bot`, `0` mocks, `0` `Env.override`, `0` `LkExprBindFastOk`!):
1. ALL `25/25` merged algebraic targets + `7/7` general DFS/binding functions `∈ lkSfFullMod.fns`,
2. `0` overlap with all `102` cyclic `lkTcFullRecMod.fns`,
3. `SF-D3` `66/66` `SfUnifiedTcLowerCicBundle`,
4. `SfZeroAlgStructExt` (`LkLctxPushBagSafeH`),
5. General (`Dom := fun _ => True`!) `lk_expr_abstract`, `lk_expr_has_loose_bvar`,
   `lk_expr_lower_loose_bvars`, `lk_lctx_mk_binding`, `lk_lctx_mk_pi`, `lk_lctx_mk_lambda`,
6. `15/15` `TcDeltaLowerOpsCastH` (`haD` 100% closed at `Γrem := bot`!). -/
theorem sfRemExtKill_allClosed_bot {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv) :
    (∀ f ∈ sfAlgAll25TargetFns ++ sfRemExtKillGenBindExtraFns, f ∈ lkSfFullMod.fns) ∧
    (∀ fn ∈ sfRemExtKillCompiledMod.fns, fn.name ∉ lkTcFullRecMod.fns.map Fn.name) ∧
    SfUnifiedTcLowerCicBundle cfg Ψ (sfRemExtKillCompiledEnv Ψ) ∧
    SfZeroAlgStructExt cfg Ψ ∧
    ((sfRemExtKillCompiledEnv Ψ).Has "lk_expr_has_loose_bvar" lkExprHasLooseBVarRcSpec ∧
     (sfRemExtKillCompiledEnv Ψ).Has "lk_expr_shift_loose_bvars_core"
       lkExprShiftLooseBVarsCoreAllocSpec ∧
     (sfRemExtKillCompiledEnv Ψ).Has "lk_expr_lower_loose_bvars" lkExprLowerLooseBVarsRcSpec ∧
     (sfRemExtKillCompiledEnv Ψ).Has "lk_expr_abstract" lkExprAbstractRcSpec ∧
     (sfRemExtKillCompiledEnv Ψ).Has "lk_lctx_mk_binding"
       (lkLctxMkBindingExtSpec lkExprAbstractRcSpec lkExprHasLooseBVarRcSpec
         lkExprLowerLooseBVarsRcSpec) ∧
     (sfRemExtKillCompiledEnv Ψ).Has "lk_lctx_mk_pi"
       (lkLctxMkPiExtSpec lkExprAbstractRcSpec lkExprHasLooseBVarRcSpec
         lkExprLowerLooseBVarsRcSpec) ∧
     (sfRemExtKillCompiledEnv Ψ).Has "lk_lctx_mk_lambda"
       (lkLctxMkLambdaExtSpec lkExprAbstractRcSpec lkExprHasLooseBVarRcSpec
         lkExprLowerLooseBVarsRcSpec)) ∧
    TcDeltaLowerOpsCastH SfAssemblyFrame cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc
      (SfAssemblyInvHExt cfg Ψ) (sfRemExtKillCompiledEnv Ψ) :=
  ⟨sfRemExtKill_allTargets_mem_lkSfFullMod, sfRemExtKillCompiledEnv_disjoint_fullRec,
   sfRemExtKill_sfD3_lowerCicBundle hMeta, sfZeroAlg_structExt_of_fullEnv cfg Ψ,
   sfRemExtKillCompiledEnv_genBind Ψ, sfRemExtKill_tcDeltaLowerOpsCastH_bot cfg Ψ⟩

end

/-! ## 4. Five New Candid `0`-Hypothesis (`isForall = false`) Sharpness Obstructions -/

private def mkSuccChainS : Nat → LkLevel
  | 0 => .zero
  | n + 1 => .succ (mkSuccChainS n)

private theorem lkLevelSize_mkSuccChainS : ∀ n, lkLevelSize (mkSuccChainS n) = n + 1
  | 0 => rfl
  | n + 1 => by simp [mkSuccChainS, lkLevelSize, lkLevelSize_mkSuccChainS n]

private theorem getOffset_mkSuccChainS : ∀ n, (mkSuccChainS n).getOffset = n
  | 0 => rfl
  | n + 1 => by simp [mkSuccChainS, LkLevel.getOffset, getOffset_mkSuccChainS n]

private def mkAppChainS : Nat → LkExpr
  | 0 => .sort .zero
  | n + 1 => .app (mkAppChainS n) (.sort .zero)

private theorem lkExprAppNumArgs_mkAppChainS : ∀ n, lkExprAppNumArgs (mkAppChainS n) = n
  | 0 => rfl
  | n + 1 => by simp [mkAppChainS, lkExprAppNumArgs, lkExprAppNumArgs_mkAppChainS n]

public section

/-- **Candid `0`-Hypothesis (`isForall = false`) Sharpness Obstruction 1
(`obstruct_isBoolTrue_untyped_us`):**
Compiled `lk_tc_is_bool_true` checks ONLY `tag = 4` and `name == Bool.true` and NEVER inspects the
universe list `us`. Consequently, the untyped expression `eE := .const (lkStrName2 "Bool" "true")
[.zero]` translates (`TrExprS`) to `e' = .const vNameBoolTrue [.zero]`, which has `e' ≠ vBoolCtor
true`! Proves that `∃ A, HasTypeCastB ... e' A` in `sfRemExtKill_isBoolTrue_typed_ok` is
mathematically necessary (and why `hrc.isBoolTrue_sound` on untyped `denVOfHC` is obstructed). -/
theorem obstruct_isBoolTrue_untyped_us :
    ∃ (eE : LkExpr) (e' : VExpr),
      eE = .const (lkStrName2 "Bool" "true") [.zero] ∧
      TrExprS VEnv.empty lkEnvEmpty [] .empty eE e' ∧
      e' = .const vNameBoolTrue [.zero] ∧
      e' ≠ vBoolCtor true := by
  refine ⟨.const (lkStrName2 "Bool" "true") [.zero], .const vNameBoolTrue [.zero], rfl, ?_, rfl,
    fun h => by cases h⟩
  exact TrExprS.const (by simp [lkLevelsToVLevels, lkLevelToVLevel])

/-- **Candid `0`-Hypothesis (`isForall = false`) Sharpness Obstruction 2
(`obstruct_inc_freshOwned_parent_rc1`):**
Under `LkDecStep` + `LkHandlesSafe`, `FreshOwnedH H (H.incAtN o 1) S o` is mathematically **FALSE**
on an arbitrary live finite-RC heap object `o` whenever `o` is a child of an unpinned `rc = 1`
parent `p`: dropping `[p]` in `H` is valid, yet in `H.incAtN o 1` the abstract `LkDecStep` relation
permits freeing `p` while lowering reachable `o`'s refcount to `0#32`, violating `LkDecDropSafe` on
the second handle `o` of `[p, o]`! Proves why `hrc.inc_ok` is genuinely obstructed on unmodified
`SfAssemblyInvH` (and why `freshOwnedH_of_incAtN_rc` requires `hunref` / `StuckSubgraphH`). -/
theorem obstruct_inc_freshOwned_parent_rc1 :
    let o : BitVec 64 := 0x2000#64
    let p : BitVec 64 := 0x3000#64
    let objO : LkHeapObj :=
      { hdr := lkMkCtorHdr 0 1 8, cap := 24, pay := .ctor [1#64] (List.replicate 8 0) }
    let objP : LkHeapObj :=
      { hdr := lkMkCtorHdr 5 1 8, cap := 24, pay := .ctor [o] (List.replicate 8 0) }
    let H : LkHeapMap := (LkHeapMap.empty.insert o objO).insert p objP
    let S : BitVec 64 → Prop := fun q => q = p ∨ q = o ∨ q = 1#64
    LkHeapWf H ∧ LkHeapNoDanglingH H ∧ LiveFootprint H S ∧ LkLiveObjAtH H o ∧
    ¬ FreshOwnedH H (H.incAtN o 1) S o := by
  intro o p objO objP H S
  have hpo : p ≠ o := by decide
  have hHo : H o = some objO := by simp [H, LkHeapMap.insert, hpo.symm]
  have hHp : H p = some objP := by simp [H, LkHeapMap.insert]
  have hwf : LkHeapWf H := fun q oq hq => by
    by_cases hqp : q = p
    · subst hqp; exact ⟨by decide, by decide⟩
    · simp only [H, LkHeapMap.insert, hqp, ↓reduceIte] at hq
      by_cases hqo : q = o
      · subst hqo; exact ⟨by decide, by decide⟩
      · simp [LkHeapMap.empty, hqo] at hq
  have hnd : LkHeapNoDanglingH H := fun q oq hq c hc => by
    by_cases hqp : q = p
    · subst hqp; simp only [H, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      simp [objP, LkObjPayload.children] at hc; subst hc; exact Or.inr (Or.inr ⟨objO, hHo⟩)
    · simp only [H, LkHeapMap.insert, hqp, ↓reduceIte] at hq
      by_cases hqo : q = o
      · subst hqo; simp only [↓reduceIte, Option.some.injEq] at hq; subst hq
        simp [objO, LkObjPayload.children] at hc; subst hc; exact Or.inr (Or.inl (by decide))
      · simp [LkHeapMap.empty, hqo] at hq
  have hfpS : LiveFootprint H S := by
    refine ⟨fun q c hq hc => ?_, fun q hq => ?_⟩
    · rcases hq with rfl | rfl | rfl
      · rcases hc with ⟨_, _, _, ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩, hmem⟩ |
            ⟨_, ⟨_, _, ⟨op, _, hop, _, hpay⟩ | ⟨_, _, _, hpe, _⟩⟩, _⟩
        · rw [hHp] at hop; cases hop; cases hpay; simp at hmem; exact Or.inr (Or.inl hmem)
        · cases hpe
        · rw [hHp] at hop; cases hop; cases hpay
        · cases hpe
      · rcases hc with ⟨_, _, _, ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩, hmem⟩ |
            ⟨_, ⟨_, _, ⟨op, _, hop, _, hpay⟩ | ⟨_, _, _, hpe, _⟩⟩, _⟩
        · rw [hHo] at hop; cases hop; cases hpay; simp at hmem; exact Or.inr (Or.inr hmem)
        · cases hpe
        · rw [hHo] at hop; cases hop; cases hpay
        · cases hpe
      · rcases hc with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
          exact absurd hns (by decide)
    · rcases hq with rfl | rfl | rfl
      · exact Or.inr (Or.inr ⟨objP, hHp⟩)
      · exact Or.inr (Or.inr ⟨objO, hHo⟩)
      · exact Or.inr (Or.inl (by decide))
  refine ⟨hwf, hnd, hfpS, Or.inr (Or.inr ⟨objO, hHo⟩), fun hFr => ?_⟩
  let S0 : BitVec 64 → Prop := fun q => q = 1#64
  have hfp0 : LiveFootprint H S0 := by
    refine ⟨fun q c hq hc => ?_, fun q hq => by rw [hq]; exact Or.inr (Or.inl (by decide))⟩
    subst hq; rcases hc with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
      exact absurd hns (by decide)
  have hSafeP : LkHandlesSafe H S0 [p] := by
    intro H0 _ _ hext0
    obtain ⟨oP0, hP0, hpayP0, _, hothP0, _⟩ := hext0.1 p objP trivial hHp
    obtain ⟨oO0, hO0, hpayO0, _, _, _⟩ := hext0.1 o objO trivial hHo
    have hgtP := hext0.2 p objP oP0 0 hHp hP0 (Or.inl ⟨by decide, by decide⟩)
    have hgtO := hext0.2 o objO oO0 0 hHo hO0 (Or.inl ⟨by decide, by decide⟩)
    have honly1 : ∀ q, HeapReach H0 (fun x => S0 x ∨ ∃ y ∈ ([] : List (BitVec 64)), x = y) q →
        q = 1#64 := fun q hq => by
      induction hq with
      | root h0 => rcases h0 with rfl | ⟨_, hm, _⟩; rfl; cases hm
      | step _ he ih =>
        subst ih; rcases he with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
          exact absurd hns (by decide)
    refine ⟨?_, fun _ _ _ _ => trivial⟩
    rcases hgtP with ⟨hposP, hubP⟩ | hskP
    · by_cases hp1 : oP0.hdr.rc = 1#32
      · refine Or.inr (Or.inr (Or.inr ⟨oP0, 1, hP0, by simp [lkRcIsLastRef, hp1], ?_⟩))
        dsimp only [LkWorklistDropOomSafe, LkDecChildrenOomPost, LkDecChildOomPost]
        rw [hpayP0]
        dsimp only [objP, LkObjPayload.children, LkDecChildrenOomPost, LkDecChildOomPost]
        rw [ite_eq_right (by decide : ¬ (o = 0#64 ∨ isTaggedScalar o = true))]
        have hErO : (H0.erase p) o = some oO0 := by simp [LkHeapMap.erase, hpo.symm, hO0]
        rw [hErO]; dsimp only [LkPersistMap.empty]
        have hStepOf : ∀ (H1 : LkHeapMap),
            (∀ q, q ≠ p → q ≠ o → H1 q = H0 q) →
            (H1 p = none) →
            (∀ o2, H1 o = some o2 → o2.pay = oO0.pay) →
            (oO0.hdr.rc = lkRcStuckSt → H1 o = some oO0) →
            LkDecStep (HeapReach H0 (fun x => S0 x ∨ ∃ y ∈ ([] : List (BitVec 64)), x = y))
              p H0 H1 := by
          intro H1 hAg hNoneP hPayO hStO
          refine ⟨fun q oq hq h0 => ?_, fun q o1 o2 h1 h2 => ?_, fun q oq hq hnr => ?_,
            fun oa ha hgt => by rw [hP0] at ha; cases ha; rcases hgt with ⟨h1, _⟩ | hsk
                                · rw [hp1] at h1; exact absurd h1 (by decide)
                                · rw [hp1] at hsk; exact absurd hsk (by decide),
            fun q oq hq hsk => ?_⟩
          · have h1 := honly1 q hq; subst h1
            rw [hAg 1#64 (by decide) (by decide)]
            exact ⟨oq, h0, rfl, rfl, rfl, rfl⟩
          · by_cases hqp : q = p
            · subst hqp; rw [hNoneP] at h2; cases h2
            · by_cases hqo : q = o
              · subst hqo; rw [hO0] at h1; cases h1; exact hPayO o2 h2
              · rw [hAg q hqp hqo] at h2; rw [h2] at h1; cases h1; rfl
          · have hqp : q ≠ p := fun h => hnr (h ▸ TwoZoneReach.root rfl)
            have hqo : q ≠ o := fun h => by
              subst h; apply hnr
              exact TwoZoneReach.step (TwoZoneReach.root rfl)
                (Or.inl ⟨_, _, _, ⟨by decide, by decide,
                  Or.inl ⟨oP0, hP0, rfl, by rw [hothP0]; decide, hpayP0⟩⟩, by simp⟩)
            rw [hAg q hqp hqo, hq]
          · have hqp : q ≠ p := fun h => by
              subst h; rw [hP0] at hq; cases hq; rw [hp1] at hsk; cases hsk
            by_cases hqo : q = o
            · subst hqo; rw [hO0] at hq; cases hq; exact hStO hsk
            · rw [hAg q hqp hqo, hq]
        by_cases hlastO : lkRcIsLastRef oO0.hdr.rc = true
        · rw [ite_eq_left hlastO]
          refine ⟨Or.inr ⟨[], o, oO0, rfl, by simp [LkHeapMap.insert], ?_⟩, Or.inl ⟨rfl, rfl, ?_⟩⟩
          · rw [hpayO0]
            dsimp only [objO, LkObjPayload.children, LkDecChildrenOomPost, LkDecChildOomPost]
            rw [ite_eq_left (Or.inr (by decide : isTaggedScalar 1#64 = true))]
            refine ⟨rfl, ?_, hStepOf _
              (fun q hqp hqo => by simp [LkHeapMap.erase, hqp, hqo])
              (by simp [LkHeapMap.erase, hpo])
              (fun o2 ho2 => by simp [LkHeapMap.erase] at ho2)
              (fun hsk => by rw [hsk] at hlastO; exact absurd hlastO (by decide))⟩
            funext q
            by_cases h : q = o <;> simp [LkHeapMap.erase, LkHeapMap.insert, LkHeapMap.empty, h]
          · exact hStepOf _
              (fun q hqp hqo => by simp [LkHeapMap.insert, LkHeapMap.erase, hqp, hqo])
              (by simp [LkHeapMap.insert, LkHeapMap.erase, hpo])
              (fun o2 ho2 => by simp [LkHeapMap.insert] at ho2; subst ho2; rfl)
              (fun hsk => by rw [hsk] at hlastO; exact absurd hlastO (by decide))
        · rw [ite_eq_right hlastO]
          refine Or.inl ⟨rfl, rfl, hStepOf _
            (fun q hqp hqo => by
              unfold LkHeapMap.decSharedAt; rw [hErO]
              simp [LkHeapMap.insert, LkHeapMap.erase, hqp, hqo])
            (by unfold LkHeapMap.decSharedAt; rw [hErO]
                simp [LkHeapMap.insert, LkHeapMap.erase, hpo])
            (fun o2 ho2 => by
              unfold LkHeapMap.decSharedAt at ho2; rw [hErO] at ho2
              simp [LkHeapMap.insert] at ho2; subst ho2; rfl)
            (fun hsk => by
              unfold LkHeapMap.decSharedAt; rw [hErO]
              simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq]
              cases oO0 with
              | mk hdr cap pay =>
                dsimp only [lkDecRc1] at hsk ⊢
                rw [ite_eq_right (by rw [hsk]; decide), ite_eq_right (by rw [hsk]; decide)])⟩
      · have hne1 : oP0.hdr.rc.toNat ≠ 1 := fun h => hp1 (BitVec.eq_of_toNat_eq h)
        exact Or.inr (Or.inr (Or.inl ⟨oP0, hP0, Or.inl ⟨by omega, hubP⟩⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨oP0, hP0, Or.inr hskP⟩))
  have hSafe2 : LkHandlesSafe (H.incAtN o 1) S0 [p, o] :=
    hFr.2.2 S0 [p] [] hfp0 (fun q hq => Or.inr (Or.inr hq))
      (fun x hx => by simp at hx; subst hx; exact Or.inl rfl) hSafeP
  let H1 := H.incAtN o 1
  have hwf1 : LkHeapWf H1 := fun q oq hq => by
    unfold H1 LkHeapMap.incAtN at hq; rw [hHo] at hq
    by_cases hqo : q = o
    · subst hqo; exact ⟨by decide, by decide⟩
    · simp only [LkHeapMap.insert, hqo, ↓reduceIte] at hq; exact hwf q oq hq
  have hnd1 : LkHeapNoDanglingH H1 := fun q oq hq c hc => by
    unfold H1 LkHeapMap.incAtN at hq; rw [hHo] at hq
    have hlive : ∀ x, LkLiveObjAtH H x → LkLiveObjAtH H1 x := fun x hx =>
      hx.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨ox, hox⟩ =>
        let ⟨ox', hox', _⟩ := (lkHeapLe_of_incAtN H o 1) x ox trivial hox
        Or.inr (Or.inr ⟨ox', hox'⟩)
    by_cases hqo : q = o
    · subst hqo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      exact hlive c (hnd o objO hHo c hc)
    · simp only [LkHeapMap.insert, hqo, ↓reduceIte] at hq
      exact hlive c (hnd q oq hq c hc)
  have hH1p : H1 p = some objP := by
    simp [H1, LkHeapMap.incAtN, hHo, LkHeapMap.insert, hpo, hHp]
  have hH1o : H1 o = some { objO with hdr := lkIncRcN objO.hdr 1 } := by
    simp [H1, LkHeapMap.incAtN, hHo, LkHeapMap.insert]
  let objO0 : LkHeapObj := { objO with hdr := { objO.hdr with rc := 0#32 } }
  let H' : LkHeapMap := (H1.erase p).insert o objO0
  have hwf' : LkHeapWf H' := fun q oq hq => by
    by_cases hqo : q = o
    · subst hqo; exact ⟨by decide, by decide⟩
    · simp only [H', LkHeapMap.insert, LkHeapMap.erase, hqo, ↓reduceIte] at hq
      split at hq; · cases hq
      · exact hwf1 q oq hq
  have hnd' : LkHeapNoDanglingH H' := fun q oq hq c hc => by
    by_cases hqo : q = o
    · subst hqo; simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      simp [objO0, objO, LkObjPayload.children] at hc; subst hc; exact Or.inr (Or.inl (by decide))
    · simp only [H', LkHeapMap.insert, LkHeapMap.erase, hqo, ↓reduceIte] at hq
      split at hq
      · cases hq
      · rename_i hqp
        simp only [H1, LkHeapMap.incAtN, hHo, LkHeapMap.insert, hqo, ↓reduceIte, H, hqp] at hq
        simp [LkHeapMap.empty] at hq
  have hStep : LkDecStep (HeapReach H1 (fun q => S0 q ∨ ∃ x ∈ [o], q = x)) p H1 H' := by
    refine ⟨fun q oq _ hq => ?_, fun q o1 o2 h1 h2 => ?_, fun q oq hq hnr => ?_,
      fun oa ha hgt => ?_, fun q oq hq hsk => ?_⟩
    · by_cases hqo : q = o
      · subst hqo; rw [hH1o] at hq; cases hq
        exact ⟨objO0, by simp [H', LkHeapMap.insert], rfl, rfl, rfl, rfl⟩
      · have hqp : q = p := by
          simp only [H1, LkHeapMap.incAtN, hHo, LkHeapMap.insert, hqo, ↓reduceIte, H] at hq
          by_cases h : q = p
          · exact h
          · simp [LkHeapMap.empty, h] at hq
        subst hqp
        -- `p` is NOT in `HeapReach H1 (S0 ∪ {o})`!
        rename_i hreach
        have hnotP : ∀ w, HeapReach H1 (fun x => S0 x ∨ ∃ y ∈ [o], x = y) w → w ≠ p := by
          intro w hw; induction hw with
          | root h0 => rcases h0 with rfl | ⟨_, hm, rfl⟩; exact by decide
                       simp at hm; subst hm; exact hpo.symm
          | step hprev he ih =>
            rename_i x y
            rcases he with ⟨_, _, _, ⟨_, hns, ⟨ox, hox, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩, hmem⟩ |
                ⟨_, ⟨_, _, ⟨ox, _, hox, _, hpay⟩ | ⟨_, _, _, hpe, _⟩⟩, _⟩
            · by_cases hxo : x = o
              · subst hxo; rw [hH1o] at hox; cases hox; cases hpay; simp at hmem; subst hmem; decide
              · simp only [H1, LkHeapMap.incAtN, hHo, LkHeapMap.insert, hxo, ↓reduceIte, H] at hox
                split at hox
                · exact absurd ‹_› ih
                · simp [LkHeapMap.empty] at hox
            · cases hpe
            · by_cases hxo : x = o
              · subst hxo; rw [hH1o] at hox; cases hox; cases hpay
              · simp only [H1, LkHeapMap.incAtN, hHo, LkHeapMap.insert, hxo, ↓reduceIte, H] at hox
                split at hox
                · exact absurd ‹_› ih
                · simp [LkHeapMap.empty] at hox
            · cases hpe
        exact absurd rfl (hnotP p hreach)
    · by_cases hqo : q = o
      · subst hqo; rw [hH1o] at h1; cases h1; simp [H', LkHeapMap.insert] at h2; subst h2; rfl
      · simp only [H', LkHeapMap.insert, LkHeapMap.erase, hqo, ↓reduceIte] at h2
        split at h2; · cases h2
        · rw [h2] at h1; cases h1; rfl
    · have hqp : q ≠ p := fun h => hnr (h ▸ TwoZoneReach.root rfl)
      have hqo : q ≠ o := fun h => by
        subst h; apply hnr
        exact TwoZoneReach.step (TwoZoneReach.root rfl)
          (Or.inl ⟨5, [o], List.replicate 8 0, ⟨by decide, by decide,
            Or.inl ⟨objP, hH1p, by decide, by decide, rfl⟩⟩, by simp⟩)
      simp [H', LkHeapMap.insert, LkHeapMap.erase, hqp, hqo, hq]
    · rw [hH1p] at ha; cases ha
      rcases hgt with ⟨h1, _⟩ | hsk
      · exact absurd h1 (by decide)
      · exact absurd hsk (by decide)
    · by_cases hqp : q = p
      · subst hqp; rw [hH1p] at hq; cases hq; exact absurd hsk (by decide)
      · by_cases hqo : q = o
        · subst hqo; rw [hH1o] at hq; cases hq; exact absurd hsk (by decide)
        · simp [H', LkHeapMap.insert, LkHeapMap.erase, hqp, hqo, hq]
  have hDropO := ((hSafe2 H1 hwf1 hnd1 (LkHeapExt.refl H1)).2 H' hwf' hnd' hStep H' hwf' hnd'
    (LkHeapExt.refl H')).1
  have hH'o : H' o = some objO0 := by simp [H', LkHeapMap.insert]
  rcases hDropO with h0 | hsc | ⟨oa, hoa, hgt⟩ | ⟨oa, _, hoa, hlast, _⟩
  · exact absurd h0 (by decide)
  · exact absurd hsc (by decide)
  · rw [hH'o] at hoa; cases hoa
    rcases hgt with ⟨h1, _⟩ | hsk
    · exact absurd h1 (by decide)
    · exact absurd hsk (by decide)
  · rw [hH'o] at hoa; cases hoa; exact absurd hlast (by decide)

/-- **Candid `0`-Hypothesis (`isForall = false`) Sharpness Obstruction 3
(`obstruct_levelMkSucc_size_ceiling`):**
`SfAssemblyHeapWf`'s fixed `lkLevelSize u < 2 ^ 60` ceiling is NOT closed under `lk_level_mk_succ`:
there exists `uE` with `lkLevelSize uE = 2 ^ 60 - 1 < 2 ^ 60` whose `.succ uE` breaks `< 2 ^ 60`!
-/
theorem obstruct_levelMkSucc_size_ceiling :
    ∃ uE : LkLevel, lkLevelSize uE < 2 ^ 60 ∧ ¬ (lkLevelSize (.succ uE) < 2 ^ 60) := by
  have hEx : ∃ uE : LkLevel, lkLevelSize uE = 2 ^ 60 - 1 :=
    ⟨mkSuccChainS (2 ^ 60 - 2), by rw [lkLevelSize_mkSuccChainS]⟩
  obtain ⟨uE, h⟩ := hEx
  exact ⟨uE, by omega, by simp [lkLevelSize, h]⟩

/-- **Candid `0`-Hypothesis (`isForall = false`) Sharpness Obstruction 4
(`obstruct_exprInstLparams_offset_ceiling`):**
`SfAssemblyHeapWf`'s fixed `u.getOffset < 2 ^ 63` ceiling is NOT closed under
`lk_expr_instantiate_lparams`: substituting `u` (`getOffset = 2 ^ 63 - 1`) into
`.sort (.succ (.param nm))` yields a level with `getOffset = 2 ^ 63`! -/
theorem obstruct_exprInstLparams_offset_ceiling :
    ∃ (nm : LkName) (u : LkLevel),
      u.getOffset < 2 ^ 63 ∧
      ¬ (((LkLevel.succ (.param nm)).substParams [nm] [u]).getOffset < 2 ^ 63) := by
  have hEx : ∃ u : LkLevel, u.getOffset = 2 ^ 63 - 1 :=
    ⟨mkSuccChainS (2 ^ 63 - 1), getOffset_mkSuccChainS _⟩
  obtain ⟨u, h⟩ := hEx
  refine ⟨.num .anonymous 0, u, by omega, ?_⟩
  have hsub : (LkLevel.succ (.param (.num .anonymous 0))).substParams [.num .anonymous 0] [u] =
      .succ u := by
    simp [LkLevel.substParams, LkLevel.structHasParam, lkLookupParam]
  rw [hsub]; simp [LkLevel.getOffset, h]

/-- **Candid `0`-Hypothesis (`isForall = false`) Sharpness Obstruction 5
(`obstruct_mkAppSlice_appNumArgs_ceiling`):**
`SfAssemblyHeapWf`'s fixed `lkExprAppNumArgs e < 2 ^ 61` ceiling is NOT closed under
`lk_tc_mk_app_slice` / `lk_apply_rev_args`: appending 1 argument via `lkMkAppSpine` to
`mkAppChainS (2 ^ 61 - 1)` breaks `< 2 ^ 61`! -/
theorem obstruct_mkAppSlice_appNumArgs_ceiling :
    ∃ fnE : LkExpr,
      lkExprAppNumArgs fnE < 2 ^ 61 ∧
      ¬ (lkExprAppNumArgs (lkMkAppSpine fnE [.sort .zero]) < 2 ^ 61) := by
  have hEx : ∃ fnE : LkExpr, lkExprAppNumArgs fnE = 2 ^ 61 - 1 :=
    ⟨mkAppChainS (2 ^ 61 - 1), lkExprAppNumArgs_mkAppChainS _⟩
  obtain ⟨fnE, h⟩ := hEx
  exact ⟨fnE, by omega, by simp [lkMkAppSpine, lkExprAppNumArgs, h]⟩

end

-- Compile-time `isForall = false` check on ALL FIVE new sharpness obstructions!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [``obstruct_isBoolTrue_untyped_us, ``obstruct_inc_freshOwned_parent_rc1,
      ``obstruct_levelMkSucc_size_ceiling, ``obstruct_exprInstLparams_offset_ceiling,
      ``obstruct_mkAppSlice_appNumArgs_ceiling] do
    let some info := env.find? nm | throwError "missing {nm}"
    if info.type.isForall then
      throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfRemExtKillAllExtraEnv
#assert_std3 sfRemExtKillTcExtEnv
#assert_std3 sfRemExtKillTcEnv
#assert_std3 sfRemExtKillCompiled_envSub_ext
#assert_std3 sfRemExtKill_allTargets_mem_lkSfFullMod
#assert_std3 SfRemExtKillWhnfRemExt
#assert_std3 SfRemExtKillWhnfRemExt.to_sfZeroAlgWhnfRemExt
#assert_std3 SfRemExtKillStructRemExt
#assert_std3 SfRemExtKillStructRemExt.to_sfAssemblyStructAlgExt
#assert_std3 SfRemExtKillInferRemExt
#assert_std3 SfRemExtKillInferRemExt.to_sfAssemblyInferAlgExt
#assert_std3 SfRemExtKillRemExt
#assert_std3 SfRemExtKillRemExt.to_sfZeroAlgRemExt
#assert_std3 sfRemExtKill_lkTcFullWithLive_sound
#assert_std3 sfRemExtKill_sfD3_lowerCicBundle
#assert_std3 sfRemExtKill_litMkNat_core_ok
#assert_std3 sfRemExtKill_exprMkLit_core_ok
#assert_std3 sfRemExtKill_exprMkConst_core_ok
#assert_std3 sfRemExtKill_exprMkApp_core_ok
#assert_std3 sfRemExtKill_levelMkSucc_core_ok
#assert_std3 sfRemExtKill_exprMkSort_core_ok
#assert_std3 sfRemExtKill_applyRevArgs_core_ok
#assert_std3 sfRemExtKill_tcDeltaLowerOpsCastH_bot
#assert_std3 sfRemExtKill_allClosed_bot
#assert_std3 obstruct_isBoolTrue_untyped_us
#assert_std3 obstruct_inc_freshOwned_parent_rc1
#assert_std3 obstruct_levelMkSucc_size_ceiling
#assert_std3 obstruct_exprInstLparams_offset_ceiling
#assert_std3 obstruct_mkAppSlice_appNumArgs_ceiling

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillSnap
