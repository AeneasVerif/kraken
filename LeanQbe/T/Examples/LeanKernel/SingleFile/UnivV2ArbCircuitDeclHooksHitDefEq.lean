/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksAccel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatFileDefEqHit
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeEnvBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3a
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3b
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3c
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart4
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqInfer
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqOps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqSteps
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arbitrary-Circuit Live Kissat `lk_sf_v2_check_decl_hooks` — Shard 10a:
  Live-Kissat Literal-vs-Call DefEq Core & Fallbacks
    (`SingleFile/UnivV2ArbCircuitDeclHooksHitDefEq`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `XPost := False`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Proves the live-Kissat literal-vs-call DefEq core and fallback helpers feeding Call 5
(`UnivV2LiveKissatFileCall5`) on `akfThmDecl` for **ARBITRARY `claimRet : Nat`**
at **UNRESTRICTED `kf`** (including `kf = 128`) with **ZERO `hToCic`, ZERO `hHitToDyn`, ZERO
`hPrfTy`**:
1. Pure CIC congruence (`kfh_tr_det`, `akf_defEq_valTy_thmType_of_litCall`) and DefEq fallback
   helpers (`akf_etaExp_nonRec_ok`, `akf_etaStruct_nonCtor_ok`,
   `akf_unitLike_valTy_false_ok`).
2. **`akf_isDefEq_lit_call_liveHit_ok`**: real compiled `lean__tc_is_def_eq(rt, tc, claimRet,
   kfUnsatCallExpr)` dispatching LIVE Kissat Mode-V `bv_solve_bytes_buf` HIT (via
   `akf_unfoldDef_call_liveHit_ok` + MR 218 `v2KissatToCic_of_trEnvCastB_pins_ctorProof`)
   AND clean 5-λ beta-reduction on MISS (`akf_whnfCore_evalNbBeta_ok`), preserving `AkfTcInv`!
-/

set_option autoImplicit false
set_option framecalc.check true

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2ArbCircuitDeclHooksHitDefEq leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksHitDefEq

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.Native.NatBytes
open LeanQbe.T.Std.Alloc.Spec
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Core.ProofsCoreAlgReplace (lkExprAppNumArgs)
open Env.Spec Env.ProofsWhnf
open Spec Spec.Model Spec.TcEnvMetaCastCore
open TypeChecker.Spec TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq TypeChecker.State
  TypeChecker.Engine
open TypeChecker.EngineProofs (lkTypeCheckerMem)
open TypeChecker.EngineWpCore (leanTcIsDefEqSpec lkTcWhnfSpec leanTcWhnfSpec cWrapExpE
  mAdoptTcOptRes mTcRt)
open TypeChecker.EngineWpCore2 (lkTcCoreRecFns leanTcIsDefEqUnitLikeSpec)
open TypeChecker.EngineWpDefEq (mTcUnfoldWhnfCore leanTcTryEtaExpansionCoreSpec
  leanTcTryEtaExpFallback leanTcEtaExpandIotaReduceRecSpec leanTcTryEtaStructCoreSpec)
open TypeChecker.EngineWpDefEq2
  (leanTcDeltaStepQuick leanTcLazyDeltaReductionStepSpec leanTcLazyDeltaLoop
   leanTcLazyDeltaReductionSpec leanTcIsUnitLikeSpec leanTcUnitPiLoop leanTcUnitAfterPi
   leanTcUnitClean)
open TypeChecker.EngineWpDefEq3 (lkTcDefEqExtFns leanTcIsDefEqCoreSpec leanTcDefEqCoreAfterBool)
open TypeChecker.EngineWpFullRec
  (lkTcFullRecMod lkTcFullRecExterns lkTcFullRecEnv lkTcFullRecBelow_iff lkTcFullStepPrev
   lkTcFullRecEnv_core_intro lkTcFullRecEnv_defEqExt_intro
   lkTcFullRecMod_mem_core lkTcFullRecMod_mem_defEqExt lkTcFullRecMod_mem_whnfRem)
open TypeChecker.EngineWpWhnf (lkTcWhnfRemFns)
open TypeChecker.EngineWpState (SpecMono lkTcU64VecFreeSpec)
open Kernel Wp Wp2 FullWpCanon FullWpL2Api NativeBinWp NativeBinMulti KissatWitness
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp (UnivModeVBlob Bag)
open UnivDecodeHelpersWp7 (PinEntryTuple)
open UnivAddDeclOwned (LkEnvProbeWf)
open UnivTcCicUnifiedWpBase (SfUnifiedTcCfg)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull BufTok bufA bufF heapReach_mono_root)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcDefEqDeltaWpBase (liveExprIn_liveObjAtH liveExprIn_lkObjTagSpec
  liveCtor_ctorGetSpec lkExprTag)
open UnivTcTotalTermBase (SfTcMemSafeCfg MsStep msStep_refl msStep_of_heapExt msStep_weaken_add1
  RcReachMs lkExprGetAppFn liveExprIn_msStep liveExprIn_ne_zero LiveLctxChainMemSafe)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv sfAssemblyCore_whnfRecCompiledSpecs
  sfAssemblyCore_extraCompiledSpecs)
open UnivTcFullCicBase (TcCastMeta)
open UnivTcFullCicCastEnv (TrEnvCastB)
open UnivMetaIndPreserveWitness (vNameUInt64W)
open UnivMetaIndPreserveWitnessHelpers (lkEqIndValW)
open UnivMpzBoundLeBase
open UnivMpzBoundLeReach
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm)
open UnivMpzBoundLePart3a (msReach_getAppFn_ok msReach_getAppNumArgs_ok)
open UnivMpzBoundLePart3b (msReach_isDelta_spec)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2Layer1bGlue (sfMpzBoundLe_lift_clean_externs_Γ1b)
open UnivV2PinDynSem UnivV2PinDynKissat UnivV2KissatSoundCb
open UnivV2KissatSoundCbExec (lkEnvCovPinsCacheSound)
open UnivV2LiveKissatHitDefEqBase
  (khd_extInv_mono khd_extInv_framed khd_msStep_mask_trans khd_msStep_mask_trans_add1 khd_rdErr)
open UnivV2LiveKissatHitDefEqOps (khd_envFind_ok)
open UnivV2LiveKissatHitDefEqInfer (khds_tcStPool khds_tcStRt khds_recExit_inv khds_decObj_inv)
open UnivV2LiveKissatHitDefEqSteps (khd_reduceNatNone_ok)
open UnivV2LiveKissatFileBase (KfEqEnvOk kfEvApp1)
open UnivV2LiveKissatFileOps (kf_dec1_ok kf_dec1N_ok)
open UnivV2LiveKissatFileTcDefEq (kf_rcReachMs_step kf_dataHasFVar_const kf_dataHasFVar_lit
  kf_dataHasFVar_app kf_hasFVar_zero_ok kf_isBoolTrue_nonConst_zero_ok)
open UnivV2LiveKissatFileAccelKf (kf_msReach_envPin_mono)
open UnivV2LiveKissatFileDefEqHit (kfh_tr_det)
open UnivV2ArbCircuitKissatPin
open UnivV2ArbCircuitKissatBase
open UnivV2ArbCircuitDeclHooksBase
open UnivV2ArbCircuitDeclHooksCache
open UnivV2ArbCircuitDeclHooksOps
open UnivV2ArbCircuitDeclHooksTcCore
open UnivV2ArbCircuitDeclHooksTcCheck
open UnivV2ArbCircuitDeclHooksTcDefEq
open UnivV2ArbCircuitDeclHooksTcApps
open UnivV2ArbCircuitDeclHooksHitCore
open UnivV2ArbCircuitDeclHooksAccel
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

local macro "mfn" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

local macro "mext" : tactic =>
  `(tactic| (dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mfn))

/-! ## 0. Pure CIC Congruence & Fallback Leaf Helpers (`eta`, `struct`, `unitLike`) -/

public theorem akf_defEq_valTy_thmType_of_litCall
    {progNat fuelNat workCap stubRet : Nat}
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv} {claimRet : Nat}
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hPass : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet))
    (hRecs : V2ArbKissatPinnedEnvRecsOk progNat fuelNat workCap stubRet bud env)
    (hEqOk : KfEqEnvOk bud lkenv)
    (hArg : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (trNatLit claimRet) (akfCallVExpr progNat fuelNat workCap) (.const vNameNat [])) :
    IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (akfValTyV claimRet) (akfThmTypeV progNat fuelNat workCap claimRet) (.sort .zero) := by
  have _ := hPass
  obtain ⟨⟨nEq, vcEq_ty⟩, hEqC, _, huvEq, htrEq⟩ := hTr.consts_tr _ _ hEqOk.1
  simp only [lkEqIndValW, LkConstInfo.toConstantVal, List.length_cons,
    List.length_nil] at huvEq; subst huvEq
  have hEqTyEq : vcEq_ty = .forallE (.sort (.param 0))
      (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) := by
    dsimp only [lkEqIndValW, LkConstInfo.toConstantVal] at htrEq
    cases htrEq with | forallE h1 h2 =>
      cases h1 with | @sort _ _ u' hu1 =>
        have hu1' : u' = .param 0 := by
          simpa [lkLevelToVLevel, lkLookupParamIdx, lkStrName1] using hu1.symm
        subst hu1'
        cases h2 with | forallE h3 h4 =>
          cases h3 with | bvar hb3 =>
            simp [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar] at hb3; subst hb3
            cases h4 with | forallE h5 h6 =>
              cases h5 with | bvar hb5 =>
                simp [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar] at hb5; subst hb5
                cases h6 with | sort hu6 => cases hu6; rfl
  have hEq1Ty : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (.const vNameEq [.succ .zero])
      (.forallE (.sort (.succ .zero))
        (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) := by
    have h0 : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
        (.const vNameEq [.succ .zero]) (vcEq_ty.instL [.succ .zero]) :=
      .constDF hEqC rfl rfl (fun l hl => by simp at hl; subst hl; trivial)
        (fun l hl => by simp at hl; subst hl; trivial)
        (VLevel.listEquiv_refl [.succ .zero]) hEqOk.2.2.1
    rw [hEqTyEq] at h0; simpa [VExpr.instL, VLevel.inst] using h0
  have hNatTy : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (.const vNameNat []) (.sort (.succ .zero)) := by
    have h0 : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
        (.const vNameNat []) ((VExpr.sort (.succ .zero)).instL []) :=
      .constDF hRecs.2.1.1 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
        (VLevel.listEquiv_refl []) hRecs.2.1.2.2.2.2.2.2.1
    simpa [VExpr.instL, VLevel.inst] using h0
  have hClaimTy : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (trNatLit claimRet) (.const vNameNat []) := hArg.trans (.symm hArg)
  have h1 := IsDefEqCastB.appDF hEq1Ty hNatTy
  have h2 := IsDefEqCastB.appDF (by simpa [VExpr.inst, VExpr.liftN] using h1) hArg
  have h3 := IsDefEqCastB.appDF (by simpa [VExpr.inst, VExpr.liftN] using h2) hClaimTy
  simpa [akfValTyV, akfThmTypeV, VExpr.apps, VExpr.inst, VExpr.liftN] using h3

private theorem kfh_const_hasType {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {c : VName} {ci : VConstant} {ls : List VLevel}
    (hc : env.constants c = some ci) (hl : ls.length = ci.uvars)
    (hw : ∀ l ∈ ls, l.WF 0) (hok : bud.okConst c (ls.map (VLevel.eval (fun _ => 0)))) :
    HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] (.const c ls) (ci.type.instL ls) :=
  .constDF hc hl hl hw hw (VLevel.listEquiv_refl ls) hok

private theorem kfh_trNatLit_nat_ty {progNat fuelNat workCap stubRet : Nat}
    {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hRecs : V2ArbKissatPinnedEnvRecsOk progNat fuelNat workCap stubRet bud env) :
    ∀ k : Nat, HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (trNatLit k) (.const vNameNat [])
  | 0 => kfh_const_hasType (ls := []) hRecs.2.1.2.1 rfl (fun _ h => nomatch h)
      hRecs.2.1.2.2.2.2.2.2.2.1
  | k + 1 => .appDF (kfh_const_hasType (ls := []) hRecs.2.1.2.2.1 rfl (fun _ h => nomatch h)
      hRecs.2.1.2.2.2.2.2.2.2.2.1) (kfh_trNatLit_nat_ty hRecs k)

private theorem kfh_trNatLit_u64_ty {progNat fuelNat workCap stubRet : Nat}
    {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hRecs : V2ArbKissatPinnedEnvRecsOk progNat fuelNat workCap stubRet bud env) (n : Nat) :
    HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (trNatLit n) (.const vNameUInt64W []) :=
  .defeq (u := .succ .zero) (by decide) (akf_nat_u64_defEq hRecs) (kfh_trNatLit_nat_ty hRecs n)

/-- `lean__tc_try_eta_expansion_core` (depth `2`) on non-lambda `t` and any `s` whose app-head is
either `.lit` (tag `9 ≠ 4`) or `.const sNm us` (not `.recInfo`) — returns `(true, false, 0#32)`
with `m' = m` (or `(false, false, ec)` preserving `SfTcMemSafeInvAtMemReachEx`)! -/
public theorem akf_etaExp_nonRec_ok
    {progNat fuelNat workCap bud env oc lkenv Γext Ψ cfgMs rawBase extInv H R A F d kf t tE s sE m}
    {Q : Post [.bool, .bool, i32]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    (ht : LiveExprIn H t tE) (htNL : BitVec.ofNat 32 (lkExprTag tE) ≠ 6#32)
    (hs : LiveExprIn H s sE) (hRs : RcReachMs cfgMs.R_env R H s)
    (hsCase : (∃ l, sE = .lit l) ∨
      (∃ sNm us, lkExprGetAppFn sE = .const sNm us ∧
        ∀ cinfo, cfgMs.lkenv.find? sNm = some cinfo → ∀ rv, cinfo ≠ .recInfo rv))
    (hQ : ∀ ok eq ec H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m') →
      (ok = true → eq = false ∧ AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase
        extInv H' R A F d kf m') →
      Q (ok, eq, ec, ()) m') :
    lkTcFullRecEnv Γext 2 "lean__tc_try_eta_expansion_core" [i64, i64, i64, i64]
      [.bool, .bool, i32] (cfgMs.rt, cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hEnvOps := UnivMpzBoundLePart4.sfMpzBoundLe_envOps_compiled_rawExt cfgMs rawBase extInv Ψ
  have hInv := akf_inv_to_ms hm
  have hLiftP : ∀ {n : Nat} {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext n ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {_ ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnEta : lean__tc_try_eta_expansion_core ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mfn
  have hFnIota : lean__tc_eta_expand_iota_reduce_recursor ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mfn
  refine lkTcFullRecEnv_defEqExt_intro hFnEta ?_
  change leanTcTryEtaExpansionCoreSpec (lkTcFullStepPrev Γext 1) (cfgMs.rt, cfgMs.tc, t, s, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [leanTcTryEtaExpansionCoreSpec]
  have hTagT := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide)
    (by decide)
    (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
      (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = BitVec.ofNat 32 (lkExprTag tE) ∧ m' = m)
        (msReach_to_liveHeapInv hInv) ht ⟨rfl, rfl⟩))
  refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTagT, ?_⟩
  rintro ⟨_, ⟨⟩⟩ m0 ⟨rfl, hm0⟩; subst m0; rw [ite_eq_right htNL]
  dsimp only [leanTcTryEtaExpFallback]
  let Qi : Post [.bool, .bool, i64, i32] := fun (ok, hv, _, ec, ()) m1 => ∃ H1,
    MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) ∧
    (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R A F d kf m1) ∧
    (ok = true → hv = false ∧ AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv
      H1 R A F d kf m1)
  refine ⟨Qi, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_defEqExt hFnIota),
    (lkTcFullRecBelow_iff Γext 2 _ _ _ _ _ _ _).mpr ⟨1, by omega,
      lkTcFullRecEnv_defEqExt_intro hFnIota ?_⟩⟩, ?_⟩
  · change leanTcEtaExpandIotaReduceRecSpec (lkTcFullStepPrev Γext 0) (cfgMs.rt, cfgMs.tc, s, ()) m
      Qi (fun _ _ _ _ => False)
    dsimp only [leanTcEtaExpandIotaReduceRecSpec]
    obtain ⟨Rst, _, hmSt, _⟩ := khds_tcStPool hInv
    refine ⟨cfgMs.st, Rst, hmSt, ?_⟩
    dsimp only [TypeChecker.EngineWpCore.collectAppArgsSpec]
    rcases hsCase with ⟨l, rfl⟩ | ⟨sNm, us, hfnS, hNotRec⟩
    · -- `sE = .lit l`: `nargs = 0`, `tag = 9 ≠ 4` → immediate `(true, false, 0, 0)`!
      have hNum := hLiftExt (ex := Extern.mk "lk_expr_get_app_num_args" [i64] [i64]) (by mext)
        (by decide) (by decide)
        (msReach_getAppNumArgs_ok (Q := fun (n, ()) m' => m' = m ∧ n = 0#64) hInv hs
          fun n hn _ _ _ => ⟨rfl, BitVec.eq_of_toNat_eq (by simpa [lkExprAppNumArgs] using hn)⟩)
      refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_get_app_num_args" [i64] [i64]) (by mext) hNum, ?_⟩
      rintro ⟨_, ⟨⟩⟩ m1 ⟨hm1, rfl⟩; subst m1
      rw [ite_eq_left rfl, ite_eq_right (liveExprIn_ne_zero hs)]
      have hTagS := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide)
        (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
          (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 9#32 ∧ m' = m)
            (msReach_to_liveHeapInv hInv) hs ⟨rfl, rfl⟩))
      refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTagS, ?_⟩
      rintro ⟨_, ⟨⟩⟩ m1a ⟨rfl, hm1a⟩; subst m1a; rw [ite_eq_left (by decide)]
      exact ⟨fun () m' => m' = m, hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] [])
        (by mext) (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
          (by decide) (by decide) (sfMpzBoundLe_lift_asm
            (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFree _ _ _ _
            (by dsimp only [lkTcU64VecFreeSpec]; rw [ite_eq_left rfl]))),
        fun () m' hm' => hm' ▸ ⟨H, msStep_refl _ _ _, (fun h => by cases h),
          fun _ => ⟨rfl, hm⟩⟩⟩
    · have hNum := hLiftExt (ex := Extern.mk "lk_expr_get_app_num_args" [i64] [i64]) (by mext)
        (by decide) (by decide)
        (msReach_getAppNumArgs_ok (Q := fun (n, ()) m' => m' = m ∧ n.toNat = lkExprAppNumArgs sE)
          hInv hs fun _ hn _ _ _ => ⟨rfl, hn⟩)
      refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_get_app_num_args" [i64] [i64]) (by mext) hNum, ?_⟩
      rintro ⟨n, ⟨⟩⟩ m1 ⟨hm1, hnEq⟩; subst m1
      have hCheckHead : ∀ {data capB ptrs mA} {elseK : BitVec 64 → Mem 64 → Prop}
          (htok : BufTok A data capB ptrs)
          (hIA : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R
            (bufA A data capB) (bufF data capB ptrs F) d kf mA)
          {fRaw : BitVec 64}, LiveExprIn H fRaw (.const sNm us) →
          if fRaw = 0#64 then
            TypeChecker.EngineWpCore.mTcFailOom (lkTcFullStepPrev Γext 0) cfgMs.tc
              (fun ec => TypeChecker.EngineWpCore.cCall0 (lkTcFullStepPrev Γext 0)
                "lk_tc_u64_vec_free" [i64, i64] (cfgMs.rt, data, ())
                (fun m' => Qi (false, false, 0#64, ec, ()) m')) mA
          else TypeChecker.EngineWpCore.cTag (lkTcFullStepPrev Γext 0) fRaw (fun ft m2 =>
            if ft ≠ 4#32 then
              TypeChecker.EngineWpCore.cCall0 (lkTcFullStepPrev Γext 0) "lk_tc_u64_vec_free"
                [i64, i64] (cfgMs.rt, data, ()) (fun m' => Qi (true, false, 0#64, 0#32, ()) m') m2
            else TypeChecker.EngineWpCore.cGet (lkTcFullStepPrev Γext 0) fRaw 0#32 (fun fnm =>
              TypeChecker.EngineWpDefEq.mTcFindCinfo (lkTcFullStepPrev Γext 0) cfgMs.tc fnm
                (fun ci m3 =>
                  if ci = 0#64 then
                    TypeChecker.EngineWpCore.mTcFail (lkTcFullStepPrev Γext 0) cfgMs.tc 1#32 s 0#64
                      fnm (fun ec => TypeChecker.EngineWpCore.cCall0 (lkTcFullStepPrev Γext 0)
                        "lk_tc_u64_vec_free" [i64, i64] (cfgMs.rt, data, ())
                        (fun m' => Qi (false, false, 0#64, ec, ()) m')) m3
                  else TypeChecker.EngineWpCore.cCall1 (lkTcFullStepPrev Γext 0)
                    "lk_cinfo_is_rec" [i64] i32 (ci, ()) (fun isR m4 =>
                      if isR = 0#32 then
                        TypeChecker.EngineWpCore.cCall0 (lkTcFullStepPrev Γext 0)
                          "lk_tc_u64_vec_free" [i64, i64] (cfgMs.rt, data, ())
                          (fun m' => Qi (true, false, 0#64, 0#32, ()) m') m4
                      else elseK ci m4) m3)) m2) mA := by
        intro data capB ptrs mA elseK htok hIA fRaw hfRaw
        have hInvA := akf_inv_to_ms hIA
        rw [ite_eq_right (liveExprIn_ne_zero hfRaw)]
        have hTagF := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide)
          (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
            (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 4#32 ∧ m' = mA)
              (msReach_to_liveHeapInv hInvA) hfRaw ⟨rfl, rfl⟩))
        refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTagF, ?_⟩
        rintro ⟨_, ⟨⟩⟩ m2 ⟨rfl, hm2⟩; subst m2; rw [ite_eq_right (by decide)]
        rcases hfRaw with ⟨nmP, _, hcF, hnm, _⟩
        have hGet0 := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext)
          (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
            (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = nmP ∧ m' = mA)
              (msReach_to_liveHeapInv hInvA) hcF (i := 0) (by simp) (by decide) ⟨rfl, rfl⟩))
        refine ⟨_, hLiftP (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext) hGet0, ?_⟩
        rintro ⟨nmP', ⟨⟩⟩ m2a ⟨hnmEq, hm2a⟩; change nmP' = nmP at hnmEq; subst nmP'; subst m2a
        have hEnvCells : ∃ R1 R2 R3 R4, (cell64 cfgMs.tc cfgMs.st ⋆ R1) mA ∧
            (cell64 (cfgMs.st + 16#64) cfgMs.envP ⋆ R2) mA ∧ (cell64 cfgMs.st cfgMs.rt ⋆ R3) mA ∧
            (cell64 (cfgMs.st + 8#64) cfgMs.pool ⋆ R4) mA ∧ cfgMs.envP ≠ 0#64 := by
          rcases hInvA with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmEnv, _, _, _, _,
            _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
          unfold msTcFixedMem lkTypeCheckerMem at hmem
          exact ⟨_, _, _, _, by fperm hmem, by fperm hmem, by fperm hmem, by fperm hmem,
            hmEnv.1.1.1⟩
        obtain ⟨Re1, Re2, Re3, Re4, hme1, hme2, hme3, hme4, henvNe0⟩ := hEnvCells
        refine ⟨cfgMs.st, Re1, hme1, cfgMs.envP, Re2, hme2, ?_⟩; dsimp only
        rw [ite_eq_right henvNe0]
        refine ⟨cfgMs.rt, Re3, hme3, cfgMs.pool, Re4, hme4, ?_⟩
        refine ⟨_, hLiftP (ex := Extern.mk "lk_env_find_rt" [i64, i64, i64, i64] [i64]) (by mext)
          (hLiftExt (ex := Extern.mk "lk_env_find_rt" [i64, i64, i64, i64] [i64]) (by mext)
            (by decide) (by decide) (khd_envFind_ok hInvA ⟨Re2, hme2⟩ hnm fun ci hci => ?_)),
          fun _ _ hp => hp⟩
        dsimp only
        by_cases hci0 : ci = 0#64
        · rw [ite_eq_left hci0]; dsimp only [TypeChecker.EngineWpCore.mTcFail]
          refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] []) (by mext)
            (hLiftExt (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] []) (by mext)
              (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hLower.hSetErr _ _ _ _
                (msReach_setErr_spec (extInv := extInv) hInvA extMono (by decide)
                  (liveExprIn_liveObjAtH hs) (Or.inl rfl)
                  (by cases sNm with
                      | anonymous => exact Or.inr (Or.inl (by rw [hnm]; decide))
                      | str _ _ =>
                        rcases hnm with ⟨_, _, hc, _⟩
                        exact hc.2.2.elim (fun ⟨o, ho, _⟩ => Or.inr (Or.inr ⟨o, ho⟩))
                          (fun ⟨_, hp, _⟩ => nomatch hp)
                      | num _ _ =>
                        rcases hnm with ⟨_, _, hc, _⟩
                        exact hc.2.2.elim (fun ⟨o, ho, _⟩ => Or.inr (Or.inr ⟨o, ho⟩))
                          (fun ⟨_, hp, _⟩ => nomatch hp))
                  fun H1 m1 hext hI1 => khd_rdErr hI1 fun ec =>
                    ⟨fun () m2 => SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R A F d kf m2,
                     hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
                       (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
                         (by decide) (by decide) (sfMpzBoundLe_lift_asm
                           (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFree _ _ _ _
                           (UnivMpzBoundLePart2.msReach_u64VecFree_spec_pub htok hI1 extFramed
                             fun _ hI2 => hI2))),
                     fun () m2 hI2 => ⟨H1, msStep_mask (msStep_of_heapExt hext),
                       fun _ => hI2, fun h => by cases h⟩⟩))), fun _ _ hp => hp⟩
        · rw [ite_eq_right hci0]
          obtain ⟨cinfo, hciL, _, _, hfind⟩ := hci hci0
          have hIsR := hLiftExt (ex := Extern.mk "lk_cinfo_is_rec" [i64] [i32]) (by mext)
            (by decide) (by decide) (hEnvOps.cinfoIsRec_ok ⟨H, hInvA, rfl⟩
              (UnivMpzBoundLePart4.liveCInfoIn_mask_iff.mpr hciL)
              (Q := fun (isr, ()) m' => m' = mA ∧ isr = 0#32) fun isr hisr =>
                ⟨rfl, Classical.byContradiction fun hne => by
                  have h := hisr hne; cases cinfo with
                  | recInfo rv => exact hNotRec (.recInfo rv) hfind rv rfl
                  | _ => simp at h⟩)
          refine ⟨_, hLiftP (ex := Extern.mk "lk_cinfo_is_rec" [i64] [i32]) (by mext) hIsR, ?_⟩
          rintro ⟨_, ⟨⟩⟩ m3 ⟨hm3, rfl⟩; subst m3; rw [ite_eq_left rfl]
          exact ⟨fun () m4 => AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv
            H R A F d kf m4,
            hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
              (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
                (by decide) (by decide) (akf_u64VecFree_ok extFramed htok hIA fun _ hI4 => hI4)),
            fun () m4 hI4 => ⟨H, msStep_refl _ _ _, (fun h => by cases h), fun _ => ⟨rfl, hI4⟩⟩⟩
      by_cases hn0 : n = 0#64
      · subst hn0; rw [ite_eq_left rfl]
        have hsC : sE = .const sNm us := by
          cases sE with
          | app _ _ => simp [lkExprAppNumArgs] at hnEq
          | _ => exact hfnS
        exact hCheckHead (data := 0#64) (capB := 0) (ptrs := []) (fun h => absurd rfl h)
          (by simpa [bufA, bufF] using hm) (hsC ▸ hs)
      · rw [ite_eq_right hn0]
        refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_u64_vec_alloc" [i64, i64, i64] [i64]) (by mext)
          (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_alloc" [i64, i64, i64] [i64]) (by mext)
            (by decide) (by decide) (akf_u64VecAlloc_ok hm hn0 fun raw m2 hAl => ?_)),
          fun _ _ hp => hp⟩
        rcases hAl with ⟨rfl, hI2⟩ | ⟨capB, old, hd0, holdL, hnLe, htok, hI2⟩
        · rw [ite_eq_left rfl, ite_eq_left rfl]
          exact akf_failOom_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
            hI2 fun _ m3 hI3 =>
              ⟨fun () m' => m' = m3,
                hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
                  (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
                    (by decide) (by decide) (sfMpzBoundLe_lift_asm
                      (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFree _ _ _ _
                      (by dsimp only [lkTcU64VecFreeSpec]; rw [ite_eq_left rfl]))),
                fun () m4 hm4 => hm4 ▸ ⟨H, msStep_refl _ _ _, fun _ => akf_inv_to_ms hI3,
                  fun h => by cases h⟩⟩
        · rw [ite_eq_right hd0]
          refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_u64_vec_fill_fwd" [i64, i64, i64] [i64])
            (by mext) (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_fill_fwd" [i64, i64, i64] [i64])
              (by mext) (by decide) (by decide)
              (akf_u64VecFill_exact_ok false hI2 hs hRs hd0 holdL hnEq hnLe
                fun hd ptrs m3 hpl hhd _ _ hI3 => ?_)), fun _ _ hp => hp⟩
          have htok' : BufTok A raw capB ptrs := fun h => by
            obtain ⟨h1, h2, h3, h4⟩ := htok h; exact ⟨h1, h2, by rw [hpl, ← holdL]; exact h3, h4⟩
          exact hCheckHead htok' hI3 (hfnS ▸ hhd)
  · rintro ⟨ok, hv, _, ec, ⟨⟩⟩ m1 ⟨H1, hMs1, hF1, hT1⟩
    cases ok
    · simp only [↓reduceIte]; exact hQ false false ec H1 m1 hMs1 hF1 (fun h => by cases h)
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨rfl, hI1⟩ := hT1 rfl; rw [ite_eq_right (by decide)]
      exact hQ true false 0#32 H1 m1 hMs1 (fun h => by cases h) fun _ => ⟨rfl, hI1⟩

/-- `lean__tc_try_eta_struct_core` (depth `1`) on ANY `s` whose app-head is either `.lit` or
`.const sNm us` (not `.ctorInfo`), preserving `AkfTcInv` on `ok = true`! -/
public theorem akf_etaStruct_nonCtor_ok
    {progNat fuelNat workCap bud env oc lkenv Γext Ψ cfgMs rawBase extInv H R A F d kf t s sE m}
    {Q : Post [.bool, .bool, i32]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    (hs : LiveExprIn H s sE) (hRs : RcReachMs cfgMs.R_env R H s)
    (hsCase : (∃ l, sE = .lit l) ∨
      (∃ sNm us, lkExprGetAppFn sE = .const sNm us ∧
        ∀ cinfo, cfgMs.lkenv.find? sNm = some cinfo → ∀ cv, cinfo ≠ .ctorInfo cv))
    (hQ : ∀ ok eq ec H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m') →
      (ok = true → eq = false ∧ AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase
        extInv H' R A F d kf m') →
      Q (ok, eq, ec, ()) m') :
    lkTcFullRecEnv Γext 1 "lean__tc_try_eta_struct_core" [i64, i64, i64, i64]
      [.bool, .bool, i32] (cfgMs.rt, cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hEnvOps := UnivMpzBoundLePart4.sfMpzBoundLe_envOps_compiled_rawExt cfgMs rawBase extInv Ψ
  have hInv := akf_inv_to_ms hm
  have hLiftP0 : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext 0 ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnES : lean__tc_try_eta_struct_core ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mfn
  refine lkTcFullRecEnv_defEqExt_intro hFnES ?_
  change leanTcTryEtaStructCoreSpec (lkTcFullStepPrev Γext 0) (cfgMs.rt, cfgMs.tc, t, s, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [leanTcTryEtaStructCoreSpec]
  have hGf := hLiftExt (ex := Extern.mk "lk_expr_get_app_fn" [i64] [i64]) (by mext) (by decide)
    (by decide) (msReach_getAppFn_ok
      (Q := fun (f, ()) m' => m' = m ∧ LiveExprIn H f (lkExprGetAppFn sE))
      hInv hs hRs fun _ _ hf => ⟨rfl, hf⟩)
  refine ⟨_, hLiftP0 (ex := Extern.mk "lk_expr_get_app_fn" [i64] [i64]) (by mext) hGf, ?_⟩
  rintro ⟨sf, ⟨⟩⟩ m0 ⟨hm0, hsfL⟩; subst m0
  rcases hsCase with ⟨l, rfl⟩ | ⟨sNm, us, hfnS, hNotCtor⟩
  · have hTag := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide)
      (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
        (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 9#32 ∧ m' = m)
          (msReach_to_liveHeapInv hInv) hsfL ⟨rfl, rfl⟩))
    refine ⟨_, hLiftP0 (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTag, ?_⟩
    rintro ⟨_, ⟨⟩⟩ m0a ⟨rfl, hm0a⟩; subst m0a; rw [ite_eq_left (by decide)]
    exact hQ true false 0#32 H m (msStep_refl _ _ _) (fun h => by cases h) fun _ => ⟨rfl, hm⟩
  · rw [hfnS] at hsfL
    have hTag := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide)
      (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
        (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 4#32 ∧ m' = m)
          (msReach_to_liveHeapInv hInv) hsfL ⟨rfl, rfl⟩))
    refine ⟨_, hLiftP0 (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTag, ?_⟩
    rintro ⟨_, ⟨⟩⟩ m0a ⟨rfl, hm0a⟩; subst m0a; rw [ite_eq_right (by decide)]
    obtain ⟨Rst, _, hmSt, _⟩ := khds_tcStPool hInv
    refine ⟨cfgMs.st, Rst, hmSt, ?_⟩
    rcases hsfL with ⟨nmP, _, hcS, hnm, _⟩
    have hGet0 := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext) (by decide)
      (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
        (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = nmP ∧ m' = m)
          (msReach_to_liveHeapInv hInv) hcS (i := 0) (by simp) (by decide) ⟨rfl, rfl⟩))
    refine ⟨_, hLiftP0 (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext) hGet0, ?_⟩
    rintro ⟨nmP', ⟨⟩⟩ m0b ⟨hnmEq, hm0b⟩; dsimp only at hnmEq; subst nmP'; subst m0b
    have hEnvCells : ∃ R1 R2 R3 R4, (cell64 cfgMs.tc cfgMs.st ⋆ R1) m ∧
        (cell64 (cfgMs.st + 16#64) cfgMs.envP ⋆ R2) m ∧ (cell64 cfgMs.st cfgMs.rt ⋆ R3) m ∧
        (cell64 (cfgMs.st + 8#64) cfgMs.pool ⋆ R4) m ∧ cfgMs.envP ≠ 0#64 := by
      rcases hInv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmEnv, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
      unfold msTcFixedMem lkTypeCheckerMem at hmem
      exact ⟨_, _, _, _, by fperm hmem, by fperm hmem, by fperm hmem, by fperm hmem, hmEnv.1.1.1⟩
    obtain ⟨Re1, Re2, Re3, Re4, hme1, hme2, hme3, hme4, henvNe0⟩ := hEnvCells
    refine ⟨cfgMs.st, Re1, hme1, cfgMs.envP, Re2, hme2, ?_⟩; dsimp only; rw [ite_eq_right henvNe0]
    refine ⟨cfgMs.rt, Re3, hme3, cfgMs.pool, Re4, hme4, ?_⟩
    refine ⟨_, hLiftP0 (ex := Extern.mk "lk_env_find_rt" [i64, i64, i64, i64] [i64]) (by mext)
      (hLiftExt (ex := Extern.mk "lk_env_find_rt" [i64, i64, i64, i64] [i64]) (by mext) (by decide)
        (by decide) (khd_envFind_ok hInv ⟨Re2, hme2⟩ hnm fun ci hci => ?_)), fun _ _ hp => hp⟩
    dsimp only
    by_cases hci0 : ci = 0#64
    · rw [ite_eq_left hci0]; dsimp only [TypeChecker.EngineWpCore.mTcFail]
      refine ⟨_, hLiftP0 (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] []) (by mext)
        (hLiftExt (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] []) (by mext)
          (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hLower.hSetErr _ _ _ _
            (msReach_setErr_spec (extInv := extInv) hInv extMono (by decide)
              (liveExprIn_liveObjAtH hs) (Or.inl rfl)
              (by cases sNm with
                  | anonymous => exact Or.inr (Or.inl (by rw [hnm]; decide))
                  | str _ _ =>
                    rcases hnm with ⟨_, _, hc, _⟩
                    exact hc.2.2.elim (fun ⟨o, ho, _⟩ => Or.inr (Or.inr ⟨o, ho⟩))
                      (fun ⟨_, hp, _⟩ => nomatch hp)
                  | num _ _ =>
                    rcases hnm with ⟨_, _, hc, _⟩
                    exact hc.2.2.elim (fun ⟨o, ho, _⟩ => Or.inr (Or.inr ⟨o, ho⟩))
                      (fun ⟨_, hp, _⟩ => nomatch hp))
              fun H1 m1 hext hI1 => khd_rdErr hI1 fun ec =>
                hQ false false (if ec ≠ 0#32 then ec else 1#32) H1 m1
                  (msStep_mask (msStep_of_heapExt hext)) (fun _ => hI1) (fun h => by cases h)))),
        fun _ _ hp => hp⟩
    · rw [ite_eq_right hci0]
      obtain ⟨cinfo, hciL, _, _, hfind⟩ := hci hci0
      have hIsC := hLiftExt (ex := Extern.mk "lk_cinfo_is_ctor" [i64] [i32]) (by mext) (by decide)
        (by decide) (hEnvOps.cinfoIsCtor_ok ⟨H, hInv, rfl⟩
          (UnivMpzBoundLePart4.liveCInfoIn_mask_iff.mpr hciL)
          (Q := fun (isc, ()) m' => m' = m ∧ isc = 0#32) fun isc hisc =>
            ⟨rfl, Classical.byContradiction fun hne => by
              have h := hisc hne; cases cinfo with
              | ctorInfo cv => exact hNotCtor (.ctorInfo cv) hfind cv rfl
              | _ => simp at h⟩)
      refine ⟨_, hLiftP0 (ex := Extern.mk "lk_cinfo_is_ctor" [i64] [i32]) (by mext) hIsC, ?_⟩
      rintro ⟨_, ⟨⟩⟩ m2 ⟨hm2, rfl⟩; subst m2; rw [ite_eq_left rfl]
      exact hQ true false 0#32 H m (msStep_refl _ _ _) (fun h => by cases h) fun _ => ⟨rfl, hm⟩

/-- `lean__tc_is_def_eq_unit_like` (depth `8`) on `t = akfValTy n` (`infer(t) = Prop`,
`whnf(Prop) = Prop` easy tag `3 ≠ 4` → `false`), returning `(true, false, 0#32)` preserving
`AkfTcInv` (or `(false, false, ec)` preserving `SfTcMemSafeInvAtMemReachEx`)! -/
public theorem akf_unitLike_valTy_false_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv} {kB : Nat}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hkB3 : minFloor + 3 * stepCost ≤ kB) (hkBmax : kB ≤ maxB)
    {progNat fuelNat workCap stubRet bud env oc lkenv cfgMs rawBase extInv H R A F kf t n s m} {Q :
      Post [.bool, .bool, i32]}
    (hM0 : cfgMs.M = 0) (hLkenvEq : cfgMs.lkenv = lkenv)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet))
    (hEqEnv : KfEqEnvOk bud lkenv)
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F 0 kf m)
    (ht : LiveExprIn H t (akfValTy n)) (hRt : RcReachMs cfgMs.R_env R H t)
    (hQ : ∀ ok eq ec H' m', MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F 0 kf m') →
      (ok = true → eq = false ∧ AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase
        extInv H' R A F 0 kf m') → Q (ok, eq, ec, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    lkTcFullRecEnv (semAt Γ1b kB) 8 "lean__tc_is_def_eq_unit_like" [i64, i64, i64, i64]
      [.bool, .bool, i32] (cfgMs.rt, cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γext := semAt Γ1b kB
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex h1 h2 {xs m0 Q0} h =>
      sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe hkB3 hkBmax ex hex h1 h2 xs m0 Q0 _ _ h
  have hLiftP : ∀ {n : Nat} {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext n ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {_ ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnUL : lean__tc_is_def_eq_unit_like ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnInf : lk_tc_infer ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnInfLn : lean__tc_infer ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnCore : lean__tc_infer_type_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnWh : lk_tc_whnf ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnWhLn : lean__tc_whnf ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnIul : lean__tc_is_unit_like ∈ lkTcDefEqExtFns := by dsimp only [lkTcDefEqExtFns]; mfn
  -- `lk_tc_whnf` on `.sort .zero` (`Prop`, easy tag `3#32`) over `AkfTcInv`!
  have hWhProp : ∀ {H0 R0 m0 p},
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H0 R0 A F 0 kf m0 →
      LiveExprIn H0 p (.sort .zero) → ∀ {Qw : Post [i64]},
        (∀ raw H1 m1, MsStep cfgMs.R_env R0 (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1) →
          (raw = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R0 A F 0 kf m1) →
          (raw ≠ 0#64 → raw = p ∧ LiveExprIn H1 p (.sort .zero) ∧
            AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H1 (rcAdd1 R0 p)
              A F 0 kf m1) → Qw (raw, ()) m1) →
        lkTcFullRecEnv Γext 2 "lk_tc_whnf" [i64, i64] [i64] (cfgMs.tc, p, ()) m0 Qw
          (fun _ _ _ _ => False) := by
    intro H0 R0 m0 p hI0 hp Qw hQw
    refine lkTcFullRecEnv_core_intro hFnWh ?_
    change lkTcWhnfSpec (lkTcFullStepPrev Γext 1) (cfgMs.tc, p, ()) m0 Qw (fun _ _ _ _ => False)
    dsimp only [lkTcWhnfSpec, cWrapExpE, mTcRt]
    obtain ⟨R1, R2, hm1, hm2⟩ := khds_tcStRt (akf_inv_to_ms hI0)
    refine ⟨cfgMs.st, R1, hm1, cfgMs.rt, R2, hm2, ?_⟩
    let Qln : Post [.bool, i64, i32] := fun (ok, r, _, ()) m1 => ∃ H1,
      MsStep cfgMs.R_env R0 (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1) ∧
      (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R0 A F 0 kf m1) ∧
      (ok = true → r = p ∧ LiveExprIn H1 p (.sort .zero) ∧
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H1 (rcAdd1 R0 p) A F
          0 kf m1)
    refine ⟨Qln, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnWhLn),
      (lkTcFullRecBelow_iff Γext 2 _ _ _ _ _ _ _).mpr ⟨1, by omega,
        lkTcFullRecEnv_core_intro hFnWhLn ?_⟩⟩, ?_⟩
    · change leanTcWhnfSpec (lkTcFullStepPrev Γext 0) (cfgMs.rt, cfgMs.tc, p, ()) m0 Qln
        (fun _ _ _ _ => False)
      dsimp only [leanTcWhnfSpec]
      refine khd_rdErr (akf_inv_to_ms hI0) fun err0 => ?_
      by_cases he0 : err0 ≠ 0#32
      · rw [ite_eq_left he0]
        exact ⟨H0, msStep_refl _ _ _, fun _ => akf_inv_to_ms hI0, fun h => by cases h⟩
      · rw [ite_eq_right he0]
        have hTag := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide)
          (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
            (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 3#32 ∧ m' = m0)
              (msReach_to_liveHeapInv (akf_inv_to_ms hI0)) hp ⟨rfl, rfl⟩))
        refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTag, ?_⟩
        rintro ⟨_, ⟨⟩⟩ m0a ⟨rfl, hm0a⟩; subst hm0a; rw [ite_eq_left (by decide)]
        exact ⟨_, hLiftP (ex := Extern.mk "lk_inc" [i64] []) (by mext)
          (hLiftExt (ex := Extern.mk "lk_inc" [i64] []) (by mext) (by decide) (by decide)
            (akf_inc_expr_ok (extInv := extInv) extMono hI0 hp fun H1 m1 hMs1 hp1 hI1 =>
              ⟨H1, hMs1, (fun h => by cases h), fun _ => ⟨rfl, hp1, hI1⟩⟩)), fun _ _ hp => hp⟩
    · rintro ⟨ok, r, _, ⟨⟩⟩ m1 ⟨H1, hMs1, hF1, hT1⟩
      cases ok
      · simp only [↓reduceIte]
        exact UnivV2LiveKissatHitDefEqInfer.khds_ensureErr_inv
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) (hF1 rfl)
          fun m2 hI2 => hQw 0#64 H1 m2 hMs1 (fun _ => hI2) (fun h => absurd rfl h)
      · simp only [Bool.true_eq_false, ↓reduceIte]
        obtain ⟨hrEq, hp1, hI1⟩ := hT1 rfl; subst r
        exact kf_dec1_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
          (hQw p H1 m1 hMs1 (fun h => absurd h (liveExprIn_ne_zero hp1)) fun _ => ⟨rfl, hp1, hI1⟩)
  refine lkTcFullRecEnv_core_intro hFnUL ?_
  change leanTcIsDefEqUnitLikeSpec (lkTcFullStepPrev Γext 7) (cfgMs.rt, cfgMs.tc, t, s, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [leanTcIsDefEqUnitLikeSpec]
  -- Step 1: `lk_tc_infer(tc, t)` (depth 7) → `tt0` with `LiveExprIn H1 tt0 (.sort .zero)`
  let Qinf : Post [i64] := fun (raw, ()) m1 => ∃ H1,
    MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) ∧
    (raw = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R A F 0 kf m1) ∧
    (raw ≠ 0#64 → LiveExprIn H1 raw (.sort .zero) ∧
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H1 (rcAdd1 R raw) A F 0
        kf m1)
  refine ⟨Qinf, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnInf),
    (lkTcFullRecBelow_iff Γext 8 _ _ _ _ _ _ _).mpr ⟨7, by omega,
      lkTcFullRecEnv_core_intro hFnInf ?_⟩⟩, ?_⟩
  · change TypeChecker.EngineWpCore.lkTcInferSpec (lkTcFullStepPrev Γext 6) (cfgMs.tc, t, ()) m
      Qinf (fun _ _ _ _ => False)
    dsimp only [TypeChecker.EngineWpCore.lkTcInferSpec, cWrapExpE, mTcRt]
    obtain ⟨R1, R2, hm1, hm2⟩ := khds_tcStRt (akf_inv_to_ms hm)
    refine ⟨cfgMs.st, R1, hm1, cfgMs.rt, R2, hm2, ?_⟩
    let Qln : Post [.bool, i64, i32] := fun (ok, r, _, ()) m1 => ∃ H1,
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) ∧
      (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R A F 0 kf m1) ∧
      (ok = true → r ≠ 0#64 ∧ LiveExprIn H1 r (.sort .zero) ∧
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H1 (rcAdd1 R r) A F 0
          kf m1)
    refine ⟨Qln, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnInfLn),
      (lkTcFullRecBelow_iff Γext 7 _ _ _ _ _ _ _).mpr ⟨6, by omega,
        lkTcFullRecEnv_core_intro hFnInfLn ?_⟩⟩, ?_⟩
    · change TypeChecker.EngineWpCore.leanTcInferSpec (lkTcFullStepPrev Γext 5)
        (cfgMs.rt, cfgMs.tc, t, ()) m Qln (fun _ _ _ _ => False)
      dsimp only [TypeChecker.EngineWpCore.leanTcInferSpec]
      exact ⟨Qln, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnCore),
        (lkTcFullRecBelow_iff Γext 6 _ _ _ _ _ _ _).mpr ⟨5, by omega,
          akf_inferEqApp_ioTrue_ok (extInv := extInv) api ro hΨM hΨLe hkB3 hkBmax hM0 hLkenvEq
            extMono extFramed hPins hEqEnv hm ht hRt
            (by unfold akfExpectedTy; simp [kfEvApp1, akfEvApp2, akfEvApp3, akfEvApp4])
            fun _ _ _ H1 m1 hMs1 hF1 hT1 => ⟨H1, hMs1, hF1, hT1⟩⟩⟩, fun _ _ hp => hp⟩
    · rintro ⟨ok, r, _, ⟨⟩⟩ m1 ⟨H1, hMs1, hF1, hT1⟩
      cases ok
      · simp only [↓reduceIte]
        exact UnivV2LiveKissatHitDefEqInfer.khds_ensureErr_inv
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) (hF1 rfl)
          fun m2 hI2 => ⟨H1, hMs1, fun _ => hI2, fun h => absurd rfl h⟩
      · simp only [Bool.true_eq_false, ↓reduceIte]
        obtain ⟨hr0, hrL, hI1⟩ := hT1 rfl
        exact kf_dec1_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
          ⟨H1, hMs1, fun h => absurd h hr0, fun _ => ⟨hrL, hI1⟩⟩
  · rintro ⟨tt0, ⟨⟩⟩ m1 ⟨H1, hMs1, hF1, hT1⟩
    by_cases htt0 : tt0 = 0#64
    · subst htt0
      exact akf_adoptErrNe0_zero_ms (extInv := extInv) extMono
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) (hF1 rfl)
        fun ec H2 m2 _ hMs2 hI2 => hQ false false ec H2 m2
          (khd_msStep_mask_trans (akf_inv_to_ms hm) hMs1 hMs2) (fun _ => hI2) (fun h => by cases h)
    · obtain ⟨httL, hI1⟩ := hT1 htt0
      refine akf_adoptErrNe0_nz (extInv := extInv) extMono extFramed
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) htt0 hI1
        (fun ec H2 m2 _ hMs2 hI2 => hQ false false ec H2 m2
          (khd_msStep_mask_trans (akf_inv_to_ms hm) hMs1 hMs2) (fun _ => akf_inv_to_ms hI2)
          (fun h => by cases h)) ?_
      -- Step 2: `lk_tc_whnf(tc, tt0)` → `tt0` (`Prop`)
      let Qw1 : Post [i64] := fun (raw, ()) m2 => ∃ H2,
        MsStep cfgMs.R_env (rcAdd1 R tt0) (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H2) ∧
        (raw = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H2
          (rcAdd1 R tt0) A F 0 kf m2) ∧ (raw ≠ 0#64 → raw = tt0 ∧ LiveExprIn H2 tt0 (.sort .zero) ∧
          AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H2 (rcAdd1 (rcAdd1
            R tt0) tt0) A F 0 kf m2)
      refine ⟨Qw1, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnWh),
        (lkTcFullRecBelow_iff Γext 8 _ _ _ _ _ _ _).mpr ⟨2, by omega,
          hWhProp hI1 httL fun _ H2 m2 hMs2 hF2 hT2 => ⟨H2, hMs2, hF2, hT2⟩⟩⟩, ?_⟩
      rintro ⟨tTy, ⟨⟩⟩ m2 ⟨H2, hMs2, hF2, hT2⟩
      by_cases ht20 : tTy = 0#64
      · subst ht20
        exact akf_adoptErrNe0_zero_ms (extInv := extInv) extMono
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) (hF2 rfl)
          fun ec H3 m3 _ hMs3 hI3 => khds_decObj_inv (extInv := extInv) extMono extFramed
            (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI3
            fun H4 m4 hMs4 hI4 => hQ false false ec H4 m4
              (khd_msStep_mask_trans (akf_inv_to_ms hm) hMs1
                (khd_msStep_mask_trans_add1 (akf_inv_to_ms hI1) (msStep_weaken_add1 hMs2)
                  (khd_msStep_mask_trans_add1 (hF2 rfl) (msStep_weaken_add1 hMs3) hMs4)))
              (fun _ => hI4) (fun h => by cases h)
      · obtain ⟨htTyEq, htt2, hI2⟩ := hT2 ht20; subst tTy
        refine akf_adoptErrNe0_nz (extInv := extInv) extMono extFramed
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) ht20 hI2
          (fun ec H3 m3 _ hMs3 hI3 => khds_decObj_inv (extInv := extInv) extMono extFramed
            (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) (akf_inv_to_ms hI3)
            fun H4 m4 hMs4 hI4 => hQ false false ec H4 m4
              (khd_msStep_mask_trans (akf_inv_to_ms hm) hMs1
                (khd_msStep_mask_trans_add1 (akf_inv_to_ms hI1) (msStep_weaken_add1 hMs2)
                  (kf_msStep_trans_add2 (akf_inv_to_ms hI2) (msStep_weaken_add1 hMs3) hMs4)))
              (fun _ => hI4) (fun h => by cases h)) ?_
        have hMs02 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H2) :=
          khd_msStep_mask_trans (akf_inv_to_ms hm) hMs1 (msStep_weaken_add1 hMs2)
        -- Step 3: `lean__tc_is_unit_like(rt, tc, tt0)` (depth 3) → `(true, false, 0#32)`!
        let Qul : Post [.bool, .bool, i32] := fun (okU, ul, _, ()) m3 => ∃ H3,
          MsStep cfgMs.R_env (rcAdd1 (rcAdd1 R tt0) tt0) (lkHeapMaskTwoZone H2)
            (lkHeapMaskTwoZone H3) ∧
          (okU = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H3
            (rcAdd1 (rcAdd1 R tt0) tt0) A F 0 kf m3) ∧
          (okU = true → ul = false ∧ AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase
            extInv H3
            (rcAdd1 (rcAdd1 R tt0) tt0) A F 0 kf m3)
        refine ⟨Qul, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_defEqExt hFnIul),
          (lkTcFullRecBelow_iff Γext 8 _ _ _ _ _ _ _).mpr ⟨3, by omega,
            lkTcFullRecEnv_defEqExt_intro hFnIul ?_⟩⟩, ?_⟩
        · change leanTcIsUnitLikeSpec (lkTcFullStepPrev Γext 2) (cfgMs.rt, cfgMs.tc, tt0, ()) m2
            Qul (fun _ _ _ _ => False)
          dsimp only [leanTcIsUnitLikeSpec, TypeChecker.EngineWpDefEq.mScopedLctxEnter]
          obtain ⟨Rp1, Rp2, hmp1, hmp2⟩ := khds_tcStPool (akf_inv_to_ms hI2)
          refine ⟨cfgMs.st, Rp1, hmp1, cfgMs.pool, Rp2, hmp2, ?_⟩
          obtain ⟨num0, Rlc, hml⟩ : ∃ num0 Rlc, (cell64 (cfgMs.tc + 8#64) 1#64 ⋆
              cell64 (cfgMs.tc + 16#64) num0 ⋆ Rlc) m2 := by
            rcases akf_inv_to_ms hI2 with ⟨_, _, _, Hr, dy, _, _, _, _, _, _, _, nd, _, _, _, _, _,
              _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlen, hch, _, _, _, hmem⟩
            cases nd with
            | nil =>
              have hdyH : dy.head = 1#64 :=
                ((fun {x : BitVec 64} (h : LiveLctxChainMemSafe Hr [] x) =>
                  match h with | .nil => rfl) :
                  ∀ {x : BitVec 64}, LiveLctxChainMemSafe Hr [] x → x = 1#64) hch
              unfold msTcFixedMem lkTypeCheckerMem TypeChecker.LocalCtxProofs.lkLocalCtxMem at hmem
              rw [hdyH, show cfgMs.tc + 8#64 + 8#64 = cfgMs.tc + 16#64 by
                rw [BitVec.add_assoc]; rfl] at hmem
              exact ⟨dy.numIdx, _, by fperm hmem⟩
            | cons _ _ => cases hlen
          refine ⟨1#64, num0, Rlc, hml, ?_⟩
          refine ⟨_, hLiftP (ex := Extern.mk "lk_inc" [i64] []) (by mext)
            (hLiftExt (ex := Extern.mk "lk_inc" [i64] []) (by mext) (by decide) (by decide)
              (akf_inc_ok (extInv := extInv) extMono hI2 (Or.inr (Or.inl (by decide)))
                fun H3 m3 hMs3 hI3 => ?_)), fun _ _ hp => hp⟩
          have htt3 : LiveExprIn H3 tt0 (.sort .zero) :=
            liveExprIn_mask_iff.mp (liveExprIn_msStep hMs3
              (TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
              (liveExprIn_mask_iff.mpr htt2))
          have hLctxExitMs : ∀ {H' m' ec},
              MsStep cfgMs.R_env (rcAdd1 (rcAdd1 R tt0) tt0) (lkHeapMaskTwoZone H2)
                (lkHeapMaskTwoZone H') → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H'
                (rcAdd1 (rcAdd1 (rcAdd1 R tt0) tt0) 1#64) A F 0 kf m' →
              TypeChecker.EngineWpDefEq.mScopedLctxExit (lkTcFullStepPrev Γext 2) cfgMs.rt cfgMs.tc
                1#64 num0 (fun m'' => Qul (false, false, ec, ()) m'') m' := by
            intro H' m' ec hMs' hI'
            dsimp only [TypeChecker.EngineWpDefEq.mScopedLctxExit]
            rcases hI' with ⟨mF, mE, mEnv, Hr, dy, cs, Rp, Re, Ae, np, ni, pn, nd, hmF, hAF, hFr,
              hmE, hmEnv, hRaw, hSub, hd1, hd2, hd3, hd4, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc,
              hLive, hcsWf, hfl, herr0, h1d, h2d, h3d, hlen, hch, hlp, hng, hngIdx, hmem⟩
            cases nd with
            | cons _ _ => cases hlen
            | nil =>
              have hdyH : dy.head = 1#64 :=
                ((fun {x : BitVec 64} (h : LiveLctxChainMemSafe Hr [] x) =>
                  match h with | .nil => rfl) :
                  ∀ {x : BitVec 64}, LiveLctxChainMemSafe Hr [] x → x = 1#64) hch
              let dy' := { dy with head := 1#64, numIdx := num0 }
              let Rlc' : Mem 64 → Prop :=
                LkTwoZoneExtInv cfgMs.rt Hr LkPersistMap.empty
                  (allocMapUnion (allocMapUnion rawBase (allocMapUnion Ae cs.bufLive)) A) ⋆
                cell64 cfgMs.tc cfgMs.st ⋆ cell64 (cfgMs.tc + 8#64 + 16#64) cfgMs.pool ⋆
                cell (t := i32) (cfgMs.tc + 32#64) cfgMs.defSafety ⋆
                cell (t := i32) (cfgMs.tc + 36#64) dy.er ⋆
                cell64 (cfgMs.tc + 40#64) dy.lpP ⋆ cell64 (cfgMs.tc + 48#64) dy.recD ⋆
                cell64 (cfgMs.tc + 56#64) dy.maxRecD ⋆ cell64 (cfgMs.tc + 64#64) dy.fl ⋆
                TypeChecker.EngineProofs.lkKernelDiagMem (cfgMs.tc + 72#64) dy.err dy.pad dy.d1
                  dy.d2 dy.dn ⋆
                cell64 (cfgMs.tc + 104#64) cfgMs.hooks ⋆ cell64 (cfgMs.tc + 112#64) cfgMs.natMax ⋆
                cell64 cfgMs.st cfgMs.rt ⋆ cell64 (cfgMs.st + 8#64) cfgMs.pool ⋆
                cell64 (cfgMs.st + 16#64) cfgMs.envP ⋆
                TypeChecker.LocalCtxProofs.lkNameGenMem (cfgMs.st + 24#64) np ni ⋆
                cell64 (cfgMs.st + 208#64)
                  (TypeChecker.EngineWpState.lkTcEnvVerTag cfgMs.envP cfgMs.envVer) ⋆
                cs.mem cfgMs.st ⋆ Eq mEnv ⋆ Eq mE ⋆ Eq mF
              have hml' : (cell64 (cfgMs.tc + 8#64) 1#64 ⋆
                  cell64 (cfgMs.tc + 16#64) dy.numIdx ⋆ Rlc') m' := by
                unfold msTcFixedMem lkTypeCheckerMem TypeChecker.LocalCtxProofs.lkLocalCtxMem
                  at hmem
                rw [hdyH, show cfgMs.tc + 8#64 + 8#64 = cfgMs.tc + 16#64 by
                  rw [BitVec.add_assoc]; rfl] at hmem
                dsimp only [Rlc']; fperm hmem
              refine ⟨1#64, dy.numIdx, Rlc', hml', fun m'' hm'' => ?_⟩
              have hLocEq : UnivTcTotalTermEnv.msLocRc dy' cs Rp np =
                  UnivTcTotalTermEnv.msLocRc dy cs Rp np := by
                funext q
                simp only [UnivTcTotalTermEnv.msLocRc, UnivTcTotalTermBase.diagRc, dy', hdyH]
              have hI'' : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H'
                  (rcAdd1 (rcAdd1 (rcAdd1 R tt0) tt0) 1#64) A F 0 kf m'' :=
                ⟨mF, mE, mEnv, Hr, dy', cs, Rp, Re, Ae, np, ni, pn, [], hmF, hAF, hFr, hmE, hmEnv,
                 hRaw, by rw [hLocEq]; exact hSub, hd1, hd2, hd3, hd4, hwf, hnd, hmd, hmpz, hmpzLe,
                 hcsSz, by rw [hLocEq]; exact hrc, by rw [hLocEq]; exact hLive, hcsWf, hfl, herr0,
                 h1d, h2d, h3d, rfl, .nil, hlp, hng, hngIdx, by
                   unfold msTcFixedMem lkTypeCheckerMem TypeChecker.LocalCtxProofs.lkLocalCtxMem
                   dsimp only [dy', Rlc'] at hm'' ⊢
                   rw [show cfgMs.tc + 8#64 + 8#64 = cfgMs.tc + 16#64 by
                     rw [BitVec.add_assoc]; rfl]
                   fperm hm''⟩
              exact khds_decObj_inv (extInv := extInv) extMono extFramed
                (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI''
                fun H4 m4 hMs4 hI4 => ⟨H4, khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs' hMs4,
                  fun _ => hI4, fun h => by cases h⟩
          have hLctxExitKf : ∀ {H' m'},
              MsStep cfgMs.R_env (rcAdd1 (rcAdd1 R tt0) tt0) (lkHeapMaskTwoZone H2)
                (lkHeapMaskTwoZone H') →
              AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H'
                (rcAdd1 (rcAdd1 (rcAdd1 R tt0) tt0) 1#64) A F 0 kf m' →
              TypeChecker.EngineWpDefEq.mScopedLctxExit (lkTcFullStepPrev Γext 2) cfgMs.rt cfgMs.tc
                1#64 num0 (fun m'' => Qul (true, false, 0#32, ()) m'') m' := by
            intro H' m' hMs' hI'
            dsimp only [TypeChecker.EngineWpDefEq.mScopedLctxExit]
            rcases hI' with ⟨mF, mE, mEnv, Hr, dy, cs, Rp, Re, Ae, np, ni, pn, nd, hC', hmF, hAF,
              hFr, hmE, hmEnv, hRaw, hSub, hd1, hd2, hd3, hd4, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz,
              hrc, hLive, hcsWf, hfl, herr0, h1d, h2d, h3d, hlen, hch, hlp, hng, hngIdx, hmem⟩
            cases nd with
            | cons _ _ => cases hlen
            | nil =>
              have hdyH : dy.head = 1#64 :=
                ((fun {x : BitVec 64} (h : LiveLctxChainMemSafe Hr [] x) =>
                  match h with | .nil => rfl) :
                  ∀ {x : BitVec 64}, LiveLctxChainMemSafe Hr [] x → x = 1#64) hch
              let dy' := { dy with head := 1#64, numIdx := num0 }
              let Rlc' : Mem 64 → Prop :=
                LkTwoZoneExtInv cfgMs.rt Hr LkPersistMap.empty
                  (allocMapUnion (allocMapUnion rawBase (allocMapUnion Ae cs.bufLive)) A) ⋆
                cell64 cfgMs.tc cfgMs.st ⋆ cell64 (cfgMs.tc + 8#64 + 16#64) cfgMs.pool ⋆
                cell (t := i32) (cfgMs.tc + 32#64) cfgMs.defSafety ⋆
                cell (t := i32) (cfgMs.tc + 36#64) dy.er ⋆
                cell64 (cfgMs.tc + 40#64) dy.lpP ⋆ cell64 (cfgMs.tc + 48#64) dy.recD ⋆
                cell64 (cfgMs.tc + 56#64) dy.maxRecD ⋆ cell64 (cfgMs.tc + 64#64) dy.fl ⋆
                TypeChecker.EngineProofs.lkKernelDiagMem (cfgMs.tc + 72#64) dy.err dy.pad dy.d1
                  dy.d2 dy.dn ⋆
                cell64 (cfgMs.tc + 104#64) cfgMs.hooks ⋆ cell64 (cfgMs.tc + 112#64) cfgMs.natMax ⋆
                cell64 cfgMs.st cfgMs.rt ⋆ cell64 (cfgMs.st + 8#64) cfgMs.pool ⋆
                cell64 (cfgMs.st + 16#64) cfgMs.envP ⋆
                TypeChecker.LocalCtxProofs.lkNameGenMem (cfgMs.st + 24#64) np ni ⋆
                cell64 (cfgMs.st + 208#64)
                  (TypeChecker.EngineWpState.lkTcEnvVerTag cfgMs.envP cfgMs.envVer) ⋆
                cs.mem cfgMs.st ⋆ Eq mEnv ⋆ Eq mE ⋆ Eq mF
              have hml' : (cell64 (cfgMs.tc + 8#64) 1#64 ⋆
                  cell64 (cfgMs.tc + 16#64) dy.numIdx ⋆ Rlc') m' := by
                unfold msTcFixedMem lkTypeCheckerMem TypeChecker.LocalCtxProofs.lkLocalCtxMem
                  at hmem
                rw [hdyH, show cfgMs.tc + 8#64 + 8#64 = cfgMs.tc + 16#64 by
                  rw [BitVec.add_assoc]; rfl] at hmem
                dsimp only [Rlc']; fperm hmem
              refine ⟨1#64, dy.numIdx, Rlc', hml', fun m'' hm'' => ?_⟩
              have hLocEq : UnivTcTotalTermEnv.msLocRc dy' cs Rp np =
                  UnivTcTotalTermEnv.msLocRc dy cs Rp np := by
                funext q
                simp only [UnivTcTotalTermEnv.msLocRc, UnivTcTotalTermBase.diagRc, dy', hdyH]
              have hI'' : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H'
                  (rcAdd1 (rcAdd1 (rcAdd1 R tt0) tt0) 1#64) A F 0 kf m'' :=
                ⟨mF, mE, mEnv, Hr, dy', cs, Rp, Re, Ae, np, ni, pn, [], hC', hmF, hAF, hFr, hmE,
                 hmEnv, hRaw, by rw [hLocEq]; exact hSub, hd1, hd2, hd3, hd4, hwf, hnd, hmd, hmpz,
                 hmpzLe, hcsSz, by rw [hLocEq]; exact hrc, by rw [hLocEq]; exact hLive, hcsWf, hfl,
                 herr0, h1d, h2d, h3d, rfl, .nil, hlp, hng, hngIdx, by
                   unfold msTcFixedMem lkTypeCheckerMem TypeChecker.LocalCtxProofs.lkLocalCtxMem
                   dsimp only [dy', Rlc'] at hm'' ⊢
                   rw [show cfgMs.tc + 8#64 + 8#64 = cfgMs.tc + 16#64 by
                     rw [BitVec.add_assoc]; rfl]
                   fperm hm''⟩
              exact akf_decObj_ok (extInv := extInv) extMono extFramed
                (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI''
                fun H4 m4 hMs4 hI4 => ⟨H4, khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs' hMs4,
                  (fun h => by cases h), fun _ => ⟨rfl, hI4⟩⟩
          let Qw2 : Post [i64] := fun (raw, ()) m4 => ∃ H4,
            MsStep cfgMs.R_env (rcAdd1 (rcAdd1 (rcAdd1 R tt0) tt0) 1#64) (lkHeapMaskTwoZone H3)
              (lkHeapMaskTwoZone H4) ∧
            (raw = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H4
              (rcAdd1 (rcAdd1 (rcAdd1 R tt0) tt0) 1#64) A F 0 kf m4) ∧
            (raw ≠ 0#64 → raw = tt0 ∧ LiveExprIn H4 tt0 (.sort .zero) ∧
              AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H4
                (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R tt0) tt0) 1#64) tt0) A F 0 kf m4)
          refine ⟨Qw2, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnWh),
            (lkTcFullRecBelow_iff Γext 3 _ _ _ _ _ _ _).mpr ⟨2, by omega,
              hWhProp hI3 htt3 fun _ H4 m4 hMs4 hF4 hT4 => ⟨H4, hMs4, hF4, hT4⟩⟩⟩, ?_⟩
          rintro ⟨ind0, ⟨⟩⟩ m4 ⟨H4, hMs4, hF4, hT4⟩
          by_cases hi0 : ind0 = 0#64
          · subst hi0
            exact akf_adoptErrNe0_zero_ms (extInv := extInv) extMono
              (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) (hF4 rfl)
              fun ec H5 m5 _ hMs5 hI5 => hLctxExitMs (ec := ec)
                (khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs3
                  (msStep_weaken_add1 (khd_msStep_mask_trans (akf_inv_to_ms hI3) hMs4 hMs5))) hI5
          · obtain ⟨hiEq, htt4, hI4⟩ := hT4 hi0; subst ind0
            refine akf_adoptErrNe0_nz (extInv := extInv) extMono extFramed
              (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hi0 hI4
              (fun ec H5 m5 _ hMs5 hI5 => hLctxExitMs (ec := ec)
                (khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs3
                  (msStep_weaken_add1 (khd_msStep_mask_trans (akf_inv_to_ms hI3) hMs4 hMs5)))
                (akf_inv_to_ms hI5)) ?_
            refine ⟨1, ?_⟩; dsimp only [leanTcUnitPiLoop]
            have hTag3 := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide)
              (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
                (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 3#32 ∧ m' = m4)
                  (msReach_to_liveHeapInv (akf_inv_to_ms hI4)) htt4 ⟨rfl, rfl⟩))
            refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTag3, ?_⟩
            rintro ⟨_, ⟨⟩⟩ m4a ⟨rfl, hm4a⟩; subst m4a; rw [ite_eq_right (by decide)]
            dsimp only [leanTcUnitAfterPi, TypeChecker.EngineWpCore.collectAppArgsSpec]
            have hNum := hLiftExt (ex := Extern.mk "lk_expr_get_app_num_args" [i64] [i64])
              (by mext) (by decide) (by decide)
              (msReach_getAppNumArgs_ok (Q := fun (n, ()) m' => m' = m4 ∧ n = 0#64)
                (akf_inv_to_ms hI4) htt4
                fun k hk _ _ _ =>
                  ⟨rfl, BitVec.eq_of_toNat_eq (by simpa [lkExprAppNumArgs] using hk)⟩)
            refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_get_app_num_args" [i64] [i64])
              (by mext) hNum, ?_⟩
            rintro ⟨_, ⟨⟩⟩ m4b ⟨hm4b, rfl⟩; subst m4b; rw [ite_eq_left rfl, ite_eq_right hi0]
            refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTag3, ?_⟩
            rintro ⟨_, ⟨⟩⟩ m4c ⟨rfl, hm4c⟩; subst m4c; rw [ite_eq_left (by decide)]
            dsimp only [leanTcUnitClean]
            refine ⟨fun () m' => m' = m4,
              hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
                (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
                  (by decide) (by decide) (sfMpzBoundLe_lift_asm
                    (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFree _ _ _ _
                    (by dsimp only [lkTcU64VecFreeSpec]; rw [ite_eq_left rfl]))), ?_⟩
            rintro ⟨⟩ m4d hm4d; subst m4d
            exact akf_decObj_ok (extInv := extInv) extMono extFramed
              (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI4
              fun H5 m5 hMs5 hI5 => hLctxExitKf (khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs3
                  (msStep_weaken_add1 (khd_msStep_mask_trans (akf_inv_to_ms hI3) hMs4 hMs5))) hI5
        · rintro ⟨okU, ul, ecU, ⟨⟩⟩ m3 ⟨H3, hMs3, hF3, hT3⟩
          have hMs03 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H3) :=
            khd_msStep_mask_trans (akf_inv_to_ms hm) hMs02
              (msStep_weaken_add1 (msStep_weaken_add1 hMs3))
          cases okU
          · simp only [↓reduceIte]
            exact khds_decObj_inv (extInv := extInv) extMono extFramed
              (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) (hF3 rfl)
              fun H4 m4 hMs4 hI4 => khds_decObj_inv (extInv := extInv) extMono extFramed
                (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI4
                fun H5 m5 hMs5 hI5 => hQ false false ecU H5 m5
                  (khd_msStep_mask_trans (akf_inv_to_ms hm) hMs03
                    (kf_msStep_trans_add2 (hF3 rfl) (msStep_weaken_add1 hMs4) hMs5))
                  (fun _ => hI5) (fun h => by cases h)
          · simp only [Bool.true_eq_false, ↓reduceIte]
            obtain ⟨rfl, hI3⟩ := hT3 rfl; rw [ite_eq_left rfl]
            exact akf_decObj_ok (extInv := extInv) extMono extFramed
              (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI3
              fun H4 m4 hMs4 hI4 => akf_decObj_ok (extInv := extInv) extMono extFramed
                (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI4
                fun H5 m5 hMs5 hI5 => hQ true false 0#32 H5 m5
                  (khd_msStep_mask_trans (akf_inv_to_ms hm) hMs03
                    (kf_msStep_trans_add2 (akf_inv_to_ms hI3) (msStep_weaken_add1 hMs4) hMs5))
                  (fun h => by cases h) fun _ => ⟨rfl, hI5⟩

/-! ## 1. Nat-Literal `lk_lit_eq` & `quick_is_def_eq` -/

private theorem kfh_litEq_nat_ok {cfg rawBase extInv Ψ H R A F d k a nA b nB m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (ha : LiveLitIn H a (.natVal nA)) (hb : LiveLitIn H b (.natVal nB))
    (hQ : ∀ r, (r ≠ 0#32 → nA = nB) → Q (r, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_lit_eq" [i64, i64, i64] [i32] (cfg.pool, a, b, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.litEq_has
  dsimp only [Core.ProofsCoreAlgReplace.lkLitEqSpec]
  by_cases hab : a = b
  · rw [ite_eq_left hab]; subst hab
    have hEq : LkLiteral.natVal nA = .natVal nB :=
      Core.ProofsTwoZone.lkLiteral_realizes_det (lkHeapWf_twoZoneWf (msReach_to_heapWf hm)) ha hb
    exact hQ 1#32 fun _ => by injection hEq
  · rw [ite_eq_right hab]
    have hwf := msReach_to_heapWf hm
    have hmpzB := msReach_to_mpzBound hm
    obtain ⟨regs, live, addrs, mR, F0, hnd, hdom, _, hpayWf, hmMH, hmR, _⟩ :=
      msReach_split_multiHeap_sub hm
    have hObjsM : (lkHeapObjsMem H addrs ⋆
        (F0 ⋆ LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap.MultiHeapInv cfg.rt regs live)) m := by
      have h1 := sep_mono_r (fun _ h => h ▸ hmR) hmMH; fperm h1
    have hLit1 := UnivTcCicRuntimeWpBase.lkHeapObjsMem_to_literalMemAt hdom hpayWf hObjsM ha
    have hLit2 := UnivTcCicRuntimeWpBase.lkHeapObjsMem_to_literalMemAt hdom hpayWf hObjsM hb
    have hNC := UnivTcCicRuntimeWpBase.lkHeapObjsMem_to_natPairCompat hnd hdom hwf hpayWf hmpzB
      hObjsM
    rcases hLit1 with ⟨hns1, hdr1, np1, R1, ht1, hm1, hn1⟩
    rcases hLit2 with ⟨hns2, hdr2, np2, R2, ht2, hm2, hn2⟩
    refine ⟨hns1, hns2, hdr1, hdr2, np1, np2, R1, R2, hm1, hm2, ?_⟩
    rw [ite_eq_right (by rw [ht1, ht2]; simp), ite_eq_left ht1]
    dsimp only [Runtime.ProofsMpzBridge.lkNatBeqSpec]
    obtain ⟨Rnp, hRnp⟩ := hNC.1 np1 np2 nA nB hn1 hn2
    refine ⟨nA, nB, Rnp, hRnp, ?_⟩
    by_cases hne : nA = nB
    · simp only [hne, ↓reduceIte]; exact hQ 1#32 fun _ => hne
    · simp only [hne, ↓reduceIte, ne_eq, not_true_eq_false]
      exact hQ 0#32 fun h => absurd rfl h

/-- `lean__tc_quick_is_def_eq` (depth `1`) on TWO `.lit (.natVal _)` expressions: returns
`1#32` (`true`, implying `IsDefEqCastB ... (trNatLit nA) (trNatLit nB) (.const vNameNat [])`)
or `0#32` (`false`), preserving `AkfTcInv`! -/
private theorem kfh_quickDefEq_natLits_ok
    {progNat fuelNat workCap stubRet bud env oc lkenv Γext Ψ cfgMs rawBase extInv H R A F d kf t nA
      s nB m}
    {Q : Post [.bool, i32, i32]}
    (hRecs : V2ArbKissatPinnedEnvRecsOk progNat fuelNat workCap stubRet bud env)
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    (ht : LiveExprIn H t (.lit (.natVal nA))) (hs : LiveExprIn H s (.lit (.natVal nB)))
    (hQ : ∀ ok r ec m',
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m' →
      (ok = false → ec ≠ 0#32) →
      (ok = true → r = 1#32 ∨ r = 0#32) →
      (ok = true → r = 1#32 →
        IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
          (trNatLit nA) (trNatLit nB) (.const vNameNat [])) →
      Q (ok, r, ec, ()) m') :
    lkTcFullRecEnv Γext 1 "lean__tc_quick_is_def_eq" [i64, i64, i64, i64] [.bool, i32, i32]
      (cfgMs.rt, cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hLiftP : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext 0 ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFailOomNz : ∀ {m0 Q0},
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m0 →
      (∀ ec m1, ec ≠ 0#32 →
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m1 → Q0
          ec m1) →
      TypeChecker.EngineWpCore.mTcFailOom (lkTcFullStepPrev Γext 0) cfgMs.tc Q0 m0 :=
    fun hI0 hK =>
      ⟨_, hLiftP (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] []) (by mext)
        (hLiftExt (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] []) (by mext)
          (by decide) (by decide)
          (akf_setErr_ok hI0 (by decide) fun m1 hI1 => khd_rdErr (akf_inv_to_ms hI1) fun err1 =>
            hK _ m1 (by split <;> first | assumption | decide) hI1)), fun _ _ hp => hp⟩
  have hFn : lean__tc_quick_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  refine lkTcFullRecEnv_core_intro hFn ?_
  change TypeChecker.EngineWpCore2.leanTcQuickIsDefEqSpec (lkTcFullStepPrev Γext 0)
    (cfgMs.rt, cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False)
  dsimp only [TypeChecker.EngineWpCore2.leanTcQuickIsDefEqSpec]
  by_cases hts : t = s
  · rw [ite_eq_left hts]; subst hts
    have hEq : LkExpr.lit (.natVal nA) = .lit (.natVal nB) :=
      lkExpr_realizes_det (lkHeapWf_twoZoneWf (msReach_to_heapWf (akf_inv_to_ms hm))) ht hs
    have hEqN : nA = nB := by injection hEq with h; injection h
    subst hEqN
    exact hQ true 1#32 0#32 m hm (fun h => by cases h) (fun _ => Or.inl rfl) fun _ _ =>
      kfh_trNatLit_nat_ty hRecs nA
  · rw [ite_eq_right hts]
    obtain ⟨Rp1, Rp2, hmp1, hmp2⟩ := khds_tcStPool (akf_inv_to_ms hm)
    refine ⟨cfgMs.st, Rp1, hmp1, cfgMs.pool, Rp2, hmp2, ?_⟩
    refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_eqv" [i64, i64, i64, i64] [i32]) (by mext)
      (hLiftExt (ex := Extern.mk "lk_expr_eqv" [i64, i64, i64, i64] [i32]) (by mext) (by decide)
        (by decide) (akf_exprEqv_ok hm ht hs fun eqv m1 h012 h1 _ hI1 => by
          dsimp only
          by_cases heqv2 : eqv = 2#32
          · rw [ite_eq_left heqv2]
            exact hFailOomNz hI1 fun ec m2 hec hI2 => hQ false 0#32 ec m2 hI2 (fun _ => hec)
              (fun h => by cases h) (fun h => by cases h)
          · rw [ite_eq_right heqv2]
            by_cases heqv0 : eqv ≠ 0#32
            · rw [ite_eq_left heqv0]
              have hEqE := h1 ((h012.resolve_left (fun h => heqv0 h)).resolve_right heqv2)
              have hEqN : nA = nB := by
                simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at hEqE
                cases hEqE; rfl
              subst hEqN
              exact hQ true 1#32 0#32 m1 hI1 (fun h => by cases h) (fun _ => Or.inl rfl) fun _ _ =>
                kfh_trNatLit_nat_ty hRecs nA
            · rw [ite_eq_right heqv0]
              dsimp only [TypeChecker.EngineWpCore2.leanTcQuickAfterEqv]
              obtain ⟨Rp1', Rp2', hmp1', hmp2'⟩ := khds_tcStPool (akf_inv_to_ms hI1)
              refine ⟨cfgMs.st, Rp1', hmp1', cfgMs.pool, Rp2', hmp2', ?_⟩
              refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_pset_contains"
                [i64, i64, i64, i64, i64] [i32]) (by mext)
                (hLiftExt (ex := Extern.mk "lk_expr_pset_contains" [i64, i64, i64, i64, i64] [i32])
                  (by mext) (by decide) (by decide)
                  (UnivMpzBoundLeEnv.sfMpzBoundLe_lift_extra (by
                    unfold UnivMpzBoundLeEnv.sfMpzBoundLeExtraSpecs
                    (iterate 35 apply List.mem_cons_of_mem); exact List.mem_cons_self) _ _ _ _
                    (akf_psetContains_defEq_ok hI1 ht hs fun sc m2 hI2 hsc => by
                    dsimp only
                    by_cases hsc2 : sc = 2#32
                    · rw [ite_eq_left hsc2]
                      exact hFailOomNz hI2 fun ec m3 hec hI3 => hQ false 0#32 ec m3 hI3
                        (fun _ => hec) (fun h => by cases h) (fun h => by cases h)
                    · rw [ite_eq_right hsc2]
                      by_cases hsc0 : sc ≠ 0#32
                      · rw [ite_eq_left hsc0]
                        obtain ⟨vA, vB, T, hta, htb, hDef⟩ := hsc hsc0 hsc2
                        have hva : vA = trNatLit nA := kfh_tr_det hta .lit trivial
                        have hvb : vB = trNatLit nB := kfh_tr_det htb .lit trivial
                        subst hva; subst hvb
                        exact hQ true 1#32 0#32 m2 hI2 (fun h => by cases h) (fun _ => Or.inl rfl)
                          fun _ _ => .defeq_cast hDef (kfh_trNatLit_nat_ty hRecs nA)
                      · rw [ite_eq_right hsc0]
                        have hinv2 := msReach_to_liveHeapInv (akf_inv_to_ms hI2)
                        have hTag9 := fun {p n} (hp : LiveExprIn H p (.lit (.natVal n))) =>
                          hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide)
                            (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
                              (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 9#32 ∧ m' = m2)
                                hinv2 hp ⟨rfl, rfl⟩))
                        refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext)
                          (hTag9 ht), ?_⟩
                        rintro ⟨_, ⟨⟩⟩ m2a ⟨rfl, hm2a⟩; subst m2a
                        refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext)
                          (hTag9 hs), ?_⟩
                        rintro ⟨_, ⟨⟩⟩ m2b ⟨rfl, hm2b⟩; subst m2b
                        rw [ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide),
                          ite_eq_right (by decide), ite_eq_left rfl]
                        obtain ⟨Rp1'', Rp2'', hmp1'', hmp2''⟩ := khds_tcStPool (akf_inv_to_ms hI2)
                        refine ⟨cfgMs.st, Rp1'', hmp1'', cfgMs.pool, Rp2'', hmp2'', ?_⟩
                        rcases ht with ⟨l1, hc1, hl1⟩; rcases hs with ⟨l2, hc2, hl2⟩
                        have hG1 := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64])
                          (by mext) (by decide) (by decide)
                          (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
                            (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = l1 ∧ m' = m2) hinv2 hc1
                              (i := 0) (by simp) (by decide) ⟨rfl, rfl⟩))
                        refine ⟨_, hLiftP (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64])
                          (by mext) hG1, ?_⟩
                        rintro ⟨l1', ⟨⟩⟩ m2c ⟨hl1Eq, hm2c⟩; change l1' = l1 at hl1Eq
                        subst l1'; subst m2c
                        have hG2 := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64])
                          (by mext) (by decide) (by decide)
                          (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
                            (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = l2 ∧ m' = m2) hinv2 hc2
                              (i := 0) (by simp) (by decide) ⟨rfl, rfl⟩))
                        refine ⟨_, hLiftP (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64])
                          (by mext) hG2, ?_⟩
                        rintro ⟨l2', ⟨⟩⟩ m2d ⟨hl2Eq, hm2d⟩; change l2' = l2 at hl2Eq
                        subst l2'; subst m2d
                        exact ⟨_, hLiftP (ex := Extern.mk "lk_lit_eq" [i64, i64, i64] [i32])
                          (by mext) (hLiftExt (ex := Extern.mk "lk_lit_eq" [i64, i64, i64] [i32])
                            (by mext) (by decide) (by decide)
                            (kfh_litEq_nat_ok (akf_inv_to_ms hI2) hl1 hl2 fun leq hleq => by
                              dsimp only
                              by_cases hl0 : leq ≠ 0#32
                              · rw [ite_eq_left hl0]; have hEqN := hleq hl0; subst hEqN
                                exact hQ true 1#32 0#32 m2 hI2 (fun h => by cases h)
                                  (fun _ => Or.inl rfl) fun _ _ => kfh_trNatLit_nat_ty hRecs nA
                              · rw [ite_eq_right hl0]
                                exact hQ true 0#32 0#32 m2 hI2 (fun h => by cases h)
                                  (fun _ => Or.inr rfl) (fun _ h => by cases h))),
                          fun _ _ hp => hp⟩))),
                fun _ _ hp => hp⟩)), fun _ _ hp => hp⟩

/-! ## 2. Probe-Complete `envFindLocal`, Live-Kissat `lazy_delta_reduction`, & `lit == unsatCall` -/

/-- Completeness of `lkSfEnvFindLocalSpec` over `SfTcMemSafeInvAtMemReachEx` when `cfg.envMemPin`
guarantees `LkEnvProbeWf` on the environment slot table: if `cfg.lkenv.find? nmN = some cinfo0`,
`lk_sf_env_find_local` MUST return a non-null `ci ≠ 0#64` realizing `cinfo0`! -/
private theorem kfh_envFindLocal_present_spec {cfg rawBase extInv H R A F d k nm nmN cinfo0 m}
    {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (hEnvProbe : ∀ mEnv, cfg.envMemPin mEnv →
      ∀ es cap slots R0, (cell64 cfg.envP es ⋆ cell64 (cfg.envP + 8#64) cap ⋆
        Env.Spec.lkEnvEntriesMem es slots ⋆ R0) mEnv →
        slots.length = cap.toNat →
        LkEnvProbeWf (slots.map UnivTcCicEnvWpBase.lkEnvEntryToSlot))
    (hnm : LiveNameIn H nm nmN) (hFind0 : cfg.lkenv.find? nmN = some cinfo0)
    (hQ : ∀ ci, ci ≠ 0#64 → LiveCInfoIn H ci cinfo0 → Q (ci, ()) m) :
    UnivTcCicEnvWpBase.lkSfEnvFindLocalSpec (cfg.pool, cfg.envP, nm, ()) m Q
      (fun _ _ _ _ => False) := by
  have hinv := msReach_to_liveHeapInv hm
  have hmpzB := msReach_to_mpzBound hm
  have hwfH := msReach_to_heapWf hm
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
    hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let A_b := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  let Fe : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_b A) ⋆
    msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mExt ⋆ Eq mF
  have hRsub : ∀ p, rcSupp cfg.R_env p →
      rcSupp (fun q => (UnivTcTotalTermEnv.msLocRc dyn cs R_pin ngPfx q + R_ext q) +
        rcFull cfg.R_env R q) p := fun p hp => by simp only [rcSupp, rcFull] at hp ⊢; omega
  have hEnvReal := hmEnv.1.1
  have hEnvSub : UnivTcWhnfDeepWpInstBase.lkEnvLiveMemCov H cfg.R_env cfg.envP cfg.lkenv mEnv := by
    have hleBack : LkHeapLeOn (HeapReach H_real (rcSupp (fun q =>
        (UnivTcTotalTermEnv.msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q)))
        H_real H := fun p o hr hp => ⟨o, hSub.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩
    have hcl := heapClosed_reach H_real (rcSupp (fun q =>
      (UnivTcTotalTermEnv.msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q))
    rcases hEnvReal with ⟨hne, es, cap, len, tomb, ver, upGen, qi, tl, slots, hqi, htl, hsl, hcn,
      hsnd, hcmp, hmE⟩
    refine ⟨hne, es, cap, len, tomb, ver, upGen, qi, tl, slots, hqi, htl, hsl, hcn, ?_, ?_, hmE⟩
    · intro ent hent hst
      obtain ⟨hrN, hrC, nm', ci', hnm', hh', hci', hciNm', hf'⟩ := hsnd ent hent hst
      have hrN' := heapReach_mono_root hRsub _ hrN
      have hrC' := heapReach_mono_root hRsub _ hrC
      exact ⟨UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach H_real (rcSupp cfg.R_env))
          (fun p o hr hp => hleBack p o (heapReach_mono_root hRsub p hr) hp)
          (fun _ h => TwoZoneReach.root h) _ hrN,
        UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach H_real (rcSupp cfg.R_env))
          (fun p o hr hp => hleBack p o (heapReach_mono_root hRsub p hr) hp)
          (fun _ h => TwoZoneReach.root h) _ hrC,
        nm', ci', liveNameIn_mono_on hleBack hcl hrN' hnm', hh',
        liveCInfoIn_mono_on hleBack hcl hrC' hci', hciNm', hf'⟩
    · intro nm' ci' hf'
      obtain ⟨ent, hent, hst, hnm', hh', hci'⟩ := hcmp nm' ci' hf'
      obtain ⟨hrN, hrC, _, _, _, _, _, _, _⟩ := hsnd ent hent hst
      exact ⟨ent, hent, hst, liveNameIn_mono_on hleBack hcl (heapReach_mono_root hRsub _ hrN) hnm',
        hh', liveCInfoIn_mono_on hleBack hcl (heapReach_mono_root hRsub _ hrC) hci'⟩
  rcases hEnvSub with ⟨hEnvNe, es, cap, len, tomb, ver, upGen, qi, tl, slots, hqi, htl, hsl, hcn,
    hsnd, hcmp, hmE⟩
  obtain ⟨ent0, hent0, hst0, hnm0, _, _⟩ := hcmp nmN cinfo0 hFind0
  have hCapPos : 0 < cap.toNat := by
    rw [← hsl]; exact List.length_pos_of_mem hent0
  have hCapNe : cap ≠ 0#64 := fun h => by rw [h] at hCapPos; simp at hCapPos
  have hEsNe : es ≠ 0#64 := hcn hCapNe
  rw [ite_eq_right hCapNe] at hmE
  have hPow : (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 := by
    unfold Env.Spec.lkEnvStructMem at hmE
    exact hmEnv.1.2.2 cap _ (by fperm hmE) hCapNe
  have hPwf : LkEnvProbeWf (slots.map UnivTcCicEnvWpBase.lkEnvEntryToSlot) := by
    unfold Env.Spec.lkEnvStructMem at hmE
    exact hEnvProbe mEnv hmEnv.2.1 es cap slots _ (by fperm hmE) hsl
  have hmFull : ((Env.Spec.lkEnvStructMem cfg.envP es cap len tomb qi tl ⋆
      cell64 (cfg.envP + 40#64) ver ⋆ cell64 (cfg.envP + 48#64) 0#64 ⋆
      cell64 (cfg.envP + 56#64) upGen ⋆ Env.Spec.lkEnvEntriesMem es slots) ⋆ Fe) m :=
    sep_mono (P := Eq mEnv) (fun _ h => h ▸ hmE) (by dsimp only [Fe, A_b]; fperm hmem)
  have hUpQ := UnivTcCicEnvWpBase.liveNameIn_to_upNameAt hinv hmpzB hnm
  dsimp only [UnivTcCicEnvWpBase.lkSfEnvFindLocalSpec]
  rw [ite_eq_right (fun h => h.elim hEnvNe hUpQ.ne_zero)]
  unfold Env.Spec.lkEnvStructMem at hmFull
  refine ⟨es, cap, _, by fperm hmFull, ?_⟩
  rw [ite_eq_left ⟨hCapNe, hEsNe⟩]
  rw [UnivTcCicEnvWpBase.lkEnvEntriesMem_eq_slots] at hmFull
  let mslots := slots.map UnivTcCicEnvWpBase.lkEnvEntryToSlot
  let kns : Nat → Option LkName := fun i =>
    if h : i < slots.length then
      if hst : (slots[i].state &&& 3#64) = 1#64 then
        some (hsnd slots[i] (List.getElem_mem h) hst).2.2.choose
      else none
    else none
  have hMeta : Env.ProofsEnv.LkEnvSlotsMeta m mslots kns := by
    intro i hi hst
    have hi' : i < slots.length := by simpa [mslots] using hi
    have hst' : (slots[i].state &&& 3#64) = 1#64 := by
      simpa [mslots, UnivTcCicEnvWpBase.lkEnvEntryToSlot] using hst
    obtain ⟨ci', hnmI, _, _, _, _⟩ := (hsnd slots[i] (List.getElem_mem hi') hst').2.2.choose_spec
    have hUpI := UnivTcCicEnvWpBase.liveNameIn_to_upNameAt hinv hmpzB hnmI
    refine ⟨(hsnd slots[i] (List.getElem_mem hi') hst').2.2.choose, by simp [kns, hi', hst'],
      by simpa [mslots, UnivTcCicEnvWpBase.lkEnvEntryToSlot] using hUpI.ne_zero,
      by simpa [mslots, UnivTcCicEnvWpBase.lkEnvEntryToSlot] using hUpI⟩
  refine ⟨mslots, kns, nmN, _, hPow.1, hPow.2, by simp [mslots, hsl], by fperm hmFull, hUpQ,
    hMeta, ?_⟩
  cases hfs : Env.ProofsEnv.lkEnvFindSlot mslots kns nmN.hash nmN (cap - 1#64)
      (nmN.hash &&& (cap - 1#64)) cap.toNat with
  | none =>
    exfalso
    have hNo := UnivDeclStepTotalSafeEnvBase.lkEnvFindSlot_none_not_in hCapNe hPow.1
      (by simpa [mslots] using hsl) hPwf
      (fun s hs hst => by
        obtain ⟨ent, hent, rfl⟩ := List.mem_map.mp hs
        have hst' : (ent.state &&& 3#64) = 1#64 := by
          simpa [UnivTcCicEnvWpBase.lkEnvEntryToSlot] using hst
        obtain ⟨_, _, nm', _, hnm', hh', _, _, _⟩ := hsnd ent hent hst'
        exact ⟨nm', by simpa [UnivTcCicEnvWpBase.lkEnvEntryToSlot] using hnm',
          by simpa [UnivTcCicEnvWpBase.lkEnvEntryToSlot] using hh'⟩)
      (fun i hi hst => by
        have hi' : i < slots.length := by simpa [mslots] using hi
        have hst' : (slots[i].state &&& 3#64) = 1#64 := by
          simpa [mslots, UnivTcCicEnvWpBase.lkEnvEntryToSlot] using hst
        obtain ⟨_, hnmI, _, _, _, _⟩ := (hsnd slots[i] (List.getElem_mem hi') hst').2.2.choose_spec
        refine ⟨(hsnd slots[i] (List.getElem_mem hi') hst').2.2.choose,
          by simp only [kns, hi', hst', ↓reduceDIte], ?_⟩
        simpa [mslots, UnivTcCicEnvWpBase.lkEnvEntryToSlot] using hnmI)
      hwfH hfs (UnivTcCicEnvWpBase.lkEnvEntryToSlot ent0) (List.mem_map.mpr ⟨ent0, hent0, rfl⟩)
      (by simpa [UnivTcCicEnvWpBase.lkEnvEntryToSlot] using hst0)
    exact hNo (by simpa [UnivTcCicEnvWpBase.lkEnvEntryToSlot] using hnm0)
  | some j =>
    obtain ⟨hj, hstJ, _, hkJ⟩ :=
      UnivTcCicEnvWpBase.lkEnvFindSlot_some_props mslots kns nmN.hash nmN _ _ _ j hfs
    have hj' : j < slots.length := by simpa [mslots] using hj
    have hstJ' : (slots[j].state &&& 3#64) = 1#64 := by
      simpa [mslots, UnivTcCicEnvWpBase.lkEnvEntryToSlot] using hstJ
    have hkEq : (hsnd slots[j] (List.getElem_mem hj') hstJ').2.2.choose = nmN := by
      simp only [kns, hj', hstJ', ↓reduceDIte, Option.some.injEq] at hkJ; exact hkJ
    obtain ⟨ci, _, _, hci, _, hfind⟩ := (hsnd slots[j] (List.getElem_mem hj') hstJ').2.2.choose_spec
    rw [hkEq, hFind0] at hfind; injection hfind with hciEq; subst hciEq
    have hciEqSlot : (mslots[j]!).cinfo = slots[j].cinfo := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      simp [mslots, UnivTcCicEnvWpBase.lkEnvEntryToSlot]
    have hciNe0 : slots[j].cinfo ≠ 0#64 := by
      cases cinfo0 <;> (rcases hci with ⟨_, hc, _⟩; exact hc.1)
    dsimp only; rw [hciEqSlot]; exact hQ slots[j].cinfo hciNe0 hci

private theorem kfh_evalNb_pin_defn {progBytes fuelBytes : List UInt8} {pinWorkCap stubRet : Nat}
    {lkenv : LkEnv}
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes)
      pinWorkCap stubRet)) :
    ∃ dv : LkDefinitionVal, lkenv.find? (lkStrName1 "evalNativeBinRc") = some (.defnInfo dv) ∧
      dv.toConstantVal.levelParams = [] ∧ dv.value = kwPinEvalNbVal stubRet := by
  have hp : (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap
    stubRet)[10]'(by simp [kwPinSpecsArb]) ∈ kwPinSpecsArb (encodeBytes progBytes) (encodeBytes
      fuelBytes)
    pinWorkCap stubRet :=
    List.getElem_mem _
  obtain ⟨got, hfind, hmat⟩ := hPins.2 _ hp
  unfold kwPinSpecsArb at hfind hmat; dsimp only at hfind hmat
  unfold lkSfPinMatchesInfo at hmat
  cases got with
  | defnInfo dv => rcases hmat with ⟨_, _, hEq⟩; subst hEq; exact ⟨_, hfind, rfl, rfl⟩
  | _ => exact False.elim hmat

/-- Probe-complete `lk_tc_is_delta` on `(akfCallExpr (encodeBytes progBytes) (encodeBytes fuelBytes)
    pinWorkCap)` returns `ci ≠ 0#64`. -/
private theorem kfh_isDelta_unsatCall_ne0_ok
    {progBytes fuelBytes : List UInt8} {pinWorkCap stubRet : Nat}
    {cfgMs rawBase extInv Γext Ψ H R A F d kf s m2} {lkenv : LkEnv}
    (hLkenv : cfgMs.lkenv = lkenv)
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hEnvProbe : ∀ mEnv, cfgMs.envMemPin mEnv →
      ∀ es cap slots R0, (cell64 cfgMs.envP es ⋆ cell64 (cfgMs.envP + 8#64) cap ⋆
        Env.Spec.lkEnvEntriesMem es slots ⋆ R0) mEnv →
        slots.length = cap.toNat → LkEnvProbeWf (slots.map UnivTcCicEnvWpBase.lkEnvEntryToSlot))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes)
      pinWorkCap stubRet))
    (hI2 : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H R A F d kf m2)
    (hs : LiveExprIn H s (akfCallExpr (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap)) :
    lkTcFullStepPrev Γext 7 "lk_tc_is_delta" [i64, i64] [i64] (cfgMs.tc, s, ()) m2
      (fun (ci, ()) m' => m' = m2 ∧ ci ≠ 0#64) (fun _ _ _ _ => False) := by
  refine Or.inr ⟨List.mem_map_of_mem (a := Extern.mk "lk_tc_is_delta" [i64, i64] [i64]) (by mext),
    hLiftExt (ex := Extern.mk "lk_tc_is_delta" [i64, i64] [i64]) (by mext) (by decide)
      (by decide) (sfMpzBoundLe_lift_asm
        (sfAssemblyCore_extraCompiledSpecs Ψ).has_isDelta _ _ _ _ ?_)⟩
  have hinv2 := msReach_to_liveHeapInv hI2
  have hptrs : ∃ R0, (cell64 cfgMs.tc cfgMs.st ⋆ cell64 cfgMs.st cfgMs.rt ⋆
      cell64 (cfgMs.st + 8#64) cfgMs.pool ⋆ cell64 (cfgMs.st + 16#64) cfgMs.envP ⋆ R0) m2 := by
    rcases hI2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem2⟩
    unfold msTcFixedMem lkTypeCheckerMem at hmem2; exact ⟨_, by fperm hmem2⟩
  obtain ⟨Rp, hptrs⟩ := hptrs
  dsimp only [TypeChecker.EngineWpState2.lkTcIsDeltaSpec, TypeChecker.EngineWpState.lkCps]
  refine UnivTcDefEqDeltaWpBase.liveExprIn_lkExprGetAppFnSpec hinv2 hs fun hdP hhd => ?_
  have hhd' : LiveExprIn H hdP (.const (lkStrName1 "evalNativeBinRc") []) := by
    simpa [akfCallExpr, lkMkAppSpine,
      UnivTcDefEqDeltaWpBase.lkExprAppDecomp] using hhd
  refine liveExprIn_lkObjTagSpec hinv2 hhd' ?_; dsimp only
  rw [show BitVec.ofNat 32 (lkExprTag (.const (lkStrName1 "evalNativeBinRc") [])) = 4#32 from rfl,
    ite_eq_right (by decide)]
  refine ⟨cfgMs.st, cfgMs.envP, _, by fperm hptrs, ?_⟩
  rw [ite_eq_right cfgMs.envPNe]
  refine ⟨cfgMs.rt, cfgMs.pool, _, hptrs, ?_⟩
  refine UnivTcDefEqDeltaWpBase.liveExprIn_const_ctorGet0 hinv2 hhd' fun nmP hnm => ?_
  dsimp only [TypeChecker.EngineWpState.lkCps, UnivTcCicEnvWpBase.lkSfEnvFindRtLocalSpec]
  obtain ⟨dvE, hfindE, hlpE, _⟩ := kfh_evalNb_pin_defn hPins
  refine kfh_envFindLocal_present_spec hI2 hEnvProbe hnm (hLkenv ▸ hfindE) fun ci hci0 hciL => ?_
  dsimp only; rw [ite_eq_right hci0]
  rcases hciL with ⟨dvp, hcCi, hdvL⟩
  obtain ⟨hdrCi, _, hTagCi, _, _, hmCi⟩ := UnivTcCicEnvWpBase.liveCtor_sep hinv2 hcCi
  have hTag1 : hdrCi.tag = 1#8 := BitVec.eq_of_toNat_eq (by simpa using hTagCi)
  have hTag1_32 : hdrCi.tag.setWidth 32 = 1#32 := by rw [hTag1]; rfl
  unfold Env.Spec.lkCinfoHasValueSpec lkObjTagSpec; dsimp only
  rw [ite_eq_right (by simp [hcCi.2.1])]
  refine ⟨hdrCi, _, by fperm hmCi, ?_⟩
  rw [ite_eq_left hTag1_32, ite_eq_right (by decide)]
  refine UnivTcDefEqDeltaWpBase.liveExprIn_const_ctorGet1 hinv2 hhd' fun usP hus => ?_
  refine ⟨0, UnivTcDefEqDeltaWpBase.liveList_lkListChainAt hinv2 hus, ?_⟩
  refine UnivTcDefEqDeltaWpBase.liveCInfoIn_lkCinfoNumLParamsSpec hinv2 (ci := .defnInfo dvE)
    ⟨dvp, hcCi, hdvL⟩ ?_
  simp only [LkConstInfo.toConstantVal, hlpE, List.length_nil]
  rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]; exact ⟨trivial, hci0⟩

/-- `lean__tc_lazy_delta_reduction` (depth `9`, `n = 1` iteration!) on `(.lit (.natVal claimRet),
(akfCallExpr (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap))` dispatching REAL LIVE
    Kissat Mode-V `bv_solve_bytes_buf` HIT (and clean 5-λ beta
reduction on MISS!) at unrestricted `kf`, returning `dSt = 1#32` (`true`, implying
`IsDefEqCastB ... (trNatLit claimRet) (akfCallVExpr (encodeBytes progBytes) (encodeBytes fuelBytes)
    pinWorkCap) (.const vNameNat [])`) or `dSt = 0#32`
(`false`), preserving `AkfTcInv`! -/
private theorem kfh_lazyDelta_lit_unsatCall_liveHit_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_in Ψ Ψ1b : CodeSpecEnv) (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hCkM : SpecMono (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    {kB : Nat} (hkB5 : minFloor + 5 * stepCost ≤ kB) (hkBmax : kB ≤ maxB)
    {progBytes fuelBytes : List UInt8} {pinWorkCap stubRet : Nat}
    (hFit : progBytes.length + fuelBytes.length + pinWorkCap ≤ qbe3MaxBytes)
    (hStub : ∀ rc : UInt64, NativeBinAlignedSlabIndep bvSolveVerifiedBin
        (ByteArray.mk progBytes.toArray) (ByteArray.mk fuelBytes.toArray) pinWorkCap rc →
      rc.toNat = stubRet)
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {okV : List LkName → Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv (fun _ => 0) okV)
    (cfgMs : SfTcMemSafeCfg)
    (hCfgEq : cfgMs.tc = cfg.base.tc ∧ cfgMs.st = cfg.base.st ∧ cfgMs.rt = cfg.base.rt ∧
      cfgMs.pool = cfg.base.pool ∧ cfgMs.envP = cfg.base.envP ∧ cfgMs.envVer = cfg.base.envVer ∧
      cfgMs.hooks = cfg.base.hooks ∧ cfgMs.defSafety = cfg.base.defSafety ∧
      cfgMs.natMax = cfg.base.natMax ∧ cfgMs.M = 0 ∧ cfgMs.R_env = cfg.R_env ∧ cfgMs.lkenv = lkenv)
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec t s : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rest : Bag}
    {rawBase rawOuter A : AllocMap} {F_outer F : Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {kf claimRet : Nat} {m : Mem 64}
    {Q : Post [i64, i64, i32, i32]}
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hHooksNe : cfg.base.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hEnvPin : ∀ mEnv, cfgMs.envMemPin mEnv →
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv)
    (hEnvProbe : ∀ mEnv, cfgMs.envMemPin mEnv →
      ∀ es cap slots R0, (cell64 cfgMs.envP es ⋆ cell64 (cfgMs.envP + 8#64) cap ⋆
        Env.Spec.lkEnvEntriesMem es slots ⋆ R0) mEnv → slots.length = cap.toNat →
        LkEnvProbeWf (slots.map UnivTcCicEnvWpBase.lkEnvEntryToSlot))
    (hHeapPinOut : ∀ H_r, cfgMs.heapEnvPin H_r)
    (hPinsEq : mvM.pins =
      ((kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet).map fun p
        => ⟨p.name, p.expected, p.pinKind⟩))
    (hEvEq : mvM.evalWpName = some (lkStrName1 "evalNativeBinRc"))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes)
      pinWorkCap stubRet))
    (hRecs : V2ArbKissatPinnedEnvRecsOk (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap
      stubRet bud env) (hEqEnv : KfEqEnvOk bud lkenv)
    (hm : AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv cfgMs
      rawBase
      (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
        mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
        rawOuter F_outer 0#32) H (rcAdd1 (rcAdd1 R t) s) A F 0 kf m)
    (ht : LiveExprIn H t (.lit (.natVal claimRet))) (hs : LiveExprIn H s (akfCallExpr (encodeBytes
      progBytes) (encodeBytes fuelBytes) pinWorkCap))
    (hRt : RcReachMs cfgMs.R_env (rcAdd1 (rcAdd1 R t) s) H t)
    (hRs : RcReachMs cfgMs.R_env (rcAdd1 (rcAdd1 R t) s) H s)
    (hQ : ∀ tN sN dSt dErr H' m',
      let cfgMsOut : SfTcMemSafeCfg :=
        { cfgMs with envMemPin := lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins }
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (dErr ≠ 0#32 → SfTcMemSafeInvAtMemReachEx cfgMsOut rawBase
        (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
          mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
          rawOuter F_outer 0#32) H' (rcAdd1 (rcAdd1 R tN) sN) A F 0 kf m') →
      (dErr = 0#32 → (dSt = 1#32 ∨ dSt = 0#32 ∨ dSt = 3#32) ∧
        AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv
          cfgMsOut rawBase
          (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt
            hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM
            rest rawOuter F_outer 0#32) H' (rcAdd1 (rcAdd1 R tN) sN) A F 0 kf m' ∧
        (dSt = 1#32 → IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
          (trNatLit claimRet) (akfCallVExpr (encodeBytes progBytes) (encodeBytes fuelBytes)
            pinWorkCap) (.const vNameNat []))) → Q (tN, sN, dSt, dErr, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    lkTcFullRecEnv (semAt Γ1b kB) 9 "lean__tc_lazy_delta_reduction" [i64, i64, i64, i64]
      [i64, i64, i32, i32] (cfgMs.rt, cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γext := semAt Γ1b kB
  let extInv := SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx
    tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
    rawOuter F_outer 0#32
  let cfgMsOut : SfTcMemSafeCfg :=
    { cfgMs with envMemPin := lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins }
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hkB3 : minFloor + 3 * stepCost ≤ kB := by omega
  have hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex h1 h2 {xs m0 Q0} h =>
      sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe hkB3 hkBmax ex hex h1 h2 xs m0 Q0 _ _ h
  have hLiftP : ∀ {n : Nat} {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext n ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {_ ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hLP : ∀ {n : Nat} {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        lkTcFullStepPrev Γext n ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {_ _} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)
  have hExtM : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0 := fun hle h => khd_extInv_mono hle h
  have hExtF : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0) :=
    fun h => khd_extInv_framed h
  have hFnLD : lean__tc_lazy_delta_reduction ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mfn
  have hFnLDS : lean__tc_lazy_delta_reduction_step ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mfn
  have hFnRN : lk_tc_reduce_nat ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mfn
  have hFnOff : lean__tc_is_def_eq_offset ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnPrj : lean__tc_try_unfold_proj_app ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mfn
  have hFnWC : lk_tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnQ : lean__tc_quick_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hCallDef20 : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (akfCallVExpr (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap) (trNatLit stubRet)
        (.const vNameNat []) :=
    (akfThm_tr_and_types hTr hPins hRecs hEqEnv claimRet).2.2.2.2.2.2.2.2.1
  have hMsWeak : ∀ {H0 H1}, MsStep cfgMs.R_env (rcAdd1 (rcAdd1 R t) s) (lkHeapMaskTwoZone H0)
      (lkHeapMaskTwoZone H1) → MsStep cfgMs.R_env R (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1) :=
    fun h => msStep_weaken_add1 (msStep_weaken_add1 h)
  refine lkTcFullRecEnv_defEqExt_intro hFnLD ?_
  change leanTcLazyDeltaReductionSpec (lkTcFullStepPrev Γext 8) (cfgMs.rt, cfgMs.tc, t, s, ()) m Q
    (fun _ _ _ _ => False)
  refine ⟨1, ?_⟩; dsimp only [leanTcLazyDeltaLoop]
  obtain ⟨fl, Rfl, hmfl, hflStep⟩ : ∃ fl Rfl, (cell64 (cfgMs.tc + 64#64) fl ⋆ Rfl) m ∧
      (fl ≠ 0#64 → ∀ m1, (cell64 (cfgMs.tc + 64#64) (fl - 1#64) ⋆ Rfl) m1 →
        AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv cfgMs
          rawBase extInv H (rcAdd1 (rcAdd1 R t) s) A F 0 kf m1) := by
    rcases hm with ⟨mF, mExt, mEnv, Hr, dy, cs, Rp, Re, Ae, np, ni, pn, nd, hC0, hmF, hAF, hFr,
      hmExt, hmEnv, hRaw, hSub, hd1, hd2, hd3, hd4, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc,
      hLive, hcsWf, hfl, herr0, h1d, h2d, h3d, hlen, hch, hlp, hng, hngIdx, hmem⟩
    refine ⟨dy.fl, _, by unfold msTcFixedMem lkTypeCheckerMem at hmem; fperm hmem,
      fun hne m1 hm1 => ?_⟩
    have hflLt : (dy.fl - 1#64).toNat ≤ kf := by
      have h0 : 0 < dy.fl.toNat := Nat.pos_of_ne_zero (fun h => hne (BitVec.eq_of_toNat_eq h))
      have hsub1 : (dy.fl - 1#64).toNat = dy.fl.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ dy.fl.toNat; omega))]; rfl
      omega
    exact ⟨mF, mExt, mEnv, Hr, { dy with fl := dy.fl - 1#64 }, cs, Rp, Re, Ae, np, ni, pn, nd, hC0,
      hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hd1, hd2, hd3, hd4, hwf, hnd, hmd, hmpz, hmpzLe,
      hcsSz, hrc, hLive, hcsWf, hflLt, herr0, h1d, h2d, h3d, hlen, hch, hlp, hng, hngIdx,
      by unfold msTcFixedMem lkTypeCheckerMem; fperm hm1⟩
  refine ⟨fl, Rfl, hmfl, ?_⟩
  by_cases hfl0 : fl = 0#64
  · rw [ite_eq_left hfl0]
    exact ⟨_, hLP (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] []) (by mext)
      (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hLower.hSetErr _ _ _ _
        (msReach_setErr_spec (extInv := extInv) (akf_inv_to_ms hm) hExtM (by decide)
          (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H1 m1 hext hI1 =>
            khd_rdErr hI1 fun err1 => kf_dec1N_ok hLP 4
              (hQ t s 3#32 (if err1 ≠ 0#32 then err1 else 17#32) H1 m1
                (hMsWeak (msStep_mask (msStep_of_heapExt hext)))
                (fun _ => kf_msReach_envPin_mono hEnvPin hI1)
                (fun h => absurd h (by split <;> first | assumption | decide))))), fun _ _ hp => hp⟩
  · rw [ite_eq_right hfl0]; intro m1 hm1
    have hI1 := hflStep hfl0 m1 hm1
    let Qoff : Post [.bool, i32, i32] := fun (ok, r, _, ()) m2 => ∃ H2,
      MsStep cfgMs.R_env (rcAdd1 (rcAdd1 R t) s) (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H2) ∧
      (ok = false → AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc
        lkenv cfgMs rawBase extInv H2
        (rcAdd1 (rcAdd1 R t) s) A F 0 kf m2) ∧
      (ok = true → r = 2#32 ∧ AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap
        bud env oc lkenv cfgMs rawBase extInv H2
        (rcAdd1 (rcAdd1 R t) s) A F 0 kf m2)
    refine ⟨Qoff, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnOff),
      (lkTcFullRecBelow_iff Γext 9 _ _ _ _ _ _ _).mpr ⟨1, by omega,
        akf_offsetUndef_litApp_ok (extInv := extInv) hExtM hExtF hLiftExt hI1 ht hs hRs
          (by simp [akfCallExpr, lkMkAppSpine, lkExprAppNumArgs])
          fun _ _ _ H2 m2 hMs2 hF2 hT2 => ⟨H2, hMs2, hF2, hT2⟩⟩⟩, ?_⟩
    rintro ⟨okO, rO, ecO, ⟨⟩⟩ m2 ⟨H2, hMs02, hF2, hT2⟩
    cases okO
    · simp only [↓reduceIte]; exact kf_dec1N_ok hLP 4 (hQ t s 3#32 ecO H2 m2 (hMsWeak hMs02)
        (fun _ => kf_msReach_envPin_mono hEnvPin (akf_inv_to_ms (hF2 rfl)))
        fun _ => ⟨Or.inr (Or.inr rfl), akf_tcInv_envPin_mono hEnvPin (hF2 rfl),
          fun h => by cases h⟩)
    simp only [Bool.true_eq_false, ↓reduceIte]
    obtain ⟨rfl, hI2⟩ := hT2 rfl; rw [ite_eq_right (by decide)]
    have ht2 : LiveExprIn H2 t (.lit (.natVal claimRet)) :=
      liveExprIn_mask_iff.mp (liveExprIn_msStep hMs02 (rcReachMs_mask_iff.mpr hRt)
        (liveExprIn_mask_iff.mpr ht))
    have hs2 : LiveExprIn H2 s (akfCallExpr (encodeBytes progBytes) (encodeBytes fuelBytes)
      pinWorkCap) :=
      liveExprIn_mask_iff.mp (liveExprIn_msStep hMs02 (rcReachMs_mask_iff.mpr hRs)
        (liveExprIn_mask_iff.mpr hs))
    have hRt2 : RcReachMs cfgMs.R_env (rcAdd1 (rcAdd1 R t) s) H2 t :=
      kf_rcReachMs_step (akf_inv_to_ms hI1) hMs02 hRt
    have hRs2 : RcReachMs cfgMs.R_env (rcAdd1 (rcAdd1 R t) s) H2 s :=
      kf_rcReachMs_step (akf_inv_to_ms hI1) hMs02 hRs
    have hNoFv : ∀ {p eE}, LiveExprIn H2 p eE → lkDataHasFVar eE.data = false →
        lkTcFullStepPrev Γext 8 "lk_expr_has_fvar" [i64] [i32] (p, ()) m2
          (fun x m' => x.1 = 0#32 ∧ m' = m2) (fun _ _ _ _ => False) := fun hp hfv =>
      hLiftP (ex := Extern.mk "lk_expr_has_fvar" [i64] [i32]) (by mext)
        (hLiftExt (ex := Extern.mk "lk_expr_has_fvar" [i64] [i32]) (by mext) (by decide)
          (by decide) (kf_hasFVar_zero_ok (Q := fun x m' => x.1 = 0#32 ∧ m' = m2)
            (akf_inv_to_ms hI2) hp hfv ⟨rfl, rfl⟩))
    refine ⟨_, hNoFv ht2 (kf_dataHasFVar_lit _), ?_⟩
    rintro ⟨_, ⟨⟩⟩ m2a ⟨rfl, hm2a⟩; subst m2a; rw [ite_eq_right (by decide)]
    refine ⟨_, hNoFv hs2 (by
      exact kf_dataHasFVar_app (kf_dataHasFVar_app (kf_dataHasFVar_app (kf_dataHasFVar_app
        (kf_dataHasFVar_app (kf_dataHasFVar_const _ _) (kf_dataHasFVar_lit _))
        (kf_dataHasFVar_app (kf_dataHasFVar_const _ _) (kf_dataHasFVar_lit _)))
        (kf_dataHasFVar_app (kf_dataHasFVar_const _ _) (kf_dataHasFVar_lit _)))
        (kf_dataHasFVar_lit _)) (kf_dataHasFVar_const _ _)), ?_⟩
    rintro ⟨_, ⟨⟩⟩ m2b ⟨rfl, hm2b⟩; subst m2b; rw [ite_eq_right (by decide)]
    refine ⟨fun x m' => x.1 = 0#64 ∧ m' = m2,
      Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_whnfRem hFnRN),
        (lkTcFullRecBelow_iff Γext 9 _ _ _ _ _ _ _).mpr ⟨2, by omega,
          khd_reduceNatNone_ok hLiftExt (akf_inv_to_ms hI2) ht2
            (by simp [lkExprAppNumArgs]) (by simp [lkExprAppNumArgs])
            ⟨rfl, rfl⟩⟩⟩, ?_⟩
    rintro ⟨_, ⟨⟩⟩ m2c ⟨rfl, hm2c⟩; subst m2c; dsimp only [mAdoptTcOptRes]
    refine khd_rdErr (akf_inv_to_ms hI2) fun err1 => ?_
    by_cases he1 : err1 ≠ 0#32
    · rw [ite_eq_left he1, ite_eq_right (by decide)]
      exact kf_dec1N_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) 4
        (hQ t s 3#32 err1 H2 m2 (hMsWeak hMs02)
          (fun _ => kf_msReach_envPin_mono hEnvPin (akf_inv_to_ms hI2))
          fun h => absurd h he1)
    rw [ite_eq_right he1, ite_eq_left rfl]; refine ⟨fun x m' => x.1 = 0#64 ∧ m' = m2,
      Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_whnfRem hFnRN),
        (lkTcFullRecBelow_iff Γext 9 _ _ _ _ _ _ _).mpr ⟨2, by omega,
          khd_reduceNatNone_ok hLiftExt (akf_inv_to_ms hI2) hs2
            (by simp [akfCallExpr, lkMkAppSpine, lkExprAppNumArgs])
            (by simp [akfCallExpr, lkMkAppSpine, lkExprAppNumArgs]) ⟨rfl, rfl⟩⟩⟩, ?_⟩
    rintro ⟨_, ⟨⟩⟩ m2d ⟨rfl, hm2d⟩; subst m2d; dsimp only [mAdoptTcOptRes]
    refine khd_rdErr (akf_inv_to_ms hI2) fun err2 => ?_
    by_cases he2 : err2 ≠ 0#32
    · rw [ite_eq_left he2, ite_eq_right (by decide)]
      exact kf_dec1N_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) 4
        (hQ t s 3#32 err2 H2 m2 (hMsWeak hMs02)
          (fun _ => kf_msReach_envPin_mono hEnvPin (akf_inv_to_ms hI2))
          fun h => absurd h he2)
    rw [ite_eq_right he2, ite_eq_left rfl]
    let Qstep : Post [i64, i64, i32, i32] := fun (a', b', st, err, ()) m3 => ∃ H3,
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H2) (lkHeapMaskTwoZone H3) ∧
      (err ≠ 0#32 → SfTcMemSafeInvAtMemReachEx cfgMsOut rawBase extInv H3
        (rcAdd1 (rcAdd1 R a') b') A F 0 kf m3) ∧ (err = 0#32 → (st = 2#32 ∨ st = 3#32) ∧
        AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv
          cfgMsOut rawBase extInv H3 (rcAdd1 (rcAdd1 R a') b') A F 0 kf m3 ∧
        (st = 2#32 → IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
          (trNatLit claimRet) (akfCallVExpr (encodeBytes progBytes) (encodeBytes fuelBytes)
            pinWorkCap) (.const vNameNat [])))
    refine ⟨Qstep, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_defEqExt hFnLDS),
      (lkTcFullRecBelow_iff Γext 9 _ _ _ _ _ _ _).mpr ⟨8, by omega,
        lkTcFullRecEnv_defEqExt_intro hFnLDS ?_⟩⟩, ?_⟩
    · change leanTcLazyDeltaReductionStepSpec (lkTcFullStepPrev Γext 7)
        (cfgMs.rt, cfgMs.tc, t, s, ()) m2 Qstep (fun _ _ _ _ => False)
      dsimp only [leanTcLazyDeltaReductionStepSpec]
      obtain ⟨Rp1, Rp2, hmp1, hmp2⟩ := khds_tcStPool (akf_inv_to_ms hI2)
      refine ⟨cfgMs.st, Rp1, hmp1, cfgMs.pool, Rp2, hmp2, ?_⟩
      have hDt0 := hLiftExt (ex := Extern.mk "lk_tc_is_delta" [i64, i64] [i64]) (by mext)
        (by decide) (by decide) (sfMpzBoundLe_lift_asm
          (sfAssemblyCore_extraCompiledSpecs Ψ).has_isDelta _ _ _ _
          (msReach_isDelta_spec (Q := fun (ci, ()) m' => m' = m2 ∧ ci = 0#64) (akf_inv_to_ms hI2)
            ht2
            fun ci hci => ⟨rfl, Classical.byContradiction fun hne => by
              obtain ⟨_, _, _, _, _, hfn⟩ := hci hne; simp [lkExprGetAppFn] at hfn⟩))
      refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_is_delta" [i64, i64] [i64]) (by mext) hDt0, ?_⟩
      rintro ⟨_, ⟨⟩⟩ m2e ⟨hm2e, rfl⟩; subst m2e
      refine ⟨_, kfh_isDelta_unsatCall_ne0_ok hCfgEq.2.2.2.2.2.2.2.2.2.2.2 hLiftExt hEnvProbe hPins
        (akf_inv_to_ms hI2) hs2, ?_⟩
      rintro ⟨ds, ⟨⟩⟩ m2f ⟨hm2f, hds0⟩; subst m2f
      rw [ite_eq_right (fun h => hds0 h.2), ite_eq_right (fun h => h.1 rfl),
        ite_eq_left ⟨rfl, hds0⟩]
      refine ⟨fun x m' => x = (true, false, 0#64, 0#32, ()) ∧ m' = m2,
        Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnPrj),
          (lkTcFullRecBelow_iff Γext 8 _ _ _ _ _ _ _).mpr ⟨1, by omega,
            akf_tryUnfoldProjApp_nonProj_ok hLiftExt (akf_inv_to_ms hI2) ht2 hRt2
              (by simp [lkExprGetAppFn, lkExprTag]) ⟨rfl, rfl⟩⟩⟩, ?_⟩
      rintro ⟨_, _, _, _, ⟨⟩⟩ m2g ⟨hEqPrj, hm2g⟩; injection hEqPrj with h1 h2; subst h1
      injection h2 with h2 h3; subst h2; subst m2g
      simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]; dsimp only [mTcUnfoldWhnfCore]
      let Qunf : Post [i64] := fun (rawU, ()) m3 => ∃ H3,
        MsStep cfgMs.R_env (rcAdd1 (rcAdd1 R t) s) (lkHeapMaskTwoZone H2) (lkHeapMaskTwoZone H3) ∧
        (rawU = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMsOut rawBase extInv H3
          (rcAdd1 (rcAdd1 R t) s) A F 0 kf m3) ∧ (rawU ≠ 0#64 →
          AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv
            cfgMsOut rawBase extInv H3
            (rcAdd1 (rcAdd1 (rcAdd1 R t) s) rawU) A F 0 kf m3 ∧
          (LiveExprIn H3 rawU (.lit (.natVal stubRet)) ∨
            ∃ outE, LiveExprIn H3 rawU outE ∧ lkExprGetAppFn outE = kwPinEvalNbVal stubRet ∧
              lkExprAppNumArgs outE = 5))
      refine ⟨Qunf, hLiftP (ex := Extern.mk "lk_tc_unfold_definition" [i64, i64] [i64]) (by mext)
        (akf_unfoldDef_call_liveHit_ok api apiP ro Ψ_in Ψ Ψ1b hΨinM hΨM hΨLe hΨNb hCkM hDqM
          hkB5 hkBmax hFit hStub cfg cfgMs hCfgEq hTr hmE hBP hHooksNe hCb0 hCbBind hEnvPin
          hHeapPinOut hPinsEq hEvEq hPins hRecs hEqEnv hI2 hs2 hRs2
          fun r H3 m3 hMs3 hF3 hT3 => ⟨H3, hMs3, hF3, fun hr0 =>
            let ⟨hI3, hOut⟩ := hT3 hr0
            ⟨hI3, hOut.elim (fun h => Or.inl h.1) Or.inr⟩⟩), ?_⟩
      rintro ⟨uRaw, ⟨⟩⟩ m3 ⟨H3, hMs3, hF3, hT3⟩
      by_cases hu0 : uRaw = 0#64
      · subst hu0
        exact akf_adoptErrNe0_zero_ms (cfgMs := cfgMsOut) (extInv := extInv) hExtM hLP (hF3 rfl)
          fun ec H4 m4 hec hMs4 hI4 => kf_dec1N_ok hLP 4
            ⟨H4, hMsWeak (khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs3 hMs4), fun _ => hI4,
              fun h => absurd h hec⟩
      · obtain ⟨hI3, hOut3⟩ := hT3 hu0
        refine akf_adoptErrNe0_nz (cfgMs := cfgMsOut) (extInv := extInv) hExtM hExtF hLP hu0 hI3
          (fun ec H4 m4 hec hMs4 hI4 => kf_dec1N_ok hLP 4
            ⟨H4, hMsWeak (khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs3 hMs4),
              fun _ => akf_inv_to_ms hI4, fun h => absurd h hec⟩) ?_
        let Qws : Post [i64] := fun (ws, ()) m4 => ∃ H4,
          MsStep cfgMs.R_env (rcAdd1 (rcAdd1 (rcAdd1 R t) s) uRaw) (lkHeapMaskTwoZone H3)
            (lkHeapMaskTwoZone H4) ∧
          (ws = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMsOut rawBase extInv H4
            (rcAdd1 (rcAdd1 (rcAdd1 R t) s) uRaw) A F 0 kf m4) ∧
          (ws ≠ 0#64 → LiveExprIn H4 ws (.lit (.natVal stubRet)) ∧
            AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv
              cfgMsOut rawBase extInv H4
              (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R t) s) uRaw) ws) A F 0 kf m4)
        have hWhU : TypeChecker.EngineWpFullRec.lkTcFullRecBelow Γext 8 "lk_tc_whnf_core"
            [i64, i64, i32, i32] [i64] (cfgMs.tc, uRaw, 0#32, 1#32, ()) m3 Qws
            (fun _ _ _ _ => False) := by
          rcases hOut3 with hLit20 | ⟨outE, hout, hfn, hn5⟩
          · exact (lkTcFullRecBelow_iff Γext 8 _ _ _ _ _ _ _).mpr ⟨3, by omega,
              akf_whnfCoreEasy_ok (cfgMs := cfgMsOut) (extInv := extInv) hExtM hLiftExt hI3 hLit20
                (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
                fun r H4 m4 hMs4 hF4 hT4 => ⟨H4, hMs4, fun h => akf_inv_to_ms (hF4 h), fun hr0 =>
                  let ⟨hrEq, _, hkf', hI4⟩ := hT4 hr0
                  have hLit4 : LiveExprIn H4 uRaw (.lit (.natVal stubRet)) :=
                    liveExprIn_mask_iff.mp (liveExprIn_msStep hMs4
                      (TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
                      (liveExprIn_mask_iff.mpr hLit20))
                  ⟨hrEq ▸ hLit4, by subst hrEq; exact akf_inv_fuel_le (by omega) hI4⟩⟩⟩
          · have hRu : RcReachMs cfgMs.R_env (rcAdd1 (rcAdd1 (rcAdd1 R t) s) uRaw) H3 uRaw :=
              TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
            exact (lkTcFullRecBelow_iff Γext 8 _ _ _ _ _ _ _).mpr ⟨6, by omega,
              akf_whnfCore_evalNbBeta_ok (cfgMs := cfgMsOut) (extInv := extInv) api ro hΨM hΨLe
                hkB3 hkBmax hCfgEq.2.2.2.2.2.2.2.2.2.1 hExtM hExtF hI3 hout hRu hfn hn5
                fun _ H4 m4 hMs4 hF4 hT4 => ⟨H4, hMs4, hF4, hT4⟩⟩
        refine ⟨Qws, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnWC), hWhU⟩, ?_⟩
        rintro ⟨ws, ⟨⟩⟩ m4 ⟨H4, hMs4, hF4, hT4⟩
        by_cases hws0 : ws = 0#64
        · subst hws0
          exact akf_adoptErrNe0_zero_ms (cfgMs := cfgMsOut) (extInv := extInv) hExtM hLP (hF4 rfl)
            fun ec H5 m5 hec hMs5 hI5 => khds_decObj_inv (cfgMs := cfgMsOut) (extInv := extInv)
              hExtM hExtF hLP hI5 fun H6 m6 hMs6 hI6 => kf_dec1N_ok hLP 4
                ⟨H6, hMsWeak (khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs3
                  (khd_msStep_mask_trans_add1 (cfg := cfgMsOut) (akf_inv_to_ms hI3)
                    (msStep_weaken_add1 hMs4)
                    (khd_msStep_mask_trans_add1 (cfg := cfgMsOut) (hF4 rfl)
                      (msStep_weaken_add1 hMs5) hMs6))), fun _ => hI6, fun h => absurd h hec⟩
        · obtain ⟨hwsL, hI4⟩ := hT4 hws0
          refine akf_adoptErrNe0_nz (cfgMs := cfgMsOut) (extInv := extInv) hExtM hExtF hLP hws0 hI4
            (fun ec H5 m5 hec hMs5 hI5 => khds_decObj_inv (cfgMs := cfgMsOut) (extInv := extInv)
              hExtM hExtF hLP (akf_inv_to_ms hI5) fun H6 m6 hMs6 hI6 => kf_dec1N_ok hLP 4
                ⟨H6, hMsWeak (khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs3
                  (khd_msStep_mask_trans_add1 (cfg := cfgMsOut) (akf_inv_to_ms hI3)
                    (msStep_weaken_add1 hMs4)
                    (kf_msStep_trans_add2 (cfg := cfgMsOut) (akf_inv_to_ms hI4)
                      (msStep_weaken_add1 hMs5) hMs6))), fun _ => hI6, fun h => absurd h hec⟩) ?_
          have hSwap : rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R t) s) uRaw) ws =
              rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R t) ws) s) uRaw := by
            funext q; simp only [rcAdd1]; omega
          have hI4s : AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc
            lkenv cfgMsOut rawBase extInv H4
              (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R t) ws) s) uRaw) A F 0 kf m4 := hSwap ▸ hI4
          refine akf_decObj_ok (cfgMs := cfgMsOut) (extInv := extInv) hExtM hExtF hLP hI4s
            fun H5 m5 hMs5 hI5 => akf_decObj_ok (cfgMs := cfgMsOut) (extInv := extInv) hExtM hExtF
              hLP hI5 fun H6 m6 hMs6 hI6 => kf_dec1_ok hLP ?_
          have hMs24 : MsStep cfgMs.R_env (rcAdd1 R t) (lkHeapMaskTwoZone H2)
              (lkHeapMaskTwoZone H4) :=
            khd_msStep_mask_trans_add1 (akf_inv_to_ms hI2) (msStep_weaken_add1 hMs3)
              (msStep_weaken_add1 (msStep_weaken_add1 hMs4))
          have hMs46 : MsStep cfgMs.R_env (rcAdd1 (rcAdd1 R t) ws) (lkHeapMaskTwoZone H4)
              (lkHeapMaskTwoZone H6) :=
            kf_msStep_trans_add2 (cfg := cfgMsOut) (akf_inv_to_ms hI4s)
              (msStep_weaken_add1 hMs5) hMs6
          have hMs26 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H2) (lkHeapMaskTwoZone H6) :=
            kf_msStep_trans_add2 (akf_inv_to_ms hI2) (msStep_weaken_add1 hMs24)
              (msStep_weaken_add1 (msStep_weaken_add1 hMs46))
          have ht6 : LiveExprIn H6 t (.lit (.natVal claimRet)) := by
            have ht4 : LiveExprIn H4 t (.lit (.natVal claimRet)) :=
              liveExprIn_mask_iff.mp (liveExprIn_msStep hMs24
                (TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
                (liveExprIn_mask_iff.mpr ht2))
            exact liveExprIn_mask_iff.mp (liveExprIn_msStep hMs46
              (TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
              (liveExprIn_mask_iff.mpr ht4))
          have hws6 : LiveExprIn H6 ws (.lit (.natVal stubRet)) :=
            liveExprIn_mask_iff.mp (liveExprIn_msStep hMs46
              (TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
              (liveExprIn_mask_iff.mpr hwsL))
          dsimp only [leanTcDeltaStepQuick]
          let Qq : Post [.bool, i32, i32] := fun (okQ, q, errQ, ()) m7 =>
            AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv
              cfgMsOut rawBase extInv H6 (rcAdd1 (rcAdd1 R t) ws) A F 0 kf
              m7 ∧ (okQ = false → errQ ≠ 0#32) ∧ (okQ = true → q = 1#32 ∨ q = 0#32) ∧
            (okQ = true → q = 1#32 → IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
              (trNatLit claimRet) (trNatLit stubRet) (.const vNameNat []))
          refine ⟨Qq, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnQ),
            (lkTcFullRecBelow_iff Γext 8 _ _ _ _ _ _ _).mpr ⟨1, by omega,
              kfh_quickDefEq_natLits_ok (cfgMs := cfgMsOut) hRecs hLiftExt hI6 ht6 hws6
                fun _ _ _ m7 hI7 hec hq hDef => ⟨hI7, hec, hq, hDef⟩⟩⟩, ?_⟩
          rintro ⟨okQ, q, errQ, ⟨⟩⟩ m7 ⟨hI7, herrQ, hq7, hDef7⟩
          cases okQ
          · simp only [↓reduceIte]; exact kf_dec1N_ok hLP 4 ⟨H6, hMs26, fun _ => akf_inv_to_ms hI7,
              fun h => absurd h (herrQ rfl)⟩
          · simp only [Bool.true_eq_false, ↓reduceIte]; rcases hq7 rfl with rfl | rfl
            · rw [ite_eq_left rfl]; exact kf_dec1N_ok hLP 4 ⟨H6, hMs26, fun h => absurd rfl h,
                fun _ => ⟨Or.inl rfl, hI7, fun _ => (hDef7 rfl rfl).trans (.symm hCallDef20)⟩⟩
            · rw [ite_eq_right (by decide), ite_eq_left rfl]
              exact kf_dec1N_ok hLP 4 ⟨H6, hMs26, fun h => absurd rfl h,
                fun _ => ⟨Or.inr rfl, hI7, fun h => by cases h⟩⟩
    · rintro ⟨a', b', st, err, ⟨⟩⟩ m3 ⟨H3, hMs23, hF3, hT3⟩
      have hMs03 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H3) :=
        kf_msStep_trans_add2 (akf_inv_to_ms hI1) (hMsWeak hMs02) hMs23
      refine kf_dec1N_ok hLP 4 ?_
      dsimp only
      by_cases herr0 : err ≠ 0#32
      · rw [ite_eq_left herr0]; exact kf_dec1N_ok hLP 4 (kf_dec1N_ok hLP 2
          (hQ a' b' 3#32 err H3 m3 hMs03 (fun _ => hF3 herr0) (fun h => absurd h herr0)))
      · have herrEq : err = 0#32 := Decidable.of_not_not herr0; subst herrEq
        rw [ite_eq_right (by decide)]; obtain ⟨hst, hI3, hDef3⟩ := hT3 rfl
        rcases hst with rfl | rfl
        · rw [ite_eq_right (by decide), ite_eq_left rfl]; exact kf_dec1N_ok hLP 4 (kf_dec1N_ok hLP 2
            (hQ a' b' 1#32 0#32 H3 m3 hMs03 (fun h => absurd rfl h)
              fun _ => ⟨Or.inl rfl, hI3, fun _ => hDef3 rfl⟩))
        · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
          exact kf_dec1N_ok hLP 4 (kf_dec1N_ok hLP 2
            (hQ a' b' 0#32 0#32 H3 m3 hMs03 (fun h => absurd rfl h)
              fun _ => ⟨Or.inr (Or.inl rfl), hI3, fun h => by cases h⟩))

/-- **Live-Kissat `lean__tc_is_def_eq(rt, tc, lit(claimRet), (akfCallExpr (encodeBytes progBytes)
    (encodeBytes fuelBytes) pinWorkCap))`** (depth `11`) at
unrestricted `kf` (including `kf = 128`):
- Dispatches REAL LIVE Kissat Mode-V `bv_solve_bytes_buf` HIT (plus 5-λ beta-reduction on MISS),
- On `ok = true ∧ eq = true`: proves Full-CIC
  `IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] (trNatLit claimRet) (akfCallVExpr
    (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap)
  (.const vNameNat [])` AND preserves `AkfTcInv`!
- On `ok = true ∧ eq = false`: preserves `AkfTcInv`!
- On `ok = false`: preserves `SfTcMemSafeInvAtMemReachEx`! -/
public theorem akf_isDefEq_lit_call_liveHit_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_in Ψ Ψ1b : CodeSpecEnv)
    (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hCkM : SpecMono (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    {kB : Nat} (hkB5 : minFloor + 5 * stepCost ≤ kB) (hkBmax : kB ≤ maxB)
    {progBytes fuelBytes : List UInt8} {pinWorkCap stubRet : Nat}
    (hFit : progBytes.length + fuelBytes.length + pinWorkCap ≤ qbe3MaxBytes)
    (hStub : ∀ rc : UInt64, NativeBinAlignedSlabIndep bvSolveVerifiedBin
        (ByteArray.mk progBytes.toArray) (ByteArray.mk fuelBytes.toArray) pinWorkCap rc →
      rc.toNat = stubRet)
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {okV : List LkName → Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv (fun _ => 0) okV)
    (cfgMs : SfTcMemSafeCfg)
    (hCfgEq : cfgMs.tc = cfg.base.tc ∧ cfgMs.st = cfg.base.st ∧ cfgMs.rt = cfg.base.rt ∧
      cfgMs.pool = cfg.base.pool ∧ cfgMs.envP = cfg.base.envP ∧ cfgMs.envVer = cfg.base.envVer ∧
      cfgMs.hooks = cfg.base.hooks ∧ cfgMs.defSafety = cfg.base.defSafety ∧
      cfgMs.natMax = cfg.base.natMax ∧ cfgMs.M = 0 ∧ cfgMs.R_env = cfg.R_env ∧ cfgMs.lkenv = lkenv)
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec t s : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rest : Bag}
    {rawBase rawOuter A : AllocMap} {F_outer F : Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {kf claimRet : Nat} {m : Mem 64}
    {Q : Post [.bool, .bool, i32]}
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hHooksNe : cfg.base.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hEnvPin : ∀ mEnv, cfgMs.envMemPin mEnv →
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv)
    (hEnvProbe : ∀ mEnv, cfgMs.envMemPin mEnv →
      ∀ es cap slots R0, (cell64 cfgMs.envP es ⋆ cell64 (cfgMs.envP + 8#64) cap ⋆
        Env.Spec.lkEnvEntriesMem es slots ⋆ R0) mEnv → slots.length = cap.toNat →
        LkEnvProbeWf (slots.map UnivTcCicEnvWpBase.lkEnvEntryToSlot))
    (hHeapPinOut : ∀ H_r, cfgMs.heapEnvPin H_r)
    (hPinsEq : mvM.pins =
      ((kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet).map fun p
        => ⟨p.name, p.expected, p.pinKind⟩))
    (hEvEq : mvM.evalWpName = some (lkStrName1 "evalNativeBinRc"))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes)
      pinWorkCap stubRet))
    (hRecs : V2ArbKissatPinnedEnvRecsOk (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap
      stubRet bud env) (hEqEnv : KfEqEnvOk bud lkenv)
    (hm : AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv cfgMs
      rawBase
      (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
        mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
        rawOuter F_outer 0#32) H R A F 0 kf m)
    (ht : LiveExprIn H t (.lit (.natVal claimRet))) (hs : LiveExprIn H s (akfCallExpr (encodeBytes
      progBytes) (encodeBytes fuelBytes) pinWorkCap))
    (hRt : RcReachMs cfgMs.R_env R H t) (hRs : RcReachMs cfgMs.R_env R H s)
    (hQ : ∀ ok eq ec H' m',
      let cfgMsOut : SfTcMemSafeCfg :=
        { cfgMs with envMemPin := lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins }
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (ok = false → SfTcMemSafeInvAtMemReachEx cfgMsOut rawBase
        (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
          mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
          rawOuter F_outer 0#32) H' R A F 0 kf m') → (ok = true →
        AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv
          cfgMsOut rawBase
          (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt
            hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM
            rest rawOuter F_outer 0#32) H' R A F 0 kf m' ∧
        (eq = true → IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
          (trNatLit claimRet) (akfCallVExpr (encodeBytes progBytes) (encodeBytes fuelBytes)
            pinWorkCap) (.const vNameNat []))) → Q (ok, eq, ec, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    lkTcFullRecEnv (semAt Γ1b kB) 11 "lean__tc_is_def_eq" [i64, i64, i64, i64]
      [.bool, .bool, i32] (cfgMs.rt, cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γext := semAt Γ1b kB
  let extInv := SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx
    tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
    rawOuter F_outer 0#32
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hkB3 : minFloor + 3 * stepCost ≤ kB := by omega
  have hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex h1 h2 {xs m0 Q0} h =>
      sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe hkB3 hkBmax ex hex h1 h2 xs m0 Q0 _ _ h
  have hLiftP : ∀ {n : Nat} {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext n ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {_ ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hLP : ∀ {n : Nat} {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        lkTcFullStepPrev Γext n ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {_ _} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)
  have hExtM : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0 := fun hle h => khd_extInv_mono hle h
  have hExtF : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0) :=
    fun h => khd_extInv_framed h
  have hFnLn : lean__tc_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnCore : lean__tc_is_def_eq_core ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mfn
  have hFnQ : lean__tc_quick_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnPI : lean__tc_is_def_eq_proof_irrel ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mfn
  have hFnWC : lk_tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnLD : lean__tc_lazy_delta_reduction ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mfn
  have hTrCall : TrExprS env lkenv [] .empty (akfCallExpr (encodeBytes progBytes) (encodeBytes
    fuelBytes) pinWorkCap) (akfCallVExpr (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap)
    :=
    (akfThm_tr_and_types hTr hPins hRecs hEqEnv claimRet).1
  refine lkTcFullRecEnv_core_intro hFnLn ?_
  change leanTcIsDefEqSpec (lkTcFullStepPrev Γext 10) (cfgMs.rt, cfgMs.tc, t, s, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [leanTcIsDefEqSpec]
  let cfgMsOut : SfTcMemSafeCfg :=
    { cfgMs with envMemPin := lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins }
  let Qc : Post [.bool, .bool, i32] := fun (ok, eq, _, ()) m1 => ∃ H1,
    MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) ∧
    (ok = false → SfTcMemSafeInvAtMemReachEx cfgMsOut rawBase extInv H1 R A F 0 kf m1) ∧
    (ok = true → AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc
      lkenv cfgMsOut rawBase extInv H1 R A F 0 kf m1 ∧
      (eq = true → IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
        (trNatLit claimRet) (akfCallVExpr (encodeBytes progBytes) (encodeBytes fuelBytes)
          pinWorkCap) (.const vNameNat [])))
  refine ⟨Qc, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_defEqExt hFnCore),
    (lkTcFullRecBelow_iff Γext 11 _ _ _ _ _ _ _).mpr ⟨10, by omega,
      lkTcFullRecEnv_defEqExt_intro hFnCore ?_⟩⟩, ?_⟩
  · change leanTcIsDefEqCoreSpec (lkTcFullStepPrev Γext 9) (cfgMs.rt, cfgMs.tc, t, s, ()) m Qc
      (fun _ _ _ _ => False)
    dsimp only [leanTcIsDefEqCoreSpec]
    refine akf_scopedEnter_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hm
      (fun m1 hI1 => akf_tcErrCode_ok
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI1 (by decide)
        fun _ m2 hI2 => ⟨H, msStep_refl _ _ _,
          fun _ => kf_msReach_envPin_mono hEnvPin (akf_inv_to_ms hI2), fun h => by cases h⟩)
      fun kf1 m1 hkf1 hI1 => ?_
    have hSync := hLiftExt (ex := Extern.mk "lk_tc_sync_env" [i64] []) (by mext) (by decide)
      (by decide) (sfMpzBoundLe_lift_asm hC.hLower.hSyncEnv _ _ _ _
        (msReach_syncEnv_spec (Q := fun () m' => m' = m1) (akf_inv_to_ms hI1) rfl))
    refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_sync_env" [i64] []) (by mext) hSync, ?_⟩
    rintro ⟨⟩ m1a hm1a; subst hm1a
    let Qq0 : Post [.bool, i32, i32] := fun (okQ, rQ, _, ()) m2 =>
      AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv cfgMs
        rawBase extInv H R A F 0 kf1 m2 ∧ (okQ = true → rQ = 1#32 ∨ rQ = 2#32) ∧
      (okQ = true → rQ = 1#32 → IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
        (trNatLit claimRet) (akfCallVExpr (encodeBytes progBytes) (encodeBytes fuelBytes)
          pinWorkCap) (.const vNameNat []))
    refine ⟨Qq0, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnQ),
      (lkTcFullRecBelow_iff Γext 10 _ _ _ _ _ _ _).mpr ⟨1, by omega,
        akf_quickDefEq_ok hLiftExt hI1 ht hs
          (Or.inr (Or.inl (by intro h; simp [lkExprTag, akfCallExpr, lkMkAppSpine] at h)))
          fun okQ rQ _ m2 hI2 hr _ hHit => ⟨hI2, hr, fun hok hr1 => by
            rcases hHit hok hr1 with heqv | ⟨t', s', T, ht', hs', hDef⟩
            · unfold akfCallExpr lkMkAppSpine LkExpr.eqv LkExpr.eqWith at heqv
              cases heqv
            · have h1 := kfh_tr_det ht' .lit trivial
              have h2 := kfh_tr_det hs' hTrCall
                ⟨⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, ⟨trivial, trivial⟩⟩, trivial⟩, trivial⟩
              subst h1; subst h2
              exact .defeq_cast hDef (kfh_trNatLit_nat_ty hRecs claimRet)⟩⟩⟩, ?_⟩
    rintro ⟨okQ, rQ, _, ⟨⟩⟩ m2 ⟨hI2, hrQ, hDefQ⟩
    cases okQ
    · simp only [↓reduceIte]
      exact akf_recExit_ok hI2 fun m3 hI3 =>
        ⟨H, msStep_refl _ _ _,
          fun _ => kf_msReach_envPin_mono hEnvPin (msReach_fuel_le (by omega) (akf_inv_to_ms hI3)),
          fun h => by cases h⟩
    · simp only [Bool.true_eq_false, ↓reduceIte]
      by_cases hr2 : rQ ≠ 2#32
      · rw [ite_eq_left hr2]
        have hr1 : rQ = 1#32 := (hrQ rfl).resolve_right hr2; subst hr1
        exact akf_recExit_ok hI2 fun m3 hI3 =>
          ⟨H, msStep_refl _ _ _, (fun h => by cases h),
            fun _ => ⟨akf_tcInv_envPin_mono hEnvPin (akf_inv_fuel_le (by omega) hI3),
              fun _ => hDefQ rfl rfl⟩⟩
      · have hrEq2 : rQ = 2#32 := Decidable.of_not_not hr2; subst hrEq2
        rw [ite_eq_right (by decide)]
        have hNoFvT : lkTcFullStepPrev Γext 9 "lk_expr_has_fvar" [i64] [i32] (t, ()) m2
            (fun x m' => x.1 = 0#32 ∧ m' = m2) (fun _ _ _ _ => False) :=
          hLiftP (ex := Extern.mk "lk_expr_has_fvar" [i64] [i32]) (by mext)
            (hLiftExt (ex := Extern.mk "lk_expr_has_fvar" [i64] [i32]) (by mext) (by decide)
              (by decide) (kf_hasFVar_zero_ok (Q := fun x m' => x.1 = 0#32 ∧ m' = m2)
                (akf_inv_to_ms hI2) ht (kf_dataHasFVar_lit _) ⟨rfl, rfl⟩))
        refine ⟨_, hNoFvT, ?_⟩; rintro ⟨_, ⟨⟩⟩ m2a ⟨rfl, hm2a⟩; subst m2a
        rw [ite_eq_right (by decide)]
        have hNotBT := hLiftExt (ex := Extern.mk "lk_tc_is_bool_true" [i64] [i32]) (by mext)
          (by decide) (by decide) (kf_isBoolTrue_nonConst_zero_ok
            (Q := fun (b, ()) m' => m' = m2 ∧ b = 0#32) (akf_inv_to_ms hI2) hs
            (by simp [akfCallExpr, lkMkAppSpine, lkExprTag]) ⟨rfl, rfl⟩)
        refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_is_bool_true" [i64] [i32]) (by mext) hNotBT, ?_⟩
        rintro ⟨_, ⟨⟩⟩ m2b ⟨hm2b, rfl⟩; subst m2b; rw [ite_eq_left rfl]
        dsimp only [leanTcDefEqCoreAfterBool]
        let Qpi : Post [.bool, i32, i32] := fun (okP, piR, _, ()) m3 => ∃ H3,
          MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H3) ∧
          (okP = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H3 R A F 0 kf1 m3) ∧
          (okP = true → piR = 2#32 ∧
            AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv
              cfgMs rawBase extInv H3 R A F 0 kf1 m3)
        refine ⟨Qpi, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnPI),
          (lkTcFullRecBelow_iff Γext 10 _ _ _ _ _ _ _).mpr ⟨7, by omega,
            akf_proofIrrel_leaf_ok (extInv := extInv) (u := .succ .zero) api ro hΨM hΨLe hkB3 hkBmax
              hCfgEq.2.2.2.2.2.2.2.2.2.2.2 hExtM hExtF hPins hEqEnv hI2 ht hRt
              (Or.inl ⟨_, rfl⟩) (by simp [akfExpectedTy])
              (Or.inr (Or.inr ⟨lkStrName1 "Nat", [], rfl⟩))
              (by unfold akfExpectedTy; simp) (by decide)
              fun _ _ _ H3 m3 hMs3 hF3 hT3 => ⟨H3, hMs3, hF3, hT3⟩⟩⟩, ?_⟩
        rintro ⟨okP, piR, _, ⟨⟩⟩ m3 ⟨H3, hMs3, hF3, hT3⟩
        cases okP
        · simp only [↓reduceIte]
          exact khds_recExit_inv (hF3 rfl) fun m4 hI4 =>
            ⟨H3, hMs3, fun _ => kf_msReach_envPin_mono hEnvPin (msReach_fuel_le (by omega) hI4),
              fun h => by cases h⟩
        · simp only [Bool.true_eq_false, ↓reduceIte]
          obtain ⟨rfl, hI3⟩ := hT3 rfl; rw [ite_eq_right (by decide)]
          have ht3 : LiveExprIn H3 t (.lit (.natVal claimRet)) :=
            liveExprIn_mask_iff.mp (liveExprIn_msStep hMs3 (rcReachMs_mask_iff.mpr hRt)
              (liveExprIn_mask_iff.mpr ht))
          have hs3 : LiveExprIn H3 s (akfCallExpr (encodeBytes progBytes) (encodeBytes fuelBytes)
            pinWorkCap) :=
            liveExprIn_mask_iff.mp (liveExprIn_msStep hMs3 (rcReachMs_mask_iff.mpr hRs)
              (liveExprIn_mask_iff.mpr hs))
          let Qwt : Post [i64] := fun (raw, ()) m4 => ∃ H4,
            MsStep cfgMs.R_env R (lkHeapMaskTwoZone H3) (lkHeapMaskTwoZone H4) ∧
            (raw = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H4 R A F 0 kf1 m4) ∧
            (raw ≠ 0#64 → raw = t ∧
              AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv
                cfgMs rawBase extInv H4 (rcAdd1 R t) A F 0 kf1 m4)
          refine ⟨Qwt, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnWC),
            (lkTcFullRecBelow_iff Γext 10 _ _ _ _ _ _ _).mpr ⟨3, by omega,
              akf_whnfCoreEasy_ok (extInv := extInv) hExtM hLiftExt hI3 ht3
                (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
                fun _ H4 m4 hMs4 hF4 hT4 => ⟨H4, hMs4, fun h => akf_inv_to_ms (hF4 h), fun hr0 =>
                  let ⟨hrEq, _, hkf', hI4⟩ := hT4 hr0
                  ⟨hrEq, akf_inv_fuel_le (by omega) hI4⟩⟩⟩⟩, ?_⟩
          rintro ⟨tN0, ⟨⟩⟩ m4 ⟨H4, hMs4, hF4, hT4⟩
          by_cases htN0 : tN0 = 0#64
          · subst htN0
            exact akf_adoptErrNe0_zero_ms (extInv := extInv) hExtM
              (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) (hF4 rfl)
              fun _ H5 m5 _ hMs5 hI5 => khds_recExit_inv hI5 fun m6 hI6 =>
                ⟨H5, khd_msStep_mask_trans (akf_inv_to_ms hm) hMs3
                  (khd_msStep_mask_trans (akf_inv_to_ms hI3) hMs4 hMs5),
                  fun _ => kf_msReach_envPin_mono hEnvPin (msReach_fuel_le (by omega) hI6),
                  fun h => by cases h⟩
          · obtain ⟨htEq, hI4⟩ := hT4 htN0; subst tN0
            refine akf_adoptErrNe0_nz (extInv := extInv) hExtM hExtF
              (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) htN0 hI4
              (fun _ H5 m5 _ hMs5 hI5 => khds_recExit_inv (akf_inv_to_ms hI5) fun m6 hI6 =>
                ⟨H5, khd_msStep_mask_trans (akf_inv_to_ms hm) hMs3
                  (khd_msStep_mask_trans (akf_inv_to_ms hI3) hMs4 hMs5),
                  fun _ => kf_msReach_envPin_mono hEnvPin (msReach_fuel_le (by omega) hI6),
                  fun h => by cases h⟩) ?_
            have hMs04 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H4) :=
              khd_msStep_mask_trans (akf_inv_to_ms hm) hMs3 hMs4
            have hs4 : LiveExprIn H4 s (akfCallExpr (encodeBytes progBytes) (encodeBytes fuelBytes)
              pinWorkCap) :=
              liveExprIn_mask_iff.mp (liveExprIn_msStep hMs04 (rcReachMs_mask_iff.mpr hRs)
                (liveExprIn_mask_iff.mpr hs))
            have hRs4 : RcReachMs cfgMs.R_env (rcAdd1 R t) H4 s :=
              UnivTcTotalTermBase.rcReachMs_add1 (kf_rcReachMs_step (akf_inv_to_ms hm) hMs04 hRs)
            obtain ⟨dvE, hfindE, _, _⟩ := kfh_evalNb_pin_defn hPins
            let Qws : Post [i64] := fun (raw, ()) m5 => ∃ H5,
              MsStep cfgMs.R_env (rcAdd1 R t) (lkHeapMaskTwoZone H4) (lkHeapMaskTwoZone H5) ∧
              (raw = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H5
                (rcAdd1 R t) A F 0 kf1 m5) ∧ (raw ≠ 0#64 → raw = s ∧
                AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv
                  cfgMs rawBase extInv H5
                  (rcAdd1 (rcAdd1 R t) s) A F 0 kf1 m5)
            refine ⟨Qws, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnWC),
              (lkTcFullRecBelow_iff Γext 10 _ _ _ _ _ _ _).mpr ⟨6, by omega,
                akf_whnfCore_appNonRec_ok (extInv := extInv) api ro hΨM hΨLe hkB3 hkBmax hExtM
                  hExtF hI4 hs4 hRs4
                  (by simp [akfCallExpr, lkMkAppSpine, lkExprAppNumArgs])
                  (by unfold akfCallExpr lkMkAppSpine lkExprGetAppFn; rfl)
                  ⟨(fun h => by unfold lkStrName1 lkStrName2 at h; injection h with h; cases h),
                   (fun h => by unfold lkStrName1 lkStrName2 at h; injection h with h; cases h)⟩
                  (fun ci hci rv hrv => by
                    rw [hCfgEq.2.2.2.2.2.2.2.2.2.2.2, hfindE] at hci
                    injection hci with h; rw [← h] at hrv; cases hrv)
                  fun _ H5 m5 hMs5 hF5 hT5 => ⟨H5, hMs5, hF5, fun hr0 =>
                    let ⟨hrEq, _, hkf', hI5⟩ := hT5 hr0
                    ⟨hrEq, akf_inv_fuel_le (by omega) hI5⟩⟩⟩⟩, ?_⟩
            rintro ⟨sN0, ⟨⟩⟩ m5 ⟨H5, hMs5, hF5, hT5⟩
            by_cases hsN0 : sN0 = 0#64
            · subst hsN0
              exact akf_adoptErrNe0_zero_ms (extInv := extInv) hExtM
                (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) (hF5 rfl)
                fun _ H6 m6 _ hMs6 hI6 => khds_decObj_inv (extInv := extInv) hExtM hExtF
                  (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI6
                  fun H7 m7 hMs7 hI7 => khds_recExit_inv hI7 fun m8 hI8 =>
                    ⟨H7, khd_msStep_mask_trans (akf_inv_to_ms hm) hMs04
                      (khd_msStep_mask_trans_add1 (akf_inv_to_ms hI4) (msStep_weaken_add1 hMs5)
                        (khd_msStep_mask_trans_add1 (hF5 rfl) (msStep_weaken_add1 hMs6) hMs7)),
                      fun _ => kf_msReach_envPin_mono hEnvPin (msReach_fuel_le (by omega) hI8),
                      fun h => by cases h⟩
            · obtain ⟨hsEq, hI5⟩ := hT5 hsN0; subst sN0
              refine akf_adoptErrNe0_nz (extInv := extInv) hExtM hExtF
                (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hsN0 hI5
                (fun _ H6 m6 _ hMs6 hI6 => khds_decObj_inv (extInv := extInv) hExtM hExtF
                  (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                  (akf_inv_to_ms hI6) fun H7 m7 hMs7 hI7 => khds_recExit_inv hI7 fun m8 hI8 =>
                    ⟨H7, khd_msStep_mask_trans (akf_inv_to_ms hm) hMs04
                      (khd_msStep_mask_trans_add1 (akf_inv_to_ms hI4) (msStep_weaken_add1 hMs5)
                        (kf_msStep_trans_add2 (akf_inv_to_ms hI5) (msStep_weaken_add1 hMs6) hMs7)),
                      fun _ => kf_msReach_envPin_mono hEnvPin (msReach_fuel_le (by omega) hI8),
                      fun h => by cases h⟩) ?_
              rw [ite_eq_right (by simp)]
              have hMs05 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H5) :=
                khd_msStep_mask_trans (akf_inv_to_ms hm) hMs04 (msStep_weaken_add1 hMs5)
              have ht5 : LiveExprIn H5 t (.lit (.natVal claimRet)) :=
                liveExprIn_mask_iff.mp (liveExprIn_msStep hMs05 (rcReachMs_mask_iff.mpr hRt)
                  (liveExprIn_mask_iff.mpr ht))
              have hs5 : LiveExprIn H5 s (akfCallExpr (encodeBytes progBytes) (encodeBytes
                fuelBytes) pinWorkCap) :=
                liveExprIn_mask_iff.mp (liveExprIn_msStep hMs05 (rcReachMs_mask_iff.mpr hRs)
                  (liveExprIn_mask_iff.mpr hs))
              have hRt5 : RcReachMs cfgMs.R_env (rcAdd1 (rcAdd1 R t) s) H5 t :=
                TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
              have hRs5 : RcReachMs cfgMs.R_env (rcAdd1 (rcAdd1 R t) s) H5 s :=
                TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
              let Qld : Post [i64, i64, i32, i32] := fun (tN, sN, dSt, dErr, ()) m6 => ∃ H6,
                MsStep cfgMs.R_env R (lkHeapMaskTwoZone H5) (lkHeapMaskTwoZone H6) ∧
                (dErr ≠ 0#32 → SfTcMemSafeInvAtMemReachEx cfgMsOut rawBase extInv H6
                  (rcAdd1 (rcAdd1 R tN) sN) A F 0 kf1 m6) ∧
                (dErr = 0#32 → (dSt = 1#32 ∨ dSt = 0#32 ∨ dSt = 3#32) ∧
                  AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc
                    lkenv cfgMsOut rawBase extInv H6
                    (rcAdd1 (rcAdd1 R tN) sN) A F 0 kf1 m6 ∧
                  (dSt = 1#32 → IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
                    (trNatLit claimRet) (akfCallVExpr (encodeBytes progBytes) (encodeBytes
                      fuelBytes) pinWorkCap) (.const vNameNat [])))
              refine ⟨Qld, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_defEqExt hFnLD),
                (lkTcFullRecBelow_iff Γext 10 _ _ _ _ _ _ _).mpr ⟨9, by omega,
                  kfh_lazyDelta_lit_unsatCall_liveHit_ok api apiP ro Ψ_in Ψ Ψ1b hΨinM hΨM hΨLe
                    hΨNb hCkM hDqM hkB5 hkBmax hFit hStub cfg cfgMs hCfgEq hTr hmE hBP hHooksNe
                    hCb0 hCbBind
                    hEnvPin hEnvProbe hHeapPinOut hPinsEq hEvEq hPins hRecs hEqEnv hI5
                    ht5 hs5 hRt5 hRs5 fun _ _ _ _ H6 m6 hMs6 hF6 hT6 => ⟨H6, hMs6, hF6, hT6⟩⟩⟩, ?_⟩
              rintro ⟨tN, sN, dSt, dErr, ⟨⟩⟩ m6 ⟨H6, hMs6, hF6, hT6⟩
              refine kf_dec1N_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                4 ?_
              dsimp only
              have hMs06 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H6) :=
                khd_msStep_mask_trans (akf_inv_to_ms hm) hMs05 hMs6
              by_cases herr0 : dErr ≠ 0#32
              · rw [ite_eq_left herr0]
                have hF6s : SfTcMemSafeInvAtMemReachEx cfgMsOut rawBase extInv H6
                    (rcAdd1 (rcAdd1 R sN) tN) A F 0 kf1 m6 := by
                  rw [show rcAdd1 (rcAdd1 R sN) tN = rcAdd1 (rcAdd1 R tN) sN by
                    funext q; simp only [rcAdd1]; omega]; exact hF6 herr0
                exact kf_dec1N_ok
                  (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) 2
                  (khds_decObj_inv (cfgMs := cfgMsOut) (extInv := extInv) hExtM hExtF
                    (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hF6s
                    fun H7 m7 hMs7 hI7 => khds_decObj_inv (cfgMs := cfgMsOut) (extInv := extInv)
                      hExtM hExtF (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                      hI7 fun H8 m8 hMs8 hI8 => kf_dec1N_ok
                        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) 2
                        (khds_recExit_inv (cfgMs := cfgMsOut) hI8 fun m9 hI9 =>
                          ⟨H8, khd_msStep_mask_trans (akf_inv_to_ms hm) hMs06
                            (kf_msStep_trans_add2 (cfg := cfgMsOut) hF6s
                              (msStep_weaken_add1 hMs7) hMs8),
                            fun _ => msReach_fuel_le (by omega) hI9, fun h => by cases h⟩))
              · have herrEq : dErr = 0#32 := Decidable.of_not_not herr0; subst herrEq
                rw [ite_eq_right (by decide)]
                obtain ⟨hdst, hI6, hDef6⟩ := hT6 rfl
                have hdNe2 : dSt ≠ 2#32 := by
                  rcases hdst with rfl | rfl | rfl <;> decide
                rw [ite_eq_left hdNe2]
                have hI6s : AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud
                  env oc lkenv cfgMsOut rawBase extInv H6
                    (rcAdd1 (rcAdd1 R sN) tN) A F 0 kf1 m6 := by
                  rw [show rcAdd1 (rcAdd1 R sN) tN = rcAdd1 (rcAdd1 R tN) sN by
                    funext q; simp only [rcAdd1]; omega]; exact hI6
                exact akf_clean_ok (cfgMs := cfgMsOut) (extInv := extInv) hExtM hExtF
                  (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI6s
                  fun H7 m7 hMs7 hI7 => ⟨H7, khd_msStep_mask_trans (akf_inv_to_ms hm) hMs06 hMs7,
                    (fun h => by cases h), fun _ => ⟨akf_inv_fuel_le (by omega) hI7, fun hdec => by
                      have h1 : dSt = 1#32 := of_decide_eq_true hdec
                      exact hDef6 h1⟩⟩
  · rintro ⟨ok, eq, ec, ⟨⟩⟩ m1 ⟨H1, hMs1, hF1, hT1⟩
    cases ok
    · simp only [↓reduceIte]; exact hQ false false ec H1 m1 hMs1 hF1 (fun h => by cases h)
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨hI1, hDef1⟩ := hT1 rfl
      cases eq
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hQ true false 0#32 H1 m1 hMs1 (fun h => by cases h)
          fun _ => ⟨hI1, fun h => by cases h⟩
      · simp only [↓reduceIte]
        obtain ⟨Rp1, Rp2, hmp1, hmp2⟩ := khds_tcStPool (akf_inv_to_ms hI1)
        refine ⟨cfgMs.st, Rp1, hmp1, cfgMs.pool, Rp2, hmp2, ?_⟩
        have ht1 : LiveExprIn H1 t (.lit (.natVal claimRet)) :=
          liveExprIn_mask_iff.mp (liveExprIn_msStep hMs1 (rcReachMs_mask_iff.mpr hRt)
            (liveExprIn_mask_iff.mpr ht))
        have hs1 : LiveExprIn H1 s (akfCallExpr (encodeBytes progBytes) (encodeBytes fuelBytes)
          pinWorkCap) :=
          liveExprIn_mask_iff.mp (liveExprIn_msStep hMs1 (rcReachMs_mask_iff.mpr hRs)
            (liveExprIn_mask_iff.mpr hs))
        exact ⟨_, hLiftP (ex := Extern.mk "lk_expr_pset_insert" [i64, i64, i64, i64, i64] [i32])
          (by mext) (hLiftExt
            (ex := Extern.mk "lk_expr_pset_insert" [i64, i64, i64, i64, i64] [i32])
            (by mext) (by decide) (by decide)
            (UnivMpzBoundLeEnv.sfMpzBoundLe_lift_extra (by
              unfold UnivMpzBoundLeEnv.sfMpzBoundLeExtraSpecs
              iterate 36 apply List.mem_cons_of_mem
              exact List.mem_cons_self) _ _ _ _
              (akf_psetInsert_defEq_ok (cfg := cfgMsOut) (extInv := extInv) hI1 hExtM ht1 hs1
                .lit hTrCall (hDef1 rfl) fun ins H2 m2 hMs2 hI2 => by
                  dsimp only
                  have hMs02 := khd_msStep_mask_trans (akf_inv_to_ms hm) hMs1 hMs2
                  by_cases hi2 : ins = 2#32
                  · rw [ite_eq_left hi2]
                    exact akf_failOom_ok (cfgMs := cfgMsOut)
                      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI2
                      fun ec2 m3 hI3 => hQ false false ec2 H2 m3 hMs02
                        (fun _ => akf_inv_to_ms hI3) (fun h => by cases h)
                  · rw [ite_eq_right hi2]
                    exact hQ true true 0#32 H2 m2 hMs02 (fun h => by cases h)
                      fun _ => ⟨hI2, fun _ => hDef1 rfl⟩))), fun _ _ hp => hp⟩

#assert_std3 akf_defEq_valTy_thmType_of_litCall
#assert_std3 akf_etaExp_nonRec_ok
#assert_std3 akf_etaStruct_nonCtor_ok
#assert_std3 akf_unitLike_valTy_false_ok
#assert_std3 akf_isDefEq_lit_call_liveHit_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksHitDefEq
