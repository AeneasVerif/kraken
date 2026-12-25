/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseTcBridge
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatSoundCbLive
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundPlainZone
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepInd
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Stage-1/3 Semantic Close — Plain & Live Kissat Mode-V `hAllTc` & `TcCastMeta`
(`SingleFile/UnivV2IndObsStage13SemTc`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Direct `GEnvIndState` → `TcCastMeta` Discharges (Stage 1 & Stage 3):**
   - `v2Obs_tcCastMeta_of_gEnvIndState`: constructs `TcCastMeta (fun k => k ≤ 8) budSub env
     (fun _ _ _ _ _ _ => False) lkenv` directly from `GEnvIndState boundedHierarchy8 budSub env`
     and `DefEqsConstInvB budSub env` (discharging `DefEqsPiInvCastB`, `DefEqsAppInvCastB`,
     `DefEqsSortInvCastB`, and `env.Closed` from `S.syn_inv` + `S.closed`).
   - `v2Obs_tcCastMeta_stage3_of_gEnvIndState`: lifts `TcCastMeta (fun k => k ≤ 8)` onto
     Stage 3's temporary environment `(addIndTypesBudget budSub vd0 okInd, vd0.addIndTypes env,
     lkenv.setConst (.axInfo ...))` directly from `GEnvIndState` + `DefEqsConstInvB` +
     `EnvFreshAligned` + `v2Stage1CheckOk`.
2. **Plain-Mode (`hooks = 0#64`) `V2IndObsTcFamily` + `sfStrict_accel_plain_sound`:**
   - `v2Obs_tcFamily_plain_of_gEnvIndState`: plugs `v2Obs_tcCastMeta_of_gEnvIndState`,
     `v2Obs_tcFamily_plain_of_lower`, and `sfV2Plain_accel_plain_sound_bundled`
     (`sfStrict_accel_plain_sound`) into `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro`
     together with `sfFullCompiledTcEnv sfBotCodeSpec` & `725`-fn `sfMasterTcCbClosedEnv`.
3. **LIVE Kissat Mode-V (`cfg.base.hooks ≠ 0#64`) `V2IndObsTcFamily` + Master Soundness:**
   - `v2Obs_tcFamily_modeV_kissat_live`: connects MR 194's live-hook
     `sfV2Kissat_dyn_all4_ad_master_sound_M0_fl128` (`cfg.base.hooks ≠ 0#64`, `0` `hCb`,
     `0` `hJitExec`, `0` global pins!) and `v2Obs_tcCastMeta_of_gEnvIndState` directly into
     `v2Obs_tcFamily_modeV_of_lower` on `sfV2IndPreEnv ro Ψ (sfV2CanonΓ2 ...)`, delivering
     `V2IndObsTcFamily`, live-hook `lk_tc_accel_dispatch` in `sfFullCompiledTcEnv Ψ` & `725`-fn
     `sfMasterTcCbClosedEnv ro Ψ`, unconditional `bvSolveVerifiedBin` `ModuleOk`, all `4/4`
     compiled `lk_sf_v2_ad_*` adapters, and dynamic `PinPass →
     m4ArbNb45_bvSolve_simultaneous_unsat_and_sat_sound`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage13SemTc

open _root_.Std Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Native.BvSolve LeanQbe.T.Examples.Native.NativeBvSolveProc
open Runtime.Spec Runtime.ProofsLeanObj
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open Env.QuotProofs (SpecMono)
open Env.Std3CleanCacheWp (lkEnvConstProofFastpathSpec)
open TypeChecker.Spec TypeChecker.EngineProofs
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open Accel.Qbe3WpKernelSound Accel.Hook.Spec
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open Spec.TcEnvMetaCastInv Spec.TcEnvMetaSound
open Kernel SimpleInductV2 Wp Wp2 WpDecode FullWpCanon FullWpL1Env FullWpL2Api
open NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivArenaDriverWpModeV (lkSfVerifyEnvPinnedRealSpec)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec)
open UnivTcCicEnvWpCtors
  (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec)
open UnivTcCicUnifiedWpBase (SfUnifiedTcCfg)
open UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull)
open UnivTcDefEqDeltaWpBase (BorrowStepH)
open UnivTcZeroAlgBase (sfFullCompiledTcEnv)
open UnivTcCbUnifiedBase (sfMasterTcCbClosedEnv)
open UnivTcEnvBridgeBase (CodeSpecLe)
open UnivTcFullCicBase UnivTcFullCicCic UnivTcFullCicCic2 UnivTcFullCicCic3 UnivTcFullCicCastEnv
open UnivTcStrictBridgeBase (SfStrictTcInvH)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivMpzBoundLeReach (lkHeapMaskTwoZone)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivMetaCrNormCastBase (DefEqsSynInvB)
open UnivGEnvIndBase (GEnvIndState)
open UnivM4ArbCircuitSound
open UnivV2AccelSoundBase (V2Nb5EnvPinnedFaithfulB8)
open UnivV2AccelSoundL2Lift (sfV2CanonΨ1b sfV2CanonΓ2)
open UnivV2AccelSoundTop (SfV2AdOpsRoMatch sfV2Ad4SpecsAt sfV2CanonΓAd sfV2AdCode)
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo3 UnivV2AccelTcPlugStd3
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2PinDynSem UnivV2PinDynCb UnivV2PinDynTop UnivV2PinDynKissat
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeSpecs (v2TcClearCachesSpec)
open UnivV2SimpleIndExtractTop (v2Stage1CheckOk)
open UnivV2IndObsBase (sfV2IndCanonPreEnv V2IndObsTcFamily)
open UnivV2IndObsDischargeL1 (v2Obs_singleVd v2Obs_addIndTypes_closed_of_teleWFB)
open UnivV2IndObsFinalCloseTcBridge (v2Obs_tcFamily_plain_of_lower v2Obs_tcFamily_modeV_of_lower)
open UnivV2KissatSoundCbRecog UnivV2KissatSoundCbExec UnivV2KissatSoundCb
open UnivV2KissatSoundCbLive (SfV2KissatLiveTcStateAt sfV2Kissat_dyn_all4_ad_master_sound_M0_fl128)
open UnivV2QuotAndNonIndSoundPlainZone (sfV2Plain_accel_plain_sound_bundled)
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsStage13SemTc leaked arch imports: {arch.toList}"

/-! ## 1. Direct `GEnvIndState` → `TcCastMeta` Discharges (Stage 1 & Stage 3) -/

private theorem tc_castMeta_of_closed_synInv {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    (hCl : env.Closed)
    (hNoPi : ∀ df, env.defeqs df → (∀ A B, df.lhs ≠ .forallE A B) ∧ (∀ A B, df.rhs ≠ .forallE A B))
    (hNoApp : ∀ df, env.defeqs df → (∀ f a, df.lhs ≠ .app f a) ∧ (∀ f a, df.rhs ≠ .app f a))
    (hNoSort : ∀ df, env.defeqs df → (∀ l, df.lhs ≠ .sort l) ∧ (∀ l, df.rhs ≠ .sort l))
    (hConst : DefEqsConstInvB bud env) :
    TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv := by
  have hpi : DefEqsPiInvCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) :=
    fun df _ hd _ _ =>
      ⟨fun A B h => False.elim ((hNoPi df hd).1 A B h),
       fun A B h => False.elim ((hNoPi df hd).2 A B h)⟩
  have happ : DefEqsAppInvCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) :=
    fun df _ hd _ _ =>
      ⟨fun f a h => False.elim ((hNoApp df hd).1 f a h),
       fun f a h => False.elim ((hNoApp df hd).2 f a h)⟩
  have hsort : DefEqsSortInvCastB (fun k => k ≤ 8) bud env :=
    fun df _ hd _ _ =>
      ⟨fun l h => False.elim ((hNoSort df hd).1 l h),
       fun l h => False.elim ((hNoSort df hd).2 l h)⟩
  refine ⟨inBoundWf_le8,
    { closed := hCl
      embed_isDefEqB := fun h => isDefEqB_to_castB h
      defeq_cast := fun hd ht => .defeq_cast hd ht
      ctx_conv := fun hcc h => isDefEqCastB_ctxConv hcc h
      pi_inv := fun h => isDefEqCastB_pi_inv hCl hpi (fun h => False.elim h) h
      pi_inv_cod := fun h => isDefEqCastB_pi_inv_cod hCl hpi (fun h => False.elim h) h
      app_inv := fun h => isDefEqCastB_app_inv hCl happ (fun h => False.elim h) h
      tr_defeq_noProj := fun _ hnp h1 h2 ht => by
        rw [← trExprS_eq_of_noProj hnp h1 h2]; exact ht
      tr_defeq := fun _ hΔ h1 h2 hcoh ht =>
        trExprS_castB_coherent hCl hpi happ hConst (fun h => False.elim h) hΔ h1 h2 hcoh ht
      tr_proj_prop := fun h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 heTy ht1 ht2
          h1 h2 =>
        .proj_coherence_prop h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 heTy ht1 ht2
          h1 h2
      tr_proj_sort := fun h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 hB1 hB2 heTy
          h1 h2 =>
        proj_coherence_sort_of_hasType hCl happ hConst (fun h => False.elim h)
          h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 hB1 hB2 heTy h1 h2
      tr_proj_eqTy := fun h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 hBs heTy hTy
          h1 h2 =>
        proj_coherence_of_hasType hCl happ hConst (fun h => False.elim h)
          h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 hBs heTy hTy h1 h2 },
    fun h => False.elim h,
    fun h => isDefEqCastB_sort_inv hsort h⟩

public section

/-- **Stage-1 `TcCastMeta` from `GEnvIndState` (`v2Obs_tcCastMeta_of_gEnvIndState`):**
discharges `TcCastMeta (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv` directly
from `S : GEnvIndState boundedHierarchy8 budSub env` and `hConst : DefEqsConstInvB budSub env`! -/
theorem v2Obs_tcCastMeta_of_gEnvIndState {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    (S : GEnvIndState boundedHierarchy8 budSub env) (hConst : DefEqsConstInvB budSub env) :
    TcCastMeta (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv :=
  tc_castMeta_of_closed_synInv S.closed S.syn_inv.no_forallE S.syn_inv.no_app S.syn_inv.no_sort
    hConst

/-- **Stage-3 `TcCastMeta` from `GEnvIndState` (`v2Obs_tcCastMeta_stage3_of_gEnvIndState`):**
lifts `TcCastMeta (fun k => k ≤ 8)` onto Stage 3's temporary environment
`(addIndTypesBudget budSub vd0 okInd, vd0.addIndTypes env, lkenvTmp)` directly from
`S : GEnvIndState boundedHierarchy8 budSub env`, `hConst : DefEqsConstInvB budSub env`,
`hFresh : EnvFreshAligned lkenv env`, and `h1 : v2Stage1CheckOk`! -/
theorem v2Obs_tcCastMeta_stage3_of_gEnvIndState {budSub : VBudget} {env : Spec.VEnv}
    {lkenv : LkEnv} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {okInd : List Nat → Prop} {isKB hasLEB : Bool}
    (S : GEnvIndState boundedHierarchy8 budSub env) (hConst : DefEqsConstInvB budSub env)
    (hFresh : EnvFreshAligned lkenv env)
    (h1 : v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl okInd) :
    let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
    let vd0 : VInductDecl :=
      { uvars := lps.length, params := params, types := [vIt0], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    let envInd := vd0.addIndTypes env
    let budInd := addIndTypesBudget budSub vd0 okInd
    let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
    TcCastMeta (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp := by
  intro vIt0 vd0 envInd budInd lkenvTmp
  obtain ⟨⟨us0, hus0L, hus0Ok⟩, hResWf, hIndAbs, _, _, hTeleAll⟩ := h1
  obtain ⟨_, hParWF0, hIdxWF0⟩ := hTeleAll us0 hus0L hus0Ok
  have hEnvFresh : env.constants (lkNameToVName lkIt.name) = none := hFresh lkIt.name hIndAbs
  have hClInd : envInd.Closed :=
    v2Obs_addIndTypes_closed_of_teleWFB (vIt := vIt0) rfl S.closed hResWf hParWF0 hIdxWF0
  have hDefEqSame : ∀ df, envInd.defeqs df → env.defeqs df := fun df hd => by
    simpa [envInd, VInductDecl.addIndTypes, vd0, Spec.VEnv.addConstRaw] using hd
  have hConstInd : DefEqsConstInvB budInd envInd := by
    intro df us hd hlen hok
    have hd0 : env.defeqs df := hDefEqSame df hd
    have hok0 : budSub.okDefEq df us := by simpa [budInd, addIndTypesBudget] using hok
    have h0 := hConst df us hd0 hlen hok0
    have hLift : ∀ {c : VName} {ls0 : List VLevel},
        (∃ ci, env.constants c = some ci ∧ ls0.length = ci.uvars ∧
          budSub.okConst c (ls0.map (VLevel.eval (fun i => us.getD i 0)))) →
        ∃ ci, envInd.constants c = some ci ∧ ls0.length = ci.uvars ∧
          budInd.okConst c (ls0.map (VLevel.eval (fun i => us.getD i 0))) := by
      rintro c ls0 ⟨ci, hc, hls, hokc⟩
      have hne : c ≠ lkNameToVName lkIt.name := fun heq => by
        subst heq; rw [hEnvFresh] at hc; cases hc
      refine ⟨ci, ?_, hls, ?_⟩
      · simpa [envInd, VInductDecl.addIndTypes, vd0, vIt0, Spec.VEnv.addConstRaw, hne] using hc
      · simpa [budInd, addIndTypesBudget, VInductDecl.indNames, vd0, vIt0, hne] using hokc
    exact ⟨fun c ls0 hl => hLift (h0.1 c ls0 hl), fun c ls0 hr => hLift (h0.2 c ls0 hr)⟩
  exact tc_castMeta_of_closed_synInv hClInd
    (fun df hd => S.syn_inv.no_forallE df (hDefEqSame df hd))
    (fun df hd => S.syn_inv.no_app df (hDefEqSame df hd))
    (fun df hd => S.syn_inv.no_sort df (hDefEqSame df hd)) hConstInd

/-! ## 2. Plain-Mode (`hooks = 0#64`) `V2IndObsTcFamily` + `sfStrict_accel_plain_sound` -/

/-- **Plain-Mode (`hooks = 0#64`) `V2IndObsTcFamily` + `sfStrict_accel_plain_sound` Bundle
(`v2Obs_tcFamily_plain_of_gEnvIndState`):**
discharges `TcCastMeta` directly from `S : GEnvIndState boundedHierarchy8 budSub env` + `hConst`,
constructs `V2IndObsTcFamily` inside `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` via
`v2Obs_tcFamily_plain_of_lower`, AND pairs it with Plain-mode `lk_tc_accel_dispatch` soundness
in BOTH `sfFullCompiledTcEnv sfBotCodeSpec` AND `725`-fn `sfMasterTcCbClosedEnv ro sfBotCodeSpec`
via `sfV2Plain_accel_plain_sound_bundled` (`sfStrict_accel_plain_sound`)! -/
theorem v2Obs_tcFamily_plain_of_gEnvIndState
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {Frame : Type} {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {okInd : List Nat → Prop} {rt pool stRaw : BitVec 64}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (S : GEnvIndState boundedHierarchy8 budSub env) (hConst : DefEqsConstInvB budSub env)
    (hNonEmpty : ∃ us0, us0.length = lps.length ∧ okInd us0)
    (hLower : ∀ us, us.length = lps.length → okInd us →
      let v := fun i => us.getD i 0
      ∀ tc : BitVec 64,
        ∃ cfg : SfUnifiedTcCfg (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv v
            (fun _ => True),
          cfg.base.rt = rt ∧ cfg.base.pool = pool ∧ cfg.base.st = stRaw ∧
          cfg.base.tc = tc ∧ cfg.base.hooks = 0#64 ∧
          TcLowerCicInvH Frame (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv v
            (fun _ => True) rt pool stRaw tc (invH v tc) 0 (sfTcCompiledExtEnv sfBotCodeSpec) ∧
          TcLowerDeepInvH Frame (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv v
            (fun _ => True) rt pool stRaw tc (invH v tc) (sfTcCompiledExtEnv sfBotCodeSpec) ∧
          TcLowerDefEqInvH Frame (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv v
            (fun _ => True) rt pool stRaw tc (invH v tc) (sfTcCompiledExtEnv sfBotCodeSpec)) :
    V2IndObsTcFamily (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps okInd
      (fun _ => True) invH (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) ∧
    (∀ us, us.length = lps.length → okInd us →
      let v := fun i => us.getD i 0
      ∀ tc : BitVec 64,
        ∃ cfg : SfUnifiedTcCfg (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv v
            (fun _ => True),
          cfg.base.rt = rt ∧ cfg.base.pool = pool ∧ cfg.base.st = stRaw ∧
          cfg.base.tc = tc ∧ cfg.base.hooks = 0#64 ∧
          ∀ {H S0 Fr Δ lps' k e m} {Q : Post [i64]},
            SfStrictTcInvH cfg sfBotCodeSpec H Fr Δ lps' k m →
            (∀ ar H' m', BorrowStepH S0 H H' →
              SfStrictTcInvH cfg sfBotCodeSpec H' Fr Δ lps' k m' →
              ar = 0#64 → Q (ar, ()) m') →
            sfFullCompiledTcEnv sfBotCodeSpec "lk_tc_accel_dispatch" [i64, i64] [i64]
              (tc, e, ()) m Q (fun _ _ _ _ => False) ∧
            sfMasterTcCbClosedEnv ro sfBotCodeSpec "lk_tc_accel_dispatch" [i64, i64] [i64]
              (tc, e, ()) m Q (fun _ _ _ _ => False)) := by
  have hmE : TcCastMeta (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv :=
    v2Obs_tcCastMeta_of_gEnvIndState S hConst
  have hBotM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (sfBotCodeSpec p as bs) :=
    fun _ _ _ _ _ _ _ _ _ h _ => h.elim
  refine ⟨v2Obs_tcFamily_plain_of_lower deps api hL2Sub ro hL1Le hB128 hNonEmpty trivial
      (fun us hlen hok => ⟨hmE, fun tc => by
        obtain ⟨_, _, _, _, _, _, hs, hdI, hdE⟩ := hLower us hlen hok tc
        exact ⟨hs, hdI, hdE⟩⟩),
    fun us hlen hok tc => ?_⟩
  obtain ⟨cfg, hrt, hpl, hst, htc, hh0, _, _, _⟩ := hLower us hlen hok tc
  refine ⟨cfg, hrt, hpl, hst, htc, hh0, fun hm hQ => ?_⟩
  rw [← htc]
  exact sfV2Plain_accel_plain_sound_bundled ro sfBotCodeSpec hBotM hh0 hm hQ

/-! ## 3. LIVE Kissat Mode-V (`cfg.base.hooks ≠ 0#64`) `V2IndObsTcFamily` + Master Soundness -/

/-- **LIVE Kissat Mode-V (`cfg.base.hooks ≠ 0#64`) `V2IndObsTcFamily` + MR 194 Master Soundness
(`v2Obs_tcFamily_modeV_kissat_live`):**
connects MR 194's REAL LIVE-HOOK `sfV2Kissat_dyn_all4_ad_master_sound_M0_fl128`
(`cfg.base.hooks ≠ 0#64`, `0` `hCb`, `0` `hJitExec`, `0` global pins!) and
`v2Obs_tcCastMeta_of_gEnvIndState` directly into `v2Obs_tcFamily_modeV_of_lower` inside
`sfV2IndPreEnv ro Ψ (sfV2CanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro)`, delivering:
1. Full `V2IndObsTcFamily` on LIVE Mode-V `sfV2IndPreEnv ro Ψ (sfV2CanonΓ2 ...)`,
2. REAL LIVE-HOOK (`cfg.base.hooks ≠ 0#64`) `lk_tc_accel_dispatch` in BOTH `sfFullCompiledTcEnv Ψ`
   AND `725`-fn `sfMasterTcCbClosedEnv ro Ψ`,
3. Unconditional `bvSolveVerifiedBin` `ModuleOk` + `nativeBinRcSpecCore`,
4. All `4/4` compiled V2 TC adapters (`lk_sf_v2_ad_*`), AND
5. Dynamic `PinPass → m4ArbNb45_bvSolve_simultaneous_unsat_and_sat_sound`! -/
theorem v2Obs_tcFamily_modeV_kissat_live
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    {Frame : Type} {nsQ : Qbe3KernelNames} {C : NativeBinSyntaxCodec}
    {evalWpName wpHeadName : LkName} {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {okInd : List Nat → Prop} {PinPass : Prop}
    {rt pool stRaw : BitVec 64}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (Ψexec Ψ_in : CodeSpecEnv) (ro : RoState) (Γbase : Env) {Γ₀ : Env}
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro))
    (hxb : EnvXFree Γbase) (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ_in) Γ₀)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hClr : Γbase.Has "lk_tc_state_clear_caches" v2TcClearCachesSpec)
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec)
    (hChk : Γbase.Has "lk_tc_check"
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq"
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hCkM : SpecMono
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    {pAccelCb : BitVec 64} (hCb0 : pAccelCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hB_cb : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hrt0 : rt ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (S : GEnvIndState boundedHierarchy8 budSub env) (hConst : DefEqsConstInvB budSub env)
    (hwfCast : WFStd3CastB (fun k => k ≤ 8) budSub budSub env (fun _ _ _ _ _ _ => False))
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩)
    (hPinToNb45 : PinPass →
      VEnvFaithfulNativeBins.{10} (fun k => k ≤ 8) nsQ C [bvSolveVerifiedBin] budSub env ∧
      V2Nb5EnvPinnedFaithfulB8 nsQ C evalWpName wpHeadName [bvSolveVerifiedBin] budSub env lkenv)
    {pChk pES pIP pDE : BitVec 64} (hAd : SfV2AdOpsRoMatch ro pChk pES pIP pDE)
    (hNonEmpty : ∃ us0, us0.length = lps.length ∧ okInd us0)
    (hLower : ∀ us, us.length = lps.length → okInd us →
      let v := fun i => us.getD i 0
      ∀ tc : BitVec 64,
        ∃ cfg : SfUnifiedTcCfg (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv v
            (fun _ => True),
          cfg.base.rt = rt ∧ cfg.base.pool = pool ∧ cfg.base.st = stRaw ∧
          cfg.base.tc = tc ∧ cfg.base.hooks ≠ 0#64 ∧
          TcLowerCicInvH Frame (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv v
            (fun _ => True) rt pool stRaw tc (invH v tc) 0 (sfTcCompiledExtEnv Ψ) ∧
          TcLowerDeepInvH Frame (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv v
            (fun _ => True) rt pool stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ) ∧
          TcLowerDefEqInvH Frame (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv v
            (fun _ => True) rt pool stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ)) :
    let K := kBudget 0 128 6 0 + 1
    let Γrec : Env := fun g a b xs m Q _ =>
      lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) K g a b xs m Q (fun _ _ _ _ => False)
    let R : VDefEq → Prop := fun df =>
      m4ArbNb4WhnfRules nsQ C [bvSolveVerifiedBin] budSub env lkenv df ∨
      m4ArbNb5WhnfRules evalWpName wpHeadName C [bvSolveVerifiedBin] budSub env lkenv df
    -- 1. Live Mode-V `V2IndObsTcFamily` in `sfV2IndPreEnv ro Ψ (sfV2CanonΓ2 ...)`:
    V2IndObsTcFamily (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps okInd
      (fun _ => True) invH
      (sfV2IndPreEnv ro Ψ (sfV2CanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro)) ∧
    -- 2. For every valuation `us ∈ okInd` and `tc`: LIVE-HOOK (`cfg.base.hooks ≠ 0#64`)
    --    `lk_tc_accel_dispatch` + `bvSolveVerifiedBin` `ModuleOk` + `4/4` `lk_sf_v2_ad_*` + M4:
    (∀ us, us.length = lps.length → okInd us →
      let v := fun i => us.getD i 0
      ∀ tc : BitVec 64,
        ∃ cfg : SfUnifiedTcCfg (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv v
            (fun _ => True),
          cfg.base.rt = rt ∧ cfg.base.pool = pool ∧ cfg.base.st = stRaw ∧
          cfg.base.tc = tc ∧ cfg.base.hooks ≠ 0#64 ∧
          (∀ {actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec
              e : BitVec 64} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
            {rest : Bag} {rawOuter : AllocMap} {F_outer F_call : Mem 64 → Prop}
            {H : LkHeapMap} {R_c : BitVec 64 → Nat} {A : AllocMap}
            {e' Aty : VExpr} {lps' : List LkName} {Δ : VLCtx}
            {m : Mem 64} {Q : Post [i64]},
            (∀ eE H' res, V2KissatLiveNb5Hit lkenv mvM H' eE res →
              V2DynHitSoundB8 (bud := budSub) (env := env) (oc := fun _ _ _ _ _ _ => False)
                (lkenv := lkenv) (v := v) (lps := lps') (Δ := Δ) PinPass H' eE res) →
            SfV2KissatLiveTcStateAt ro cfg pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
              pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter F_outer H R_c A F_call m →
            denVOfHC (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps' v H Δ
              e e' →
            HeapReach H (rcSupp (rcFull cfg.R_env R_c)) e →
            HasTypeCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lps'.length v
              Δ.toVCtx e' Aty →
            (∀ ar H' m',
              LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (rcFull cfg.R_env R_c)))
                (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
              SfV2KissatLiveTcStateAt ro cfg pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
                pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter F_outer
                H' (if ar = 0#64 then R_c else rcAdd1 R_c ar) A F_call m' →
              (ar ≠ 0#64 →
                (∃ eE, LiveExprIn H e eE ∧
                  V2KissatLiveNb5Hit lkenv mvM H' eE ar ∧
                  V2DynHitSoundB8 (bud := budSub) (env := env) (oc := fun _ _ _ _ _ _ => False)
                    (lkenv := lkenv) (v := v) (lps := lps') (Δ := Δ) PinPass H' eE ar) ∧
                ∃ r', denVOfHC (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps' v
                    H' Δ ar r' ∧
                  IsDefEqCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False)
                    lps'.length v Δ.toVCtx e' r' Aty) →
              Q (ar, ()) m') →
            sfFullCompiledTcEnv Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (tc, e, ()) m Q
              (fun _ _ _ _ => False) ∧
            sfMasterTcCbClosedEnv ro Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (tc, e, ()) m Q
              (fun _ _ _ _ => False))) ∧
    (∀ (body : Func qbe3Sig [i64]),
      (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
          Func.wp Γ body xs m Q X) ∧
    sfV2Ad4SpecsAt (sfV2CanonΓAd L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro)
      (sfV2AdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro) pChk pES pIP pDE
      (Γrec "lk_tc_check" [i64, i64, i64] [i64])
      (Γrec "lk_tc_ensure_sort" [i64, i64, i64] [i64])
      (Γrec "lk_tc_is_prop" [i64, i64] [i32])
      (Γrec "lk_tc_is_def_eq" [i64, i64, i64] [i32]) ∧
    (PinPass →
      ValidQbe3WhnfRulesCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) R ∧
      (∀ U v0 Γ e1 e2 A,
        IsDefEqCastB (fun k => k ≤ 8) (budWithQbe3Rules budSub R) (env.addDefEqs R)
          (fun _ _ _ _ _ _ => False) U v0 Γ e1 e2 A →
        IsDefEqCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) U v0 Γ e1 e2 A) ∧
      (∃ M : ConstInterp boundedHierarchy8,
        EnvModel boundedHierarchy8 (budWithQbe3Rules budSub R) (env.addDefEqs R) M ∧
        HasAllStdHooks boundedHierarchy8 (env.addDefEqs R) M ∧
        DefEqSemHasType boundedHierarchy8 (budWithQbe3Rules budSub R) (env.addDefEqs R) M ∧
        OneCtorProjSem boundedHierarchy8 (budWithQbe3Rules budSub R) (env.addDefEqs R) M
          (fun _ _ _ _ _ _ => False)) ∧
      (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) (budWithQbe3Rules budSub R) (env.addDefEqs R)
        (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) [] t (.const stdFalseName [])) ∧
      (∀ (b0u b1u b0s b1s : ByteArray) (wu ws : Nat) (eu es : BVLogicalExpr),
        b0u.size + b1u.size + wu ≤ qbe3MaxBytes →
        b0s.size + b1s.size + ws ≤ qbe3MaxBytes →
        BVProg.parse b0u.data.toList = some eu →
        BVProg.parse b0s.data.toList = some es →
        ¬ es.Unsat →
        ∃ (hwpu : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0u b1u
            (zeroByteArray wu))
          (hwps : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0s b1s
            (zeroByteArray ws)),
          let rcu := NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0u b1u
            wu hwpu
          let rcs := NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0s b1s
            ws hwps
          NativeBinAlignedSlabIndep bvSolveVerifiedBin b0u b1u wu rcu ∧
          NativeBinAlignedSlabIndep bvSolveVerifiedBin b0s b1s ws rcs ∧
          (rcu = 20 → eu.Unsat ∧ rcu ≠ rcs) ∧
          rcs ≠ 20)) := by
  have hmE : TcCastMeta (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv :=
    v2Obs_tcCastMeta_of_gEnvIndState S hConst
  have hB26 : minFloor + 26 * 129 * stepCost ≤ maxB := by
    have hEq : sfTcSoundBudgetC 0 * (128 + 1) = 26 * 129 := by decide
    rwa [hEq] at hB128
  obtain ⟨us0, hus0L, hus0Ok⟩ := hNonEmpty
  obtain ⟨cfg0, hrt0Eq, hpl0Eq, hst0Eq, htc0Eq, hhk0Ne, hs0, hdI0, hdE0⟩ :=
    hLower us0 hus0L hus0Ok 0#64
  have hMaster0 := sfV2Kissat_dyn_all4_ad_master_sound_M0_fl128 deps api hL2Sub
    (nsQ := nsQ) (C := C) (evalWpName := evalWpName) (wpHeadName := wpHeadName)
    (PinPass := PinPass) Ψexec Ψ_in ro Γbase cfg0 hhk0Ne hL1Le hΨM hΨLe hxb hΨinM hΓ₀ hΨNb
    hIp hTg hGt hGd hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq hCkM hDqM
    hInc hDec hNat hNil hApp hMc hMkLit hCb0 hCbBind hB26 hB_cb (hrt0Eq.symm ▸ hrt0) hRecAr hmE
    hwfCast hFalse hPinToNb45
    (hrt0Eq.symm ▸ hpl0Eq.symm ▸ hst0Eq.symm ▸ htc0Eq.symm ▸ hs0)
    (hrt0Eq.symm ▸ hpl0Eq.symm ▸ hst0Eq.symm ▸ htc0Eq.symm ▸ hdI0)
    (hrt0Eq.symm ▸ hpl0Eq.symm ▸ hst0Eq.symm ▸ htc0Eq.symm ▸ hdE0) hAd
  refine ⟨v2Obs_tcFamily_modeV_of_lower deps api hL2Sub Ψexec ro hL1Le hΨM hΨLe hB128
      ⟨us0, hus0L, hus0Ok⟩ trivial (fun us hlen hok => ⟨hmE, fun tc => by
        obtain ⟨_, _, _, _, _, _, hs, hdI, hdE⟩ := hLower us hlen hok tc
        exact ⟨hs, hdI, hdE⟩⟩),
    fun us hlen hok tc => ?_, hMaster0.2.1, hMaster0.2.2.2.1, hMaster0.2.2.2.2⟩
  obtain ⟨cfg, hrtEq, hplEq, hstEq, htcEq, hhkNe, hs, hdI, hdE⟩ := hLower us hlen hok tc
  have hM := sfV2Kissat_dyn_all4_ad_master_sound_M0_fl128 deps api hL2Sub
    (nsQ := nsQ) (C := C) (evalWpName := evalWpName) (wpHeadName := wpHeadName)
    (PinPass := PinPass) Ψexec Ψ_in ro Γbase cfg hhkNe hL1Le hΨM hΨLe hxb hΨinM hΓ₀ hΨNb
    hIp hTg hGt hGd hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq hCkM hDqM
    hInc hDec hNat hNil hApp hMc hMkLit hCb0 hCbBind hB26 hB_cb (hrtEq.symm ▸ hrt0) hRecAr hmE
    hwfCast hFalse hPinToNb45
    (hrtEq.symm ▸ hplEq.symm ▸ hstEq.symm ▸ htcEq.symm ▸ hs)
    (hrtEq.symm ▸ hplEq.symm ▸ hstEq.symm ▸ htcEq.symm ▸ hdI)
    (hrtEq.symm ▸ hplEq.symm ▸ hstEq.symm ▸ htcEq.symm ▸ hdE) hAd
  refine ⟨cfg, hrtEq, hplEq, hstEq, htcEq, hhkNe, fun hHit hSt hd hRE heT hQ => ?_⟩
  rw [← htcEq]
  exact hM.1 hHit hSt hd hRE heT hQ

end

#assert_std3 v2Obs_tcCastMeta_of_gEnvIndState
#assert_std3 v2Obs_tcCastMeta_stage3_of_gEnvIndState
#assert_std3 v2Obs_tcFamily_plain_of_gEnvIndState
#assert_std3 v2Obs_tcFamily_modeV_kissat_live

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage13SemTc
