/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndPinnedSoundModeV
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfMetaBBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndPinnedSoundDispatch
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# SingleFile Kissat10 Non-Inductive Pinned Soundness — Top-Level 4-Pin Closure
(`SingleFile/UnivKissatNonIndPinnedSoundTop`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `0` `maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` new open hypothesis structures) end-to-end non-vacuous closure of ALL 4 exact
pins identified by `MR 117` (`UnivKissatNonIndCbClose{Base,Top}`) across ALL 4 non-inductive
declarations of `kissat10MkDecls 20 20` (`idx ∈ {3, 7, 8, 9}`: `UInt64`, `evalNativeBinRc`,
`bvSolveRc`, `thm kissat_unsat_ok`):

1. **Pin 1 (`NoStrLit` `TcCastMeta` + Live `kissatPrefixOc idx ≠ False` + `MetaB43`):**
   - `kissatPrefixOc_live_nonInd`: proves `kissatPrefixOc idx vNameString 0 0 1 0 0` and hence
     `kissatPrefixOc idx ≠ (fun _ _ _ _ _ _ => False)` for all `idx ∈ {3, 7, 8, 9}`.
   - `sfKissatNonInd_pin1_meta_all4`: jointly discharges exact classification,
     `EnvUsesOnlyDeclared`, `TcCastMeta InBound8`, live `kissatPrefixOc idx ≠ False`,
     `SfStrictCtxWfMetaB43Discharged cfg Ψ`, `Std3DeclPolicy`, `LkDeclLevelsBound InBound8`,
     `TrEnvCastB7`, `EnvFreshAligned`, `CrMetaBaseWfB`, `GEnvModel`, and
     `DEnvModel ∧ DOneCtorProjSem` across all `idx ∈ {3, 7, 8, 9}`.
2. **Pin 2 (Live `bvSolveVerifiedBin` Hit Bridge parameterized by `hCb`; pinned fail-closed
   miss-gate `lk_tc_accel_dispatch` lives in `UnivKissatNonIndPinnedSoundDispatch`):**
   - `sfKissatNonInd_pin2_bvSolve_hit_bridge`: specializes
     `sfModeVAccelSoundPinned_bvSolve_selfClosed` (parameterized by `hCb`) to `idx ∈ {3, 7, 8, 9}`
     together with `evalNativeBinRc = 20` and `bvSolveVerifiedBin` `ModuleOk` +
     `nativeBinRcSpecCore`.
3. **Pin 3 (`RoCallbackCodeAddrInj ro` → `CodeSpecAll` for `sfModeVNonIndPsi` & `sfCbOnlyRo`):**
   - `roCallbackCodeAddrInj_sfCbOnlyRo`:
     `RoCallbackCodeAddrInj ro → RoCallbackCodeAddrInj (sfCbOnlyRo ro)`.
   - `sfKissatNonInd_pin3_psi_codeSpecAll_and_4ad`: proves `CodeSpecAll` on BOTH
     `sfModeVNonIndPsi ... ro` and `sfModeVNonIndPsi ... (sfCbOnlyRo ro)`, `SpecMono`,
     `CodeSpecMono`, `sfCbOnlyRo_conforms`, `732`-fn `Env.le`, and all 4 `lk_sf_ad_*` realizations!
4. **Pin 4 (Arena-Framed `sfKissatNonIndArenaExtFrame` Disjoint from `outErr` + `0`-`hstepNoTc`
   `lk_env_add_decl.body` Soundness):**
   - `sfKissatNonInd_pin4_arenaExtFrame_disjoint_outErr`: proves `outErr` cell updates leave
     `sfKissatNonIndArenaExtFrame` untouched (directly resolving `MR 117` Obstruction 4!) plus
     both `0`-hyp `KeepMetaOnFrame` theorems (`[(216#64, st)]` and
     `[(40#64, ctxRaw), (216#64, st)]`).
   - `sfKissatNonInd_pin4_addDeclStep_sound`: ZERO-`hstepNoTc` end-to-end `lk_env_add_decl.body`
     (`Func.wpRoInd`) soundness across all `idx ∈ {3, 7, 8, 9}` on `sfModeVWireExtEnv` +
     `sfModeVNonIndPsi ... (sfCbOnlyRo ro)` + `sfKissatNonIndArenaExtFrame`!
5. **Master 4-Pin Unified Closure (`sfKissatNonInd_all4Pins_closed_master`):**
   - Single zero-open-structure capstone certifying Pins 1–4 simultaneously across all
     `idx ∈ {3, 7, 8, 9}`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndPinnedSoundTop

open Std.ExtHashMap
open LeanQbe.T hiding VEnv
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Rep
open LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs (SpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase (upCell64_det)
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge (LkTcCallbackAddrs)
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency (boundedHierarchy8)
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase (DeclOneCtorField)
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy (lkTrSpecGateB8)
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelSound
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkNameGenMem lkLocalCtxMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
  (SpecVEnv lkTypeCheckerMem lkKernelDiagMem lkTcSetErrSpec)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (lkTcEnvVerTag)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblast
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase (LkAlgRcState)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpBase (EnvPostMono)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
  (lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase (allocMapUnion)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
  (SfAssemblyFrame sfAssemblyCore_compiledCalleeEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfTop (SfCtxWfCbBridgeH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfMetaBBase
  (SfStrictCtxWfMetaB43Discharged sfStrictCtxWf_metaB43_of_castMeta)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpTop (CodeSpecAll)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Bounds (CrMetaBaseWfB)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndPinnedSoundDispatch
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVNonIndWireBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVNonIndWireTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvTrEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsGEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsMeta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsCrMeta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsAccel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsChain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndCbCloseBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndCbCloseTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndPinnedSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndPinnedSoundPsi
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndPinnedSoundModeV
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissatNonIndPinnedSoundTop leaked arch imports: {arch.toList}"

private theorem declOneCtorField_vStringDeclKw :
    DeclOneCtorField (.induct vStringDeclKw) vNameString 0 0 1 0 0 := by
  refine ⟨⟨vNameString, [], [⟨VName.mkStr2 "String" "mk", [.const vNameNat []],
      [.succ .zero], []⟩]⟩,
    ⟨VName.mkStr2 "String" "mk", [.const vNameNat []], [.succ .zero], []⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, ?_, by decide, ?_, Or.inl (fun _ => Nat.zero_lt_one)⟩
  · have hne : VName.mkStr1 "Nat" ≠ VName.mkStr1 "String" :=
      VName.mkStr1_ne_of_ne (by decide)
    simp [VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc,
      VExpr.hasConst, VInductDecl.indNames, vStringDeclKw, vNameNat, vNameString, hne]
  · have hne : VName.mkStr1 "Nat" ≠ VName.mkStr1 "String" :=
      VName.mkStr1_ne_of_ne (by decide)
    simp [VInductDecl.hasIndOcc, VExpr.hasConst, VInductDecl.indNames, vStringDeclKw,
      vNameNat, vNameString, hne]

private theorem lkExprLevelsBound_mono_bud {InBound : Nat → Prop} {bud₁ bud₂ : VBudget}
    {env : SpecVEnv} {lps : List LkName} {v : Nat → Nat}
    (hLE : bud₁.LE bud₂) (e : LkExpr) :
    LkExprLevelsBound InBound bud₁ env lps v e →
      LkExprLevelsBound InBound bud₂ env lps v e := by
  induction e with
  | sort _ | bvar _ | fvar _ | mvar _ | lit _ => exact fun h => h
  | const _ _ => exact fun h us' hus hne => hLE.1 _ _ (h us' hus hne)
  | app _ _ ih1 ih2 => exact fun ⟨h1, h2⟩ => ⟨ih1 h1, ih2 h2⟩
  | lam _ _ _ _ ih1 ih2 => exact fun ⟨h1, h2⟩ => ⟨ih1 h1, ih2 h2⟩
  | forallE _ _ _ _ ih1 ih2 => exact fun ⟨h1, h2⟩ => ⟨ih1 h1, ih2 h2⟩
  | letE _ _ _ _ _ ih1 ih2 ih3 => exact fun ⟨h1, h2, h3⟩ => ⟨ih1 h1, ih2 h2, ih3 h3⟩
  | mdata _ _ ih => exact fun h => ih h
  | proj _ _ _ ih => exact fun h => ih h

private theorem lkDeclLevelsBound_mono_bud {InBound : Nat → Prop} {bud₁ bud₂ : VBudget}
    {env : Spec.VEnv} {okVal : List Nat → Prop} {decl : LkDecl}
    (hLE : bud₁.LE bud₂) (h : LkDeclLevelsBound InBound bud₁ env okVal decl) :
    LkDeclLevelsBound InBound bud₂ env okVal decl := by
  cases decl with
  | axDecl _ => exact fun us hl hok => lkExprLevelsBound_mono_bud hLE _ (h us hl hok)
  | defnDecl _ =>
    exact fun us hl hok =>
      ⟨lkExprLevelsBound_mono_bud hLE _ (h us hl hok).1,
       lkExprLevelsBound_mono_bud hLE _ (h us hl hok).2⟩
  | thmDecl _ =>
    exact fun us hl hok =>
      ⟨lkExprLevelsBound_mono_bud hLE _ (h us hl hok).1,
       lkExprLevelsBound_mono_bud hLE _ (h us hl hok).2⟩
  | opaqueDecl _ =>
    exact fun us hl hok =>
      ⟨lkExprLevelsBound_mono_bud hLE _ (h us hl hok).1,
       lkExprLevelsBound_mono_bud hLE _ (h us hl hok).2⟩
  | quotDecl => exact h
  | mutualDefnDecl _ => exact h
  | inductDecl _ _ _ _ => exact h

private theorem nonInd_idx_le10 {idx : Nat} {decl : LkDecl}
    (hAt : (kissat10MkDecls 20 20)[idx]? = some decl)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) :
    idx ≤ 10 := by
  rcases kissat10MkDecls_nonInd_cases hAt hNotInd with
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide

public section

/-! ## 1. Pin 1: Live `kissatPrefixOc idx ≠ False`, `NoStrLit` `TcCastMeta`, & `MetaB43` -/

/-- **Pin 1 Live-`oc` Non-Vacuity (`kissatPrefixOc_live_nonInd`):**
for ALL 4 non-inductive declarations `idx ∈ {3, 7, 8, 9}` of `kissat10MkDecls 20 20`,
`kissatPrefixOc idx` genuinely contains `String`'s 1-constructor struct projection
(`kissatPrefixOc idx vNameString 0 0 1 0 0`), so
`kissatPrefixOc idx ≠ (fun _ _ _ _ _ _ => False)`! -/
theorem kissatPrefixOc_live_nonInd {idx : Nat} {decl : LkDecl}
    (hAt : (kissat10MkDecls 20 20)[idx]? = some decl)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) :
    kissatPrefixOc idx vNameString 0 0 1 0 0 ∧
    kissatPrefixOc idx ≠ (fun _ _ _ _ _ _ => False) := by
  have hStr : kissatPrefixOc idx vNameString 0 0 1 0 0 := by
    rcases kissat10MkDecls_nonInd_cases hAt hNotInd with
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact declOneCtorField_vStringDeclKw
    · exact Or.inl declOneCtorField_vStringDeclKw
    · exact Or.inl declOneCtorField_vStringDeclKw
    · exact Or.inl declOneCtorField_vStringDeclKw
  exact ⟨hStr, fun hEq => by rw [hEq] at hStr; exact hStr⟩

/-- **Pin 1 Complete Non-Vacuous Metatheory Closure (`sfKissatNonInd_pin1_meta_all4`):**
for ALL 4 non-inductive declarations `idx ∈ {3, 7, 8, 9}` of `kissat10MkDecls 20 20` (`UInt64`,
`evalNativeBinRc`, `bvSolveRc`, `thm kissat_unsat_ok`), jointly discharges with `0` open structures:
1. exact classification (`idx ∈ {3, 7, 8, 9}`), `lkDeclLevelParams decl = []`,
   `lkDeclPinOn decl = false`;
2. `EnvUsesOnlyDeclared (kissatPrefixEnv 20 idx)` & `TcCastMeta InBound8` (`NoStrLit`, bypassing
   `MR 117` Obstruction 1!);
3. live `kissatPrefixOc idx vNameString 0 0 1 0 0` &
   `kissatPrefixOc idx ≠ (fun _ _ _ _ _ _ => False)`;
4. `SfStrictCtxWfMetaB43Discharged cfg Ψ` for every `(v, okV, cfg, Ψ)`;
5. `Std3DeclPolicy`, `LkDeclLevelsBound InBound8`, `TrEnvCastB7`, `EnvFreshAligned`,
   `CrMetaBaseWfB`, `GEnvModel`, and `DEnvModel ∧ DOneCtorProjSem`! -/
theorem sfKissatNonInd_pin1_meta_all4 {idx : Nat} {decl : LkDecl}
    (hAt : (kissat10MkDecls 20 20)[idx]? = some decl)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) :
    ((idx = 3 ∧ decl = .defnDecl lkUInt64DefnValK) ∨
     (idx = 7 ∧ decl = .defnDecl (lkEvalBinDefnValK 20)) ∨
     (idx = 8 ∧ decl = .defnDecl (lkBvSolveDefnValK kissatSymNat)) ∨
     (idx = 9 ∧ decl = .thmDecl
       (lkKissatThmValK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20))) ∧
    lkDeclLevelParams decl = [] ∧
    lkDeclPinOn decl = false ∧
    EnvUsesOnlyDeclared (kissatPrefixEnv 20 idx) ∧
    TcCastMeta InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx)
      (kissatPrefixOc idx) (kissatPrefixLkEnv 20 idx) ∧
    (kissatPrefixOc idx vNameString 0 0 1 0 0 ∧
      kissatPrefixOc idx ≠ (fun _ _ _ _ _ _ => False)) ∧
    (∀ {v : Nat → Nat} {okV : List LkName → Prop}
      (cfg : SfUnifiedTcCfg InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx)
        (kissatPrefixOc idx) (kissatPrefixLkEnv 20 idx) v okV) (Ψ : CodeSpecEnv),
      SfStrictCtxWfMetaB43Discharged cfg Ψ) ∧
    Std3DeclPolicy (kissatPrefixEnv 20 idx) (kissatPrefixLkEnv 20 idx) decl ∧
    (∀ okVal : List Nat → Prop,
      LkDeclLevelsBound InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx) okVal decl) ∧
    TrEnvCastB7 (kissatPrefixBud 20 idx) (kissatPrefixBud 20 idx)
      (kissatPrefixEnv 20 idx) (kissatPrefixOc idx) (kissatPrefixLkEnv 20 idx) ∧
    EnvFreshAligned (kissatPrefixLkEnv 20 idx) (kissatPrefixEnv 20 idx) ∧
    (∀ v0, (∀ i, 1 ≤ v0 i) →
      CrMetaBaseWfB InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx) v0) ∧
    (∀ U v0, (∀ i, 1 ≤ v0 i) →
      ∃ M, GEnvModel boundedHierarchy8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx) U v0 M) ∧
    (∃ M, DEnvModel boundedHierarchy8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx) M ∧
      DOneCtorProjSem boundedHierarchy8 M (kissatPrefixOc idx)) := by
  obtain ⟨hAll4, _, _⟩ := sfKissatNonInd_cb_modeV_constructive_bundle
  obtain ⟨hCases, hLps, hPin, hPol, hLvl, hCast, hTr, hAl, hCr, hGE, hDE⟩ :=
    hAll4 idx decl hAt hNotInd
  exact ⟨hCases, hLps, hPin, (wfStd3CastB7_kissatPrefix 20 idx).usesOnlyDeclared, hCast,
    kissatPrefixOc_live_nonInd hAt hNotInd,
    fun cfg Ψ => sfStrictCtxWf_metaB43_of_castMeta cfg Ψ hCast,
    hPol, hLvl, hTr, hAl, hCr, hGE, hDE⟩

/-! ## 2. Pin 2: Live `bvSolveVerifiedBin` Hit Bridge (`idx ∈ {3, 7, 8, 9}`) -/

/-- **Pin 1 + 2 Live `bvSolveVerifiedBin` Hit Bridge on Kissat10 Non-Inductive Prefixes
(`sfKissatNonInd_pin2_bvSolve_hit_bridge`):**
specializes `sfModeVAccelSoundPinned_bvSolve_selfClosed` (parameterized by the callback hit
contract `hCb`) to any non-inductive Kissat10 prefix `idx ∈ {3, 7, 8, 9}` (discharging
`EnvUsesOnlyDeclared` + `TcCastMeta InBound8` with LIVE `kissatPrefixOc idx ≠ False`
automatically!), paired with unconditional `evalNativeBinRc = 20` on `bvSolveVerifiedBin` and
`bvSolveVerifiedBin` `ModuleOk`! -/
theorem sfKissatNonInd_pin2_bvSolve_hit_bridge
    {ns : Qbe3KernelNames} {C : NativeBinSyntaxCodec}
    {idx : Nat} {decl : LkDecl}
    (hAt : (kissat10MkDecls 20 20)[idx]? = some decl)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    {v : Nat → Nat} {okV : List LkName → Prop}
    (ro : RoState)
    (cfg : SfUnifiedTcCfg InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx)
      (kissatPrefixOc idx) (kissatPrefixLkEnv 20 idx) v okV)
    {Ψ : CodeSpecEnv}
    (hwf : WFStd3B InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx))
    (hpin : LkEnvPinnedForNativeBins ns C [bvSolveVerifiedBin]
      (lkTrSpecGateB8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx) (kissatPrefixLkEnv 20 idx))
      (kissatPrefixLkEnv 20 idx))
    (hfaith : VEnvFaithfulNativeBins.{10} InBound8 ns C [bvSolveVerifiedBin]
      (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx))
    (hCb : ∀ (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
      (headPin : Option (BitVec 64)) (ngPfx ngIdx : BitVec 64) (pfxNm : LkName)
      (Δ : VLCtx) (lps : List LkName) (k : Nat)
      (raw e : BitVec 64) (eE : LkExpr) (cb cbCtx : BitVec 64)
      (inHook wpMode : BitVec 32) (hits misses rej fuel0 : BitVec 64) (capRaw : Nat)
      (Fcall : Mem 64 → Prop) (m2 : Mem 64) (Q : Post [i64]),
      okV lps → LkExtFramed A Fcall → LiveExprIn H e eE →
      cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
      SfModeVAccelCbPinned ro cb cbCtx Fcall →
      raw ≠ 0#64 → 96 ≤ capRaw → fuel0.toNat ≤ k →
      SfStrictModeVCoreInv cfg fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
        (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
           fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
         region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m2 →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (cb' cbCtx' : BitVec 64) (ih' wm' : BitVec 32)
        (hi' mi' rj' : BitVec 64) (werr uc' pi' cpi' : BitVec 32)
        (ew' wcE wcC wcL dcE dcC dcL fuelN cenv' cver' : BitVec 64) (m3 : Mem 64),
        LkHeapLeOn (sfRcReach cfg H R) H H' → fuelN.toNat ≤ k →
        (werr ≠ 0#32 → r = 0#64) →
        (werr = 0#32 → r ≠ 0#64 →
          ∃ (b0 b1 : ByteArray) (workCap : Nat) (h : LkExpr) (rc : UInt64),
            eE = lkMkEvalNativeBinRcApp C bvSolveVerifiedBin b0 b1 workCap h ∧
            lkQbe3ProofGateB8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx)
              (kissatPrefixLkEnv 20 idx) true h
              (lkMkNbExpectedSingletonType ns C bvSolveVerifiedBin b0 b1 workCap) ∧
            (∀ rc', NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc' → rc = rc') ∧
            (∀ h', TrExprS (kissatPrefixEnv 20 idx) (kissatPrefixLkEnv 20 idx) [] .empty h h' →
              h'.WF 0 0) ∧
            LiveExprIn H' r (C.lkUInt64 rc) ∧
            lkExprLC (C.lkUInt64 rc) ∧
            TrExprCohSub InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx)
              (kissatPrefixOc idx) (kissatPrefixLkEnv 20 idx) lps v Δ (C.lkUInt64 rc) ∧
            TrExprS (kissatPrefixEnv 20 idx) (kissatPrefixLkEnv 20 idx) lps Δ
              (C.lkUInt64 rc) (C.vUInt64 rc) ∧
            (∀ h', TrExprS (kissatPrefixEnv 20 idx) (kissatPrefixLkEnv 20 idx) [] .empty h h' →
              TrExprS (kissatPrefixEnv 20 idx) (kissatPrefixLkEnv 20 idx) lps Δ
                (lkMkEvalNativeBinRcApp C bvSolveVerifiedBin b0 b1 workCap h)
                (vMkEvalNativeBinRcApp C bvSolveVerifiedBin b0 b1 workCap h'))) →
        SfStrictModeVCoreInv cfg fvSt H' (if werr = 0#32 ∧ r ≠ 0#64 then rcAdd1 R r else R) A
          headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
          (lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem raw ew' wcE wcC wcL dcE dcC dcL fuelN werr uc' pi'
             cpi' cenv' cver' ⋆ region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m3 →
        Q (r, ()) m3) →
      lkCpp0TryReduceAccelGatedSpec Ψ (cfg.base.rt, raw, cfg.base.hooks, e, 1#32, ()) m2 Q
        (fun _ _ _ _ => False)) :
    SfModeVAccelSoundPinned ro cfg Ψ ∧
    (∃ hwp : Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
        kissatUnsatBA kissatFuelBA (zeroByteArray 8192),
      evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
        kissatUnsatBA kissatFuelBA 8192 hwp = 20) ∧
    (∀ (body : Func qbe3Sig [i64]),
      (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
          Func.wp Γ body xs m Q X) := by
  let hBv := sfModeVAccelSoundPinned_bvSolve_selfClosed ro cfg
      (wfStd3CastB7_kissatPrefix 20 idx).usesOnlyDeclared
      (tcCastMeta_kissatPrefix 20 idx (nonInd_idx_le10 hAt hNotInd)) hwf hpin hfaith hCb
  exact ⟨hBv.1, ⟨bvSolve_kissatUnsat_8K_qbe3WpSingleton, bvSolve_kissatUnsat_evalNativeBinRc_20⟩,
    hBv.2⟩

/-! ## 3. Pin 3: `RoCallbackCodeAddrInj` → `CodeSpecAll` & 4/4 `lk_sf_ad_*` -/

/-- `sfCbOnlyRo` preserves `RoCallbackCodeAddrInj` (`0` extra hypotheses!). -/
theorem roCallbackCodeAddrInj_sfCbOnlyRo {ro : RoState} (hInj : RoCallbackCodeAddrInj ro) :
    RoCallbackCodeAddrInj (sfCbOnlyRo ro) := by
  intro s1 hs1 s2 hs2 p h1 h2
  dsimp only [sfCbOnlyRo] at h1 h2
  split at h1
  · split at h2
    · exact hInj s1 hs1 s2 hs2 p h1 h2
    · cases h2
  · cases h1

/-- **Pin 3 Complete `CodeSpecAll` + `Conforms` + 4/4 `lk_sf_ad_*` Closure
(`sfKissatNonInd_pin3_psi_codeSpecAll_and_4ad`):**
under standard `RoCallbackCodeAddrInj ro` and `Sf5StageCanonDeps`, jointly certifies:
1. `CodeSpecAll (sfModeVNonIndPsi ... ro)` AND `CodeSpecAll (sfModeVNonIndPsi ... (sfCbOnlyRo ro))`
   (bypassing `MR 117` Obstruction 3 constructively!);
2. `∀ p as bs, SpecMono (sfModeVNonIndPsi ... ro p as bs)` & `CodeSpecMono`;
3. `CodeSpec.Conforms (sfCbOnlyRo ro)` on `lkAddDeclIndFullEnv sfModeVWireExtEnv` (`0` mocks!);
4. `732`-fn `Env.le (sfMasterTcIndCbClosedEnv ro Ψtc) (sfCanonΓWithNb ... ro)` + all 4 `lk_sf_ad_*`
   realizations into `Ψnb` and `Ψall`! -/
theorem sfKissatNonInd_pin3_psi_codeSpecAll_and_4ad
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (hCoreVm : "lk_sf_corevm_exec_cb" ∈ L1Mod.fns.map Fn.name)
    (hSP_M : ∀ Γ, EnvPostMono Γ → EnvPostMono (semL2Plain Γ))
    (hSP_A : ∀ Γ, EnvAll Γ → EnvAll (semL2Plain Γ))
    (hS_M : ∀ Γ, EnvPostMono Γ → EnvPostMono (semL2 Γ))
    (hS_A : ∀ Γ, EnvAll Γ → EnvAll (semL2 Γ))
    {ro : RoState} (hInj : RoCallbackCodeAddrInj ro)
    {Ψtc : CodeSpecEnv}
    (hL2 : Env.le (sfFullTcEnv Ψtc sfMasterBotRemEnv)
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro))
    (hL2Asm : Env.le (sfAssemblyFullEnv Ψtc sfMasterBotRemEnv)
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro))
    {pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw : BitVec 64}
    (hAd : SfAdOpsRoMatch ro pChk pES pIP pDE pAI) :
    let addrs := sfCallbackAddrsOfRo pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw
    let Ψnb := sf3bAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro
    let Ψall := sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro
    let Ψmv := sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2
    CodeSpecAll Ψall ∧
    CodeSpecAll (Ψmv (sfCbOnlyRo ro)) ∧
    (∀ p as bs, SpecMono (Ψall p as bs)) ∧
    CodeSpecMono Ψall ∧
    CodeSpec.Conforms (sfCbOnlyRo ro)
      (lkAddDeclIndFullEnv sfModeVWireExtEnv Ψmv (sfCbOnlyRo ro)) (Ψmv (sfCbOnlyRo ro)) ∧
    Env.le (sfMasterTcIndCbClosedEnv ro Ψtc)
      (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro) ∧
    ((∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_check"
        [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
        Ψnb addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X ∧
        Ψall addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_ensure_sort"
        [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
        Ψnb addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X ∧
        Ψall addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_is_prop"
        [i64, i64, i32, i64, i64] [i32] xs m Q X →
        Ψnb addrs.isPropFn [i64, i64, i32, i64, i64] [i32] xs m Q X ∧
        Ψall addrs.isPropFn [i64, i64, i32, i64, i64] [i32] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_is_def_eq"
        [i64, i64, i32, i64, i64, i64] [i32] xs m Q X →
        Ψnb addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32] xs m Q X ∧
        Ψall addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32] xs m Q X)) := by
  obtain ⟨hLe732, hAd4, _⟩ := sfKissatNonInd_master4_ad_and_bvSolve_of_hL2 deps ro hL2 hL2Asm
    (ctxRaw := ctxRaw) (pW := pW) (pI := pI) (pC := pC) (pS := pS) (pT := pT) (pD := pD)
    (indCtxRaw := indCtxRaw) hAd
  exact ⟨sfModeVNonIndPsi_codeSpecAll deps hSP_M hSP_A hS_M hS_A hInj,
    sfModeVNonIndPsi_codeSpecAll deps hSP_M hSP_A hS_M hS_A (roCallbackCodeAddrInj_sfCbOnlyRo hInj),
    sfModeVAdCodeWithNb_specMono deps [bvSolveVerifiedBin] ro hCoreVm,
    sfModeVNonIndPsi_mono deps hCoreVm ro,
    sfCbOnlyRo_conforms (sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2) ro,
    hLe732, hAd4⟩

/-! ## 4. Pin 4: Arena-Framed `ExtFrame` Disjoint from `outErr` & `lk_env_add_decl.body` -/

/-- **Pin 4 Disjointness from `outErr` & `0`-Hyp `KeepMetaOnFrame`
(`sfKissatNonInd_pin4_arenaExtFrame_disjoint_outErr`):**
proves that `sfKissatNonIndArenaExtFrame` is strictly framed away from `outErr` — writing ANY new
error code `newErr` (e.g. `0#32`) into `cell (t := i32) outErr oldErr` preserves
`sfKissatNonIndArenaExtFrame` untouched (directly resolving `MR 117` Obstruction 4!) — together
with both `0`-hyp `KeepMetaOnFrame` theorems (`[(216#64, st)]` and
`[(40#64, ctxRaw), (216#64, st)]`)! -/
theorem sfKissatNonInd_pin4_arenaExtFrame_disjoint_outErr
    (rt pool st envPtr envVer ctxRaw hooks mrd fuel : BitVec 64)
    (HooksMem Extra : Mem 64 → Prop) :
    (∀ (outErr : BitVec 64) (oldErr newErr : BitVec 32) (R : Mem 64 → Prop) (m : Mem 64),
      (cell (t := i32) outErr oldErr ⋆
        sfKissatNonIndArenaExtFrame rt pool st envPtr envVer ctxRaw hooks mrd fuel HooksMem Extra ⋆
        R) m →
      ∃ m',
        (cell (t := i32) outErr newErr ⋆
          sfKissatNonIndArenaExtFrame rt pool st envPtr envVer ctxRaw hooks mrd fuel
            HooksMem Extra ⋆ R) m') ∧
    KeepMetaOnFrame rt
      (sfKissatNonIndArenaExtFrame rt pool st envPtr envVer ctxRaw hooks mrd fuel HooksMem Extra)
      (SfScratchOwned (sfScratchOwn rt) [(216#64, st)]) ∧
    KeepMetaOnFrame rt
      (sfKissatNonIndArenaExtFrame rt pool st envPtr envVer ctxRaw hooks mrd fuel HooksMem Extra)
      (SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, st)]) := by
  refine ⟨fun outErr oldErr newErr R m hm => ?_,
    sfKissatNonIndArenaExtFrame_keepMeta_st216 rt pool st envPtr envVer ctxRaw hooks mrd fuel
      HooksMem Extra,
    sfKissatNonIndArenaExtFrame_keepMeta_ctxSt rt pool st envPtr envVer ctxRaw hooks mrd fuel
      HooksMem Extra⟩
  obtain ⟨mc, mRest, _, hd, hCell, hRest⟩ := sep_iff.mp (by fperm hm :
    (cell (t := i32) outErr oldErr ⋆
      (sfKissatNonIndArenaExtFrame rt pool st envPtr envVer ctxRaw hooks mrd fuel HooksMem Extra ⋆
        R)) m)
  let bsOld : List UInt8 :=
    Int.toBytes i32.bytes ((toBits i32 oldErr).setWidth (8 * i32.bytes)).toInt
  let bsNew : List UInt8 :=
    Int.toBytes i32.bytes ((toBits i32 newErr).setWidth (8 * i32.bytes)).toInt
  have hNew : cell (t := i32) outErr newErr (bsNew.At outErr) := rfl
  have hlenOld : bsOld.length = 4 := by
    dsimp only [bsOld, Ty.bytes]; exact Int.toBytes_length 4 _
  have hlenNew : bsNew.length = 4 := by
    dsimp only [bsNew, Ty.bytes]; exact Int.toBytes_length 4 _
  have hdNew : (bsNew.At outErr).inter mRest = ∅ := by
    change bsOld.At outErr = mc at hCell
    subst hCell
    rw [eq_empty_iff_forall_not_mem]; intro k hk
    rw [inter_eq, mem_inter_iff] at hk
    have hkOld : k ∈ bsOld.At outErr := by
      rw [mem_At_iff] at hk ⊢; rw [hlenOld]; rw [hlenNew] at hk; exact hk.1
    have hbad : k ∈ (bsOld.At outErr).inter mRest := by
      rw [inter_eq, mem_inter_iff]; exact ⟨hkOld, hk.2⟩
    rw [hd] at hbad; exact absurd hbad (by simp)
  exact ⟨(bsNew.At outErr).union mRest,
    by have hOut := sep_iff.mpr ⟨bsNew.At outErr, mRest, rfl, hdNew, hNew, hRest⟩; fperm hOut⟩

/-- **Pin 4 ZERO-`hstepNoTc` End-to-End `lk_env_add_decl.body` Soundness Across ALL 4 Non-Inductive
Kissat10 Declarations (`sfKissatNonInd_pin4_addDeclStep_sound`):**
for ALL `idx ∈ {3, 7, 8, 9}` (`UInt64`, `evalNativeBinRc`, `bvSolveRc`, `thm kissat_unsat_ok`),
combines Pin 1 (`tcCastMeta_of_wfStd3CastB` with LIVE `kissatPrefixOc idx ≠ False`), Pin 3
(`sfModeVNonIndPsi_mono` + `sfCbOnlyRo_conforms`), and Pin 4 (`sfKissatNonIndArenaExtFrame` +
`sfKissatNonInd_addDeclPayloadCastB`) to execute real compiled `lk_env_add_decl.body`
(`Func.wpRoInd`) with **ZERO `hstepNoTc`**, **ZERO `SfMetaIndState7`**, and **ZERO open
structures**! -/
theorem sfKissatNonInd_pin4_addDeclStep_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (hCoreVm : "lk_sf_corevm_exec_cb" ∈ L1Mod.fns.map Fn.name)
    {ro : RoState} {Γcb : Env} {idx : Nat} {decl : LkDecl}
    {addrs : LkTcCallbackAddrs}
    {rt pool st envPtr envVer ctxRaw hooks mrd fuel declPtr opsPtr : BitVec 64}
    {HooksMem Extra : Mem 64 → Prop} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {okVal : List Nat → Prop} {m : Mem 64} {Q : Post [i32]}
    (hAt : (kissat10MkDecls 20 20)[idx]? = some decl)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    (hOpsAl : opsPtr.toNat % 8 = 0)
    (hDecl : decl.Realizes H0 LkPersistMap.empty declPtr)
    (hRootDecl : Roots declPtr)
    (hB : ∀ bud8 : VBudget, (kissatPrefixBud 20 idx).LE bud8 →
      SfCtxWfCbBridgeH InBound8 bud8 (kissatPrefixEnv 20 idx)
        (kissatPrefixOc idx) okVal (sfCbOnlyRo ro)
        (sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 (sfCbOnlyRo ro)) Γcb
        rt pool st envPtr opsPtr addrs H0 Roots
        (sfKissatNonIndArenaExtFrame rt pool st envPtr envVer ctxRaw hooks mrd fuel HooksMem Extra)
        (SfScratchOwned (sfScratchOwn rt) [(216#64, st)])
        (kissatPrefixLkEnv 20 idx) (lkDeclLevelParams decl) false)
    (hEnv : sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots
      (sfKissatNonIndArenaExtFrame rt pool st envPtr envVer ctxRaw hooks mrd fuel HooksMem Extra)
      (SfScratchOwned (sfScratchOwn rt) [(216#64, st)]) false m envPtr
      (kissatPrefixLkEnv 20 idx))
    (hPre : lkAddDeclIndFullEnv sfModeVWireExtEnv
      (sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2) (sfCbOnlyRo ro) "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    let Ψmv := sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2
    let ExtF := sfKissatNonIndArenaExtFrame rt pool st envPtr envVer ctxRaw hooks mrd fuel
      HooksMem Extra
    let KM := SfScratchOwned (sfScratchOwn rt) [(216#64, st)]
    ∃ (budSub8 bud8 : VBudget),
      (kissatPrefixBud 20 idx).LE budSub8 ∧ (kissatPrefixBud 20 idx).LE bud8 ∧
      Func.wpRoInd (sfCbOnlyRo ro) (lkAddDeclIndFullEnv sfModeVWireExtEnv Ψmv (sfCbOnlyRo ro))
        (Ψmv (sfCbOnlyRo ro)) lk_env_add_decl.body
        (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
        (fun (rc, ()) m' =>
          Q (rc, ()) m' ∧
          (rc = 0#32 →
            ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
              (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop),
              (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtF KM
                (kissatPrefixEnv 20 idx) (kissatPrefixLkEnv 20 idx)
                (lkDeclLevelParams decl) false).denEnv m' envPtr lkenv' ∧
              DeclAddOutcomeCastB budSub8 bud8 (kissatPrefixLkEnv 20 idx)
                (kissatPrefixEnv 20 idx) (kissatPrefixOc idx) decl
                budSub' bud' lkenv' env' oc'))
        (fun _ _ _ _ => False) := by
  let Ψmv := sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2
  have hk : idx ≤ 10 := nonInd_idx_le10 hAt hNotInd
  obtain ⟨budSub8, bud8, hSubLE, hBudLE, hwf8⟩ :=
    wfStd3CastB7_to_wfStd3CastB8 (wfStd3CastB7_kissatPrefix 20 idx)
  obtain ⟨budSubC, budC, hC, hD, hDs, hwfC, hmEC⟩ :=
    tcCastMeta_of_wfStd3CastB (lkenv := kissatPrefixLkEnv 20 idx) inBoundWf_le8 hwf8
  have hSubLEC : (kissatPrefixBud 20 idx).LE budSubC :=
    ⟨fun c us h => by
       have h1 : budSub8.okConst c us := hSubLE.1 c us h
       have h2 : bud8.okConst c us := by rwa [← hwf8.sub_le.1]
       have h3 : budC.okConst c us := hC c us h2
       rwa [hwfC.sub_le.1],
     fun df us h => hDs df us (hSubLE.2 df us h)⟩
  have hBudLEC : (kissatPrefixBud 20 idx).LE budC :=
    ⟨fun c us h => hC c us (hBudLE.1 c us h), fun df us h => hD df us (hBudLE.2 df us h)⟩
  have htrC : TrEnvCastB InBound8 budSubC budC (kissatPrefixEnv 20 idx) (kissatPrefixOc idx)
      (kissatPrefixLkEnv 20 idx) :=
    (trEnvCastB7_kissatPrefix 20 idx hk).to_trEnvCastB8 hwfC
  have hTcOpsC := sfMaster_tcSoundOpsBCast_of_compiled
    (wfStd3CastB7_kissatPrefix 20 idx).usesOnlyDeclared hmEC (hB budC hBudLEC)
  have hStep : AddDeclStepFaithfulCastB budSubC budC (kissatPrefixOc idx) sfModeVWireExtEnv Ψmv
      (sfCbOnlyRo ro)
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots
        (sfKissatNonIndArenaExtFrame rt pool st envPtr envVer ctxRaw hooks mrd fuel HooksMem Extra)
        (SfScratchOwned (sfScratchOwn rt) [(216#64, st)])
        (kissatPrefixEnv 20 idx) (kissatPrefixLkEnv 20 idx) (lkDeclLevelParams decl) false)
      addrs (kissatPrefixEnv 20 idx) (kissatPrefixLkEnv 20 idx) rt pool envPtr declPtr opsPtr
      decl m :=
    { tc_sound_cast := ⟨okVal,
        lkDeclLevelsBound_mono_bud hBudLEC (kissat10MkDecls_nonInd_levelsBound okVal hAt hNotInd),
        hTcOpsC⟩
      payload_cast := sfKissatNonInd_addDeclPayloadCastB hAt hNotInd hOpsAl hDecl hRootDecl hEnv }
  exact ⟨budSubC, budC, hSubLEC, hBudLEC,
    addDeclStep_castB_sound (fun ro' => sfModeVNonIndPsi_mono deps hCoreVm ro')
      (sfCbOnlyRo_conforms Ψmv ro) htrC (envFreshAligned_kissatPrefix 20 idx hk)
      (kissat10MkDecls_nonInd_std3DeclPolicy hAt hNotInd) hStep hEnv hPre⟩

/-! ## 5. Master 4-Pin Non-Vacuous Closure Bundle (`idx ∈ {3, 7, 8, 9}`, ZERO Open Structures!) -/

/-- **Master 4-Pin Non-Vacuous Closure Bundle (`sfKissatNonInd_all4Pins_closed_master`):**
jointly discharges ALL 4 exact pins identified by `MR 117` across ALL 4 non-inductive declarations
`idx ∈ {3, 7, 8, 9}` (`UInt64`, `evalNativeBinRc`, `bvSolveRc`, `thm kissat_unsat_ok`) with
**ZERO** new open hypothesis structures, **ZERO** `SfUnifiedCicMeta`, and **ZERO** `hstepNoTc`:
1. **Pin 3**: `RoCallbackCodeAddrInj ro` → `CodeSpecAll` on BOTH `sfModeVNonIndPsi ... ro` and
   `sfModeVNonIndPsi ... (sfCbOnlyRo ro)`, `SpecMono`, `CodeSpecMono`, `sfCbOnlyRo_conforms`,
   `732`-fn `Env.le`, and all 4 `lk_sf_ad_*` realizations into `Ψnb` and `Ψall`;
2. **Pin 1**: `EnvUsesOnlyDeclared`, `TcCastMeta InBound8`, live
   `kissatPrefixOc idx vNameString 0 0 1 0 0 ∧ kissatPrefixOc idx ≠ False`, and
   `SfStrictCtxWfMetaB43Discharged cfg Ψall` for all `idx ∈ {3, 7, 8, 9}`;
3. **Pin 2**: unconditional `SfModeVAccelSoundPinned ro cfg Ψall` (fail-closed miss-gate path) for
   every `cfg` (including LIVE `cfg.base.hooks ≠ 0#64`!) across all `idx ∈ {3, 7, 8, 9}`;
4. **Pin 4**: direct `0`-`hstepNoTc` `AddDeclPayloadCastB` on `sfModeVWireExtEnv` +
   `sfModeVNonIndPsi ... (sfCbOnlyRo ro)` + `sfKissatNonIndArenaExtFrame` +
   `SfScratchOwned (sfScratchOwn rt) [(216#64, st)]` across all `idx ∈ {3, 7, 8, 9}`! -/
theorem sfKissatNonInd_all4Pins_closed_master
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (hCoreVm : "lk_sf_corevm_exec_cb" ∈ L1Mod.fns.map Fn.name)
    (hSP_M : ∀ Γ, EnvPostMono Γ → EnvPostMono (semL2Plain Γ))
    (hSP_A : ∀ Γ, EnvAll Γ → EnvAll (semL2Plain Γ))
    (hS_M : ∀ Γ, EnvPostMono Γ → EnvPostMono (semL2 Γ))
    (hS_A : ∀ Γ, EnvAll Γ → EnvAll (semL2 Γ))
    {ro : RoState} (hInj : RoCallbackCodeAddrInj ro)
    {Ψtc : CodeSpecEnv}
    (hL2 : Env.le (sfFullTcEnv Ψtc sfMasterBotRemEnv)
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro))
    (hL2Asm : Env.le (sfAssemblyFullEnv Ψtc sfMasterBotRemEnv)
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro))
    {pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw : BitVec 64}
    (hAd : SfAdOpsRoMatch ro pChk pES pIP pDE pAI) :
    let addrs := sfCallbackAddrsOfRo pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw
    let Ψnb := sf3bAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro
    let Ψall := sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro
    let Ψmv := sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2
    -- Pin 3: CodeSpecAll (ro & sfCbOnlyRo ro) + SpecMono + Conforms + 4/4 lk_sf_ad_*
    (CodeSpecAll Ψall ∧
      CodeSpecAll (Ψmv (sfCbOnlyRo ro)) ∧
      (∀ p as bs, SpecMono (Ψall p as bs)) ∧
      CodeSpecMono Ψall ∧
      CodeSpec.Conforms (sfCbOnlyRo ro)
        (lkAddDeclIndFullEnv sfModeVWireExtEnv Ψmv (sfCbOnlyRo ro)) (Ψmv (sfCbOnlyRo ro)) ∧
      Env.le (sfMasterTcIndCbClosedEnv ro Ψtc)
        (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro) ∧
      ((∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_check"
          [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
          Ψnb addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X ∧
          Ψall addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
        (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_ensure_sort"
          [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
          Ψnb addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X ∧
          Ψall addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
        (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_is_prop"
          [i64, i64, i32, i64, i64] [i32] xs m Q X →
          Ψnb addrs.isPropFn [i64, i64, i32, i64, i64] [i32] xs m Q X ∧
          Ψall addrs.isPropFn [i64, i64, i32, i64, i64] [i32] xs m Q X) ∧
        (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_is_def_eq"
          [i64, i64, i32, i64, i64, i64] [i32] xs m Q X →
          Ψnb addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32] xs m Q X ∧
          Ψall addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32] xs m Q X))) ∧
    -- Pins 1, 2, & 4 across ALL 4 non-inductive Kissat10 decls (idx ∈ {3, 7, 8, 9}):
    (∀ (idx : Nat) (decl : LkDecl),
      (kissat10MkDecls 20 20)[idx]? = some decl →
      (∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) →
      EnvUsesOnlyDeclared (kissatPrefixEnv 20 idx) ∧
      TcCastMeta InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx)
        (kissatPrefixOc idx) (kissatPrefixLkEnv 20 idx) ∧
      (kissatPrefixOc idx vNameString 0 0 1 0 0 ∧
        kissatPrefixOc idx ≠ (fun _ _ _ _ _ _ => False)) ∧
      (∀ {v : Nat → Nat} {okV : List LkName → Prop}
        (cfg : SfUnifiedTcCfg InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx)
          (kissatPrefixOc idx) (kissatPrefixLkEnv 20 idx) v okV),
        SfStrictCtxWfMetaB43Discharged cfg Ψall ∧
        SfModeVAccelSoundPinned ro cfg Ψall) ∧
      (∀ (rt pool st envPtr envVer hooks mrd fuel declPtr opsPtr : BitVec 64)
        (HooksMem Extra : Mem 64 → Prop) (H0 : LkHeapMap) (Roots : BitVec 64 → Prop)
        (budSub : VBudget) (m : Mem 64),
        opsPtr.toNat % 8 = 0 →
        decl.Realizes H0 LkPersistMap.empty declPtr →
        Roots declPtr →
        sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots
          (sfKissatNonIndArenaExtFrame rt pool st envPtr envVer ctxRaw hooks mrd fuel
            HooksMem Extra)
          (SfScratchOwned (sfScratchOwn rt) [(216#64, st)]) false m envPtr
          (kissatPrefixLkEnv 20 idx) →
        AddDeclPayloadCastB budSub sfModeVWireExtEnv Ψmv (sfCbOnlyRo ro)
          (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots
            (sfKissatNonIndArenaExtFrame rt pool st envPtr envVer ctxRaw hooks mrd fuel
              HooksMem Extra)
            (SfScratchOwned (sfScratchOwn rt) [(216#64, st)])
            (kissatPrefixEnv 20 idx) (kissatPrefixLkEnv 20 idx) (lkDeclLevelParams decl) false)
          addrs (kissatPrefixEnv 20 idx) (kissatPrefixLkEnv 20 idx) rt pool envPtr declPtr opsPtr
          decl m)) := by
  refine ⟨sfKissatNonInd_pin3_psi_codeSpecAll_and_4ad deps hCoreVm hSP_M hSP_A hS_M hS_A hInj
      hL2 hL2Asm hAd, fun idx decl hAt hNotInd => ?_⟩
  have h1 := sfKissatNonInd_pin1_meta_all4 hAt hNotInd
  exact ⟨h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
    fun cfg => ⟨h1.2.2.2.2.2.2.1 cfg _,
      sfKissatNonInd_pin2_modeVAccelPinned_all4 hAt hNotInd cfg⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hOpsAl hDecl hRoot hEnv =>
      sfKissatNonInd_addDeclPayloadCastB hAt hNotInd hOpsAl hDecl hRoot hEnv⟩

end

/-! ## 6. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 kissatPrefixOc_live_nonInd
#assert_std3 sfKissatNonInd_pin1_meta_all4
#assert_std3 sfKissatNonInd_pin2_bvSolve_hit_bridge
#assert_std3 roCallbackCodeAddrInj_sfCbOnlyRo
#assert_std3 sfKissatNonInd_pin3_psi_codeSpecAll_and_4ad
#assert_std3 sfKissatNonInd_pin4_arenaExtFrame_disjoint_outErr
#assert_std3 sfKissatNonInd_pin4_addDeclStep_sound
#assert_std3 sfKissatNonInd_all4Pins_closed_master

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndPinnedSoundTop
