/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeKissatPol
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `SfTcSnap7Components` & Complete Mode-V / Plain `sf3bAdCode` Environment Wiring
(`SingleFile/UnivTcEnvBridgeTop`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
convergence module eliminating the serial `sfMasterTcCbClosedEnv → sf3bAdCode / sfCanonΓWithNb`
bottleneck across ALL 7 in-flight Wave-E6 tracks:

1. **`SfTcSnap7Components`** (ZERO unguarded-`Γ` `→ False` fields!):
   packages the exact `7` Wave-E6 convergence components:
   - `(1) crMetaWf`: `CtxWfCastB`-guarded `CrMetaBaseWf InBound8 bud8 env v` (`#60`/`#66`),
   - `(2) loopHeadroom`: headroom-7 `WFStd3CastB7` (`LoopCastB7`) lifted via
     `wfStd3CastB7_to_wfStd3CastB8` into `WFStd3CastB InBound8` + `TrEnvCastB` + `EnvFreshAligned`,
   - `(3) tcSoundOps`: 19-rule CastB `TcSoundOpsBCast` on `addrs` (wired from `SfAdOpsRoMatch` +
     `SfIndOpsRoMatch`),
   - `(4) addIndBridge`: `#63` `SfIndPhase1CompiledBridge` (real compiled `lk_env_add_inductive` +
     `6/6` `SfInd6CbSoundOps`),
   - `(5) modeVAccel`: `#67` `SfStrictModeVAccelSound` + `CodeSpecLe` + `SfUnifiedCicMeta`,
   - `(6) envEmbed`: Layer-2 `sfFullTcEnv` / `sfAssemblyFullEnv` → `sfCanonΓ2` embedding,
   - `(7) streamPolicy`: non-vacuous step-indexed `sfUnivStepStreamPolicyOk` + headroom-7
     `sfCheckDeclLevelsLeBool 5 5 = true` (discharged with `0` hyps for `bs_kissat`!).
2. **`sfTcSnap7_modeV_sf3bAdCode_wiring`**, **`sfTcSnap7_modeV_withNb_bvSolve_wiring`**, &
   **`sfTcSnap7_plain_sf3bAdCode_wiring`**:
   one-shot Mode-V (`modeV = true` / `sfCanonΓWithNb` + Kissat `bvSolveVerifiedBin`) AND Plain
   (`modeV = false`) wiring theorems producing full zero-downgrade `725`-fn
   `SfStrictModeVAllClosedBundle`, `732`-fn `sfMasterTcIndCbClosedEnv → sfCanonΓWithNb`, `4/4`
   `lk_sf_ad_*` on `sf3bAdCode`/`sf3bAdCodeWithNb`, `6/6` `lk_sf_ind_*` via `SfInd6CbSoundOps`,
   `AddIndFaithfulB`, `TcSoundOpsBCast`, `CrMetaBaseWf`, and `bvSolveVerifiedBin` `ModuleOk`!
3. **`SfTcSnap7Components.mk_kissat_of_wf7`**: direct Kissat constructor plugging
   `wfStd3CastB7_to_wfStd3CastB8`, `sfUnivStepStreamPolicyOk_kissat_uncond`, and
   `sfKissat10_maxLevel_le7` automatically (`0` Kissat policy or headroom-7 boilerplate)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeTop

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge (EnvFreshAligned)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge (LkHeapDen LkTcCallbackAddrs)
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness (bs_kissat bs_kissat_decls)
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti (bvSolveVerifiedBin)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblast
  (bvSolve_universal_alignedSlabIndep)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeSpec (sfDecodeFilePure)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTopWp (sfDecodeFilePure_bs_kissat)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCanonAxiomsWpBase (LkAxiomIsCanonStd3)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
  (SfIndOpsRoMatch AddIndFaithfulB SfIndDeclAt)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp (SfAdOpsRoMatch)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt (sf3bAdCode)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpPlain (sfCanonΓWithNb)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpBase (sfUnivStepStreamPolicyOk)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled (envOr)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
  (SfUnifiedTcCfg SfUnifiedCicMeta)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase (WFStd3CastB)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv (TrEnvCastB TcSoundOpsBCast)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop (sfAssemblyFullEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase (sfFullTcEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
  (sfMasterBotRemEnv sfMasterTcCbClosedEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpTop
  (SfInd6CbSoundOps SfIndPhase1CompiledBridge lkAddDeclIndFull_addIndSpec
   addIndFaithfulB_of_compiled_env_add_inductive)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
  (InBound7 InBound8 WFStd3CastB7 wfStd3CastB7_to_wfStd3CastB8)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf (CrMetaBaseWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictBase (SfStrictModeVAccelSound)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictUnfold
  (SfStrictModeVAllClosedBundle)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeKissatPol
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcEnvBridgeTop leaked arch imports: {arch.toList}"

public section

/-! ## 1. `SfTcSnap7Components` (Zero Unguarded-`Γ` `→ False` Fields!) -/

/-- **Wave-E6 7-Component Convergence Bundle (`SfTcSnap7Components`, `0` unguarded-`Γ` `→ False`
fields!):**
consumes ONLY `CtxWfCastB`-guarded `CrMetaBaseWf` (`#60`/`#66`), headroom-7 `WFStd3CastB7`
(`LoopCastB7`), 19-rule CastB `TcSoundOpsBCast`, compiled `#63` `SfIndPhase1CompiledBridge`,
`#67` `SfStrictModeVAccelSound`, Layer-2 `sfFullTcEnv → sfCanonΓ2` embedding, and non-vacuous
step-indexed `sfUnivStepStreamPolicyOk` + headroom-7 level bounds! -/
structure SfTcSnap7Components
    (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env) (modeV : Bool)
    (ro : RoState) (Ψtarget Ψmv Ψtc : CodeSpecEnv) (Ψind : RoState → CodeSpecEnv)
    (Γext Γalg : Env)
    (budSub7 bud7 budSub8 bud8 : VBudget)
    (env : Spec.VEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (v : Nat → Nat) (okV : List LkName → Prop) (okVal : List Nat → Prop)
    (cfg : SfUnifiedTcCfg InBound8 bud8 env oc lkenv v okV)
    (den denInd : LkHeapDen)
    (rt pool envPtr declPtr opsPtr' : BitVec 64)
    (pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw : BitVec 64)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType)
    (bs : List UInt8) : Prop where
  /-- (1) `CtxWfCastB`-guarded Church-Rosser core (`#60`/`#66`, ZERO unguarded-`Γ` fields!). -/
  crMetaWf : CrMetaBaseWf InBound8 bud8 env v
  /-- (2) Headroom-7 `WFStd3CastB7` (`LoopCastB7`) lifted cleanly to `InBound8` + `TrEnvCastB`. -/
  wf7 : WFStd3CastB7 budSub7 bud7 env oc
  budSub_le : budSub7.LE budSub8
  bud_le : bud7.LE bud8
  wf8 : WFStd3CastB InBound8 budSub8 bud8 env oc
  trEnv8 : TrEnvCastB InBound8 budSub8 bud8 env oc lkenv
  freshAligned : EnvFreshAligned lkenv env
  /-- (3) 19-rule CastB `LkAddDeclTcOps` soundness directly at `Ψtarget` on `addrs`. -/
  tcSoundOps :
    TcSoundOpsBCast InBound8 bud8 env oc okVal den
      (sfCallbackAddrsOfRo pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw)
      Ψtarget lkenv envPtr
  /-- (4) `#63` compiled Phase-1 inductive bridge (`lk_env_add_inductive` + `6/6` callbacks). -/
  addIndBridge :
    SfIndPhase1CompiledBridge budSub8 Γext Ψind ro Γalg denInd env lkenv rt pool envPtr declPtr
      opsPtr' pW pI pC pS pT pD lps np tys
  /-- (5) `#67` live Mode-V acceleration soundness + `CodeSpecLe` into `Ψtarget` + CIC meta. -/
  modeVAccel : SfStrictModeVAccelSound cfg Ψmv
  modeVCodeLe : CodeSpecLe Ψmv Ψtarget
  cicMeta : SfUnifiedCicMeta InBound8 bud8 env oc lkenv
  /-- (6) Layer-2 `sfFullTcEnv` / `sfAssemblyFullEnv` embedding into `sfCanonΓ2`. -/
  embedL2 : Env.le (sfFullTcEnv Ψtc sfMasterBotRemEnv)
    (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
  embedL2Asm : Env.le (sfAssemblyFullEnv Ψtc sfMasterBotRemEnv)
    (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
  /-- (7) Non-vacuous step-indexed 19-rule CastB stream policy + headroom-7 level ceiling. -/
  streamStepPol : sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs
  streamHeadroom7 : ∃ ds, sfDecodeFilePure bs = some ds ∧
    ds.all (sfCheckDeclLevelsLeBool 5 5) = true

/-- **Direct Kissat + `WFStd3CastB7` Constructor (`SfTcSnap7Components.mk_kissat_of_wf7`):**
automatically supplies `sfUnivStepStreamPolicyOk_kissat_uncond`, `sfKissat10_maxLevel_le7`, AND
`wfStd3CastB7_to_wfStd3CastB8` with ZERO Kissat policy or headroom-7 glue! -/
theorem SfTcSnap7Components.mk_kissat_of_wf7
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env} {modeV : Bool}
    {ro : RoState} {Ψtarget Ψmv Ψtc : CodeSpecEnv} {Ψind : RoState → CodeSpecEnv}
    {Γext Γalg : Env} {budSub7 bud7 : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop} {okVal : List Nat → Prop}
    {den denInd : LkHeapDen}
    {rt pool envPtr declPtr opsPtr' : BitVec 64}
    {pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hwf7 : WFStd3CastB7 budSub7 bud7 env oc)
    (hRest : ∀ budSub8 bud8, budSub7.LE budSub8 → bud7.LE bud8 →
      WFStd3CastB InBound8 budSub8 bud8 env oc →
      ∃ cfg : SfUnifiedTcCfg InBound8 bud8 env oc lkenv v okV,
        CrMetaBaseWf InBound8 bud8 env v ∧
        TrEnvCastB InBound8 budSub8 bud8 env oc lkenv ∧
        EnvFreshAligned lkenv env ∧
        TcSoundOpsBCast InBound8 bud8 env oc okVal den
          (sfCallbackAddrsOfRo pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw)
          Ψtarget lkenv envPtr ∧
        SfIndPhase1CompiledBridge budSub8 Γext Ψind ro Γalg denInd env lkenv rt pool envPtr declPtr
          opsPtr' pW pI pC pS pT pD lps np tys ∧
        SfStrictModeVAccelSound cfg Ψmv ∧
        CodeSpecLe Ψmv Ψtarget ∧
        SfUnifiedCicMeta InBound8 bud8 env oc lkenv ∧
        Env.le (sfFullTcEnv Ψtc sfMasterBotRemEnv)
          (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) ∧
        Env.le (sfAssemblyFullEnv Ψtc sfMasterBotRemEnv)
          (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)) :
    ∃ (budSub8 bud8 : VBudget) (cfg : SfUnifiedTcCfg InBound8 bud8 env oc lkenv v okV),
      SfTcSnap7Components L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro Ψtarget Ψmv Ψtc Ψind
        Γext Γalg budSub7 bud7 budSub8 bud8 env oc lkenv v okV okVal cfg den denInd rt pool envPtr
        declPtr opsPtr' pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw lps np tys
        bs_kissat := by
  obtain ⟨budSub8, bud8, hSubLE, hBudLE, hwf8⟩ := wfStd3CastB7_to_wfStd3CastB8 hwf7
  obtain ⟨cfg, hCr, hTr, hAl, hTc, hInd, hMv, hLe, hMeta, hL2, hL2A⟩ :=
    hRest budSub8 bud8 hSubLE hBudLE hwf8
  exact ⟨budSub8, bud8, cfg,
    { crMetaWf := hCr
      wf7 := hwf7
      budSub_le := hSubLE
      bud_le := hBudLE
      wf8 := hwf8
      trEnv8 := hTr
      freshAligned := hAl
      tcSoundOps := hTc
      addIndBridge := hInd
      modeVAccel := hMv
      modeVCodeLe := hLe
      cicMeta := hMeta
      embedL2 := hL2
      embedL2Asm := hL2A
      streamStepPol := sfUnivStepStreamPolicyOk_kissat_uncond
      streamHeadroom7 := ⟨bs_kissat_decls, sfDecodeFilePure_bs_kissat.1,
        List.all_eq_true.mpr fun d hd => (sfKissat10_maxLevel_le7.2.2 d hd).1⟩ }⟩

/-! ## 2. Complete Mode-V, Pass-2 `WithNb` (`bvSolve`), & Plain `sf3bAdCode` Wiring Theorems -/

/-- **Complete Mode-V `sf3bAdCode` Callback & Environment Wiring Theorem
(`sfTcSnap7_modeV_sf3bAdCode_wiring`):**
takes `SfTcSnap7Components` at `modeV = true` / `Ψtarget := sf3bAdCode ... true ro` plus
`Sf5StageCanonDeps` and `SfAdOpsRoMatch`, and delivers in ONE theorem:
1. Full zero-downgrade `725`-fn `SfStrictModeVAllClosedBundle ro cfg (sf3bAdCode ... true ro)`,
2. Full `732`-fn `Env.le (sfMasterTcIndCbClosedEnv ro Ψtc)` into BOTH `sfCanonΓ ... true ro` AND
   Pass-2 `sfCanonΓWithNb ... [bvSolveVerifiedBin] ro`,
3. Complete `4/4` `lk_sf_ad_{check,ensure_sort,is_prop,is_def_eq}` realization from
   `sfMasterTcCbClosedEnv` directly into `sf3bAdCode ... true ro` AND `sf3bAdCodeWithNb ...
   [bvSolveVerifiedBin] ro` at `addrs`,
4. Direct `TcSoundOpsBCast` on `sf3bAdCode ... true ro`,
5. Direct `#63` `AddIndFaithfulB` on compiled `lk_env_add_inductive` + `6/6` `SfInd6CbSoundOps`,
6. `CtxWfCastB`-guarded `CrMetaBaseWf`, headroom-7 `WFStd3CastB7` → `WFStd3CastB InBound8`,
   non-vacuous `sfUnivStepStreamPolicyOk`, AND `bvSolveVerifiedBin` `ModuleOk` +
   `nativeBinRcSpecCore`! -/
theorem sfTcSnap7_modeV_sf3bAdCode_wiring
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    (hCoreVm : "lk_sf_corevm_exec_cb" ∈ L1Mod.fns.map Fn.name)
    {Ψmv Ψtc : CodeSpecEnv} {Ψind : RoState → CodeSpecEnv} {Γext Γalg : Env}
    {budSub7 bud7 budSub8 bud8 : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop} {okVal : List Nat → Prop}
    {cfg : SfUnifiedTcCfg InBound8 bud8 env oc lkenv v okV}
    {den denInd : LkHeapDen}
    {rt pool envPtr declPtr opsPtr' : BitVec 64}
    {pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {bs : List UInt8}
    (hAd : SfAdOpsRoMatch ro pChk pES pIP pDE pAI)
    (S : SfTcSnap7Components L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro
      (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro) Ψmv Ψtc Ψind Γext Γalg
      budSub7 bud7 budSub8 bud8 env oc lkenv v okV okVal cfg den denInd rt pool envPtr declPtr
      opsPtr' pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw lps np tys bs) :
    let addrs := sfCallbackAddrsOfRo pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw
    let Ψ3b := sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro
    let Ψnb := sf3bAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro
    -- 1. Zero-downgrade 725-fn Mode-V certificate directly on `sf3bAdCode ... true ro`:
    SfStrictModeVAllClosedBundle ro cfg Ψ3b ∧
    -- 2. Full 732-fn `sfMasterTcIndCbClosedEnv` embedding into `sfCanonΓ` & `sfCanonΓWithNb`:
    Env.le (sfMasterTcIndCbClosedEnv ro Ψtc)
      (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro) ∧
    Env.le (sfMasterTcIndCbClosedEnv ro Ψtc)
      (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro) ∧
    -- 3. Complete `4/4` `lk_sf_ad_*` realization on BOTH `sf3bAdCode` AND `sf3bAdCodeWithNb`:
    ((∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_check"
        [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
        Ψ3b addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X ∧
        Ψnb addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_ensure_sort"
        [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
        Ψ3b addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X ∧
        Ψnb addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_is_prop"
        [i64, i64, i32, i64, i64] [i32] xs m Q X →
        Ψ3b addrs.isPropFn [i64, i64, i32, i64, i64] [i32] xs m Q X ∧
        Ψnb addrs.isPropFn [i64, i64, i32, i64, i64] [i32] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_is_def_eq"
        [i64, i64, i32, i64, i64, i64] [i32] xs m Q X →
        Ψ3b addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32] xs m Q X ∧
        Ψnb addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32] xs m Q X)) ∧
    -- 4. Direct `TcSoundOpsBCast` on `sf3bAdCode ... true ro`:
    TcSoundOpsBCast InBound8 bud8 env oc okVal den addrs Ψ3b lkenv envPtr ∧
    -- 5. Direct compiled `AddIndFaithfulB` + `6/6` `SfInd6CbSoundOps`:
    (AddIndFaithfulB budSub8 (lkAddDeclIndFull_addIndSpec Γext Ψind ro) denInd
        (SfIndDeclAt rt lps np tys) env lkenv rt pool envPtr declPtr opsPtr' lps np tys ∧
      SfInd6CbSoundOps Ψind ro Γalg pW pI pC pS pT pD) ∧
    -- 6. `CtxWfCastB`-guarded `CrMetaBaseWf`, headroom-7 `WFStd3CastB7`, & step policy:
    (CrMetaBaseWf InBound8 bud8 env v ∧ WFStd3CastB7 budSub7 bud7 env oc ∧
      WFStd3CastB InBound8 budSub8 bud8 env oc ∧ sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs) ∧
    -- 7. Unconditional `bvSolveVerifiedBin` `ModuleOk` + `nativeBinRcSpecCore`:
    (∀ (body : Func qbe3Sig [i64]),
      (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
          Func.wp Γ body xs m Q X) := by
  have h4 := sf3bAdCode_has_all4_ad_of_master deps true ro Ψtc S.embedL2 S.embedL2Asm
    (ctxRaw := ctxRaw) (pW := pW) (pI := pI) (pC := pC) (pS := pS) (pT := pT) (pD := pD)
    (indCtxRaw := indCtxRaw) hAd
  have h4nb := sf3bAdCodeWithNb_has_all4_ad_of_master deps [bvSolveVerifiedBin] ro Ψtc
    S.embedL2 S.embedL2Asm (ctxRaw := ctxRaw) (pW := pW) (pI := pI) (pC := pC) (pS := pS)
    (pT := pT) (pD := pD) (indCtxRaw := indCtxRaw) hAd
  exact
    ⟨sfStrict_modeV_allClosed_sf3bAdCode_certified deps true ro hCoreVm cfg S.modeVCodeLe
       S.cicMeta S.modeVAccel,
     sfMasterTcIndCbClosedEnv_le_sfCanonΓ deps true ro Ψtc S.embedL2 S.embedL2Asm,
     sfMasterTcIndCbClosedEnv_le_sfCanonΓWithNb deps [bvSolveVerifiedBin] ro Ψtc
       S.embedL2 S.embedL2Asm,
     ⟨fun xs m Q X h => ⟨h4.1 xs m Q X h, h4nb.1 xs m Q X h⟩,
      fun xs m Q X h => ⟨h4.2.1 xs m Q X h, h4nb.2.1 xs m Q X h⟩,
      fun xs m Q X h => ⟨h4.2.2.1 xs m Q X h, h4nb.2.2.1 xs m Q X h⟩,
      fun xs m Q X h => ⟨h4.2.2.2 xs m Q X h, h4nb.2.2.2 xs m Q X h⟩⟩,
     S.tcSoundOps,
     ⟨addIndFaithfulB_of_compiled_env_add_inductive S.addIndBridge, S.addIndBridge.cbs⟩,
     ⟨S.crMetaWf, S.wf7, S.wf8, S.streamStepPol⟩,
     fun _ hmem =>
       nativeBinRcSpecCore_of_alignedSlabIndep bvSolveVerifiedBin
         bvSolve_universal_alignedSlabIndep hmem⟩

/-- **Pass-2 `WithNb` Mode-V + Kissat `bvSolveVerifiedBin` Environment Wiring Theorem
(`sfTcSnap7_modeV_withNb_bvSolve_wiring`):**
targets `sfModeVAdCodeWithNb ... [bvSolveVerifiedBin] ro` directly (dispatching ALL `4/4`
`lk_sf_ad_*`, `lk_sf_ad_add_inductive`, `lk_sf_corevm_exec_cb`, `lk_sf_mode_v_cb`, AND
`lk_sf_native_bin_cb` for `bvSolveVerifiedBin`!)! -/
theorem sfTcSnap7_modeV_withNb_bvSolve_wiring
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    (hCoreVm : "lk_sf_corevm_exec_cb" ∈ L1Mod.fns.map Fn.name)
    {Ψmv Ψtc : CodeSpecEnv} {Ψind : RoState → CodeSpecEnv} {Γext Γalg : Env}
    {budSub7 bud7 budSub8 bud8 : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop} {okVal : List Nat → Prop}
    {cfg : SfUnifiedTcCfg InBound8 bud8 env oc lkenv v okV}
    {den denInd : LkHeapDen}
    {rt pool envPtr declPtr opsPtr' : BitVec 64}
    {pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {bs : List UInt8}
    (hAd : SfAdOpsRoMatch ro pChk pES pIP pDE pAI)
    (S : SfTcSnap7Components L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro
      (sfModeVAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro)
      Ψmv Ψtc Ψind Γext Γalg budSub7 bud7 budSub8 bud8 env oc lkenv v okV okVal cfg den denInd
      rt pool envPtr declPtr opsPtr' pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw
      lps np tys bs) :
    let addrs := sfCallbackAddrsOfRo pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw
    let Ψall := sfModeVAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro
    SfStrictModeVAllClosedBundle ro cfg Ψall ∧
    Env.le (sfMasterTcIndCbClosedEnv ro Ψtc)
      (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro) ∧
    ((∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_check"
        [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
        Ψall addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_ensure_sort"
        [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
        Ψall addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_is_prop"
        [i64, i64, i32, i64, i64] [i32] xs m Q X →
        Ψall addrs.isPropFn [i64, i64, i32, i64, i64] [i32] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_is_def_eq"
        [i64, i64, i32, i64, i64, i64] [i32] xs m Q X →
        Ψall addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32] xs m Q X)) ∧
    TcSoundOpsBCast InBound8 bud8 env oc okVal den addrs Ψall lkenv envPtr ∧
    AddIndFaithfulB budSub8 (lkAddDeclIndFull_addIndSpec Γext Ψind ro) denInd
      (SfIndDeclAt rt lps np tys) env lkenv rt pool envPtr declPtr opsPtr' lps np tys ∧
    (∀ (body : Func qbe3Sig [i64]),
      (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
          Func.wp Γ body xs m Q X) := by
  have hBv := sfStrict_modeV_bvSolveCb8_to_sfModeVAdCodeWithNb deps ro hCoreVm cfg S.cicMeta
    S.modeVCodeLe S.modeVAccel
  have h4nb := sf3bAdCodeWithNb_has_all4_ad_of_master deps [bvSolveVerifiedBin] ro Ψtc
    S.embedL2 S.embedL2Asm (ctxRaw := ctxRaw) (pW := pW) (pI := pI) (pC := pC) (pS := pS)
    (pT := pT) (pD := pD) (indCtxRaw := indCtxRaw) hAd
  exact
    ⟨hBv.1,
     sfMasterTcIndCbClosedEnv_le_sfCanonΓWithNb deps [bvSolveVerifiedBin] ro Ψtc
       S.embedL2 S.embedL2Asm,
     ⟨fun xs m Q X h => Or.inl (h4nb.1 xs m Q X h),
      fun xs m Q X h => Or.inl (h4nb.2.1 xs m Q X h),
      fun xs m Q X h => Or.inl (h4nb.2.2.1 xs m Q X h),
      fun xs m Q X h => Or.inl (h4nb.2.2.2 xs m Q X h)⟩,
     S.tcSoundOps,
     addIndFaithfulB_of_compiled_env_add_inductive S.addIndBridge,
     hBv.2⟩

/-- **Plain-Mode (`modeV = false`) Companion Wiring Theorem (`sfTcSnap7_plain_sf3bAdCode_wiring`):**
mirrors `sfTcSnap7_modeV_sf3bAdCode_wiring` directly onto Plain `sf3bAdCode ... false ro` and
`sfCanonΓ ... false ro`! -/
theorem sfTcSnap7_plain_sf3bAdCode_wiring
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    (hCoreVm : "lk_sf_corevm_exec_cb" ∈ L1Mod.fns.map Fn.name)
    {Ψmv Ψtc : CodeSpecEnv} {Ψind : RoState → CodeSpecEnv} {Γext Γalg : Env}
    {budSub7 bud7 budSub8 bud8 : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop} {okVal : List Nat → Prop}
    {cfg : SfUnifiedTcCfg InBound8 bud8 env oc lkenv v okV}
    {den denInd : LkHeapDen}
    {rt pool envPtr declPtr opsPtr' : BitVec 64}
    {pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {bs : List UInt8}
    (hAd : SfAdOpsRoMatch ro pChk pES pIP pDE pAI)
    (S : SfTcSnap7Components L1Mod L2PlainMod L2Mod semL2Plain semL2 false ro
      (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 false ro) Ψmv Ψtc Ψind Γext Γalg
      budSub7 bud7 budSub8 bud8 env oc lkenv v okV okVal cfg den denInd rt pool envPtr declPtr
      opsPtr' pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw lps np tys bs) :
    let addrs := sfCallbackAddrsOfRo pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw
    let Ψ3b := sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 false ro
    SfStrictModeVAllClosedBundle ro cfg Ψ3b ∧
    Env.le (sfMasterTcIndCbClosedEnv ro Ψtc)
      (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 false ro) ∧
    ((∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_check"
        [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
        Ψ3b addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_ensure_sort"
        [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
        Ψ3b addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_is_prop"
        [i64, i64, i32, i64, i64] [i32] xs m Q X →
        Ψ3b addrs.isPropFn [i64, i64, i32, i64, i64] [i32] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_is_def_eq"
        [i64, i64, i32, i64, i64, i64] [i32] xs m Q X →
        Ψ3b addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32] xs m Q X)) ∧
    TcSoundOpsBCast InBound8 bud8 env oc okVal den addrs Ψ3b lkenv envPtr ∧
    AddIndFaithfulB budSub8 (lkAddDeclIndFull_addIndSpec Γext Ψind ro) denInd
      (SfIndDeclAt rt lps np tys) env lkenv rt pool envPtr declPtr opsPtr' lps np tys := by
  have h4 := sf3bAdCode_has_all4_ad_of_master deps false ro Ψtc S.embedL2 S.embedL2Asm
    (ctxRaw := ctxRaw) (pW := pW) (pI := pI) (pC := pC) (pS := pS) (pT := pT) (pD := pD)
    (indCtxRaw := indCtxRaw) hAd
  exact
    ⟨sfStrict_modeV_allClosed_sf3bAdCode_certified deps false ro hCoreVm cfg S.modeVCodeLe
       S.cicMeta S.modeVAccel,
     sfMasterTcIndCbClosedEnv_le_sfCanonΓ deps false ro Ψtc S.embedL2 S.embedL2Asm,
     h4,
     S.tcSoundOps,
     addIndFaithfulB_of_compiled_env_add_inductive S.addIndBridge⟩

end

/-! ## 3. Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 SfTcSnap7Components
#assert_std3 SfTcSnap7Components.mk_kissat_of_wf7
#assert_std3 sfTcSnap7_modeV_sf3bAdCode_wiring
#assert_std3 sfTcSnap7_modeV_withNb_bvSolve_wiring
#assert_std3 sfTcSnap7_plain_sf3bAdCode_wiring

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeTop
