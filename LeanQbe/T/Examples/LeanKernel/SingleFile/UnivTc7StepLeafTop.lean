/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTc7StepLeafNonInd
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Top
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Top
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
# Universal Arbitrary-File Headroom-7 `CastB7` Step-Soundness Top (`SingleFile/UnivTc7StepLeafTop`)

Architecture-free (`0` ISA imports `#eval` guard, `framecalc.check true`, `autoImplicit false`,
`0` `maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`) universal arbitrary-file
(`∀ bs`) per-declaration soundness builder discharging
`UnivLoopCastB7Base.SfLoopStepSoundCastB7Step` (for `MR 94` `LkSfTc7StepLeaf`) over
`ExtraInv := sfUnivTc7ExtraInv` (`SfMetaInd7GEnvExtraInv` with `GEnvIndState boundedHierarchy8`):

1. **Universal Mode-V Non-Inductive Wiring (`SfUnivModeVNonIndWiring`):**
   - Arbitrary-file counterpart of `MR 104`'s `SfKissat10ModeVNonIndWiring` (Track 3
     `SF-E6-ModeVNonIndWire` interface),
   - `sfUnivModeV_withNb_allClosed_and_tcOps_of_gEnvIndState`: certifies `CrMetaBaseWfB`,
     `SfCtxWfTcMetaBundleB`, `SfStrictModeVAllClosedBundle` (`MR 67`), `732`-fn
     `sfMasterTcIndCbClosedEnv → sfCanonΓWithNb` (`MR 90`), `4/4` `lk_sf_ad_*` on both
     `sf3bAdCodeWithNb` and `sfModeVAdCodeWithNb`, `TcSoundOpsBCast InBound8`, and
     `bvSolveVerifiedBin` `ModuleOk` from any `sfUnivTc7ExtraInv` state,
   - `sfAddDeclStepProviderUnivStd_nonInd_modeV_withNb`: closes ALL 5 non-inductive kinds
     (`axiom`, `defn`, `thm`, `opaque`, `quot` — with `0` semantic obligations for `quot`!) directly
     via `addDeclStep_nonInd_castB7_sound`.
2. **Clean `.inductDecl` Interfaces (`SfUnivIndBridgeStd`, `SfUnivIndEntry7Wiring`,
   `SfUnivIndLoops8Wiring`):**
   - Connects directly to `SfIndCoreEntry7Bundle` (`sfUnivIndBridgeStd_of_entry7Bundle`) AND to
     `SfNestedInner7` + `SfIndNonLoopStages6` + `SfIndLoopOkObligs8`
     (`sfUnivIndBridgeStd_of_nestedAndLoops8`), plus `SfNestedInner7TailBundle` via
     `sfNestedInner7_compiled`.
3. **Headline Universal Builders (`sfLoopStepSoundCastB7Step_univ_of_indAndWire`,
   `sfLoopStepSoundCastB7Step_univ_weaken_of_indAndWire`,
   `sfLoopStepSoundCastB7Step_univ_of_nestedLoops8_and_wire`):**
   - Deliver `UnivLoopCastB7Base.SfLoopStepSoundCastB7Step LkAxiomIsCanonStd3 sfUnivTc7ExtraInv`
     directly for ANY arbitrary valid single-file input `bs`.
-/

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTc7StepLeafTop

set_option autoImplicit false
set_option framecalc.check true

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.LinkRec
open LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap (MultiHeapInv c0MheapMallocSpec c0MheapFreeSpec)
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec (LkHeapMap lkRtMetaMem)
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5 (lkIndStateNewSpec)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert hiding envOr
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency (boundedHierarchy8)
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (SpecMono)
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp (lkSfCheckDeclHooksSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
  (lkSfAdAddInductiveSpec lkSfAdAddInductiveRunSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Dec (sfTcStateDestroyGenSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon hiding sfCanonΓ_of_L1
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti (bvSolveVerifiedBin)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCanonAxiomsWpBase (LkAxiomIsCanonStd3)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase (sfFullTcEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictUnfold
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileDeclLoop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpInit
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase (NoMultiFieldStruct)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Bounds
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfMetaBBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Base
  hiding TrEnvCastB7 DeclAddOutcomeCastB7 SfDeclLoopInvCastB7
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Top
  hiding SfLoopStepSoundCastB7Step
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Base
  hiding SfDeclLoopInvCastB7
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcSnapKissatFinalBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcSnapKissatFinalTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10HookStepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase (lkIndPreK)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Nested
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Stages
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Top
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Top
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTc7StepLeafBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTc7StepLeafNonInd
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

/-! ## 0. Compile-Time Zero-ISA-Import Hygiene Guard -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "Kraken.AArch64" || s.startsWith "Kraken.Arm64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError s!"UnivTc7StepLeafTop must be arch-free, found ISA imports: {arch}"

public section

/-! ## 1. Universal Arbitrary-File Mode-V Non-Inductive Wiring (`SfUnivModeVNonIndWiring`) -/

/-- **Universal Arbitrary-File Mode-V `WithNb` Non-Inductive Wiring (`SfUnivModeVNonIndWiring`):**
Track-3 (`SF-E6-ModeVNonIndWire`) arbitrary-file counterpart of `SfKissat10ModeVNonIndWiring`,
quantifying over ALL non-inductive `decl : LkDecl` (ZERO `bs_kissat` restriction!). -/
structure SfUnivModeVNonIndWiring
    (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env) (ro : RoState)
    (Γext Γcb : Env) (Ψ : RoState → CodeSpecEnv) (Ψtc : CodeSpecEnv)
    (rt pool envPtr : BitVec 64)
    (StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop) : Prop where
  hCoreVm : "lk_sf_corevm_exec_cb" ∈ L1Mod.fns.map Fn.name
  hL2 : Env.le (sfFullTcEnv Ψtc sfMasterBotRemEnv)
    (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro)
  hL2Asm : Env.le (sfAssemblyFullEnv Ψtc sfMasterBotRemEnv)
    (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro)
  ext3a : AddDeclCoreExtCompat Γext
  kmF : ∀ (ExtFrame : Mem 64 → Prop) (kept : List (BitVec 64 × BitVec 64)),
    KeepMetaOnFrame rt ExtFrame (SfScratchOwned (sfScratchOwn rt) kept)
  envWf3aStd : ∀ (decl : LkDecl) (lkenv : LkEnv) (H0 : LkHeapMap)
    (st hooks ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64)
    (RoFrame F0 : Mem 64 → Prop) (m3 : Mem 64),
    (∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) →
    let ExtFrame := SfDeclStepExtFrame StInitMem sfScratchPad rt pool envPtr st hooks ctxRaw
      opsRaw RoFrame
    (LkLiveHeapInvCore rt H0 ⋆ lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
     lkEnvLiveMem H0 envPtr lkenv ⋆ ExtFrame ⋆ F0) m3 →
    opsRaw.toNat % 8 = 0 ∧
    (∃ Fwf, (SfEnvLiveCore rt H0 envPtr lkenv ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ ExtFrame ⋆ Fwf) m3) ∧
    (lkDeclPinOn decl = true → lkenv.quotInit = false →
      ∀ regs live rm R, rm.delCap < 2 ^ 64 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m3 →
        ExtraLivePinSafe rt H0 rm live m3)
  cbBridge : ∀ (decl : LkDecl) (pChk pES pIP pDE pAI ctxRaw : BitVec 64),
    (∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) →
    SfAdOpsRoMatch ro pChk pES pIP pDE pAI →
    ∃ addrs : LkTcCallbackAddrs,
      addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw ∧
      ∀ (bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv : LkEnv) (env : Spec.VEnv) (H0 : LkHeapMap)
        (st opsRaw : BitVec 64) (Roots : BitVec 64 → Prop) (ExtFrame : Mem 64 → Prop)
        (kept : List (BitVec 64 × BitVec 64)),
        TcCastMeta InBound8 bud env oc lkenv → EnvFreshAligned lkenv env →
        ∃ okVal, LkDeclLevelsBound InBound8 bud env okVal decl ∧
          SfCtxWfCbBridgeH InBound8 bud env oc okVal ro (Ψ ro) Γcb rt pool st envPtr opsRaw
            addrs H0 Roots ExtFrame (SfScratchOwned (sfScratchOwn rt) kept) lkenv
            (lkDeclLevelParams decl) (lkDeclPinOn decl)
  modeVAccel : ∀ (decl : LkDecl) {bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv} {env : Spec.VEnv}
    {v : Nat → Nat} {okV : List LkName → Prop}
    (cfg : SfUnifiedTcCfg InBound8 bud env oc lkenv v okV),
    (∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) →
    SfUnifiedCicMeta InBound8 bud env oc lkenv →
    ∃ Ψmv, CodeSpecLe Ψmv
        (sfModeVAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro) ∧
      SfStrictModeVAccelSound cfg Ψmv

/-- **Universal Mode-V `WithNb` Convergence Certificate from `sfUnivTc7ExtraInv` (`MR 79 + MR 81 +
MR 82 + MR 89 + MR 96 + MR 67`):**
at ANY `sfUnivTc7ExtraInv` state (`SfMetaIndState7 ∧ GEnvIndState boundedHierarchy8`) and ANY
non-inductive `decl`, jointly certifies `CrMetaBaseWfB`, `SfCtxWfTcMetaBundleB` (at `oc = False`),
`SfStrictModeVAllClosedBundle` (`MR 67`), `732`-fn `sfMasterTcIndCbClosedEnv → sfCanonΓWithNb`
(`MR 90`), `4/4` `lk_sf_ad_*` on both `sf3bAdCodeWithNb` and `sfModeVAdCodeWithNb`,
`TcSoundOpsBCast InBound8`, and `bvSolveVerifiedBin` `ModuleOk`! -/
theorem sfUnivModeV_withNb_allClosed_and_tcOps_of_gEnvIndState
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    {Γext Γcb : Env} {Ψ : RoState → CodeSpecEnv} {Ψtc : CodeSpecEnv}
    {rt pool st envPtr opsRaw : BitVec 64}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (W : SfUnivModeVNonIndWiring L1Mod L2PlainMod L2Mod semL2Plain semL2 ro Γext Γcb Ψ Ψtc
      rt pool envPtr StInitMem)
    {pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw : BitVec 64}
    (hAd : SfAdOpsRoMatch ro pChk pES pIP pDE pAI)
    {decl : LkDecl} (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv}
    {v : Nat → Nat} {okV : List LkName → Prop} {okVal : List Nat → Prop}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    (hEx : sfUnivTc7ExtraInv budSub bud (fun _ _ _ _ _ _ => False) lkenv env)
    (hvPos : ∀ i, 1 ≤ v i)
    (hnm : NoMultiFieldStruct lkenv) (hNZI : NoZeroIndexOneCtor lkenv)
    (hnoEta : ∀ nm iv, lkenv.find? nm = some (.inductInfo iv) → iv.hasEta = false)
    (cfg : SfUnifiedTcCfg InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv v okV)
    (hMeta : SfUnifiedCicMeta InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hCb : SfCtxWfCbBridgeH InBound8 bud env (fun _ _ _ _ _ _ => False) okVal ro (Ψ ro) Γcb
      rt pool st envPtr opsRaw
      (sfCallbackAddrsOfRo pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw)
      H0 Roots ExtFrame KeepMeta lkenv (lkDeclLevelParams decl) (lkDeclPinOn decl)) :
    let addrs := sfCallbackAddrsOfRo pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw
    let Ψ3b := sf3bAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro
    let ΨmvAll := sfModeVAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2
      [bvSolveVerifiedBin] ro
    CrMetaBaseWfB InBound8 bud env v ∧
    SfCtxWfTcMetaBundleB InBound8 bud env lkenv v ∧
    SfStrictModeVAllClosedBundle ro cfg ΨmvAll ∧
    Env.le (sfMasterTcIndCbClosedEnv ro Ψtc)
      (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro) ∧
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
    ((∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_check"
        [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
        ΨmvAll addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_ensure_sort"
        [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
        ΨmvAll addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_is_prop"
        [i64, i64, i32, i64, i64] [i32] xs m Q X →
        ΨmvAll addrs.isPropFn [i64, i64, i32, i64, i64] [i32] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_is_def_eq"
        [i64, i64, i32, i64, i64, i64] [i32] xs m Q X →
        ΨmvAll addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32] xs m Q X)) ∧
    TcSoundOpsBCast InBound8 bud env (fun _ _ _ _ _ _ => False) okVal
      (sfOpsLkHeapDenFramedWf rt addrs opsRaw H0 Roots ExtFrame KeepMeta env lkenv
        (lkDeclLevelParams decl) (lkDeclPinOn decl))
      addrs (Ψ ro) lkenv envPtr ∧
    (∀ (body : Func qbe3Sig [i64]),
      (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
          Func.wp Γ body xs m Q X) := by
  obtain ⟨⟨Msem, hS7⟩, hG⟩ := hEx
  obtain ⟨Ψmv, hLeMv, hAccel⟩ := W.modeVAccel decl cfg hNotInd hMeta
  have hMvBv := sfStrict_modeV_bvSolveCb8_to_sfModeVAdCodeWithNb deps ro W.hCoreVm cfg hMeta hLeMv
    hAccel
  have h4b := sf3bAdCode_has_all4_ad_of_master deps true ro Ψtc W.hL2 W.hL2Asm
    (ctxRaw := ctxRaw) (pW := pW) (pI := pI) (pC := pC) (pS := pS) (pT := pT) (pD := pD)
    (indCtxRaw := indCtxRaw) hAd
  have hLeAll := sf3bAdCode_le_sfModeVAdCodeWithNb deps [bvSolveVerifiedBin] ro
  have hCr := gEnvIndState_to_crMetaBaseWfB hG hvPos
  have hMetaB := sfMetaIndState7_to_ctxWfTcMetaB_of_crMetaBaseWfB hS7 hvPos
    (hG.to_gEnvModel hvPos) hG.syn_inv hnm hNZI hnoEta
    (fun _ hv0 => gEnvIndState_to_crMetaBaseWfB hG hv0)
  exact ⟨hCr, hMetaB, hMvBv.1,
    sfMasterTcIndCbClosedEnv_le_sfCanonΓWithNb deps [bvSolveVerifiedBin] ro Ψtc W.hL2 W.hL2Asm,
    sf3bAdCodeWithNb_has_all4_ad_of_master deps [bvSolveVerifiedBin] ro Ψtc W.hL2 W.hL2Asm
      (ctxRaw := ctxRaw) (pW := pW) (pI := pI) (pC := pC) (pS := pS) (pT := pT) (pD := pD)
      (indCtxRaw := indCtxRaw) hAd,
    ⟨fun xs m Q X h => hLeAll _ _ _ xs m Q X (h4b.1 xs m Q X h),
     fun xs m Q X h => hLeAll _ _ _ xs m Q X (h4b.2.1 xs m Q X h),
     fun xs m Q X h => hLeAll _ _ _ xs m Q X (h4b.2.2.1 xs m Q X h),
     fun xs m Q X h => hLeAll _ _ _ xs m Q X (h4b.2.2.2 xs m Q X h)⟩,
    sfTcSnap_tcSoundOpsBCast_of_state7 hS7 hCb,
    hMvBv.2⟩

/-- **Universal Standard-Core Compiled Mode-V `WithNb` Non-Inductive Provider
(`sfAddDeclStepProviderUnivStd_nonInd_modeV_withNb`):**
closes ALL 5 non-inductive declaration kinds (`axiom`, `defn`, `thm`, `opaque`, `quot` — with ZERO
semantic obligations for `quot`!) directly at headroom-7 `(budSub, bud)` via
`addDeclStep_nonInd_castB7_sound`! -/
theorem sfAddDeclStepProviderUnivStd_nonInd_modeV_withNb
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {Γext Γcb : Env} {Ψ : RoState → CodeSpecEnv} {Ψtc : CodeSpecEnv}
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {rt pool envPtr : BitVec 64}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (W : SfUnivModeVNonIndWiring L1Mod L2PlainMod L2Mod semL2Plain semL2 ro Γext Γcb Ψ Ψtc
      rt pool envPtr StInitMem)
    (hSem : SfUnivNonIndSemStep)
    {decl : LkDecl} (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) :
    SfAddDeclStepProviderUnivStd sfUnivTc7ExtraInv Γext Ψ ro rt pool envPtr StInitMem
      sfScratchPad (sfScratchOwn rt) decl := by
  intro budSub bud oc lkenv env H0 st hooks ctxRaw opsRaw declPtr pChk pES pIP pDE pAI
    Roots RoFrame F0 kept m3 hRo hInv _ hPol hDecl hRoot hOwn3 ExtFrame _ hm3
  obtain ⟨addrs, h0, h1, h2, h3, h4, h5, hCbAll⟩ :=
    W.cbBridge decl pChk pES pIP pDE pAI ctxRaw hNotInd hRo
  obtain ⟨⟨Msem, hS7⟩, hG⟩ := hInv.2.2.2.2.2.2
  obtain ⟨okVal7, hLvlB7, hCb7⟩ :=
    hCbAll bud oc lkenv env H0 st opsRaw Roots ExtFrame kept
      (sfMetaIndState7_to_castMeta hS7) hInv.2.2.1
  let denWf := sfOpsLkHeapDenFramedWf rt addrs opsRaw H0 Roots ExtFrame
    (SfScratchOwned (sfScratchOwn rt) kept) env lkenv (lkDeclLevelParams decl) (lkDeclPinOn decl)
  have hTc7 : TcSoundOpsBCast InBound8 bud env oc okVal7 denWf addrs (Ψ ro) lkenv envPtr :=
    sfTcSnap_tcSoundOpsBCast_of_state7 hS7 hCb7
  obtain ⟨hOpsAl, ⟨Fwf, hSepWf⟩, hPin3⟩ :=
    W.envWf3aStd decl lkenv H0 st hooks ctxRaw opsRaw pChk pES pIP pDE pAI RoFrame F0 m3
      hNotInd (by dsimp only [lkConcreteHeapDen] at hm3; exact hm3)
  have hEnv3 :=
    sfTcSnap_mkNonIndEnvWf (Roots := Roots) h0 h1 h2 h3 h4 h5 hOwn3 hSepWf hPin3
  have hPay7 := sfTcSnap_mkNonIndPayCastB (budSubC := budSub) (Γext := Γext) (Ψ := Ψ) (ro := ro)
    (pool := pool) (env := env) W.ext3a (W.kmF ExtFrame kept) hOpsAl hDecl hRoot hNotInd hEnv3
  refine ⟨denWf, addrs, h0, h1, h2, h3, h4, h5, hEnv3, ?_, ⟨okVal7, hLvlB7, hTc7⟩, ?_⟩
  · intro lkenv' m' hDen'
    obtain ⟨H', _, F2', hLe', hOwn', hCore'⟩ := sfOpsDenEnvFramedWf_to_liveEnvCore hDen'
    exact ⟨H', F2', hLe', hOwn', hCore'.2.2.2⟩
  · intro Q hPre
    exact addDeclStep_nonInd_castB7_sound hΨm hcs hS7 hG hInv.2.2.1 hPol.1 hNotInd hLvlB7 hTc7
      hPay7 hSem hEnv3 hPre

/-! ## 2. Clean `.inductDecl` Interfaces (`SfIndCoreEntry7Bundle` / `SfNestedInner7` +
`SfIndLoopOkObligs8`) -/

/-- **Universal Standard-Core `.inductDecl` Bridge (`SfUnivIndBridgeStd`):**
supplies standard-core `SfAddDeclStepProviderUnivStd sfUnivTc7ExtraInv` for every `.inductDecl`. -/
structure SfUnivIndBridgeStd
    (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState) (rt pool envPtr : BitVec 64)
    (StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop) : Prop where
  ind_prov : ∀ lpsI np tys isU,
    SfAddDeclStepProviderUnivStd sfUnivTc7ExtraInv Γext Ψ ro rt pool envPtr StInitMem
      sfScratchPad (sfScratchOwn rt) (.inductDecl lpsI np tys isU)

/-- Builds `SfUnivIndBridgeStd` from `MR 96`'s `SfIndCoreWiringExt sfUnivGEnvIndInv7` +
`hDelSep`. -/
theorem sfUnivIndBridgeStd_of_indCoreWiring
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {rt pool envPtr : BitVec 64}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hIndCore : ∀ lpsI np tys isU,
      SfIndCoreWiringExt sfUnivGEnvIndInv7 Γext Ψ ro rt pool envPtr lpsI np tys isU)
    (hDelSep : ∀ (H0 : LkHeapMap) (P : Mem 64 → Prop) (m3 : Mem 64),
      (LkLiveHeapInvCore rt H0 ⋆ P) m3 → ∃ F0', (LkLiveHeapExtCore rt H0 ⋆ P ⋆ F0') m3) :
    SfUnivIndBridgeStd Γext Ψ ro rt pool envPtr StInitMem :=
  ⟨fun lpsI np tys isU =>
    sfAddDeclStepProviderUnivStd_of_ext
      (sfAddDeclStepProviderPrefixExt_of_induct_addIndCore (PrefixInv := fun _ => sfUnivTc7ExtraInv)
        (StInitMem := StInitMem) hΨm hcs (fun h => h) (fun h1 h2 => ⟨h1, h2⟩)
        (hIndCore lpsI np tys isU))
      hDelSep⟩

/-- **`.inductDecl` Wiring via `SfIndCoreEntry7Bundle` (`SfUnivIndEntry7Wiring`):**
parameterized directly over `MR 99`'s `SfIndCoreEntry7Bundle` (`SfNestedInner7` +
`SfIndCoreStagesInner7`), `SfIndLoop7StepOracle7 sfUnivGEnvIndInv7`, `lk_sf_ad_add_inductive`, and
`hDelSep`. -/
structure SfUnivIndEntry7Wiring
    (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState) (rt pool envPtr : BitVec 64) :
    Prop where
  hDelSep : ∀ (H0 : LkHeapMap) (P : Mem 64 → Prop) (m3 : Mem 64),
    (LkLiveHeapInvCore rt H0 ⋆ P) m3 → ∃ F0', (LkLiveHeapExtCore rt H0 ⋆ P ⋆ F0') m3
  indAddrs : ∀ (lpsI : List LkName) (np : Nat) (tys : List LkInductiveType) (isU : Bool)
    (pChk pES pIP pDE pAI ctxRaw : BitVec 64),
    SfAdOpsRoMatch ro pChk pES pIP pDE pAI →
    ∃ addrs : LkTcCallbackAddrs,
      addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw ∧
      ∀ (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv : LkEnv) (env : Spec.VEnv) (Msem : VName → List Nat → boundedHierarchy8.Val)
        (H0 : LkHeapMap) (opsRaw declPtr : BitVec 64) (Roots : BitVec 64 → Prop)
        (ExtFrame : Mem 64 → Prop) (kept : List (BitVec 64 × BitVec 64)),
        SfLoop7State sfUnivGEnvIndInv7 budSub bud oc lkenv env Msem →
        let denInd := sfOpsLkHeapDenFramed (lkConcreteHeapDenExt rt) addrs opsRaw H0 Roots
          ExtFrame (SfScratchOwned (sfScratchOwn rt) kept) env lkenv lpsI
        (∃ okVal, LkDeclLevelsBound InBound8 bud env okVal (.inductDecl lpsI np tys isU) ∧
          TcSoundOpsBCast InBound8 bud env oc okVal denInd addrs (Ψ ro) lkenv envPtr) ∧
        (∀ {m0 : Mem 64} {Q0 : Post [i32]},
          Ψ ro addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
            (addrs.tcCtx, rt, pool, envPtr, declPtr, opsRaw + 48#64, ()) m0 Q0
            (fun _ _ _ _ => False) ↔
          lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
            (lkSfAdAddInductiveRunSpec ro sfTcStateDestroyGenSpec c0MheapFreeSpec
              (lkAddDeclIndFull_addIndSpec Γext Ψ ro))
            (addrs.tcCtx, rt, pool, envPtr, declPtr, opsRaw + 48#64, ()) m0 Q0
            (fun _ _ _ _ => False)) ∧
        (∀ (stRaw' ctxRaw' opsRaw' pW pI pC pS pT pD : BitVec 64),
          SfIndOpsRoMatch ro pW pI pC pS pT pD →
          let denH := sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsRaw H0 Roots
            (fun H => SfIndScratchFrameH sfTcStateLiveMemH sfScratchPad rt pool envPtr stRaw'
              ctxRaw' opsRaw' pW pI pC pS pT pD H ⋆ ExtFrame)
            (fun H mx => sfTcStateLivePrivOwn rt H stRaw' mx ∧
              SfScratchOwned (sfScratchOwn rt)
                ((56#64, opsRaw') :: (40#64, ctxRaw') :: (216#64, stRaw') :: kept) mx)
            env lkenv lpsI
          SfIndCoreEntry7Bundle budSub Γext Ψ ro denH (SfIndDeclAt rt lpsI np tys) env lkenv
            rt pool envPtr declPtr opsRaw' lpsI np tys) ∧
        SfIndLoop7StepOracle7 sfUnivGEnvIndInv7 budSub bud env oc lkenv lpsI np tys

/-- Constructs `SfUnivIndBridgeStd` directly from `SfUnivIndEntry7Wiring`
(`SfIndCoreEntry7Bundle`). -/
theorem sfUnivIndBridgeStd_of_entry7Bundle
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {rt pool envPtr : BitVec 64}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hE7 : SfUnivIndEntry7Wiring Γext Ψ ro rt pool envPtr) :
    SfUnivIndBridgeStd Γext Ψ ro rt pool envPtr StInitMem := by
  refine sfUnivIndBridgeStd_of_indCoreWiring hΨm hcs (fun lpsI np tys isU => ⟨?_⟩) hE7.hDelSep
  intro pChk pES pIP pDE pAI ctxRaw hRo
  obtain ⟨addrs, h0, h1, h2, h3, h4, h5, hRest⟩ :=
    hE7.indAddrs lpsI np tys isU pChk pES pIP pDE pAI ctxRaw hRo
  refine ⟨addrs, h0, h1, h2, h3, h4, h5, fun budSub bud oc lkenv env Msem H0 opsRaw declPtr
      Roots ExtFrame kept hSt => ?_⟩
  obtain ⟨hTc, hPsi, hB, hOr⟩ :=
    hRest budSub bud oc lkenv env Msem H0 opsRaw declPtr Roots ExtFrame kept hSt
  refine ⟨hTc, hPsi, fun stRaw' ctxRaw' opsRaw' pW pI pC pS pT pD hIndRo => ?_, hOr⟩
  let b := hB stRaw' ctxRaw' opsRaw' pW pI pC pS pT pD hIndRo
  exact ⟨_, _, _, lkIndPhase1NestedWrapFaithful_compiled b.nested,
    sfIndCoreEntryFaithful_compiled b.stages⟩

/-- **`.inductDecl` Wiring via `SfNestedInner7` + `SfIndNonLoopStages6` + `SfIndLoopOkObligs8`
(`SfUnivIndLoops8Wiring`):**
parameterized directly over the exact interfaces being closed by `nested-tail-close`
(`SfNestedInner7` / `sfNestedInner7_compiled`) and `ind-loops-sem-early`/`late`
(`SfIndNonLoopStages6` + `SfIndLoopOkObligs8` via `sfIndCoreStagesInner7_of_loops8`)! -/
structure SfUnivIndLoops8Wiring
    (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState) (rt pool envPtr : BitVec 64) :
    Prop where
  hDelSep : ∀ (H0 : LkHeapMap) (P : Mem 64 → Prop) (m3 : Mem 64),
    (LkLiveHeapInvCore rt H0 ⋆ P) m3 → ∃ F0', (LkLiveHeapExtCore rt H0 ⋆ P ⋆ F0') m3
  indAddrs : ∀ (lpsI : List LkName) (np : Nat) (tys : List LkInductiveType) (isU : Bool)
    (pChk pES pIP pDE pAI ctxRaw : BitVec 64),
    SfAdOpsRoMatch ro pChk pES pIP pDE pAI →
    ∃ addrs : LkTcCallbackAddrs,
      addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw ∧
      ∀ (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv : LkEnv) (env : Spec.VEnv) (Msem : VName → List Nat → boundedHierarchy8.Val)
        (H0 : LkHeapMap) (opsRaw declPtr : BitVec 64) (Roots : BitVec 64 → Prop)
        (ExtFrame : Mem 64 → Prop) (kept : List (BitVec 64 × BitVec 64)),
        SfLoop7State sfUnivGEnvIndInv7 budSub bud oc lkenv env Msem →
        let denInd := sfOpsLkHeapDenFramed (lkConcreteHeapDenExt rt) addrs opsRaw H0 Roots
          ExtFrame (SfScratchOwned (sfScratchOwn rt) kept) env lkenv lpsI
        (∃ okVal, LkDeclLevelsBound InBound8 bud env okVal (.inductDecl lpsI np tys isU) ∧
          TcSoundOpsBCast InBound8 bud env oc okVal denInd addrs (Ψ ro) lkenv envPtr) ∧
        (∀ {m0 : Mem 64} {Q0 : Post [i32]},
          Ψ ro addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
            (addrs.tcCtx, rt, pool, envPtr, declPtr, opsRaw + 48#64, ()) m0 Q0
            (fun _ _ _ _ => False) ↔
          lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
            (lkSfAdAddInductiveRunSpec ro sfTcStateDestroyGenSpec c0MheapFreeSpec
              (lkAddDeclIndFull_addIndSpec Γext Ψ ro))
            (addrs.tcCtx, rt, pool, envPtr, declPtr, opsRaw + 48#64, ()) m0 Q0
            (fun _ _ _ _ => False)) ∧
        (∀ (stRaw' ctxRaw' opsRaw' pW pI pC pS pT pD : BitVec 64),
          SfIndOpsRoMatch ro pW pI pC pS pT pD →
          let denH := sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsRaw H0 Roots
            (fun H => SfIndScratchFrameH sfTcStateLiveMemH sfScratchPad rt pool envPtr stRaw'
              ctxRaw' opsRaw' pW pI pC pS pT pD H ⋆ ExtFrame)
            (fun H mx => sfTcStateLivePrivOwn rt H stRaw' mx ∧
              SfScratchOwned (sfScratchOwn rt)
                ((56#64, opsRaw') :: (40#64, ctxRaw') :: (216#64, stRaw') :: kept) mx)
            env lkenv lpsI
          SfNestedInner7 Γext Ψ ro denH (SfIndDeclAt rt lpsI np tys) rt pool envPtr declPtr
            opsRaw' lkenv tys ∧
          (∀ {stWrap decl' : BitVec 64} {m : Mem 64} {Q : Post [i64]},
            denH.denEnv m envPtr lkenv → SfIndDeclAt rt lpsI np tys m decl' →
            SfOwnedIndDecl denH rt envPtr stWrap decl' m →
            lkIndStateNewSpec (lkIndPreK 13 Γext Ψ ro)
              (rt, pool, envPtr, decl', 0#64, opsRaw', ()) m Q (fun _ _ _ _ => False) →
            lkIndStateNewSpec (lkIndPreK 13 Γext Ψ ro)
              (rt, pool, envPtr, decl', 0#64, opsRaw', ()) m
              (fun (self, ()) m' => Q (self, ()) m' ∧
                (self ≠ 0#64 →
                  ∃ StInv : Fin 14 → Mem 64 → Prop,
                    StInv 0 m' ∧
                    SfIndNonLoopStages6 budSub Γext Ψ ro denH (SfIndDeclAt rt lpsI np tys)
                      (SfOwnedIndDecl denH rt envPtr) env lkenv rt pool envPtr opsRaw' lpsI np tys
                      stWrap decl' self StInv ∧
                    SfIndLoopOkObligs8 Γext Ψ ro rt self StInv))
              (fun _ _ _ _ => False))) ∧
        SfIndLoop7StepOracle7 sfUnivGEnvIndInv7 budSub bud env oc lkenv lpsI np tys

/-- Upgrades `SfUnivIndLoops8Wiring` (`SfNestedInner7` + `SfIndNonLoopStages6` +
`SfIndLoopOkObligs8`) directly into `SfUnivIndEntry7Wiring` via
`sfIndCoreStagesInner7_of_loops8`. -/
theorem sfUnivIndEntry7Wiring_of_loops8
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} (hΨm : CodeSpecMono (Ψ ro))
    {rt pool envPtr : BitVec 64}
    (hL8 : SfUnivIndLoops8Wiring Γext Ψ ro rt pool envPtr) :
    SfUnivIndEntry7Wiring Γext Ψ ro rt pool envPtr where
  hDelSep := hL8.hDelSep
  indAddrs := fun lpsI np tys isU pChk pES pIP pDE pAI ctxRaw hRo => by
    obtain ⟨addrs, h0, h1, h2, h3, h4, h5, hRest⟩ :=
      hL8.indAddrs lpsI np tys isU pChk pES pIP pDE pAI ctxRaw hRo
    refine ⟨addrs, h0, h1, h2, h3, h4, h5, fun budSub bud oc lkenv env Msem H0 opsRaw declPtr
        Roots ExtFrame kept hSt => ?_⟩
    obtain ⟨hTc, hPsi, hNL8, hOr⟩ :=
      hRest budSub bud oc lkenv env Msem H0 opsRaw declPtr Roots ExtFrame kept hSt
    refine ⟨hTc, hPsi, fun stRaw' ctxRaw' opsRaw' pW pI pC pS pT pD hIndRo => ?_, hOr⟩
    obtain ⟨hNest, hSn⟩ := hNL8 stRaw' ctxRaw' opsRaw' pW pI pC pS pT pD hIndRo
    exact ⟨hNest, sfIndCoreStagesInner7_of_loops8 hΨm hSn⟩

/-- Constructs `SfUnivIndBridgeStd` directly from `SfUnivIndLoops8Wiring`
(`SfNestedInner7` + `SfIndNonLoopStages6` + `SfIndLoopOkObligs8`)! -/
theorem sfUnivIndBridgeStd_of_nestedAndLoops8
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {rt pool envPtr : BitVec 64}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hL8 : SfUnivIndLoops8Wiring Γext Ψ ro rt pool envPtr) :
    SfUnivIndBridgeStd Γext Ψ ro rt pool envPtr StInitMem :=
  sfUnivIndBridgeStd_of_entry7Bundle hΨm hcs (sfUnivIndEntry7Wiring_of_loops8 (hΨm ro) hL8)

/-! ## 3. Headline Universal Arbitrary-File `SfLoopStepSoundCastB7Step` Builders -/

/-- **HEADLINE UNIVERSAL ARBITRARY-FILE STEP-SOUNDNESS BUILDER
(`sfLoopStepSoundCastB7Step_univ_of_indAndWire`):**
discharges `UnivLoopCastB7Base.SfLoopStepSoundCastB7Step LkAxiomIsCanonStd3 sfUnivTc7ExtraInv`
across ALL `6/6` `SfSupportedDecl` kinds (`axiom`, `defn`, `thm`, `opaque`, `quot`, `inductDecl`)
for ANY arbitrary valid single-file input `bs`, parameterized cleanly over:
- `W : SfUnivModeVNonIndWiring` (Track 3 `SF-E6-ModeVNonIndWire`),
- `hSem : SfUnivNonIndSemStep` (minimal non-inductive semantic obligations; `0` for `quotDecl`!),
- `hInd : SfUnivIndBridgeStd` (built from `SfIndCoreEntry7Bundle` or `SfNestedInner7` +
  `SfIndLoopOkObligs8` via `sfUnivIndBridgeStd_of_entry7Bundle` /
  `sfUnivIndBridgeStd_of_nestedAndLoops8`)! -/
theorem sfLoopStepSoundCastB7Step_univ_of_indAndWire
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {Γext Γcb : Env} {Ψ : RoState → CodeSpecEnv} {Ψtc : CodeSpecEnv}
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {slabPtr hooks envRaw stRaw declsPtr : BitVec 64}
    (W : SfUnivModeVNonIndWiring L1Mod L2PlainMod L2Mod semL2Plain semL2 ro Γext Γcb Ψ Ψtc
      slabPtr 0#64 envRaw sfTcStateInitMem)
    (hSem : SfUnivNonIndSemStep)
    (hInd : SfUnivIndBridgeStd Γext Ψ ro slabPtr 0#64 envRaw sfTcStateInitMem) :
    UnivLoopCastB7Base.SfLoopStepSoundCastB7Step LkAxiomIsCanonStd3 sfUnivTc7ExtraInv
      sfTcStateInitMem (sfScratchPad 216#64 stRaw)
      (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)])
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullEntrySpec Γext Ψ ro))
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullBodySpec Γext Ψ ro))
      slabPtr 0#64 stRaw envRaw declsPtr hooks :=
  sfLoopStepSoundCastB7Step_of_univProviders_std
    (fun h => sfTcStateInitMem_header h)
    (fun bp hbp => by simp only [List.mem_singleton] at hbp; exact Or.inl (by rw [hbp]))
    (fun lpsI np tys isU => hInd.ind_prov lpsI np tys isU)
    (fun _ _ hNotInd => sfAddDeclStepProviderUnivStd_nonInd_modeV_withNb hΨm hcs W hSem hNotInd)

/-- Spec-weakened universal builder (`sfLoopStepSoundCastB7Step_univ_weaken_of_indAndWire`) lifting
`sfLoopStepSoundCastB7Step_univ_of_indAndWire` directly onto ANY caller `(S_declIn, S_declOut)`
(plugging directly into `MR 94`'s `LkSfTc7StepLeaf S_declIn S_declOut`!). -/
theorem sfLoopStepSoundCastB7Step_univ_weaken_of_indAndWire
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {Γext Γcb : Env} {Ψ : RoState → CodeSpecEnv} {Ψtc : CodeSpecEnv}
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hIn : ∀ xs m Q, S_declIn xs m Q (fun _ _ _ _ => False) →
      lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullEntrySpec Γext Ψ ro) xs m Q (fun _ _ _ _ => False))
    (hOut : ∀ xs m Q,
      lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullBodySpec Γext Ψ ro) xs m Q (fun _ _ _ _ => False) →
      S_declOut xs m Q (fun _ _ _ _ => False))
    {slabPtr hooks envRaw stRaw declsPtr : BitVec 64}
    (W : SfUnivModeVNonIndWiring L1Mod L2PlainMod L2Mod semL2Plain semL2 ro Γext Γcb Ψ Ψtc
      slabPtr 0#64 envRaw sfTcStateInitMem)
    (hSem : SfUnivNonIndSemStep)
    (hInd : SfUnivIndBridgeStd Γext Ψ ro slabPtr 0#64 envRaw sfTcStateInitMem) :
    UnivLoopCastB7Base.SfLoopStepSoundCastB7Step LkAxiomIsCanonStd3 sfUnivTc7ExtraInv
      sfTcStateInitMem (sfScratchPad 216#64 stRaw)
      (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)])
      S_declIn S_declOut slabPtr 0#64 stRaw envRaw declsPtr hooks :=
  sfLoopStepSoundCastB7Step_weaken hIn hOut
    (sfLoopStepSoundCastB7Step_univ_of_indAndWire hΨm hcs W hSem hInd)

/-- 1-call convenience capstone (`sfLoopStepSoundCastB7Step_univ_of_nestedLoops8_and_wire`) wiring
`SfUnivModeVNonIndWiring` + `SfUnivNonIndSemStep` + `SfUnivIndLoops8Wiring` (`SfNestedInner7` +
`SfIndNonLoopStages6` + `SfIndLoopOkObligs8`) directly into `SfLoopStepSoundCastB7Step`! -/
theorem sfLoopStepSoundCastB7Step_univ_of_nestedLoops8_and_wire
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {Γext Γcb : Env} {Ψ : RoState → CodeSpecEnv} {Ψtc : CodeSpecEnv}
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {slabPtr hooks envRaw stRaw declsPtr : BitVec 64}
    (W : SfUnivModeVNonIndWiring L1Mod L2PlainMod L2Mod semL2Plain semL2 ro Γext Γcb Ψ Ψtc
      slabPtr 0#64 envRaw sfTcStateInitMem)
    (hSem : SfUnivNonIndSemStep)
    (hL8 : SfUnivIndLoops8Wiring Γext Ψ ro slabPtr 0#64 envRaw) :
    UnivLoopCastB7Base.SfLoopStepSoundCastB7Step LkAxiomIsCanonStd3 sfUnivTc7ExtraInv
      sfTcStateInitMem (sfScratchPad 216#64 stRaw)
      (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)])
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullEntrySpec Γext Ψ ro))
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullBodySpec Γext Ψ ro))
      slabPtr 0#64 stRaw envRaw declsPtr hooks :=
  sfLoopStepSoundCastB7Step_univ_of_indAndWire hΨm hcs W hSem
    (sfUnivIndBridgeStd_of_nestedAndLoops8 hΨm hcs hL8)

end

/-! ## 4. Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 SfUnivModeVNonIndWiring
#assert_std3 sfUnivModeV_withNb_allClosed_and_tcOps_of_gEnvIndState
#assert_std3 sfAddDeclStepProviderUnivStd_nonInd_modeV_withNb
#assert_std3 SfUnivIndBridgeStd
#assert_std3 sfUnivIndBridgeStd_of_indCoreWiring
#assert_std3 SfUnivIndEntry7Wiring
#assert_std3 sfUnivIndBridgeStd_of_entry7Bundle
#assert_std3 SfUnivIndLoops8Wiring
#assert_std3 sfUnivIndEntry7Wiring_of_loops8
#assert_std3 sfUnivIndBridgeStd_of_nestedAndLoops8
#assert_std3 sfLoopStepSoundCastB7Step_univ_of_indAndWire
#assert_std3 sfLoopStepSoundCastB7Step_univ_weaken_of_indAndWire
#assert_std3 sfLoopStepSoundCastB7Step_univ_of_nestedLoops8_and_wire

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTc7StepLeafTop
