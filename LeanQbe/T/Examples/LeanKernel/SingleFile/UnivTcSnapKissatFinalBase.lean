/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictUnfold
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Base
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolyInstStrictTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfMetaBTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Top
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCrMetaBBridgeTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileDeclLoop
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
# Wave-E6 Final Bucket-2 Convergence Base (`SingleFile/UnivTcSnapKissatFinalBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) final Bucket-2 convergence
base closing freeing-safe `SfAddDeclStepProviderCastB7Ext` and `#86` `SfLoopStepSoundCastB7Step`
directly from merged stacks `#67`, `#69`, `#71`, `#72`, `#73`, `#75`, `#77`, `#78`, `#82`, `#86`,
`#89`, and `#90`:

1. **Freeing-Safe `SfEnvLiveCore → SfLiveEnvCore (lkConcreteHeapDenExt rt)` & Direct Headroom-7
   `AddIndCore` Wiring:**
   - `sfEnvLiveCore_to_liveHeapExt_env` & `sfOpsDenEnvFramedWf_to_liveEnvCoreExt` unpack
     `LkDelStackIdleMem` inside `SfEnvLiveCoreAt` directly into `LkLiveHeapExtCore rt H`.
   - `sfAddIndLoop7_induct_half_of_addIndCore` wires `#71`'s `LkIndPhase1NestedWrapFaithful` +
     `SfIndCoreEntryFaithful InBound7` directly into `#86`'s `addIndFaithfulB7_of_addIndCore` +
     `addDeclPayloadCastB7_of_induct_phase1_ext7` + `addDeclStep_induct_castB7_sound`.
2. **General-`oc` `TcSoundOpsBCast` & Unified Convergence Metatheory (`#67+#69+#72+#73+#75+#78+
   #82+#89`):**
   - `sfTcSnap_tcSoundOpsBCast_of_state7` & `sfTcSnap_cumCastB8_of_wfStd3CastB7` construct
     `TcSoundOpsBCast InBound8` on `SF-3a`'s real `sfOpsLkHeapDenFramedWf` for **ANY `oc`** (both
     `oc = False` AND live `ocKissat10 = ocKissat6 ≠ False`) directly from `SfCtxWfCbBridgeH`.
   - `SfTcFinalMetaPack` + `sfTcFinalMetaPack_of_bundleB`, `sfTcFinalMetaPack_of_structEta`, and
     `sfTcFinalMetaPack_of_state7_crMetaBaseWfB` unify `#69`, `#72`, `#73`, `#75`, `#78`, `#82`,
     `#89`, and `#67` (`0` `hStr2`, `0` unguarded-`Γ`, `0` `hSuccArgAll`).
3. **Closed `7/7`-Decl Freeing-Safe `#86` `SfAddDeclStepProviderCastB7Ext` &
   `SfLoopStepSoundCastB7Step`:**
   - **NO** opaque `provider : SfAddDeclStepProviderCastB` assumption and **NO** external
     `TcSoundOpsBCast` assumption for all `6/6` non-inductive declaration kinds!
   - `sfAddDeclStepProviderCastB7Ext_nonInd_of_tcEnvBridge`,
     `sfAddDeclStepProviderCastB7Ext_induct_of_addIndCore`,
     `sfAddDeclStepProviderCastB7Ext_all7_of_tcEnvBridge`, and
     `sfLoopStepSoundCastB7Step_ext_of_tcEnvBridge` close `#86`'s freeing-safe headroom-7
     loop step across ALL `7/7` `LkDecl` kinds.
4. **Direct `#90 TcEnvBridge` Zero-Stub Mode-V `WithNb` & `bs_kissat` Wiring:**
   - `sfTcFinalMetaPack_modeV_withNb_of_tcEnvBridge` plugs `SfTcSnap7Components` directly into
     `SfTcFinalMetaPack` at `sfModeVAdCodeWithNb ... [bvSolveVerifiedBin] ro` alongside `732`-fn
     `sfMasterTcIndCbClosedEnv → sfCanonΓWithNb`, `4/4` `lk_sf_ad_*`, compiled `AddIndFaithfulB`,
     and `bvSolveVerifiedBin` `ModuleOk`.
   - `sfTcSnap_all7_loopStep_withNb_tcEnvBridge` combines `7/7` freeing-safe
     `SfLoopStepSoundCastB7Step` with `sf3bAdCodeWithNb_has_all4_ad_of_master`,
     `sfInd6CbSoundOps_withNb_of_sfMaster_L2`, `sfUnivStepStreamPolicyOk_kissat_uncond`, and
     `sfKissat10_maxLevel_le7`.
-/

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcSnapKissatFinalBase

set_option autoImplicit false
set_option framecalc.check true

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.LinkRec
open LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec.Slab (allocCap)
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap (MultiHeapInv c0MheapMallocSpec c0MheapFreeSpec)
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec (LkHeapMap lkRtMetaMem lkHeapObjsMem
  lkDelStackMem)
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv (lkEnvFullMem lkEnvSlots)
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl (lk_env_add_decl)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert hiding envOr
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency (boundedHierarchy8)
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore (EnvSub)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp (lkSfCheckDeclHooksSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
  (lkSfAdAddInductiveSpec lkSfAdAddInductiveRunSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Dec (sfTcStateDestroyGenSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness (bs_kissat bs_kissat_decls)
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb (VerifiedNativeBin)
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp (nativeBinRcSpecCore)
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti (bvSolveVerifiedBin)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCanonAxiomsWpBase (LkAxiomIsCanonStd3)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpBase (sfUnivStepStreamPolicyOk)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
  (sfScratchPad sfScratchOwn lkTcStateInitExtSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt (sf3bAdCode)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpPlain
  (sfCanonΓWithNb sfCanonΓ3aPreWithNb)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase (AddDeclCoreExtCompat)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpInit
  (sfTcStateLiveMemH sfTcStateLivePrivOwn)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpOps (lkIndHeapExtFaithful_of_compiled)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileDeclLoop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled (envOr)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop (sfAssemblyFullEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeStruct
  (sfStrict_lift_masterCbClosed)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictUnfold
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase (NoMultiFieldStruct)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Bounds
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase (DefEqsSynInvB)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase (GEnvModel)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundRun
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolyInstStrictTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfMetaBBase
  (SfCtxWfStructEtaTcMetaBundleB SfStrictCtxWfMetaB43Discharged
   sfStrictCtxWf_metaB43_of_castMeta sfMetaIndState7_to_ctxWfTcMetaB_of_crMetaBaseWfB)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfMetaBTop
  (sfCtxWfMetaB_tcSoundOpsBCast_of_structEta)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Base
  (SfLoop7State SfIndLoop7StepOracle7 AddIndFaithfulB7)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Walk
  (addDeclPayloadCastB7_of_induct_phase1_ext7 addDeclStep_induct_castB7_sound)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Top
  (SfAddDeclStepProviderCastB7Ext sfLoopStepSoundCastB7Step_of_checkDeclHooks_ext
   trEnvCastB7_to_loopCastB7 addIndFaithfulB7_of_addIndCore)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCrMetaBBridgeTop
  (SfUnifiedCicMetaWfPos sfCrMetaB_tcSoundOpsBCast_of_bundleB)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeKissatPol
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeTop
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcSnapKissatFinalBase leaked arch imports: {arch.toList}"

private theorem budLE_trans {b1 b2 b3 : VBudget} (h12 : b1.LE b2) (h23 : b2.LE b3) :
    b1.LE b3 :=
  ⟨fun c us h => h23.1 c us (h12.1 c us h), fun df us h => h23.2 df us (h12.2 df us h)⟩

public section

/-! ## 1. Freeing-Safe `SfEnvLiveCore → SfLiveEnvCore (lkConcreteHeapDenExt rt)` & Headroom-7
`AddIndCore` Wiring -/

/-- Packs `SfEnvLiveCore` + `lkAddDeclTcOpsMem` + `ExtFrame` + `ExtraLivePinSafe` directly into
`SF-3a`'s `sfOpsDenEnvFramedWf`. -/
theorem sfTcSnap_mkNonIndEnvWf
    {rt envPtr opsRaw pChk pES pIP pDE pAI ctxRaw : BitVec 64}
    {addrs : LkTcCallbackAddrs} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrame KeepMeta Fwf : Mem 64 → Prop} {lkenv : LkEnv} {pinOn : Bool} {m3 : Mem 64}
    (h0 : addrs.checkFn = pChk) (h1 : addrs.ensureSortFn = pES) (h2 : addrs.isPropFn = pIP)
    (h3 : addrs.isDefEqFn = pDE) (h4 : addrs.addIndFn = pAI) (h5 : addrs.tcCtx = ctxRaw)
    (hKm : KeepMeta m3)
    (hSepWf : (SfEnvLiveCore rt H0 envPtr lkenv ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ ExtFrame ⋆ Fwf) m3)
    (hPin3 : pinOn = true → lkenv.quotInit = false →
      ∀ regs live rm R, rm.delCap < 2 ^ 64 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m3 →
        ExtraLivePinSafe rt H0 rm live m3) :
    sfOpsDenEnvFramedWf rt addrs opsRaw H0 Roots ExtFrame KeepMeta pinOn m3 envPtr lkenv := by
  have hsep1 : (SfEnvLiveCore rt H0 envPtr lkenv ⋆
      (lkAddDeclTcOpsMem opsRaw addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx 0#32 0#32 ⋆ ExtFrame ⋆ Fwf)) m3 := by
    rw [h0, h1, h2, h3, h4, h5]; fperm hSepWf
  obtain ⟨mS, mR, huS, hdS, ⟨es, cap, len, tomb, ver, upGen, qi, tl, slots, hS⟩, hR⟩ :=
    sep_iff.mp hsep1
  have hsep2 : (SfEnvLiveCoreAt rt H0 envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
      lkAddDeclTcOpsMem opsRaw addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx 0#32 0#32 ⋆ ExtFrame ⋆ Fwf) m3 := by
    have t := sep_iff.mpr ⟨mS, mR, huS, hdS, hS, hR⟩; fperm t
  exact ⟨H0, 0#32, 0#32, Fwf, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    LkHeapLeOn.refl _ H0, hKm, hsep2, hPin3⟩

/-- Builds `AddDeclPayloadCastB` for ALL `6/6` non-inductive `LkDecl` kinds directly from `SF-3a`
(`sfOpsDen_addDeclPayloadU`). -/
theorem sfTcSnap_mkNonIndPayCastB
    {budSubC : VBudget} {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {rt pool envPtr declPtr opsRaw : BitVec 64} {addrs : LkTcCallbackAddrs}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {decl : LkDecl} {m3 : Mem 64}
    (hExt : AddDeclCoreExtCompat Γext) (hKmF : KeepMetaOnFrame rt ExtFrame KeepMeta)
    (hOpsAl : opsRaw.toNat % 8 = 0) (hDecl : LiveDeclIn H0 declPtr decl) (hRoot : Roots declPtr)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    (hEnv3 : sfOpsDenEnvFramedWf rt addrs opsRaw H0 Roots ExtFrame KeepMeta
      (lkDeclPinOn decl) m3 envPtr lkenv) :
    AddDeclPayloadCastB budSubC Γext Ψ ro
      (sfOpsLkHeapDenFramedWf rt addrs opsRaw H0 Roots ExtFrame KeepMeta env lkenv
        (lkDeclLevelParams decl) (lkDeclPinOn decl))
      addrs env lkenv rt pool envPtr declPtr opsRaw decl m3 := by
  have hPayU := sfOpsDen_addDeclPayloadU (allowNested := false) (Γext := Γext) (Ψ := Ψ) (ro := ro)
    (pool := pool) (env := env) hExt hKmF hOpsAl hDecl hRoot hNotInd hEnv3
  cases decl with
  | inductDecl lps np tys isU => exact absurd rfl (hNotInd lps np tys isU)
  | axDecl _ | defnDecl _ | thmDecl _ | opaqueDecl _ | quotDecl | mutualDefnDecl _ => exact hPayU

/-- Unpacks `LkDelStackIdleMem` inside `SfEnvLiveCore` directly into freeing-safe
`SfLiveEnvCore (lkConcreteHeapDenExt rt)` (`LkLiveHeapExtCore rt H ⋆ lkEnvLiveMem H envPtr lkenv`),
preserving `rm.delStack` ownership without downgrading to `lkConcreteHeapDen rt`! -/
theorem sfEnvLiveCore_to_liveHeapExt_env {rt : BitVec 64} {H : LkHeapMap}
    {envPtr : BitVec 64} {lkenv : LkEnv} {m : Mem 64}
    (h : SfEnvLiveCore rt H envPtr lkenv m) :
    ∃ F' : Mem 64 → Prop,
      (SfLiveEnvCore (lkConcreteHeapDenExt rt) H envPtr lkenv ⋆ F') m := by
  obtain ⟨es, cap, len, tomb, ver, upGen, qi, tl, slots,
    regs, live, rm, addrsH, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0, hcne,
    hcnt, hpwf, hsnd, hcmp, hunu, hm1⟩ := h
  obtain ⟨mAD, mE, hu1, hd1, hAD, hEnvM⟩ := sep_iff.mp hm1
  obtain ⟨mA, mD, hu2, hd2, hA, hIdle⟩ := sep_iff.mp hAD
  obtain ⟨hDelLen, hDel0, hDelPos⟩ := hIdle
  have hExtMem : ∃ dsRest dsCapBytes,
      (rm.delCap = 0 → rm.delStack = 0#64 ∧ dsRest = [] ∧ dsCapBytes = 0) ∧
      (0 < rm.delCap → rm.delStack ≠ 0#64 ∧ dsRest.length = rm.delCap ∧
        rm.delCap * 8 ≤ dsCapBytes ∧ dsCapBytes ≤ 2 ^ 64 ∧ live rm.delStack = some dsCapBytes) ∧
      lkDelStackMem rm [] dsRest dsCapBytes mD := by
    by_cases hcap0 : rm.delCap = 0
    · obtain ⟨hstk0, hemp⟩ := hDel0 hcap0
      refine ⟨[], 0, fun _ => ⟨hstk0, rfl, rfl⟩, fun hlt => by omega, ?_⟩
      simpa [lkDelStackMem, hcap0] using hemp
    · have hpos : 0 < rm.delCap := Nat.pos_of_ne_zero hcap0
      obtain ⟨dsRest, dsCapBytes, hstkNe, hliveD, hleD, hcap264, hlenD, hmD⟩ := hDelPos hpos
      refine ⟨dsRest, dsCapBytes, fun h0 => absurd h0 hcap0,
        fun _ => ⟨hstkNe, hlenD, hleD, hcap264, hliveD⟩, ?_⟩
      simpa [lkDelStackMem, hcap0] using hmD
  obtain ⟨dsRest, dsCapBytes, hC0, hCPos, hDsM⟩ := hExtMem
  have hCore : (LkLiveHeapExtCore rt H ⋆
      (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
       (if cap = 0#64 then emp
        else lkEnvSlots es slots ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32))
               (allocCap (cap.toNat * 32) - cap.toNat * 32)))) m := by
    have t1 : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
        lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrsH) ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32)))) m := by
      have t0 := sep_iff.mpr ⟨mAD, mE, hu1, hd1, sep_iff.mpr ⟨mA, mD, hu2, hd2, hA, hDsM⟩, hEnvM⟩
      fperm t0
    exact sep_mono (P' := LkLiveHeapExtCore rt H)
      (fun _ hc => ⟨regs, live, rm, addrsH, dsRest, dsCapBytes, hnd, hdom, hwf,
        hDelLen, hC0, hCPos, hc⟩) t1
  have hEnvWf : (LkLiveHeapExtCore rt H ⋆ lkEnvLiveMemWf H envPtr lkenv) m :=
    sep_mono_r (fun _ hmE => ⟨hne, es, cap, len, tomb, ver, upGen, qi, tl, slots, hqi, htl, hsl,
      hc0, fun hcn => ⟨(hcne hcn).1, (hcne hcn).2.1, (hcne hcn).2.2.1, (hcne hcn).2.2.2.1,
        (hcne hcn).2.2.2.2.1⟩, hcnt, hpwf, hsnd, hcmp, hunu, hmE⟩) hCore
  obtain ⟨mC, mW, huW, hdW, hC, hW⟩ := sep_iff.mp hEnvWf
  obtain ⟨Ftail, hLive⟩ := lkEnvLiveMemWf_to_lkEnvLiveMem (by rwa [sep_emp] :
    (lkEnvLiveMemWf H envPtr lkenv ⋆ emp) mW)
  have hFinal : ((LkLiveHeapExtCore rt H ⋆ lkEnvLiveMem H envPtr lkenv) ⋆ Ftail) m := by
    have t := sep_iff.mpr ⟨mC, mW, huW, hdW, hC, hLive⟩; fperm t
  exact ⟨Ftail, by
    dsimp only [SfLiveEnvCore, lkConcreteHeapDenExt, lkConcreteHeapDen]; exact hFinal⟩

/-- Unpacks `sfOpsDenEnvFramedWf` directly into freeing-safe
`SfLiveEnvCore (lkConcreteHeapDenExt rt)` alongside `LkHeapLeOn`, `KeepMeta`, and
`region opsPtr 56 ⋆ ExtFrame ⋆ F'`. -/
theorem sfOpsDenEnvFramedWf_to_liveEnvCoreExt {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrame KeepMeta : Mem 64 → Prop} {pinOn : Bool} {lkenv : LkEnv} {m : Mem 64}
    (h : sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta pinOn m envPtr lkenv) :
    ∃ (H : LkHeapMap) (F' : Mem 64 → Prop),
      LkHeapLeOn (HeapReach H0 Roots) H0 H ∧
      KeepMeta m ∧
      (SfLiveEnvCore (lkConcreteHeapDenExt rt) H envPtr lkenv ⋆
        region opsPtr 56 ⋆ ExtFrame ⋆ F') m := by
  obtain ⟨H, F, _, hLe, hKm, _, _, hCore, _⟩ := sfOpsDenEnvFramedWf_to_liveEnvCore h
  obtain ⟨mS, mR, huS, hdS, hS, hR⟩ := sep_iff.mp (by fperm hCore :
    (SfEnvLiveCore rt H envPtr lkenv ⋆ (region opsPtr 56 ⋆ ExtFrame ⋆ F)) m)
  obtain ⟨Ftail, hExtS⟩ := sfEnvLiveCore_to_liveHeapExt_env hS
  have hOut : (SfLiveEnvCore (lkConcreteHeapDenExt rt) H envPtr lkenv ⋆
      region opsPtr 56 ⋆ ExtFrame ⋆ (Ftail ⋆ F)) m := by
    have t := sep_iff.mpr ⟨mS, mR, huS, hdS, hExtS, hR⟩; fperm t
  exact ⟨H, Ftail ⋆ F, hLe, hKm, hOut⟩

/-- **Direct Headroom-7 `.inductDecl` Half from `#71 AddIndCore`
(`sfAddIndLoop7_induct_half_of_addIndCore`):** snaps `#71`'s `LkIndPhase1NestedWrapFaithful` +
`SfIndCoreEntryFaithful InBound7` directly into `#86`'s `addIndFaithfulB7_of_addIndCore` +
`addDeclPayloadCastB7_of_induct_phase1_ext7` + `addDeclStep_induct_castB7_sound` (ZERO
`SfIndPhase1CompiledBridge7` wrapper, ZERO `TcSoundOpsBCast` needed on `.inductDecl`!). -/
theorem sfAddIndLoop7_induct_half_of_addIndCore
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {rt : BitVec 64} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {addrs : LkTcCallbackAddrs}
    {env : Spec.VEnv} {lkenv : LkEnv} {Msem : VName → List Nat → boundedHierarchy8.Val}
    {H H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)}
    {pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    {m : Mem 64} {Q : Post [i32]}
    (hKeptIn : ∀ bp ∈ kept, bp.2 = opsPtr ∨ ∀ mE, ExtFrame mE → bp.2 ∈ mE)
    (hState : SfLoop7State GEnvInv budSub bud oc lkenv env Msem)
    (hpol : Std3DeclPolicy env lkenv (.inductDecl lps np tys isU))
    (hinv : LkLiveHeapInv rt H m)
    (hEnv : sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
      (SfScratchOwned (sfScratchOwn rt) kept) m envPtr lkenv)
    (hdecl : LiveDeclIn H declPtr (.inductDecl lps np tys isU))
    (hdecl0 : isU = false → LiveDeclIn H0 declPtr (.inductDecl lps np tys false))
    (hRootDecl : Roots declPtr)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hPsiAddInd : ∀ {m0 : Mem 64} {Q0 : Post [i32]},
      Ψ ro addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
        (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) m0 Q0
        (fun _ _ _ _ => False) ↔
      lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
        (lkSfAdAddInductiveRunSpec ro sfTcStateDestroyGenSpec c0MheapFreeSpec
          (lkAddDeclIndFull_addIndSpec Γext Ψ ro))
        (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) m0 Q0
        (fun _ _ _ _ => False))
    (hCore7 : ∀ (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      let denH := sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots
        (fun H => SfIndScratchFrameH sfTcStateLiveMemH sfScratchPad rt pool envPtr stRaw ctxRaw
          opsRaw pW pI pC pS pT pD H ⋆ ExtFrame)
        (fun H mx => sfTcStateLivePrivOwn rt H stRaw mx ∧
          SfScratchOwned (sfScratchOwn rt)
            ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept) mx)
        env lkenv lps
      ∃ (NestedStateFor : BitVec 64 → Mem 64 → Prop)
        (OwnedDeclFor : BitVec 64 → BitVec 64 → Mem 64 → Prop)
        (IndStateFor : BitVec 64 → Mem 64 → Prop),
        LkIndPhase1NestedWrapFaithful (lkIndNestedPre23 Γext Ψ ro) denH
          (SfIndDeclAt rt lps np tys) NestedStateFor OwnedDeclFor
          rt pool envPtr declPtr opsRaw lkenv tys ∧
        SfIndCoreEntryFaithful InBound7 budSub Γext Ψ ro denH
          (SfIndDeclAt rt lps np tys) OwnedDeclFor IndStateFor
          env lkenv rt pool envPtr opsRaw lps np tys)
    (hOracle7 : SfIndLoop7StepOracle7 GEnvInv budSub bud env oc lkenv lps np tys)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
            (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop),
            sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
              (SfScratchOwned (sfScratchOwn rt) kept) m' envPtr lkenv' ∧
            UnivAddIndLoop7Base.DeclAddOutcomeCastB7 GEnvInv budSub bud lkenv env oc
              (.inductDecl lps np tys isU) budSub' bud' lkenv' env' oc'))
      (fun _ _ _ _ => False) := by
  have hHeap := lkIndHeapExtFaithful_of_compiled (lkAddDeclIndFull_addIndSpec_mono Γext Ψ ro)
    hPsiAddInd
  have hIndF7 : ∀ (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      AddIndFaithfulB7 budSub (lkAddDeclIndFull_addIndSpec Γext Ψ ro)
        (sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots
          (fun H => SfIndScratchFrameH sfTcStateLiveMemH sfScratchPad rt pool envPtr stRaw ctxRaw
            opsRaw pW pI pC pS pT pD H ⋆ ExtFrame)
          (fun H mx => sfTcStateLivePrivOwn rt H stRaw mx ∧
            SfScratchOwned (sfScratchOwn rt)
              ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept) mx)
          env lkenv lps)
        (SfIndDeclAt rt lps np tys)
        env lkenv rt pool envPtr declPtr opsRaw lps np tys := by
    intro stRaw ctxRaw opsRaw pW pI pC pS pT pD hRo
    obtain ⟨_, _, _, hWrap, hEntry⟩ := hCore7 stRaw ctxRaw opsRaw pW pI pC pS pT pD hRo
    exact addIndFaithfulB7_of_addIndCore hWrap hEntry
  have hPay7 := addDeclPayloadCastB7_of_induct_phase1_ext7 hKeptIn hinv hEnv hdecl hdecl0 hRootDecl
    hNonNest hHook hHeap hIndF7 hOracle7
  exact addDeclStep_induct_castB7_sound hΨm hcs hState hpol hPay7 hPre

/-! ## 2. General-`oc` `TcSoundOpsBCast` & Unified Convergence Metatheory
(`#67+#69+#72+#73+#75+#78+#82+#89`) -/

/-- **General-`oc` Direct `TcSoundOpsBCast InBound8` from `SfMetaIndState7`:**
works for **ANY `oc`** (both `oc = False` AND live 1-field-struct `ocKissat10 = ocKissat6 ≠ False`),
discharging all 4 `LkAddDeclTcOps` callbacks on `SF-3a`'s real `sfOpsLkHeapDenFramedWf` directly
from `SfCtxWfCbBridgeH` inside closed `725`-fn `sfMasterTcCbClosedEnv`! -/
theorem sfTcSnap_tcSoundOpsBCast_of_state7 {budSub bud env oc okVal ro Ψ Γcb rt pool st
    envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn Msem}
    (S : SfMetaIndState7 budSub bud env oc lkenv Msem)
    (hB : SfCtxWfCbBridgeH InBound8 bud env oc okVal ro Ψ Γcb rt pool st envPtr opsPtr addrs H0
      Roots ExtFrame KeepMeta lkenv lpsDecl pinOn) :
    TcSoundOpsBCast InBound8 bud env oc okVal
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
      addrs Ψ lkenv envPtr :=
  sfMaster_tcSoundOpsBCast_of_compiled S.hUses (sfMetaIndState7_to_castMeta S) hB

/-- **General-`oc` Cumulative `CastB8` `TrEnvCastB` + `TcCastMeta` + `EnvUsesOnlyDeclared`
Discharge Directly from ANY `WFStd3CastB7` + `TrEnvCastB7`:**
widens `(budSub, bud)` monotonically to `(budSubC, budC)` where BOTH `TrEnvCastB InBound8` AND
`TcCastMeta InBound8` hold simultaneously at the exact same `budC` (`0` Church-Rosser needed!)! -/
theorem sfTcSnap_cumCastB8_of_wfStd3CastB7 {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (hwf7 : WFStd3CastB7 budSub bud env oc)
    (htr7 : UnivLoopCastB7Base.TrEnvCastB7 budSub bud env oc lkenv) :
    ∃ budSubC budC : VBudget,
      budSub.LE budSubC ∧ bud.LE budC ∧
      WFStd3CastB InBound8 budSubC budC env oc ∧
      TrEnvCastB InBound8 budSubC budC env oc lkenv ∧
      EnvUsesOnlyDeclared env ∧
      TcCastMeta InBound8 budC env oc lkenv := by
  obtain ⟨budSub8, bud8, hSub8, hBud8, hwf8⟩ := wfStd3CastB7_to_wfStd3CastB8 hwf7
  obtain ⟨budSubC, budC, hC8, hD8, hDs8, hwfC, hmC⟩ :=
    tcCastMeta_of_wfStd3CastB ⟨Nat.zero_le 8, by decide, fun hle hb => Nat.le_trans hle hb⟩ hwf8
  obtain ⟨hSubCeq, _⟩ := hwfC.sub_le
  obtain ⟨hSub8eq, _⟩ := hwf8.sub_le
  have hSubLE8C : budSub8.LE budSubC :=
    ⟨fun c us h => by rw [hSubCeq]; rw [hSub8eq] at h; exact hC8 c us h, hDs8⟩
  have hBudLE8C : bud8.LE budC := ⟨hC8, hD8⟩
  obtain ⟨_, _, _, _, _, _, hUses, _⟩ := wfStd3CastB_to_cum hwfC
  exact ⟨budSubC, budC, budLE_trans hSub8 hSubLE8C, budLE_trans hBud8 hBudLE8C,
    hwfC, ⟨hwfC, htr7.consts_tr, htr7.quot_tr, htr7.defns_tr⟩, hUses, hmC⟩

/-- **Unified Bucket-2 Convergence Certificate (`SfTcFinalMetaPack`, `#67+#69+#72+#73+#75+#78+#82+
#89`):** packages closed `725`-fn `sfMasterTcCbClosedEnv` soundness, `#75/#82`
`SfStrictCtxWfMetaB43Discharged`, `#78` `SfStrictWhnfPolyDischarged` + `SfStrictPolyInstPinBridge`,
`#67` `SfStrictModeVAllClosedBundle`, AND `SF-3a` `TcSoundOpsBCast` on `sfOpsLkHeapDenFramedWf`! -/
structure SfTcFinalMetaPack {bud env oc lkenv v okV okVal ro Ψ rt envPtr opsPtr addrs
    H0 Roots ExtFrame KeepMeta lpsDecl pinOn}
    (cfg : SfUnifiedTcCfg InBound8 bud env oc lkenv v okV) : Prop where
  master_sound :
    ∀ nm as bs xs m0 Q0 X0, sfMasterTcCbClosedEnv ro Ψ nm as bs xs m0 Q0 X0 →
      ∃ f ∈ sfMasterTcCbMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd ro (sfMasterTcCbClosedEnv ro Ψ) Ψ f.body
          (has ▸ xs) m0 (fun r m' => Q0 (hrs ▸ r) m') X0
  lift_master : EnvSub (sfFullCompiledTcEnv Ψ) (sfMasterTcCbClosedEnv ro Ψ)
  metaB43 : SfStrictCtxWfMetaB43Discharged cfg Ψ
  polyWhnf : SfStrictWhnfPolyDischarged cfg Ψ
  polyPin : SfStrictPolyInstPinBridge cfg Ψ
  modeV : SfStrictModeVAllClosedBundle ro cfg Ψ
  tcOps : TcSoundOpsBCast InBound8 bud env oc okVal
    (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
    addrs Ψ lkenv envPtr

/-- **Track A (`#69+#72+#75+#78+#82+#89+#67`) Convergence Pack from `SfMetaIndWfMetaBundleB`:**
discharges `SfTcFinalMetaPack` + `#89`'s `SfUnifiedCicMetaWfPos` (`0` `hStr2`, `0` `hSuccArgAll`,
`0` unguarded-`Γ`!) directly from `SfMetaIndWfMetaBundleB` + `SfCtxWfCbBridgeH` + `ModeV`! -/
theorem sfTcFinalMetaPack_of_bundleB {budSub bud env lkenv v okV okVal ro Ψ Γcb rt pool st envPtr
    opsPtr addrs H0 Roots ExtFrame KeepMeta lpsDecl pinOn Hsem Msem}
    {cfg : SfUnifiedTcCfg InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv v okV}
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs))
    (B : SfMetaIndWfMetaBundleB InBound8 budSub bud env lkenv v Hsem Msem)
    (hModeV : SfStrictModeVAllClosedBundle ro cfg Ψ)
    (hCb : SfCtxWfCbBridgeH InBound8 bud env (fun _ _ _ _ _ _ => False) okVal ro Ψ Γcb rt pool st
      envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn) :
    SfTcFinalMetaPack (okVal := okVal) (ro := ro) (Ψ := Ψ)
      (rt := rt) (envPtr := envPtr) (opsPtr := opsPtr) (addrs := addrs)
      (H0 := H0) (Roots := Roots) (ExtFrame := ExtFrame) (KeepMeta := KeepMeta)
      (lpsDecl := lpsDecl) (pinOn := pinOn) cfg ∧
    SfUnifiedCicMetaWfPos InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv ∧
    UnivCrMetaBBridgeTop.SfCtxWfTcMetaBundleB InBound8 bud env lkenv v :=
  ⟨⟨sfMasterTcCbEnv_sound ro Ψ hΨM,
    sfStrict_lift_masterCbClosed ro Ψ hΨM,
    sfStrictCtxWf_metaB43_of_castMeta cfg Ψ
      (UnivTcCtxWfMetaBBase.SfMetaIndWfMetaBundleB.to_castMeta B),
    sfStrict_whnfPolyDischarged_of_polyInst cfg Ψ,
    sfStrictPolyInstPinBridge_ok cfg Ψ,
    hModeV,
    sfCrMetaB_tcSoundOpsBCast_of_bundleB B hCb⟩,
   UnivCrMetaBBridgeTop.SfMetaIndWfMetaBundleB.to_cicMetaWfPos B,
   UnivCrMetaBBridgeTop.SfMetaIndWfMetaBundleB.to_ctxWfTcMetaB B⟩

/-- **Track B (`#73+#75+#78+#82+#67`) Convergence Pack with LIVE `oc ≠ False`:**
discharges `SfTcFinalMetaPack` + `SfCtxWfStructEtaTcMetaBundleB` directly from `#73`'s
`SfMetaStructEtaWfMetaBundle` + `SfCtxWfCbBridgeH` + `ModeV` (1-field structs `String` /
`ByteArray` / `bs_kissat`)! -/
theorem sfTcFinalMetaPack_of_structEta {budSub bud env oc lkenv v okV okVal ro Ψ Γcb rt pool st
    envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lpsDecl pinOn Hsem Msem}
    {cfg : SfUnifiedTcCfg InBound8 bud env oc lkenv v okV}
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs))
    (B : SfMetaStructEtaWfMetaBundle InBound8 budSub bud env oc lkenv v Hsem Msem)
    (hModeV : SfStrictModeVAllClosedBundle ro cfg Ψ)
    (hCb : SfCtxWfCbBridgeH InBound8 bud env oc okVal ro Ψ Γcb rt pool st envPtr opsPtr addrs H0
      Roots ExtFrame KeepMeta lkenv lpsDecl pinOn) :
    SfTcFinalMetaPack (okVal := okVal) (ro := ro) (Ψ := Ψ)
      (rt := rt) (envPtr := envPtr) (opsPtr := opsPtr) (addrs := addrs)
      (H0 := H0) (Roots := Roots) (ExtFrame := ExtFrame) (KeepMeta := KeepMeta)
      (lpsDecl := lpsDecl) (pinOn := pinOn) cfg ∧
    SfCtxWfStructEtaTcMetaBundleB InBound8 bud env oc lkenv v :=
  ⟨⟨sfMasterTcCbEnv_sound ro Ψ hΨM,
    sfStrict_lift_masterCbClosed ro Ψ hΨM,
    sfStrictCtxWf_metaB43_of_castMeta cfg Ψ
      (UnivTcCtxWfMetaBBase.SfMetaStructEtaWfMetaBundle.to_castMeta B),
    sfStrict_whnfPolyDischarged_of_polyInst cfg Ψ,
    sfStrictPolyInstPinBridge_ok cfg Ψ,
    hModeV,
    sfCtxWfMetaB_tcSoundOpsBCast_of_structEta B hCb⟩,
   UnivTcCtxWfMetaBBase.SfMetaStructEtaWfMetaBundle.to_ctxWfStructEtaTcMetaB B⟩

/-- **Track C (`#69+#72+#75+#78+#82+#67`) Direct `SfMetaIndState7` + `CrMetaBaseWfB` Pack:**
discharges `SfCtxWfTcMetaBundleB` + `SfTcFinalMetaPack` directly from headroom-7
`SfMetaIndState7` + `CrMetaBaseWfB` + `GEnvModel` + `DefEqsSynInvB` + `SfCtxWfCbBridgeH`! -/
theorem sfTcFinalMetaPack_of_state7_crMetaBaseWfB {budSub bud env lkenv v okV okVal ro Ψ Γcb rt
    pool st envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lpsDecl pinOn Msem}
    {cfg : SfUnifiedTcCfg InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv v okV}
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs))
    (S : SfMetaIndState7 budSub bud env (fun _ _ _ _ _ _ => False) lkenv Msem)
    (hvPos : ∀ i, 1 ≤ v i)
    (hMG : ∀ U, ∃ M, GEnvModel boundedHierarchy8 bud env U v M)
    (hSyn : DefEqsSynInvB InBound8 bud env)
    (hnm : NoMultiFieldStruct lkenv) (hNZI : NoZeroIndexOneCtor lkenv)
    (hnoEta : ∀ nm iv, lkenv.find? nm = some (.inductInfo iv) → iv.hasEta = false)
    (hCrB : ∀ v0, (∀ i, 1 ≤ v0 i) → CrMetaBaseWfB InBound8 bud env v0)
    (hModeV : SfStrictModeVAllClosedBundle ro cfg Ψ)
    (hCb : SfCtxWfCbBridgeH InBound8 bud env (fun _ _ _ _ _ _ => False) okVal ro Ψ Γcb rt pool st
      envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn) :
    UnivTcCtxWfMetaBBase.SfCtxWfTcMetaBundleB InBound8 bud env lkenv v ∧
    SfTcFinalMetaPack (okVal := okVal) (ro := ro) (Ψ := Ψ)
      (rt := rt) (envPtr := envPtr) (opsPtr := opsPtr) (addrs := addrs)
      (H0 := H0) (Roots := Roots) (ExtFrame := ExtFrame) (KeepMeta := KeepMeta)
      (lpsDecl := lpsDecl) (pinOn := pinOn) cfg :=
  ⟨sfMetaIndState7_to_ctxWfTcMetaB_of_crMetaBaseWfB S hvPos hMG hSyn hnm hNZI hnoEta hCrB,
   ⟨sfMasterTcCbEnv_sound ro Ψ hΨM,
    sfStrict_lift_masterCbClosed ro Ψ hΨM,
    sfStrictCtxWf_metaB43_of_castMeta cfg Ψ (sfMetaIndState7_to_castMeta S),
    sfStrict_whnfPolyDischarged_of_polyInst cfg Ψ,
    sfStrictPolyInstPinBridge_ok cfg Ψ,
    hModeV,
    sfTcSnap_tcSoundOpsBCast_of_state7 S hCb⟩⟩

/-! ## 3. Closed `7/7`-Decl Freeing-Safe `#86` `SfAddDeclStepProviderCastB7Ext` &
`SfLoopStepSoundCastB7Step` -/

/-- Exact `sfMasterTcCbClosedEnv → Ψ ro` non-inductive environment-embedding hook for `#86`
freeing-safe `LkLiveHeapExtCore rt` (NO `provider` assumption, NO `TcSoundOpsBCast` assumption!). -/
structure SfTcEnvBridgeNonIndExt
    (GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop)
    (Γext Γcb : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (rt pool envPtr : BitVec 64)
    (StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop) : Prop where
  ext3a : AddDeclCoreExtCompat Γext
  kmF : ∀ (ExtFrame : Mem 64 → Prop) (kept : List (BitVec 64 × BitVec 64)),
    KeepMetaOnFrame rt ExtFrame (SfScratchOwned (sfScratchOwn rt) kept)
  envWf3a : ∀ (decl : LkDecl) (lkenv : LkEnv) (H0 : LkHeapMap)
    (st hooks ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64)
    (RoFrame F0 : Mem 64 → Prop) (m3 : Mem 64),
    (∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) →
    let ExtFrame := SfDeclStepExtFrame StInitMem sfScratchPad rt pool envPtr st hooks ctxRaw
      opsRaw RoFrame
    (LkLiveHeapExtCore rt H0 ⋆
     lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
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
        TcCastMeta InBound8 bud env oc lkenv →
        EnvFreshAligned lkenv env →
        ∃ okVal,
          LkDeclLevelsBound InBound8 bud env okVal decl ∧
          SfCtxWfCbBridgeH InBound8 bud env oc okVal ro (Ψ ro) Γcb rt pool st envPtr opsRaw
            addrs H0 Roots ExtFrame (SfScratchOwned (sfScratchOwn rt) kept) lkenv
            (lkDeclLevelParams decl) (lkDeclPinOn decl)
  nonIndPres : ∀ {budSub bud budSubC budC budSubC' budC' : VBudget}
    {oc oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv lkenv' : LkEnv} {env env' : Spec.VEnv} {decl : LkDecl},
    (∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) →
    budSub.LE budSubC → bud.LE budC →
    WFStd3CastB7 budSub bud env oc →
    UnivAddIndLoop7Base.TrEnvCastB7 budSub bud env oc lkenv →
    (∃ Msem, SfMetaIndState7 budSub bud env oc lkenv Msem) →
    GEnvInv budSub bud env oc lkenv →
    DeclAddOutcomeCastB budSubC budC lkenv env oc decl budSubC' budC' lkenv' env' oc' →
    ∃ budSub7' bud7',
      UnivAddIndLoop7Base.DeclAddOutcomeCastB7 GEnvInv budSub bud lkenv env oc decl
        budSub7' bud7' lkenv' env' oc'

/-- Exact `#71 + #86` `.inductDecl` wiring for freeing-safe `SfAddDeclStepProviderCastB7Ext`:
supplies `LkIndPhase1NestedWrapFaithful` + `SfIndCoreEntryFaithful InBound7` directly into
`addIndFaithfulB7_of_addIndCore` + `addDeclPayloadCastB7_of_induct_phase1_ext7` +
`addDeclStep_induct_castB7_sound`! -/
structure SfIndCoreWiringExt
    (GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop)
    (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (rt pool envPtr : BitVec 64)
    (lpsI : List LkName) (np : Nat) (tys : List LkInductiveType) (isU : Bool) : Prop where
  indAddrs : ∀ (pChk pES pIP pDE pAI ctxRaw : BitVec 64),
    SfAdOpsRoMatch ro pChk pES pIP pDE pAI →
    ∃ addrs : LkTcCallbackAddrs,
      addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw ∧
      ∀ (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv : LkEnv) (env : Spec.VEnv) (Msem : VName → List Nat → boundedHierarchy8.Val)
        (H0 : LkHeapMap) (opsRaw declPtr : BitVec 64) (Roots : BitVec 64 → Prop)
        (ExtFrame : Mem 64 → Prop) (kept : List (BitVec 64 × BitVec 64)),
        SfLoop7State GEnvInv budSub bud oc lkenv env Msem →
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
          ∃ (NestedStateFor : BitVec 64 → Mem 64 → Prop)
            (OwnedDeclFor : BitVec 64 → BitVec 64 → Mem 64 → Prop)
            (IndStateFor : BitVec 64 → Mem 64 → Prop),
            LkIndPhase1NestedWrapFaithful (lkIndNestedPre23 Γext Ψ ro) denH
              (SfIndDeclAt rt lpsI np tys) NestedStateFor OwnedDeclFor
              rt pool envPtr declPtr opsRaw' lkenv tys ∧
            SfIndCoreEntryFaithful InBound7 budSub Γext Ψ ro denH
              (SfIndDeclAt rt lpsI np tys) OwnedDeclFor IndStateFor
              env lkenv rt pool envPtr opsRaw' lpsI np tys) ∧
        SfIndLoop7StepOracle7 GEnvInv budSub bud env oc lkenv lpsI np tys

/-- **Non-Inductive (`6/6` Decl Kinds) Freeing-Safe `SfAddDeclStepProviderCastB7Ext` Directly from
`#82` (`sfMaster_tcSoundOpsBCast_of_compiled`) + `SF-3a` (`sfOpsDen_addDeclPayloadU`) +
`addDeclStep_castB_sound`:** ZERO `provider` assumption, ZERO `TcSoundOpsBCast` assumption! -/
theorem sfAddDeclStepProviderCastB7Ext_nonInd_of_tcEnvBridge
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {Γext Γcb : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {rt pool envPtr : BitVec 64}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hBr : SfTcEnvBridgeNonIndExt GEnvInv Γext Γcb Ψ ro rt pool envPtr StInitMem)
    {decl : LkDecl} (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) :
    SfAddDeclStepProviderCastB7Ext GEnvInv Γext Ψ ro rt pool envPtr StInitMem sfScratchPad
      (sfScratchOwn rt) decl := by
  intro budSub bud oc lkenv env H0 st hooks ctxRaw opsRaw declPtr pChk pES pIP pDE pAI
    Roots RoFrame F0 kept m3 hRo hInv _ hPol hDecl hRoot hOwn3 ExtFrame _ hm3
  obtain ⟨addrs, h0, h1, h2, h3, h4, h5, hCbAll⟩ :=
    hBr.cbBridge decl pChk pES pIP pDE pAI ctxRaw hNotInd hRo
  obtain ⟨Msem, hS7⟩ := hInv.2.2.2.1
  obtain ⟨budSubC, budC, hSubLEC, hBudLEC, _, hTrC, hUsesC, hmC⟩ :=
    sfTcSnap_cumCastB8_of_wfStd3CastB7 hInv.1 (trEnvCastB7_to_loopCastB7 hInv.2.1)
  obtain ⟨okValC, hLvlBC, hCbC⟩ :=
    hCbAll budC oc lkenv env H0 st opsRaw Roots ExtFrame kept hmC hInv.2.2.1
  obtain ⟨okVal7, hLvlB7, hCb7⟩ :=
    hCbAll bud oc lkenv env H0 st opsRaw Roots ExtFrame kept
      (sfMetaIndState7_to_castMeta hS7) hInv.2.2.1
  let denWf := sfOpsLkHeapDenFramedWf rt addrs opsRaw H0 Roots ExtFrame
    (SfScratchOwned (sfScratchOwn rt) kept) env lkenv (lkDeclLevelParams decl) (lkDeclPinOn decl)
  have hTcC : TcSoundOpsBCast InBound8 budC env oc okValC denWf addrs (Ψ ro) lkenv envPtr :=
    sfMaster_tcSoundOpsBCast_of_compiled hUsesC hmC hCbC
  have hTc7 : TcSoundOpsBCast InBound8 bud env oc okVal7 denWf addrs (Ψ ro) lkenv envPtr :=
    sfTcSnap_tcSoundOpsBCast_of_state7 hS7 hCb7
  obtain ⟨hOpsAl, ⟨Fwf, hSepWf⟩, hPin3⟩ :=
    hBr.envWf3a decl lkenv H0 st hooks ctxRaw opsRaw pChk pES pIP pDE pAI RoFrame F0 m3 hNotInd hm3
  have hEnv3 :=
    sfTcSnap_mkNonIndEnvWf (Roots := Roots) h0 h1 h2 h3 h4 h5 hOwn3 hSepWf hPin3
  have hPayC := sfTcSnap_mkNonIndPayCastB (budSubC := budSubC) (Γext := Γext) (Ψ := Ψ) (ro := ro)
    (pool := pool) (env := env) hBr.ext3a (hBr.kmF ExtFrame kept) hOpsAl hDecl hRoot hNotInd hEnv3
  refine ⟨denWf, addrs, h0, h1, h2, h3, h4, h5, hEnv3,
    fun lkenv' m' hDen' => sfOpsDenEnvFramedWf_to_liveEnvCoreExt hDen',
    ⟨okVal7, hLvlB7, hTc7⟩, ?_⟩
  intro Q hPre
  have hWp := addDeclStep_castB_sound hΨm hcs hTrC hInv.2.2.1 hPol.1
    ⟨⟨okValC, hLvlBC, hTcC⟩, hPayC⟩ hEnv3 hPre
  refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ m3 hWp
  rintro ⟨rc, ⟨⟩⟩ m' ⟨hq, hok⟩
  refine ⟨hq, fun hrc => ?_⟩
  obtain ⟨budSubC', budC', lkenv', env', oc', hDen', hOutC⟩ := hok hrc
  obtain ⟨budSub7', bud7', hOut7⟩ :=
    hBr.nonIndPres hNotInd hSubLEC hBudLEC hInv.1 hInv.2.1 ⟨Msem, hS7⟩ hInv.2.2.2.2.1 hOutC
  exact ⟨budSub7', bud7', lkenv', env', oc', hDen', hOut7⟩

/-- **`.inductDecl` Freeing-Safe `SfAddDeclStepProviderCastB7Ext` Directly from `#71 AddIndCore` +
`#86` (`sfAddIndLoop7_induct_half_of_addIndCore`):** ZERO `SfIndPhase1CompiledBridge` wrapper! -/
theorem sfAddDeclStepProviderCastB7Ext_induct_of_addIndCore
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {rt pool envPtr : BitVec 64}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {lpsI : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    (hInd : SfIndCoreWiringExt GEnvInv Γext Ψ ro rt pool envPtr lpsI np tys isU) :
    SfAddDeclStepProviderCastB7Ext GEnvInv Γext Ψ ro rt pool envPtr StInitMem sfScratchPad
      (sfScratchOwn rt) (.inductDecl lpsI np tys isU) := by
  intro budSub bud oc lkenv env H0 st hooks ctxRaw opsRaw declPtr pChk pES pIP pDE pAI
    Roots RoFrame F0 kept m3 hRo hInv _ hPol hDecl hRoot hOwn3 ExtFrame hKeptIn hm3
  obtain ⟨Msem, hMeta7⟩ := hInv.2.2.2.1
  have hState : SfLoop7State GEnvInv budSub bud oc lkenv env Msem :=
    ⟨hInv.1, hInv.2.1, hInv.2.2.1, hMeta7, hInv.2.2.2.2.1⟩
  obtain ⟨addrs, h0, h1, h2, h3, h4, h5, hRest⟩ := hInd.indAddrs pChk pES pIP pDE pAI ctxRaw hRo
  obtain ⟨hTcInd, hPsiAddInd, hCore7, hOracle7⟩ :=
    hRest budSub bud oc lkenv env Msem H0 opsRaw declPtr Roots ExtFrame kept hState
  have hOps3 : sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsRaw H0 Roots ExtFrame
      (SfScratchOwned (sfScratchOwn rt) kept) m3 envPtr lkenv := by
    have t : ((LkLiveHeapExtCore rt H0 ⋆
        lkAddDeclTcOpsMem opsRaw addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx 0#32 0#32 ⋆
        lkEnvLiveMem H0 envPtr lkenv) ⋆ (ExtFrame ⋆ F0)) m3 := by
      rw [h0, h1, h2, h3, h4, h5]; fperm hm3
    have t' := sep_mono (P' := sfOpsEnvCore (lkConcreteHeapDenExt rt) addrs opsRaw H0 envPtr lkenv)
      (fun _ hc => ⟨0#32, 0#32, hc⟩) t
    exact ⟨H0, F0, LkHeapLeOn.refl _ H0, hOwn3, by fperm t'⟩
  have hisU : isU = false := hPol.1
  refine ⟨sfOpsLkHeapDenFramed (lkConcreteHeapDenExt rt) addrs opsRaw H0 Roots ExtFrame
      (SfScratchOwned (sfScratchOwn rt) kept) env lkenv lpsI,
    addrs, h0, h1, h2, h3, h4, h5, hOps3, ?_, hTcInd, ?_⟩
  · intro lkenv' m' hDen'
    obtain ⟨H', F', hLe', hOwn', _, _, hCore'⟩ := sfOpsDenEnvFramed_to_liveEnvCore hDen'
    exact ⟨H', F', hLe', hOwn', hCore'⟩
  · intro Q hPre
    exact sfAddIndLoop7_induct_half_of_addIndCore hΨm hcs hKeptIn hState hPol.1
      hInv.2.2.2.2.2.2.1 hOps3 hDecl (fun _ => hisU ▸ hDecl) hRoot hPol.2.1 hPol.2.2
      hPsiAddInd hCore7 hOracle7 hPre

/-- **Unified `7/7`-Decl Freeing-Safe `SfAddDeclStepProviderCastB7Ext` (`#82+#71+#86+SF-3a`):**
combines `sfAddDeclStepProviderCastB7Ext_nonInd_of_tcEnvBridge` (`6/6` non-inductive kinds) AND
`sfAddDeclStepProviderCastB7Ext_induct_of_addIndCore` (`.inductDecl`) into a `7/7` provider! -/
theorem sfAddDeclStepProviderCastB7Ext_all7_of_tcEnvBridge
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {Γext Γcb : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {rt pool envPtr : BitVec 64}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hNonInd : SfTcEnvBridgeNonIndExt GEnvInv Γext Γcb Ψ ro rt pool envPtr StInitMem)
    (hIndAll : ∀ lpsI np tys isU,
      SfIndCoreWiringExt GEnvInv Γext Ψ ro rt pool envPtr lpsI np tys isU)
    (decl : LkDecl) :
    SfAddDeclStepProviderCastB7Ext GEnvInv Γext Ψ ro rt pool envPtr StInitMem sfScratchPad
      (sfScratchOwn rt) decl := by
  by_cases hInd : ∃ lpsI np tys isU, decl = .inductDecl lpsI np tys isU
  · obtain ⟨lpsI, np, tys, isU, rfl⟩ := hInd
    exact sfAddDeclStepProviderCastB7Ext_induct_of_addIndCore hΨm hcs (hIndAll lpsI np tys isU)
  · exact sfAddDeclStepProviderCastB7Ext_nonInd_of_tcEnvBridge hΨm hcs hNonInd
      (fun lps np tys isU heq => hInd ⟨lps, np, tys, isU, heq⟩)

/-- **Closed `7/7`-Decl Freeing-Safe `SfLoopStepSoundCastB7Step` (`#86`,
`sfLoopStepSoundCastB7Step_ext_of_tcEnvBridge`):** derives
`UnivAddIndLoop7Top.SfLoopStepSoundCastB7Step` across ALL `7/7` `LkDecl` kinds directly from
`SfTcEnvBridgeNonIndExt` (`#82 + SF-3a`) + `SfIndCoreWiringExt` (`#71 + #86`)! -/
theorem sfLoopStepSoundCastB7Step_ext_of_tcEnvBridge
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {CanonAxOk : LkAxiomVal → Prop}
    {Γext Γcb : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hStHdr : ∀ {stRaw rt pool envPtr : BitVec 64} {m : Mem 64},
      StInitMem stRaw rt pool envPtr m →
      ∃ R, (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆ R) m)
    {KeepFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {rt pool st envPtr declsPtr hooks : BitVec 64}
    (hKeptSt : ∀ bp ∈ kept, bp.2 = st ∨ ∀ mK, KeepFrame mK → bp.2 ∈ mK)
    (hNonInd : SfTcEnvBridgeNonIndExt GEnvInv Γext Γcb Ψ ro rt pool envPtr StInitMem)
    (hIndAll : ∀ lpsI np tys isU,
      SfIndCoreWiringExt GEnvInv Γext Ψ ro rt pool envPtr lpsI np tys isU) :
    UnivAddIndLoop7Top.SfLoopStepSoundCastB7Step GEnvInv CanonAxOk StInitMem KeepFrame
      (SfScratchOwned (sfScratchOwn rt) kept)
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullEntrySpec Γext Ψ ro))
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullBodySpec Γext Ψ ro))
      rt pool st envPtr declsPtr hooks :=
  sfLoopStepSoundCastB7Step_of_checkDeclHooks_ext hStHdr hKeptSt fun d _ =>
    sfAddDeclStepProviderCastB7Ext_all7_of_tcEnvBridge hΨm hcs hNonInd hIndAll d

/-! ## 4. Direct `#90 TcEnvBridge` Zero-Stub Mode-V `WithNb` & `bs_kissat` Convergence Wiring -/

/-- **Zero-Stub `#90 TcEnvBridge` Mode-V `WithNb` + `bvSolveVerifiedBin` Master Convergence Pack
(`sfTcFinalMetaPack_modeV_withNb_of_tcEnvBridge`):**
plugs `#90`'s `SfTcSnap7Components` + `sfTcSnap7_modeV_withNb_bvSolve_wiring` +
`sfModeVAdCodeWithNb_specMono` + `#82/#78/#67` directly into `SfTcFinalMetaPack` at
`sfModeVAdCodeWithNb ... [bvSolveVerifiedBin] ro`, jointly certifying `732`-fn
`sfMasterTcIndCbClosedEnv → sfCanonΓWithNb`, `4/4` `lk_sf_ad_*` on `sfModeVAdCodeWithNb`,
compiled `#63` `AddIndFaithfulB`, AND unconditional `bvSolveVerifiedBin` `ModuleOk`! -/
theorem sfTcFinalMetaPack_modeV_withNb_of_tcEnvBridge
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    (hCoreVm : "lk_sf_corevm_exec_cb" ∈ L1Mod.fns.map Fn.name)
    {Ψmv Ψtc : CodeSpecEnv} {Ψind : RoState → CodeSpecEnv} {Γext Γalg Γcb : Env}
    {budSub7 bud7 budSub8 bud8 : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop} {okVal : List Nat → Prop}
    {cfg : SfUnifiedTcCfg InBound8 bud8 env oc lkenv v okV}
    {den denInd : Env.InductiveCicBridge.LkHeapDen}
    {rt pool st envPtr declPtr opsPtr' : BitVec 64}
    {pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw : BitVec 64}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lpsDecl lps : List LkName} {pinOn : Bool} {np : Nat} {tys : List LkInductiveType}
    {bs : List UInt8}
    (hAd : SfAdOpsRoMatch ro pChk pES pIP pDE pAI)
    (S : SfTcSnap7Components L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro
      (sfModeVAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro)
      Ψmv Ψtc Ψind Γext Γalg budSub7 bud7 budSub8 bud8 env oc lkenv v okV okVal cfg den denInd
      rt pool envPtr declPtr opsPtr' pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw
      lps np tys bs)
    (hCb : SfCtxWfCbBridgeH InBound8 bud8 env oc okVal ro
      (sfModeVAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro)
      Γcb rt pool st envPtr opsPtr'
      (sfCallbackAddrsOfRo pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw)
      H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn) :
    let addrs := sfCallbackAddrsOfRo pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw
    let Ψall := sfModeVAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro
    SfTcFinalMetaPack (okVal := okVal) (ro := ro) (Ψ := Ψall) (rt := rt) (envPtr := envPtr)
      (opsPtr := opsPtr') (addrs := addrs) (H0 := H0) (Roots := Roots) (ExtFrame := ExtFrame)
      (KeepMeta := KeepMeta) (lpsDecl := lpsDecl) (pinOn := pinOn) cfg ∧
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
    AddIndFaithfulB budSub8 (lkAddDeclIndFull_addIndSpec Γext Ψind ro) denInd
      (SfIndDeclAt rt lps np tys) env lkenv rt pool envPtr declPtr opsPtr' lps np tys ∧
    (∀ (body : Func qbe3Sig [i64]),
      (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
          Func.wp Γ body xs m Q X) := by
  have hW := sfTcSnap7_modeV_withNb_bvSolve_wiring deps ro hCoreVm hAd S
  have hΨM := sfModeVAdCodeWithNb_specMono deps [bvSolveVerifiedBin] ro hCoreVm
  obtain ⟨_, _, _, _, _, _, hUses, _⟩ := wfStd3CastB_to_cum S.wf8
  exact
    ⟨⟨sfMasterTcCbEnv_sound ro _ hΨM,
      sfStrict_lift_masterCbClosed ro _ hΨM,
      sfStrictCtxWf_metaB43_of_castMeta cfg _ S.cicMeta.castMeta,
      sfStrict_whnfPolyDischarged_of_polyInst cfg _,
      sfStrictPolyInstPinBridge_ok cfg _,
      hW.1,
      sfMaster_tcSoundOpsBCast_of_compiled hUses S.cicMeta.castMeta hCb⟩,
     hW.2.1, hW.2.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2⟩

/-- **Direct `#86 + #90` Closed `7/7` Freeing-Safe Loop Step + Pass-2 `WithNb` Environment
Embedding + Unconditional `bs_kissat` Stream Policy (`sfTcSnap_all7_loopStep_withNb_tcEnvBridge`):**
combines `sfLoopStepSoundCastB7Step_ext_of_tcEnvBridge` (`7/7` decl kinds) DIRECTLY with `#90`'s
`732`-fn `sfMasterTcIndCbClosedEnv → sfCanonΓWithNb`, `4/4` `lk_sf_ad_*` on `sf3bAdCodeWithNb`,
`6/6` `lk_sf_ind_*` (`SfInd6CbSoundOps`) on `sfCanonΓ3aPreWithNb`, unconditional
`sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat`, and `sfKissat10_maxLevel_le7`! -/
theorem sfTcSnap_all7_loopStep_withNb_tcEnvBridge
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    {Ψtc : CodeSpecEnv}
    (hL2 : Env.le (sfFullTcEnv Ψtc sfMasterBotRemEnv)
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro))
    (hL2Asm : Env.le (sfAssemblyFullEnv Ψtc sfMasterBotRemEnv)
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro))
    (hL2Ind : Env.le
      (sfFullTcEnv
        (sfIndCodeSpec
          (sfCanonΓ3aPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin]) ro)
        sfMasterBotRemEnv)
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro))
    {pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw : BitVec 64}
    (hAd : SfAdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hIndRo : SfIndOpsRoMatch ro pW pI pC pS pT pD)
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {Γext Γcb : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hStHdr : ∀ {stRaw rt pool envPtr : BitVec 64} {m : Mem 64},
      StInitMem stRaw rt pool envPtr m →
      ∃ R, (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆ R) m)
    {KeepFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {rt pool st envPtr declsPtr hooks : BitVec 64}
    (hKeptSt : ∀ bp ∈ kept, bp.2 = st ∨ ∀ mK, KeepFrame mK → bp.2 ∈ mK)
    (hNonInd : SfTcEnvBridgeNonIndExt GEnvInv Γext Γcb Ψ ro rt pool envPtr StInitMem)
    (hIndAll : ∀ lpsI np tys isU,
      SfIndCoreWiringExt GEnvInv Γext Ψ ro rt pool envPtr lpsI np tys isU) :
    let addrs := sfCallbackAddrsOfRo pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw
    let Ψnb := sf3bAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro
    let Ψi := sfIndCodeSpec
      (sfCanonΓ3aPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin])
    UnivAddIndLoop7Top.SfLoopStepSoundCastB7Step GEnvInv LkAxiomIsCanonStd3 StInitMem KeepFrame
      (SfScratchOwned (sfScratchOwn rt) kept)
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullEntrySpec Γext Ψ ro))
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullBodySpec Γext Ψ ro))
      rt pool st envPtr declsPtr hooks ∧
    Env.le (sfMasterTcIndCbClosedEnv ro Ψtc)
      (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro) ∧
    ((∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_check"
        [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
        Ψnb addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_ensure_sort"
        [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
        Ψnb addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_is_prop"
        [i64, i64, i32, i64, i64] [i32] xs m Q X →
        Ψnb addrs.isPropFn [i64, i64, i32, i64, i64] [i32] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_is_def_eq"
        [i64, i64, i32, i64, i64, i64] [i32] xs m Q X →
        Ψnb addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32] xs m Q X)) ∧
    SfInd6CbSoundOps Ψi ro (envOr (sfAlgAllCompiledEnv (Ψi ro)) sfMasterBotRemEnv)
      pW pI pC pS pT pD ∧
    sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat ∧
    (∀ d ∈ bs_kissat_decls, sfCheckDeclLevelsLeBool 5 5 d = true) :=
  ⟨sfLoopStepSoundCastB7Step_ext_of_tcEnvBridge hΨm hcs hStHdr hKeptSt hNonInd hIndAll,
   sfMasterTcIndCbClosedEnv_le_sfCanonΓWithNb deps [bvSolveVerifiedBin] ro Ψtc hL2 hL2Asm,
   sf3bAdCodeWithNb_has_all4_ad_of_master deps [bvSolveVerifiedBin] ro Ψtc hL2 hL2Asm
     (ctxRaw := ctxRaw) (pW := pW) (pI := pI) (pC := pC) (pS := pS) (pT := pT) (pD := pD)
     (indCtxRaw := indCtxRaw) hAd,
   sfInd6CbSoundOps_withNb_of_sfMaster_L2 deps [bvSolveVerifiedBin] ro hL2Ind hIndRo,
   sfUnivStepStreamPolicyOk_kissat_uncond,
   fun d hd => (sfKissat10_maxLevel_le7.2.2 d hd).1⟩

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 sfTcSnap_mkNonIndEnvWf
#assert_std3 sfTcSnap_mkNonIndPayCastB
#assert_std3 sfEnvLiveCore_to_liveHeapExt_env
#assert_std3 sfOpsDenEnvFramedWf_to_liveEnvCoreExt
#assert_std3 sfAddIndLoop7_induct_half_of_addIndCore
#assert_std3 sfTcSnap_tcSoundOpsBCast_of_state7
#assert_std3 sfTcSnap_cumCastB8_of_wfStd3CastB7
#assert_std3 SfTcFinalMetaPack
#assert_std3 sfTcFinalMetaPack_of_bundleB
#assert_std3 sfTcFinalMetaPack_of_structEta
#assert_std3 sfTcFinalMetaPack_of_state7_crMetaBaseWfB
#assert_std3 SfTcEnvBridgeNonIndExt
#assert_std3 SfIndCoreWiringExt
#assert_std3 sfAddDeclStepProviderCastB7Ext_nonInd_of_tcEnvBridge
#assert_std3 sfAddDeclStepProviderCastB7Ext_induct_of_addIndCore
#assert_std3 sfAddDeclStepProviderCastB7Ext_all7_of_tcEnvBridge
#assert_std3 sfLoopStepSoundCastB7Step_ext_of_tcEnvBridge
#assert_std3 sfTcFinalMetaPack_modeV_withNb_of_tcEnvBridge
#assert_std3 sfTcSnap_all7_loopStep_withNb_tcEnvBridge

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcSnapKissatFinalBase
