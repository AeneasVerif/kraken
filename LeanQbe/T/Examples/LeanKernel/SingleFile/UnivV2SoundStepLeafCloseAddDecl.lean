/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseAddDeclBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeBase
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Sound Step Leaf Close — Compiled `lk_env_add_decl` (`hAdSound`) Soundness Discharges
(`SingleFile/UnivV2SoundStepLeafCloseAddDecl`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/
`abbrev .*Hyp`**):

1. **All 4 Non-Inductive Decl Kinds (`axDecl`, `defnDecl`, `thmDecl`, `quotDecl`) — ZERO `h438`,
   ZERO `hNonHook`, ZERO `hRef` (`sfV2Leaf_addDecl_nonInd_sound` &
   `sfV2Leaf_addDecl_nonInd_mvDyn12Pin_sound`).**
2. **`.inductDecl` Discharge (`sfV2Leaf_addDecl_ind_sound`):**
   walks compiled `lk_env_add_decl` -> `lean__add_decl` -> `lean__add_decl_tc_add_inductive`
   -> `Ψ pAI` (`lk_sf_v2_ad_add_inductive`) + `sfV2Capstone_indExtract_to_wfStd3`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseAddDecl

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.Quot Env.ProofsEnv Env.ProofsUpstreamBase Env.Std3CleanCacheWp
open Env.AddDecl Env.AddDeclProofs Env.DeclCicBridge Env.InductiveCicBridge
open Env.QuotProofs (SpecMono lkCps lkCps_mono lkExpVoidCps lkQuotErrOfEnvRc lkEnvAddQuotPure
  lkQuotCheckEqTypePure)
open TypeChecker.Spec TypeChecker.EngineProofs TypeChecker.EngineWpFullRec
open TypeChecker.EngineWpFullCic
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open Kernel KernelV2 SimpleInductV2 Wp Wp2 KissatWitness NativeBinCb NativeBinWpCore NativeBinWp
  NativeBinMulti
open FullWpCanon FullWpBadHdr FullWpL1Env FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase
open UnivArenaDriverWpBase UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeEnvBase UnivDeclStepTotalSafeAddDeclBase
open UnivAddDeclLeafTotalSafeBase UnivAddDeclLeafTotalSafeStructBase
open UnivLeafUpdQuotSafeUpd UnivLeafQuotSafeCore
open UnivAddDeclOwned UnivAddDeclCoreWp UnivAddDeclCoreWpEnv UnivAddDeclCoreWpQuotCheck
open UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivTcCicRuntimeWpBase UnivTcEnvBridgeBase UnivTcCicEnvWpBase
open UnivTcCicUnifiedWpBase (SfUnifiedTcCfg sfRcReach)
open UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open UnivTcDefEqDeltaWpBase (LiveFootprint BorrowStepH FreshOwnedH)
open UnivTcFullCicBase UnivTcFullCicCic UnivTcFullCicCic2 UnivTcFullCicCic3
open UnivTcFullCicCastEnv UnivTcStrictBridgeBase UnivModeVAccelStrictBase
open UnivSingleFileDeclLoop
open UnivArenaSnapWpBase UnivArenaSnapWpExprBase UnivArenaSnapWpExpr UnivArenaSnapWpCleanCore
open UnivArenaSnapWpZone UnivArenaSnapWpZoneOps
open UnivArenaSnapWpZoneWalk UnivArenaSnapWpZoneQuotInstall
open UnivV2DriverWpRo UnivV2DriverWpDeclStep UnivV2DriverWpLoop
open UnivV2DriverBodyCloseChain UnivV2DriverBodyCloseSound
open UnivV2Std3GateWpBase UnivV2Std3GateWpSc UnivV2Std3GateWpTop
open UnivV2CapstoneWireGates
open UnivV2AccelSoundBase UnivV2AccelSoundL2Lift UnivV2AccelSoundTop
open UnivV2PinRoDecode UnivV2PinRoDecodeTop UnivV2PinDynSem UnivV2PinDynKissat UnivV2PinFullLink
open UnivGEnvIndBase
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundTop UnivV2SimpleIndExtractTop
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage12
open UnivV2IndObsStage3Base UnivV2IndObsStage3Walk UnivV2IndObsStage3Main UnivV2IndObsStage4
open UnivV2IndObsDischargeTop
open UnivV2CapstoneSoundStepBase UnivV2CapstoneSoundStepGates
open UnivV2CapstoneSoundStepInd UnivV2CapstoneSoundStepCore UnivV2CapstoneSoundStepTop
open UnivV2SoundStepLeafCloseAddDeclBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SoundStepLeafCloseAddDecl leaked arch imports: {arch.toList}"

attribute [local irreducible] sfL1WpEnv sfCanonΓL1 sfDecRealSpec

private theorem ad_sound_quot (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt envPtr stRaw hooks : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H2 : LkHeapMap} {envD : LkDecodeEnvData}
    {declPtr ctxRaw opsRaw : BitVec 64} {Roots : BitVec 64 → Prop} {RoFrame : Mem 64 → Prop}
    {m3 : Mem 64} {addrs : LkTcCallbackAddrs}
    (hGate : LkDeclStd3GateOk H2 envD .quotDecl)
    (hRef : LkEnvDataReflectsLkEnv H2 envD lkenv)
    (hDecl2 : LiveDeclIn H2 declPtr .quotDecl)
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hal : EnvFreshAligned lkenv env)
    (hZone3 : sfOpsDenEnvFramedZone rt addrs opsRaw H2 Roots
      (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks ctxRaw opsRaw
        RoFrame)
      [(40#64, ctxRaw), (216#64, stRaw)] m3 envPtr lkenv)
    (hDecl : lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ sfEnvAddQuot0Spec
      (sfLeanAddAxiomGenRealSpec Ψ lkCheckNameSpec sfEnvStoreConst0Spec)
      (sfLeanAddDefnGenRealSpec Ψ lkCheckNameSpec sfEnvStoreConst0Spec)
      (sfLeanAddThmGenRealSpec Ψ lkCheckNameSpec sfEnvStoreConst0Spec)
      (lkLeanAddOpaqueSpec Ψ sfExprCheckStructuralGenSpec sfEnvStoreConst0Spec)
      (sfLeanAddMutualLocalSpec Ψ))
      (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3 (fun _ _ => True) (fun _ _ _ _ => False)) :
    let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks
      ctxRaw opsRaw RoFrame
    foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 =>
        rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧
            env.LE env' ∧
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4)
      (fun _ _ _ _ => False) := by
  intro ExtFrame
  have hKmF : KeepMetaOnFrame rt ExtFrame
      (SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)]) :=
    sfV2Capstone_keepMetaOnFrame_ctxSt rt 0#64 envPtr stRaw hooks ctxRaw opsRaw RoFrame
  have hqPtr : declPtr = 9#64 := hDecl2; subst hqPtr
  have hpol : Std3DeclPolicy env lkenv .quotDecl :=
    lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook hGate hRef (fun _ _ h => by cases h)
  dsimp only [lkCWrapVoidSpec] at hDecl
  replace hDecl := ad_qCps_to_spec hDecl
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec] at hDecl
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ (9#64 : BitVec 64) = 0#64
  · refine v2PreDeclHooks_has_addDecl_real ro Ψ hxb hΨm hL1 (S_quot := fun _ _ _ _ => False)
      (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ h => False.elim h)
      _ m3 _ (fun _ _ _ _ => False) ?_
    dsimp only [lkCWrapVoidSpec, lkLeanAddDeclSpec, lkCps]; rw [ite_eq_left h0]
    intro h; exact absurd h (by decide)
  rw [ite_eq_right h0] at hDecl
  replace hDecl := ad_qCps_to_spec hDecl
  dsimp only [lkObjTagSpec] at hDecl
  simp only [show isTaggedScalar 9#64 = true by decide, ↓reduceIte,
    show (lkUnbox 9#64).setWidth 32 = 4#32 by decide, ne_eq, not_true_eq_false] at hDecl
  replace hDecl := ad_qCps_to_spec hDecl
  have hQWp := sfEnvAddQuot0_castB_sound_zone hndRt hKmF hZone3 hDecl
  let S_q : Spec [i64, i64, i64] [i32] := fun xs mx Px _ =>
    xs = (rt, 0#64, envPtr, ()) ∧ mx = m3 ∧
    ∀ (rc : BitVec 32) m'',
      (lkCps lkExpectOkRcSpec (rt, rc, ()) (fun _ _ => True) m'' ∧
       (rc = 0#32 → ∃ lkenv',
         sfOpsDenEnvFramedWf rt addrs opsRaw H2 Roots ExtFrame
           (SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)])
           false m'' envPtr lkenv' ∧ lkEnvAddQuotPure lkenv = .ok lkenv')) →
      Px (rc, ()) m''
  have hSqM : SpecMono S_q := fun _ _ _ _ _ _ ⟨h1, h2, hk⟩ hi =>
    ⟨h1, h2, fun rc m'' hr => hi _ _ (hk rc m'' hr)⟩
  have hSqL1 : sfL1WpEnv.Has "lk_env_add_quot" S_q := fun xs mx Px Xx ⟨h1, h2, hk⟩ => by
    subst h1; subst mx
    exact sfL1WpEnv_xFree "lk_env_add_quot" [i64, i64, i64] [i32]
      (rt, 0#64, envPtr, ()) m3 Px (fun _ _ _ _ => False) Xx
      (sfL1WpEnv_postMono "lk_env_add_quot" [i64, i64, i64] [i32]
        (rt, 0#64, envPtr, ()) m3 _ Px (fun _ _ _ _ => False)
        (fun ⟨rc, ⟨⟩⟩ m'' hr => hk rc m'' hr) hQWp)
  refine v2PreDeclHooks_has_addDecl_real ro Ψ hxb hΨm hL1 hSqM hSqL1
    _ m3 _ (fun _ _ _ _ => False) ?_
  dsimp only [lkCWrapVoidSpec, lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec, lkCps]
  rw [ite_eq_right h0]
  dsimp only [lkObjTagSpec]
  simp only [show isTaggedScalar 9#64 = true by decide, ↓reduceIte,
    show (lkUnbox 9#64).setWidth 32 = 4#32 by decide, ne_eq, not_true_eq_false]
  refine ⟨rfl, rfl, fun rc m'' ⟨hq, hres⟩ => ?_⟩
  replace hq := ad_qCps_to_spec hq
  dsimp only [lkExpectOkRcSpec, lkCps] at hq ⊢
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc] at hq ⊢; intro h; exact absurd h hrc
  rw [ite_eq_right hrc] at hq ⊢; have hrc0 : rc = 0#32 := Classical.not_not.mp hrc; subst hrc0
  obtain ⟨lkenv', hDen', hqOk⟩ := hres rfl
  intro _
  cases hqi : lkenv.quotInit with
  | true =>
    have hEq : lkenv' = lkenv := by
      unfold lkEnvAddQuotPure at hqOk; simp only [hqi, ↓reduceIte, Except.ok.injEq] at hqOk
      exact hqOk.symm
    rw [hEq] at hDen'
    obtain ⟨H4, _, F4, hLe24, hOwn4, _, _, _, hCore4⟩ := sfOpsDenEnvFramedWf_to_liveEnvCore hDen'
    exact ⟨budSub, bud, oc, lkenv, env, H4, F4, htr.wf_cast, htr, hal, Spec.VEnv.le_refl _,
      hLe24, hOwn4, hCore4⟩
  | false =>
    have hFr : env.constants vNameQuot = none ∧ env.constants vNameQuotMk = none ∧
        env.constants vNameQuotLift = none ∧ env.constants vNameQuotInd = none := by
      unfold lkEnvAddQuotPure at hqOk; simp only [hqi, Bool.false_eq_true, ↓reduceIte] at hqOk
      cases hchk : lkQuotCheckEqTypePure lkenv; · simp [hchk] at hqOk
      simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hqOk
      by_cases hdup : lkenv.contains (lkStrName1 "Quot") ||
          lkenv.contains (lkStrName2 "Quot" "mk") ||
          lkenv.contains (lkStrName2 "Quot" "lift") || lkenv.contains (lkStrName2 "Quot" "ind")
      · simp [hdup] at hqOk
      have hdupF := Bool.eq_false_iff.mpr hdup
      simp only [Bool.or_eq_false_iff, LkEnv.contains, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none] at hdupF
      exact ⟨by simpa [vNameQuot, lkNameToVName_lkStrName1] using hal _ hdupF.1.1.1,
             by simpa [vNameQuotMk, lkNameToVName_lkStrName2] using hal _ hdupF.1.1.2,
             by simpa [vNameQuotLift, lkNameToVName_lkStrName2] using hal _ hdupF.1.2,
             by simpa [vNameQuotInd, lkNameToVName_lkStrName2] using hal _ hdupF.2⟩
    obtain ⟨_, hAddQ, _, htr', hle⟩ :=
      lkEnvAddQuotPure_sound_trEnvCastB htr hqi hpol hFr hqOk
    obtain ⟨H4, _, F4, hLe24, hOwn4, _, _, _, hCore4⟩ := sfOpsDenEnvFramedWf_to_liveEnvCore hDen'
    exact ⟨_, _, _, lkenv', env.addQuot, H4, F4, htr'.wf_cast, htr',
      envFreshAligned_addQuot hal hAddQ, hle, hLe24, hOwn4, hCore4⟩

private theorem ad_sound_ax (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt envPtr stRaw hooks : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H2 : LkHeapMap} {envD : LkDecodeEnvData}
    {declPtr ctxRaw opsRaw : BitVec 64} {av : LkAxiomVal}
    {Roots : BitVec 64 → Prop} {RoFrame : Mem 64 → Prop}
    {m3 : Mem 64} {addrs : LkTcCallbackAddrs} {okVal : List Nat → Prop}
    (hGate : LkDeclStd3GateOk H2 envD (.axDecl av))
    (hRef : LkEnvDataReflectsLkEnv H2 envD lkenv)
    (hDecl2 : LiveDeclIn H2 declPtr (.axDecl av)) (hRootDecl : Roots declPtr)
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hal : EnvFreshAligned lkenv env) (hOpsAl : opsRaw.toNat % 8 = 0)
    (hZone3 : sfOpsDenEnvFramedZone rt addrs opsRaw H2 Roots
      (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks ctxRaw opsRaw
        RoFrame)
      [(40#64, ctxRaw), (216#64, stRaw)] m3 envPtr lkenv)
    (hOk0Ax : okVal (List.replicate av.toConstantVal.levelParams.length 0))
    (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal (.axDecl av))
    (htc : TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal
      (sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots
        (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks ctxRaw
          opsRaw RoFrame)
        [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams (.axDecl av)))
      addrs Ψ lkenv envPtr)
    (hup : envPtr ≠ 0#64 → ∃ R0, (cell64 (envPtr + 48#64) 0#64 ⋆ R0) m3)
    (hDecl : lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ sfEnvAddQuot0Spec
      (sfLeanAddAxiomGenRealSpec Ψ lkCheckNameSpec sfEnvStoreConst0Spec)
      (sfLeanAddDefnGenRealSpec Ψ lkCheckNameSpec sfEnvStoreConst0Spec)
      (sfLeanAddThmGenRealSpec Ψ lkCheckNameSpec sfEnvStoreConst0Spec)
      (lkLeanAddOpaqueSpec Ψ sfExprCheckStructuralGenSpec sfEnvStoreConst0Spec)
      (sfLeanAddMutualLocalSpec Ψ))
      (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3 (fun _ _ => True) (fun _ _ _ _ => False)) :
    let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks
      ctxRaw opsRaw RoFrame
    foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 =>
        rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧
            env.LE env' ∧
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4)
      (fun _ _ _ _ => False) := by
  intro ExtFrame
  have hKmF : KeepMetaOnFrame rt ExtFrame
      (SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)]) :=
    sfV2Capstone_keepMetaOnFrame_ctxSt rt 0#64 envPtr stRaw hooks ctxRaw opsRaw RoFrame
  have hSubLE := htr.wf_cast.sub_le
  obtain ⟨Hcur, hLeCur, hInvCur⟩ := ad_zone_liveHeapInv hZone3
  have hReachDecl : HeapReach H2 Roots declPtr := TwoZoneReach.root hRootDecl
  refine v2PreDeclHooks_has_addDecl_real ro Ψ hxb hΨm hL1 (S_quot := fun _ _ _ _ => False)
    (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ h => False.elim h)
    _ m3 _ (fun _ _ _ _ => False) ?_
  dsimp only [lkCWrapVoidSpec] at hDecl ⊢
  replace hDecl := ad_qCps_to_spec hDecl; refine ad_spec_to_qCps ?_
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec] at hDecl ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64
  · rw [ite_eq_left h0] at hDecl ⊢; intro h; exact absurd h (by decide)
  rw [ite_eq_right h0] at hDecl ⊢
  replace hDecl := ad_qCps_to_spec hDecl; refine ad_spec_to_qCps ?_
  dsimp only [lkObjTagSpec] at hDecl ⊢
  obtain ⟨vp0, hc0, cv0, hc1, hcv0⟩ := hDecl2
  have hRvp : HeapReach H2 Roots vp0 := ad_reach_child hReachDecl hc0 List.mem_cons_self
  have hRcv : HeapReach H2 Roots cv0 := ad_reach_child hRvp hc1 List.mem_cons_self
  have hc0H := ad_liftCtor hLeCur hReachDecl hc0
  have hc1H := ad_liftCtor hLeCur hRvp hc1
  rw [hc0.2.1] at hDecl ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
  rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  rw [ad_ctor_tag_det hInvCur hc0H hmH, ite_eq_right (by decide),
    ite_eq_left (by decide)] at hbr ⊢
  replace hbr := ad_qCps_to_spec hbr; refine ad_spec_to_qCps ?_
  dsimp only [sfLeanAddAxiomGenRealSpec] at hbr ⊢
  have h0' : ¬ (rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64 ∨ isTaggedScalar declPtr = true) := by
    rintro (rfl | rfl | rfl | hs); exact h0 (.inl rfl); exact h0 (.inr (.inl rfl))
    exact h0 (.inr (.inr rfl)); rw [hc0.2.1] at hs; cases hs
  rw [ite_eq_right h0'] at hbr ⊢
  replace hbr := ad_qCps_to_spec hbr; refine ad_spec_to_qCps ?_
  dsimp only [lkObjTagSpec] at hbr ⊢; rw [hc0.2.1] at hbr ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hbr ⊢
  rcases hbr with ⟨hdr2, Rh2, hmH2, hbr2⟩; refine ⟨hdr2, Rh2, hmH2, ?_⟩
  rw [ad_ctor_tag_det hInvCur hc0H hmH2, ite_eq_right (by decide)] at hbr2 ⊢
  replace hbr2 := ad_qCps_to_spec hbr2; refine ad_spec_to_qCps ?_
  dsimp only [lkFieldGetSpec] at hbr2 ⊢
  rcases hbr2 with ⟨v, Rv, hmv, hbr3⟩; refine ⟨v, Rv, hmv, ?_⟩
  have hv : v = vp0 := liveCtor_field_det hInvCur hc0H (idx := 0) (by simp) hmv; subst v
  rw [ite_eq_left (by decide)] at hbr3 ⊢
  replace hbr3 := ad_qCps_to_spec hbr3; refine ad_spec_to_qCps ?_
  dsimp only [lkCtorGetSpec] at hbr3 ⊢
  rcases hbr3 with ⟨cv, Rcv, hmcv, hbr4⟩; refine ⟨cv, Rcv, hmcv, ?_⟩
  have hcv : cv = cv0 :=
    liveCtor_field_det hInvCur hc1H (idx := 0) (by simp) (by simpa using hmcv)
  subst cv
  replace hbr4 := ad_qCps_to_spec hbr4; refine ad_spec_to_qCps ?_
  dsimp only [lkScalarU8GetSpec] at hbr4 ⊢
  rcases hbr4 with ⟨iu, Riu, hmiu, hCv⟩; refine ⟨iu, Riu, hmiu, ?_⟩
  have hiu : iu = (if av.isUnsafe then 1 else 0 : UInt8).toBitVec :=
    ad_scalar0_det hInvCur hc1H (by simpa using hmiu)
  have hsafeFlag : av.isUnsafe = false := hGate.1.1
  rw [hiu, hsafeFlag] at hCv ⊢
  simp only [Bool.false_eq_true, ↓reduceIte, show ((0 : UInt8).toBitVec.setWidth 32) = 0#32 by
    decide] at hCv ⊢
  replace hCv := ad_expVoid_to_spec hCv; refine ad_spec_to_expVoid ?_
  have hCv' := sfLeanCheckConstantValRealSpec_castB_sound_zone hndRt okVal hKmF hOpsAl hcv0
    hRcv htc hLvlB hZone3 hCv
  refine ad_checkCval_to_local hup
    (sfLeanCheckConstantValRealSpec_mono hΨm lkCheckNameSpec_mono_cic _ _ _ _ _ _ hCv' ?_)
  rintro ⟨ok1, e1, ⟨⟩⟩ m1 ⟨hq1, he1, hres1⟩
  cases ok1
  · simp only [↓reduceIte] at hq1 ⊢; intro h; exact absurd h (he1 rfl)
  simp only [Bool.true_eq_false, ↓reduceIte] at hq1 ⊢
  obtain ⟨hFresh, hnd, _, hEnv1, ty', u, htrTy, _, hTyUses, hHasTy⟩ := hres1 rfl
  have hTy0 : HasTypeCastB (fun k => k ≤ 8) bud env oc av.toConstantVal.levelParams.length
      (fun _ => 0) [] ty' (.sort u) := by
    have h := (hHasTy (List.replicate av.toConstantVal.levelParams.length 0) (by simp) hOk0Ax).2
    have hEqFn : (fun i => (List.replicate av.toConstantVal.levelParams.length 0).getD i 0) =
        fun _ => 0 := by funext i; simp [List.getD, List.getElem?_replicate]; split <;> rfl
    rwa [hEqFn] at h
  have hPolAx : Std3DeclPolicy env lkenv (.axDecl av) :=
    sfV2Capstone_ax_policy_of_gate_and_type htr hGate hRef htrTy hTy0
  replace hq1 := ad_qCps_to_spec hq1; refine ad_spec_to_qCps ?_
  refine sfEnvStoreConst0_walk_zone hKmF (ci := .axInfo av)
    ⟨vp0, hc0, cv0, hc1, hcv0⟩ hRootDecl hEnv1 hFresh (fun e m' he _ h => absurd h he)
    (fun lkenv' m2 hDen' hadd _ _ => ?_) hq1
  have hFreshV : env.constants (lkNameToVName av.toConstantVal.name) = none := hal _ hFresh
  have hSafe3 := hPolAx.2 ty' htrTy
  have hstepCast : AddDeclCastB (fun k => k ≤ 8) budSub bud env oc
      (.ax (lkNameToVName av.toConstantVal.name) av.toConstantVal.levelParams.length ty')
      (budAx8 budSub (lkNameToVName av.toConstantVal.name))
      (budAx8 bud (lkNameToVName av.toConstantVal.name))
      (env.addConstRaw (lkNameToVName av.toConstantVal.name)
        ⟨av.toConstantVal.levelParams.length, ty'⟩) := by
    simp only [VDecl.IsStd3Safe] at hSafe3
    rcases hSafe3 with ⟨hnm, huv, hty⟩ | ⟨hnm, huv, hty⟩ | ⟨hnm, huv, hty⟩
    · rw [hnm] at hFreshV ⊢; rw [hty] at hTyUses ⊢; rw [huv]
      exact .axPropext hFreshV
        (fun h0 => by simp [vPropextType, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
        (fun h0 => by simp [vPropextType, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
        (by funext c us; simp only [budAx8, hSubLE.1]) hSubLE.2
        (fun c us hne hok => by dsimp only [budAx8] at hok; rwa [ite_eq_right hne] at hok)
        (fun _ _ h => h) (fun _ _ h => h)
    · rw [hnm] at hFreshV ⊢; rw [hty] at hTyUses ⊢; rw [huv]
      exact .axQuotSound hFreshV
        (fun h0 => by simp [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
        (fun h0 => by simp [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
        (fun h0 => by simp [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
        (by funext c us; simp only [budAx8, hSubLE.1]) hSubLE.2
        (fun c us hne hok => by dsimp only [budAx8] at hok; rwa [ite_eq_right hne] at hok)
        (fun _ _ h => h) (fun _ _ h => h)
        (fun u hok => by
          dsimp only [budAx8] at hok; rw [ite_eq_left rfl] at hok; exact hok u List.mem_cons_self)
    · rw [hnm] at hFreshV ⊢; rw [hty] at hTyUses ⊢; rw [huv]
      exact .axClassicalChoice hFreshV
        (fun h0 => by simp [vClassicalChoiceType, VExpr.hasConst, h0] at hTyUses)
        (by funext c us; simp only [budAx8, hSubLE.1]) hSubLE.2
        (fun c us hne hok => by dsimp only [budAx8] at hok; rwa [ite_eq_right hne] at hok)
        (fun _ _ h => h) (fun _ _ h => h)
        (fun u hok => by
          dsimp only [budAx8] at hok; rw [ite_eq_left rfl] at hok; exact hok u List.mem_cons_self)
  have hwf' := WFStd3CastB.decl htr.wf_cast hstepCast
  have hle := hstepCast.le
  have htr' := trEnvCastB_addConst_cic htr hwf' hle hadd hnd htrTy
    (by simp [Spec.VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal])
    (fun _ hc => by cases hc)
  obtain ⟨H4, _, F4, hLe24, hOwn4, _, _, _, hCore4⟩ := sfOpsDenEnvFramedWf_to_liveEnvCore hDen'
  exact ⟨_, _, _, lkenv', _, H4, F4, hwf', htr', envFreshAligned_addConstRaw hal hadd, hle,
    hLe24, hOwn4, hCore4⟩

private theorem ad_sound_defn (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt envPtr stRaw hooks : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H2 : LkHeapMap} {envD : LkDecodeEnvData}
    {declPtr ctxRaw opsRaw : BitVec 64} {dv : LkDefinitionVal}
    {Roots : BitVec 64 → Prop} {RoFrame : Mem 64 → Prop}
    {m3 : Mem 64} {addrs : LkTcCallbackAddrs} {okVal : List Nat → Prop}
    (hGate : LkDeclStd3GateOk H2 envD (.defnDecl dv))
    (hRef : LkEnvDataReflectsLkEnv H2 envD lkenv)
    (hDecl2 : LiveDeclIn H2 declPtr (.defnDecl dv)) (hRootDecl : Roots declPtr)
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hal : EnvFreshAligned lkenv env) (hOpsAl : opsRaw.toNat % 8 = 0)
    (hZone3 : sfOpsDenEnvFramedZone rt addrs opsRaw H2 Roots
      (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks ctxRaw opsRaw
        RoFrame)
      [(40#64, ctxRaw), (216#64, stRaw)] m3 envPtr lkenv)
    (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal (.defnDecl dv))
    (htc : TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal
      (sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots
        (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks ctxRaw
          opsRaw RoFrame)
        [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams (.defnDecl dv)))
      addrs Ψ lkenv envPtr)
    (hup : envPtr ≠ 0#64 → ∃ R0, (cell64 (envPtr + 48#64) 0#64 ⋆ R0) m3)
    (hDecl : lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ sfEnvAddQuot0Spec
      (sfLeanAddAxiomGenRealSpec Ψ lkCheckNameSpec sfEnvStoreConst0Spec)
      (sfLeanAddDefnGenRealSpec Ψ lkCheckNameSpec sfEnvStoreConst0Spec)
      (sfLeanAddThmGenRealSpec Ψ lkCheckNameSpec sfEnvStoreConst0Spec)
      (lkLeanAddOpaqueSpec Ψ sfExprCheckStructuralGenSpec sfEnvStoreConst0Spec)
      (sfLeanAddMutualLocalSpec Ψ))
      (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3 (fun _ _ => True) (fun _ _ _ _ => False)) :
    let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks
      ctxRaw opsRaw RoFrame
    foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 =>
        rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧
            env.LE env' ∧
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4)
      (fun _ _ _ _ => False) := by
  intro ExtFrame
  have hKmF : KeepMetaOnFrame rt ExtFrame
      (SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)]) :=
    sfV2Capstone_keepMetaOnFrame_ctxSt rt 0#64 envPtr stRaw hooks ctxRaw opsRaw RoFrame
  have hSubLE := htr.wf_cast.sub_le
  obtain ⟨Hcur, hLeCur, hInvCur⟩ := ad_zone_liveHeapInv hZone3
  have hReachDecl : HeapReach H2 Roots declPtr := TwoZoneReach.root hRootDecl
  have hpol : Std3DeclPolicy env lkenv (.defnDecl dv) :=
    lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook hGate hRef (fun _ _ h => by cases h)
  obtain ⟨hsafeFlag, hHooksDf⟩ := hpol
  refine v2PreDeclHooks_has_addDecl_real ro Ψ hxb hΨm hL1 (S_quot := fun _ _ _ _ => False)
    (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ h => False.elim h)
    _ m3 _ (fun _ _ _ _ => False) ?_
  dsimp only [lkCWrapVoidSpec] at hDecl ⊢
  replace hDecl := ad_qCps_to_spec hDecl; refine ad_spec_to_qCps ?_
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec] at hDecl ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64
  · rw [ite_eq_left h0] at hDecl ⊢; intro h; exact absurd h (by decide)
  rw [ite_eq_right h0] at hDecl ⊢
  replace hDecl := ad_qCps_to_spec hDecl; refine ad_spec_to_qCps ?_
  dsimp only [lkObjTagSpec] at hDecl ⊢
  obtain ⟨vp0, hc0, cv0, val0, hp0, ap0, hc1, hcv0, hval0, hhints0, hall0⟩ := hDecl2
  have hRvp : HeapReach H2 Roots vp0 := ad_reach_child hReachDecl hc0 List.mem_cons_self
  have hRcv : HeapReach H2 Roots cv0 := ad_reach_child hRvp hc1 List.mem_cons_self
  have hRval : HeapReach H2 Roots val0 :=
    ad_reach_child hRvp hc1 (List.mem_cons_of_mem _ List.mem_cons_self)
  have hc0H := ad_liftCtor hLeCur hReachDecl hc0
  have hc1H := ad_liftCtor hLeCur hRvp hc1
  rw [hc0.2.1] at hDecl ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
  rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  rw [ad_ctor_tag_det hInvCur hc0H hmH, ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_left (by decide)] at hbr ⊢
  replace hbr := ad_qCps_to_spec hbr; refine ad_spec_to_qCps ?_
  dsimp only [sfLeanAddDefnGenRealSpec] at hbr ⊢
  have h0' : ¬ (rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64 ∨ isTaggedScalar declPtr = true) := by
    rintro (rfl | rfl | rfl | hs); exact h0 (.inl rfl); exact h0 (.inr (.inl rfl))
    exact h0 (.inr (.inr rfl)); rw [hc0.2.1] at hs; cases hs
  rw [ite_eq_right h0'] at hbr ⊢
  replace hbr := ad_qCps_to_spec hbr; refine ad_spec_to_qCps ?_
  dsimp only [lkObjTagSpec] at hbr ⊢; rw [hc0.2.1] at hbr ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hbr ⊢
  rcases hbr with ⟨hdr2, Rh2, hmH2, hbr2⟩; refine ⟨hdr2, Rh2, hmH2, ?_⟩
  rw [ad_ctor_tag_det hInvCur hc0H hmH2, ite_eq_right (by decide)] at hbr2 ⊢
  replace hbr2 := ad_qCps_to_spec hbr2; refine ad_spec_to_qCps ?_
  dsimp only [lkFieldGetSpec] at hbr2 ⊢
  rcases hbr2 with ⟨v, Rv, hmv, hbr3⟩; refine ⟨v, Rv, hmv, ?_⟩
  have hv : v = vp0 := liveCtor_field_det hInvCur hc0H (idx := 0) (by simp) hmv; subst v
  replace hbr3 := ad_qCps_to_spec hbr3; refine ad_spec_to_qCps ?_
  dsimp only [lkCtorGetSpec] at hbr3 ⊢
  rcases hbr3 with ⟨cv, Rcv, hmcv, hbr4⟩; refine ⟨cv, Rcv, hmcv, ?_⟩
  have hcv : cv = cv0 :=
    liveCtor_field_det hInvCur hc1H (idx := 0) (by simp) (by simpa using hmcv)
  subst cv
  replace hbr4 := ad_qCps_to_spec hbr4; refine ad_spec_to_qCps ?_
  dsimp only [lkFieldGetSpec] at hbr4 ⊢
  rcases hbr4 with ⟨val, Rval, hmval, hbr5⟩; refine ⟨val, Rval, hmval, ?_⟩
  have hval : val = val0 := liveCtor_field_det hInvCur hc1H (idx := 1) (by simp) hmval; subst val
  replace hbr5 := ad_qCps_to_spec hbr5; refine ad_spec_to_qCps ?_
  dsimp only [lkScalarU8GetSpec] at hbr5 ⊢
  rcases hbr5 with ⟨saf, Rsaf, hmsaf, hCv⟩; refine ⟨saf, Rsaf, hmsaf, ?_⟩
  have hsaf : saf = dv.safety.toU8.toNat.toUInt8.toBitVec :=
    ad_scalar0_det hInvCur hc1H
      (show (cell (t := i8) (vp0 + BitVec.ofNat 64 (8 + [cv0, val0, hp0, ap0].length * 8)) saf ⋆
        Rsaf) m3 by simpa using hmsaf)
  rw [hsaf, hsafeFlag] at hCv ⊢
  simp only [LkDefSafety.toU8,
    show ((1#8 : BitVec 8).toNat.toUInt8.toBitVec.setWidth 32) = 1#32 by decide,
    ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32),
    ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)] at hCv ⊢
  replace hCv := ad_expVoid_to_spec hCv; refine ad_spec_to_expVoid ?_
  have hCv' := sfLeanCheckConstantValRealSpec_castB_sound_zone hndRt okVal hKmF hOpsAl hcv0
    hRcv htc (fun us hl hok => (hLvlB us hl hok).1) hZone3 hCv
  refine ad_checkCval_to_local hup
    (sfLeanCheckConstantValRealSpec_mono hΨm lkCheckNameSpec_mono_cic _ _ _ _ _ _ hCv' ?_)
  rintro ⟨ok1, e1, ⟨⟩⟩ m1 ⟨h1, he1, hres1⟩
  cases ok1
  · simp only [↓reduceIte] at h1 ⊢; intro h; exact absurd h (he1 rfl)
  simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
  obtain ⟨hFresh, hnd, _, hEnv1, ty', u, htrTy, hTyWf, hTyUses, hHasTy⟩ := hres1 rfl
  replace h1 := ad_expVoid_to_spec h1; refine ad_spec_to_expVoid ?_
  have hVal' := sfLeanCheckValHasTypeRealSpec_castB_sound_zone (pool := 0#64) hndRt okVal hKmF
    hOpsAl hcv0 hRcv htc hnd htrTy hHasTy (fun us hl hok => (hLvlB us hl hok).2) hEnv1
    (ad_zone_denExpr hEnv1 hRval hval0) h1
  refine sfLeanCheckValHasTypeRealSpec_mono hΨm _ _ _ _ _ _ hVal' ?_
  rintro ⟨ok2, e2, ⟨⟩⟩ m2 ⟨hq2, he2, hres2⟩
  cases ok2
  · simp only [↓reduceIte] at hq2 ⊢; intro h; exact absurd h (he2 rfl)
  simp only [Bool.true_eq_false, ↓reduceIte] at hq2 ⊢
  obtain ⟨hEnv2, val', htrVal, hValWf, hValUses, hValB⟩ := hres2 rfl
  replace hq2 := ad_qCps_to_spec hq2; refine ad_spec_to_qCps ?_
  refine sfEnvStoreConst0_walk_zone hKmF (ci := .defnInfo dv)
    ⟨vp0, hc0, cv0, val0, hp0, ap0, hc1, hcv0, hval0, hhints0, hall0⟩ hRootDecl hEnv2 hFresh
    (fun e m' he _ h => absurd h he) (fun lkenv' m4 hDen' hadd _ _ => ?_) hq2
  have hstepCast := ad_addDeclCastB_defn8 hSubLE (hal _ hFresh) (hHooksDf ty' val')
    hTyWf hValWf hTyUses hValUses hValB
  have hwf' := WFStd3CastB.decl htr.wf_cast hstepCast
  have hle := hstepCast.le
  have htr' := trEnvCastB_addConst_cic htr hwf' hle hadd hnd htrTy
    (by simp [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, LkConstInfo.name,
      LkConstInfo.toConstantVal])
    (fun dv0 hci _ => by injection hci with hEq; subst hEq; exact ⟨val', htrVal, Or.inr rfl⟩)
  obtain ⟨H4, _, F4, hLe24, hOwn4, _, _, _, hCore4⟩ := sfOpsDenEnvFramedWf_to_liveEnvCore hDen'
  exact ⟨_, _, _, lkenv', _, H4, F4, hwf', htr', envFreshAligned_addDefn hal hadd, hle,
    hLe24, hOwn4, hCore4⟩

private theorem ad_sound_thm (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt envPtr stRaw hooks : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H2 : LkHeapMap} {envD : LkDecodeEnvData}
    {declPtr ctxRaw opsRaw : BitVec 64} {tv : LkTheoremVal}
    {Roots : BitVec 64 → Prop} {RoFrame : Mem 64 → Prop}
    {m3 : Mem 64} {addrs : LkTcCallbackAddrs} {okVal : List Nat → Prop}
    (hGate : LkDeclStd3GateOk H2 envD (.thmDecl tv))
    (hRef : LkEnvDataReflectsLkEnv H2 envD lkenv)
    (hDecl2 : LiveDeclIn H2 declPtr (.thmDecl tv)) (hRootDecl : Roots declPtr)
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hal : EnvFreshAligned lkenv env) (hOpsAl : opsRaw.toNat % 8 = 0)
    (hZone3 : sfOpsDenEnvFramedZone rt addrs opsRaw H2 Roots
      (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks ctxRaw opsRaw
        RoFrame)
      [(40#64, ctxRaw), (216#64, stRaw)] m3 envPtr lkenv)
    (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal (.thmDecl tv))
    (htc : TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal
      (sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots
        (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks ctxRaw
          opsRaw RoFrame)
        [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams (.thmDecl tv)))
      addrs Ψ lkenv envPtr)
    (hup : envPtr ≠ 0#64 → ∃ R0, (cell64 (envPtr + 48#64) 0#64 ⋆ R0) m3)
    (hDecl : lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ sfEnvAddQuot0Spec
      (sfLeanAddAxiomGenRealSpec Ψ lkCheckNameSpec sfEnvStoreConst0Spec)
      (sfLeanAddDefnGenRealSpec Ψ lkCheckNameSpec sfEnvStoreConst0Spec)
      (sfLeanAddThmGenRealSpec Ψ lkCheckNameSpec sfEnvStoreConst0Spec)
      (lkLeanAddOpaqueSpec Ψ sfExprCheckStructuralGenSpec sfEnvStoreConst0Spec)
      (sfLeanAddMutualLocalSpec Ψ))
      (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3 (fun _ _ => True) (fun _ _ _ _ => False)) :
    let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks
      ctxRaw opsRaw RoFrame
    foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 =>
        rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧
            env.LE env' ∧
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4)
      (fun _ _ _ _ => False) := by
  intro ExtFrame
  have hKmF : KeepMetaOnFrame rt ExtFrame
      (SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)]) :=
    sfV2Capstone_keepMetaOnFrame_ctxSt rt 0#64 envPtr stRaw hooks ctxRaw opsRaw RoFrame
  have hSubLE := htr.wf_cast.sub_le
  obtain ⟨Hcur, hLeCur, hInvCur⟩ := ad_zone_liveHeapInv hZone3
  have hReachDecl : HeapReach H2 Roots declPtr := TwoZoneReach.root hRootDecl
  have hpol : Std3DeclPolicy env lkenv (.thmDecl tv) :=
    lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook hGate hRef (fun _ _ h => by cases h)
  refine v2PreDeclHooks_has_addDecl_real ro Ψ hxb hΨm hL1 (S_quot := fun _ _ _ _ => False)
    (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ h => False.elim h)
    _ m3 _ (fun _ _ _ _ => False) ?_
  dsimp only [lkCWrapVoidSpec] at hDecl ⊢
  replace hDecl := ad_qCps_to_spec hDecl; refine ad_spec_to_qCps ?_
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec] at hDecl ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64
  · rw [ite_eq_left h0] at hDecl ⊢; intro h; exact absurd h (by decide)
  rw [ite_eq_right h0] at hDecl ⊢
  replace hDecl := ad_qCps_to_spec hDecl; refine ad_spec_to_qCps ?_
  dsimp only [lkObjTagSpec] at hDecl ⊢
  obtain ⟨vp0, hc0, cv0, val0, ap0, hc1, hcv0, hval0, hall0⟩ := hDecl2
  obtain ⟨nm0, lps0, ty0, hcCv, hnm0, hlps0, hty0⟩ := hcv0
  have hRvp : HeapReach H2 Roots vp0 := ad_reach_child hReachDecl hc0 List.mem_cons_self
  have hRcv : HeapReach H2 Roots cv0 := ad_reach_child hRvp hc1 List.mem_cons_self
  have hRval : HeapReach H2 Roots val0 :=
    ad_reach_child hRvp hc1 (List.mem_cons_of_mem _ List.mem_cons_self)
  have hRty : HeapReach H2 Roots ty0 :=
    ad_reach_child hRcv hcCv
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hc0H := ad_liftCtor hLeCur hReachDecl hc0
  have hc1H := ad_liftCtor hLeCur hRvp hc1
  have hcCvH := ad_liftCtor hLeCur hRcv hcCv
  rw [hc0.2.1] at hDecl ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
  rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  rw [ad_ctor_tag_det hInvCur hc0H hmH, ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at hbr ⊢
  replace hbr := ad_qCps_to_spec hbr; refine ad_spec_to_qCps ?_
  dsimp only [sfLeanAddThmGenRealSpec] at hbr ⊢
  have h0' : ¬ (rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64 ∨ isTaggedScalar declPtr = true) := by
    rintro (rfl | rfl | rfl | hs); exact h0 (.inl rfl); exact h0 (.inr (.inl rfl))
    exact h0 (.inr (.inr rfl)); rw [hc0.2.1] at hs; cases hs
  rw [ite_eq_right h0'] at hbr ⊢
  replace hbr := ad_qCps_to_spec hbr; refine ad_spec_to_qCps ?_
  dsimp only [lkObjTagSpec] at hbr ⊢; rw [hc0.2.1] at hbr ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hbr ⊢
  rcases hbr with ⟨hdr2, Rh2, hmH2, hbr2⟩; refine ⟨hdr2, Rh2, hmH2, ?_⟩
  rw [ad_ctor_tag_det hInvCur hc0H hmH2, ite_eq_right (by decide)] at hbr2 ⊢
  replace hbr2 := ad_qCps_to_spec hbr2; refine ad_spec_to_qCps ?_
  dsimp only [lkFieldGetSpec] at hbr2 ⊢
  rcases hbr2 with ⟨v, Rv, hmv, hbr3⟩; refine ⟨v, Rv, hmv, ?_⟩
  have hv : v = vp0 := liveCtor_field_det hInvCur hc0H (idx := 0) (by simp) hmv; subst v
  rw [ite_eq_left (by decide)] at hbr3 ⊢
  by_cases hops : opsRaw = 0#64
  · rw [ite_eq_left hops] at hbr3 ⊢; intro h; exact absurd h (by decide)
  rw [ite_eq_right hops] at hbr3 ⊢
  rcases hbr3 with ⟨ipFn, Rip, hmip, hbr4⟩; refine ⟨ipFn, Rip, hmip, ?_⟩
  by_cases hip0 : ipFn = 0#64
  · rw [ite_eq_left hip0] at hbr4 ⊢; intro h; exact absurd h (by decide)
  rw [ite_eq_right hip0] at hbr4 ⊢
  replace hbr4 := ad_qCps_to_spec hbr4; refine ad_spec_to_qCps ?_
  dsimp only [lkCtorGetSpec] at hbr4 ⊢
  rcases hbr4 with ⟨cv, Rcv, hmcv, hbr5⟩; refine ⟨cv, Rcv, hmcv, ?_⟩
  have hcv : cv = cv0 :=
    liveCtor_field_det hInvCur hc1H (idx := 0) (by simp) (by simpa using hmcv)
  subst cv
  replace hbr5 := ad_qCps_to_spec hbr5; refine ad_spec_to_qCps ?_
  dsimp only [lkFieldGetSpec] at hbr5 ⊢
  rcases hbr5 with ⟨ty, Rty, hmty, hbr6⟩; refine ⟨ty, Rty, hmty, ?_⟩
  have hty : ty = ty0 := liveCtor_field_det hInvCur hcCvH (idx := 2) (by simp) hmty; subst ty
  replace hbr6 := ad_qCps_to_spec hbr6; refine ad_spec_to_qCps ?_
  dsimp only [lkFieldGetSpec] at hbr6 ⊢
  rcases hbr6 with ⟨val, Rval, hmval, hCv⟩; refine ⟨val, Rval, hmval, ?_⟩
  have hval : val = val0 := liveCtor_field_det hInvCur hc1H (idx := 1) (by simp) hmval; subst val
  replace hCv := ad_expVoid_to_spec hCv; refine ad_spec_to_expVoid ?_
  have hCv' := sfLeanCheckConstantValRealSpec_castB_sound_zone hndRt okVal hKmF hOpsAl
    ⟨nm0, lps0, ty0, hcCv, hnm0, hlps0, hty0⟩ hRcv htc (fun us hl hok => (hLvlB us hl hok).1)
    hZone3 hCv
  refine ad_checkCval_to_local hup
    (sfLeanCheckConstantValRealSpec_mono hΨm lkCheckNameSpec_mono_cic _ _ _ _ _ _ hCv' ?_)
  rintro ⟨ok1, e1, ⟨⟩⟩ m1 ⟨h1, he1, hres1⟩
  cases ok1
  · simp only [↓reduceIte] at h1 ⊢; intro h; exact absurd h (he1 rfl)
  simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
  obtain ⟨hFresh, hnd, hLcTy, hEnv1, ty', u, htrTy, hTyWf, hTyUses, hHasTy⟩ := hres1 rfl
  dsimp only [lkExpBoolCps, lkCps, lkTcIsPropSpec] at h1 ⊢
  rcases h1 with ⟨pFn, tcP, oeP, RP, hmP, hkP⟩
  have hSlots1 := ad_zone_ops_slot hEnv1
  have rflPFn : pFn = addrs.isPropFn := hSlots1.1 pFn _ (by fperm hmP); subst rflPFn
  have rflTcP : tcP = addrs.tcCtx := hSlots1.2 tcP _ (by fperm hmP); subst rflTcP
  obtain ⟨mRP, mOP, hmPT, hmOP, hFrameP⟩ := sep_err_zero_frame
    (P := cell64 (opsRaw + 16#64) addrs.isPropFn ⋆ cell64 (opsRaw + 40#64) addrs.tcCtx)
    (fun a b ha hb => by
      obtain ⟨a1, a2, hua, _, ha1, ha2⟩ := sep_iff.mp ha
      obtain ⟨b1, b2, hub, _, hb1, hb2⟩ := sep_iff.mp hb
      rw [← hua, ← hub, ha1.symm.trans hb1, ha2.symm.trans hb2])
    (by simpa only [sep_assoc] using hmP)
  refine ⟨addrs.isPropFn, addrs.tcCtx, oeP, Eq mRP, by simpa only [sep_assoc] using hmPT,
    fun mwP hmwP => ?_⟩
  obtain ⟨hmwPR, hmwPO⟩ := hFrameP mwP (by simpa only [sep_assoc] using hmwP)
  have hEnvW := ad_zone_err_zero_stable hEnv1 hmOP hmwPO
  have hCallP := htc.is_prop_cast hEnvW (ad_zone_denExpr hEnvW hRty hty0) hLcTy htrTy hHasTy
    (hkP mwP (by simpa only [sep_assoc] using hmwPR))
  refine hΨm _ _ _ _ _ _ _ hCallP fun ⟨rP, ⟨⟩⟩ m2 ⟨⟨eP, ReP, hmeP, hbrP⟩, hSP'⟩ => ?_
  refine ⟨eP, ReP, hmeP, ?_⟩
  by_cases heP : eP ≠ 0#32; · rw [ite_eq_left heP] at hbrP ⊢; intro h; exact absurd h heP
  rw [ite_eq_right heP] at hbrP ⊢; have heP0 : eP = 0#32 := Classical.not_not.mp heP; subst heP0
  by_cases hrP : rP = 0#32
  · subst hrP
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.true_eq_false, ↓reduceIte] at hbrP ⊢
    intro h; exact absurd h (by decide)
  simp only [ne_eq, hrP, not_false_eq_true, decide_true, Bool.true_eq_false, ↓reduceIte] at hbrP ⊢
  obtain ⟨hPropTy, hEnv2, _⟩ := hSP' ⟨ReP, hmeP⟩ hrP
  replace hbrP := ad_expVoid_to_spec hbrP; refine ad_spec_to_expVoid ?_
  have hVal' := sfLeanCheckValHasTypeRealSpec_castB_sound_zone (pool := 0#64) (u := .zero) hndRt
    okVal hKmF hOpsAl ⟨nm0, lps0, ty0, hcCv, hnm0, hlps0, hty0⟩ hRcv htc hnd htrTy
    (fun us hl hok => ⟨Nat.zero_le 8, hPropTy us hl hok⟩)
    (fun us hl hok => (hLvlB us hl hok).2) hEnv2 (ad_zone_denExpr hEnv2 hRval hval0) hbrP
  refine sfLeanCheckValHasTypeRealSpec_mono hΨm _ _ _ _ _ _ hVal' ?_
  rintro ⟨ok2, e2, ⟨⟩⟩ m4 ⟨hq2, he2, hres2⟩
  cases ok2
  · simp only [↓reduceIte] at hq2 ⊢; intro h; exact absurd h (he2 rfl)
  simp only [Bool.true_eq_false, ↓reduceIte] at hq2 ⊢
  obtain ⟨hEnv3, val', htrVal, hValWf, hValUses, hValB⟩ := hres2 rfl
  refine sfEnvStoreConst0_walk_zone hKmF (ci := .thmInfo tv)
    ⟨vp0, hc0, cv0, val0, ap0, hc1, ⟨nm0, lps0, ty0, hcCv, hnm0, hlps0, hty0⟩, hval0, hall0⟩
    hRootDecl hEnv3 hFresh (fun e m' he _ h => absurd h he)
    (fun lkenv' m5 hDen' hadd _ _ => ?_) hq2
  have hFreshV : env.constants (lkNameToVName tv.toConstantVal.name) = none := hal _ hFresh
  let nm := lkNameToVName tv.toConstantVal.name
  let uv := tv.toConstantVal.levelParams.length
  have hstepCast : AddDeclCastB (fun k => k ≤ 8) budSub bud env oc (.thm nm uv ty' val')
      (budThm8 budSub nm okVal) (budThm8 bud nm okVal) (env.addConstRaw nm ⟨uv, ty'⟩) :=
    .thm hFreshV (hpol ty' val') hTyWf hValWf hTyUses hValUses
      (by funext c us; simp only [budThm8, hSubLE.1]) hSubLE.2
      (fun c us hne hok => by dsimp only [budThm8] at hok; rwa [ite_eq_right hne] at hok)
      (fun _ _ h => h) (fun _ _ h => h)
      (fun us hlen hok => by
        dsimp only [budThm8] at hok; rw [ite_eq_left rfl] at hok; exact hValB us hlen hok)
  have hwf' := WFStd3CastB.decl htr.wf_cast hstepCast
  have hle := hstepCast.le
  have htr' := trEnvCastB_addConst_cic htr hwf' hle hadd hnd htrTy
    (by simp [nm, uv, Spec.VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal])
    (fun _ hc => by cases hc)
  obtain ⟨H4, _, F4, hLe24, hOwn4, _, _, _, hCore4⟩ := sfOpsDenEnvFramedWf_to_liveEnvCore hDen'
  exact ⟨_, _, _, lkenv', _, H4, F4, hwf', htr', envFreshAligned_addConstRaw hal hadd, hle,
    hLe24, hOwn4, hCore4⟩

public section

/-- **All-`4` Non-Inductive `lk_env_add_decl` Soundness (`sfV2Leaf_addDecl_nonInd_sound`):**
discharges `hAdSound` on ALL `4` non-inductive supported decl kinds (`axDecl`, `defnDecl`,
`thmDecl`, `quotDecl`) directly inside `foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks` with:
- **ZERO `h438`** (eliminated right after `sfLeanCheckConstantValRealSpec_castB_sound_zone` via
  `sfV2Capstone_ax_policy_of_gate_and_type`!),
- **ZERO `hNonHook`** (via `lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook`),
- **ZERO `hRef`** (via `LkEnvDataReflectsLkEnv`),
- **ZERO `ExtraLivePinSafe`**, **ZERO `CodeSpec.Conforms`**, **ZERO `lkAddDeclIndFullEnv`**! -/
theorem sfV2Leaf_addDecl_nonInd_sound (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    {rt envPtr stRaw hooks : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H2 : LkHeapMap} {envD : LkDecodeEnvData}
    {declPtr ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64} {decl : LkDecl}
    {Roots : BitVec 64 → Prop} {RoFrame : Mem 64 → Prop}
    {m3 : Mem 64} {Q3 : Post [i32]}
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    (hGate : LkDeclStd3GateOk H2 envD decl)
    (hRef : LkEnvDataReflectsLkEnv H2 envD lkenv)
    (hSup : SfSupportedDecl decl)
    (hDecl2 : LiveDeclIn H2 declPtr decl) (hRootDecl : Roots declPtr)
    (hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3)
    (hOpsAl : opsRaw.toNat % 8 = 0)
    (addrs : LkTcCallbackAddrs)
    (_hAddrsEq : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (hZone3 : sfOpsDenEnvFramedZone rt addrs opsRaw H2 Roots
      (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks ctxRaw opsRaw
        RoFrame)
      [(40#64, ctxRaw), (216#64, stRaw)] m3 envPtr lkenv)
    (hTc : ∃ okVal,
      (∀ av, decl = .axDecl av → okVal (List.replicate av.toConstantVal.levelParams.length 0)) ∧
      LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal decl ∧
      TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal
        (sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots
          (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks ctxRaw
            opsRaw RoFrame)
          [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams decl))
        addrs Ψ lkenv envPtr)
    (hPre0 : sfEnvAddDecl0Spec Ψ (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun _ _ => True) (fun _ _ _ _ => False))
    (hPre3 : lkCps (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
      (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) Q3 m3) :
    let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks
      ctxRaw opsRaw RoFrame
    foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 =>
        Q3 (rc, ()) m4 ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧
            env.LE env' ∧
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
      (fun _ _ _ _ => False) := by
  have hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup :=
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have h5 := sfV2Capstone_preDeclHooks_has_all5 ro Ψ hxb hL1 hShortNm hGd hΨM hΨA hM0 hA0
  have hHasExt := h5.2.2.2.2.1
  have hMonoDH := h5.2.2.2.2.2.1
  have hConjDH : v2ObsEnvConj (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks) := h5.2.2.2.2.2.2
  have hCall1 := hHasExt (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3 Q3
    (fun _ _ _ _ => False) hPre3
  obtain ⟨okVal, hOk0Ax, hLvlB, htc⟩ := hTc
  obtain ⟨hup, hDecl⟩ := hPre0
  have hCall2 : foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 =>
        rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧
            env.LE env' ∧
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆
              SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks ctxRaw
                opsRaw RoFrame ⋆ F4) m4)
      (fun _ _ _ _ => False) := by
    cases decl with
    | opaqueDecl _ => exact False.elim hSup
    | mutualDefnDecl _ => exact False.elim hSup
    | inductDecl lps np tys isU => exact absurd rfl (hNotInd lps np tys isU)
    | quotDecl =>
      exact ad_sound_quot ro Ψ hxb hΨm hL1 hndRt hGate hRef hDecl2 hInv3.2.1 hInv3.2.2.1 hZone3
        hDecl
    | axDecl av =>
      exact ad_sound_ax ro Ψ hxb hΨm hL1 hndRt hGate hRef hDecl2 hRootDecl hInv3.2.1 hInv3.2.2.1
        hOpsAl hZone3 (hOk0Ax av rfl) hLvlB htc hup hDecl
    | defnDecl dv =>
      exact ad_sound_defn ro Ψ hxb hΨm hL1 hndRt hGate hRef hDecl2 hRootDecl hInv3.2.1 hInv3.2.2.1
        hOpsAl hZone3 hLvlB htc hup hDecl
    | thmDecl tv =>
      exact ad_sound_thm ro Ψ hxb hΨm hL1 hndRt hGate hRef hDecl2 hRootDecl hInv3.2.1 hInv3.2.2.1
        hOpsAl hZone3 hLvlB htc hup hDecl
  exact hMonoDH _ _ _ _ _ _ _ _ (fun _ _ h => h) (hConjDH hCall1 hCall2)

/-! ## 3. Compiled `.inductDecl` Soundness (`sfV2Leaf_addDecl_ind_sound`) -/

/-- **Compiled `.inductDecl` `hAdSound` Discharge (`sfV2Leaf_addDecl_ind_sound`):**
directly walks `foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"` on `.inductDecl`
into `lean__add_decl_tc_add_inductive` -> `Ψ pAI` (`lk_sf_v2_ad_add_inductive`) and plugs
`sfV2Capstone_indExtract_to_wfStd3`! -/
theorem sfV2Leaf_addDecl_ind_sound (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    {rt envPtr stRaw hooks : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H2 : LkHeapMap}
    {declPtr ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    {Roots : BitVec 64 → Prop} {RoFrame F2 : Mem 64 → Prop}
    {m3 : Mem 64} {Q3 : Post [i32]}
    (hDecl2 : LiveDeclIn H2 declPtr (.inductDecl lps np tys isU))
    (hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3)
    (hm3 : (LkLiveHeapInvCore rt H2 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      lkEnvLiveMem H2 envPtr lkenv ⋆
      SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks ctxRaw opsRaw
        RoFrame ⋆ F2) m3)
    (hIndCb : ∀ mW,
      (cell64 (opsRaw + 32#64) pAI ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
        cell (t := i32) (opsRaw + 48#64) 0#32 ⋆
        (LkLiveHeapInvCore rt H2 ⋆
         cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
         cell64 (opsRaw + 24#64) pDE ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆
         lkEnvLiveMem H2 envPtr lkenv ⋆
         SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks ctxRaw opsRaw
           RoFrame ⋆ F2)) mW →
      Ψ pAI [i64, i64, i64, i64, i64, i64] [i32]
        (ctxRaw, rt, 0#64, envPtr, declPtr, opsRaw + 48#64, ()) mW
        (fun (rc, ()) m4 =>
          ∃ (eb : BitVec 32) (Re : Mem 64 → Prop),
            (cell (t := i32) (opsRaw + 48#64) eb ⋆ Re) m4 ∧
            (rc = 0#32 → eb = 0#32 →
              ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv)
                (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
                v2IndExtractOutcome.{10} (fun k => k ≤ 8) budSub bud env oc vd okInd lkenv' ∧
                ((vd.largeElim = true → vd.CanLargeElim) ∧
                 (vd.CanLargeElim → vd.largeElim = true)) ∧
                LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
                SfScratchOwned (sfScratchOwn rt)
                  [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m4 ∧
                (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
                  region opsRaw 56 ⋆
                  SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks
                    ctxRaw opsRaw RoFrame ⋆ F4) m4))
        (fun _ _ _ _ => False))
    (hPre3 : lkCps (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
      (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) Q3 m3) :
    let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks
      ctxRaw opsRaw RoFrame
    foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 =>
        Q3 (rc, ()) m4 ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧
            env.LE env' ∧
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt)
              [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m4 ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
      (fun _ _ _ _ => False) := by
  intro ExtFrame
  have hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup :=
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have h5 := sfV2Capstone_preDeclHooks_has_all5 ro Ψ hxb hL1 hShortNm hGd hΨM hΨA hM0 hA0
  have hHasExt := h5.2.2.2.2.1
  have hMonoDH := h5.2.2.2.2.2.1
  have hConjDH : v2ObsEnvConj (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks) := h5.2.2.2.2.2.2
  have hCall1 := hHasExt (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3 Q3
    (fun _ _ _ _ => False) hPre3
  have hCall2 : foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 =>
        rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧
            env.LE env' ∧
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt)
              [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m4 ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4)
      (fun _ _ _ _ => False) := by
    refine v2PreDeclHooks_has_addDecl_real ro Ψ hxb hΨm hL1 (S_quot := fun _ _ _ _ => False)
      (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ h => False.elim h)
      _ m3 _ (fun _ _ _ _ => False) ?_
    dsimp only [lkCWrapVoidSpec, lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec, lkCps]
    by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64
    · rw [ite_eq_left h0]; intro h; exact absurd h (by decide)
    rw [ite_eq_right h0]
    rcases hDecl2 with ⟨_, _, _, hcD, _, _, _⟩
    obtain ⟨_, _, oD, hoD, htD, _, _⟩ := liveCtor_extract_lt hcD
    obtain ⟨Fobj, hFobj⟩ := lkLiveHeapInv_obj_sep hInv3.2.2.2.2.1 hoD
    obtain ⟨FhD, hFhD⟩ := lkHeapObj_hdr_sep hFobj
    dsimp only [lkObjTagSpec]; rw [hcD.2.1]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨oD.hdr, FhD, hFhD, ?_⟩
    have htag6 : oD.hdr.tag.setWidth 32 = 6#32 := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, htD]; rfl
    rw [htag6]
    simp only [show (6#32 : BitVec 32) ≠ 4#32 by decide, show (6#32 : BitVec 32) ≠ 0#32 by decide,
      show (6#32 : BitVec 32) ≠ 1#32 by decide, show (6#32 : BitVec 32) ≠ 2#32 by decide,
      show (6#32 : BitVec 32) ≠ 3#32 by decide, show (6#32 : BitVec 32) ≠ 5#32 by decide,
      ↓reduceIte]
    dsimp only [lkTcAddInductiveSpec]
    by_cases hops : opsRaw = 0#64
    · rw [ite_eq_left hops]; intro h; exact absurd h (by decide)
    rw [ite_eq_right hops]
    unfold lkAddDeclTcOpsMem at hm3
    refine ⟨pAI, _, by fperm hm3, ?_⟩
    by_cases hp0 : pAI = 0#64
    · rw [ite_eq_left hp0]; intro h; exact absurd h (by decide)
    rw [ite_eq_right hp0]
    refine ⟨ctxRaw, 0#32, _, by fperm hm3, fun mW hmW => ?_⟩
    refine hΨm _ _ _ _ _ _ _ (hIndCb mW (by fperm hmW)) ?_
    rintro ⟨rc, ⟨⟩⟩ m4 ⟨eb, Re, hme, hOk⟩
    by_cases hrc : rc ≠ 0#32
    · rw [ite_eq_left hrc]; intro h; exact absurd h hrc
    rw [ite_eq_right hrc]; have hrc0 : rc = 0#32 := Classical.not_not.mp hrc; subst hrc0
    refine ⟨eb, Re, hme, ?_⟩
    by_cases heb : eb ≠ 0#32
    · rw [ite_eq_left heb]; intro h; exact absurd h heb
    rw [ite_eq_right heb]; have heb0 : eb = 0#32 := Classical.not_not.mp heb; subst heb0
    intro _
    obtain ⟨vd, okInd, lkenv', H4, F4, hOut, hRep, hLe24, hOwn4, hCore4⟩ := hOk rfl rfl
    obtain ⟨budSub', bud', oc', env', hwf', htr', hal', hle'⟩ :=
      sfV2Capstone_indExtract_to_wfStd3 hOut hRep
    exact ⟨budSub', bud', oc', lkenv', env', H4, F4, hwf', htr', hal', hle', hLe24, hOwn4, hCore4⟩
  exact hMonoDH _ _ _ _ _ _ _ _ (fun _ _ h => h) (hConjDH hCall1 hCall2)

/-! ## 4. Dynamic 12-Pin Mode-V (`mv_kissat_cic`, `workCap = 8192, stubRet = 20`) Specialization -/

/-- **Dynamic 12-Pin Mode-V (`hooks = blk + 400#64`) Non-Inductive `lk_env_add_decl` Soundness
(`sfV2Leaf_addDecl_nonInd_mvDyn12Pin_sound`):**
directly chains `sfV2Capstone_mv_dyn12pin_tcSoundOpsBCast` (MR 163/173 dynamic 12-pin
`mv_kissat_cic`, `workCap = 8192`, `stubRet = 20`) into `sfV2Leaf_addDecl_nonInd_sound`! -/
theorem sfV2Leaf_addDecl_nonInd_mvDyn12Pin_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    {Frame : Type} {C : NativeBinSyntaxCodec} {symIdx : VExpr}
    (Ψexec : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ_tc : CodeSpecEnv} (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨtcLe : CodeSpecLe Ψ_tc (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro))
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    {rt blk envPtr stRaw : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H2 : LkHeapMap} {envD : LkDecodeEnvData}
    {declPtr ctxRaw opsRaw pChk pES pIP pDE pAI tc : BitVec 64} {decl : LkDecl}
    {Roots : BitVec 64 → Prop} {RoFrame : Mem 64 → Prop}
    {okVal : List Nat → Prop} {m3 : Mem 64} {Q3 : Post [i32]}
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    (hGate : LkDeclStd3GateOk H2 envD decl)
    (hRef : LkEnvDataReflectsLkEnv H2 envD lkenv)
    (hSup : SfSupportedDecl decl)
    (hDecl2 : LiveDeclIn H2 declPtr decl) (hRootDecl : Roots declPtr)
    (hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3)
    (hOpsAl : opsRaw.toNat % 8 = 0)
    (addrs : LkTcCallbackAddrs)
    (hAddrsEq : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (hAdRo : SfV2AdOpsRoMatch ro pChk pES pIP pDE)
    (hZone3 : sfOpsDenEnvFramedZone rt addrs opsRaw H2 Roots
      (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw (blk + 400#64)
        ctxRaw opsRaw RoFrame)
      [(40#64, ctxRaw), (216#64, stRaw)] m3 envPtr lkenv)
    (hOk0Ax : ∀ av, decl = .axDecl av →
      okVal (List.replicate av.toConstantVal.levelParams.length 0))
    (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal decl)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hNonEmpty : ∀ lps : List LkName, ∃ us, us.length = lps.length ∧ okVal us)
    {invH : (Nat → Nat) → LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hDet : ∀ {v1 v2 H1 H2' Fr1 Fr2 lps k1 k2 m p e1 e2},
      invH v1 H1 Fr1 .empty lps k1 m → invH v2 H2' Fr2 .empty lps k2 m →
      LiveExprIn H1 p e1 → LiveExprIn H2' p e2 → e1 = e2)
    (hCfgOf : ∀ (v : Nat → Nat),
      ∃ cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0),
        cfg.base.tc = tc ∧
        (∀ (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
            (headPin : Option (BitVec 64)) (ngPfx ngIdx : BitVec 64) (pfxNm : LkName)
            (Δ : VLCtx) (lps : List LkName) (k : Nat)
            (raw e : BitVec 64) (eE : LkExpr) (cb cbCtx : BitVec 64)
            (inHook wpMode : BitVec 32) (hits misses rej fuel0 : BitVec 64) (capRaw : Nat)
            (Fcall : Mem 64 → Prop) (m2 : Mem 64) (Q : Post [i64]),
          (∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0) →
          LkExtFramed A Fcall → LiveExprIn H e eE →
          cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
          raw ≠ 0#64 → 96 ≤ capRaw → fuel0.toNat ≤ k →
          SfStrictModeVCoreInv cfg fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
            (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆
             TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
               fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
             region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m2 →
          (∀ (r : BitVec 64) (H' : LkHeapMap) (cb' cbCtx' : BitVec 64) (ih' wm' : BitVec 32)
            (hi' mi' rj' : BitVec 64) (werr uc' pi' cpi' : BitVec 32)
            (ew' wcE wcC wcL dcE dcC dcL fuelN cenv' cver' : BitVec 64) (m3' : Mem 64),
            LkHeapLeOn (sfRcReach cfg H R) H H' → fuelN.toNat ≤ k →
            (werr ≠ 0#32 → r = 0#64) →
            (werr = 0#32 → r ≠ 0#64 →
              LkEnvBlobPinsMatch lkenv (kwPinBlob kissatWorkCap8K 20) ∧
              (lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) →
                V2MvKissatCicHitB8 C bud env oc lkenv v lps Δ symIdx H' eE r)) →
            SfStrictModeVCoreInv cfg fvSt H'
              (if werr = 0#32 ∧ r ≠ 0#64 then UnivTcWhnfDeepWpBase.rcAdd1 R r else R) A
              headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
              (lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
               TypeChecker.LiveAccelWp.lkWhnfCtxMem raw ew' wcE wcC wcL dcE dcC dcL fuelN werr uc'
                 pi' cpi' cenv' cver' ⋆ region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m3' →
            Q (r, ()) m3') →
          lkCpp0TryReduceAccelGatedSpec Ψ_tc (cfg.base.rt, raw, cfg.base.hooks, e, 1#32, ()) m2 Q
            (fun _ _ _ _ => False)) ∧
        TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
        TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) (sfTcCompiledExtEnv Ψ_tc) ∧
        TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) (sfTcCompiledExtEnv Ψ_tc))
    (hBridge :
      let den := sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots
        (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw (blk + 400#64)
          ctxRaw opsRaw RoFrame)
        [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams decl)
      (∀ {lps : List LkName} {eE : LkExpr} {ePtr lpsPtr errPtr : BitVec 64} {m : Mem 64}
        {os : List (BitVec 64)} {Q : Post [i64]},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denLps m lpsPtr lps → den.denExpr m ePtr eE →
      Ψ_ad addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
        (addrs.tcCtx, envPtr, 1#32, ePtr, lpsPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ H S Fr k,
        (∀ us, us.length = lps.length → okVal us →
          k ≤ 128 ∧ invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
        LiveFootprint H S ∧ S ePtr ∧ LiveExprIn H ePtr eE ∧ LiveLpsIn H lpsPtr lps ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty eE) ∧
        ∀ (P : (Nat → Nat) → Post [i64]),
          (∀ us, us.length = lps.length → okVal us →
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
              "lk_tc_check" [i64, i64, i64] [i64] (tc, ePtr, lpsPtr, ()) m
              (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
          Ψ_ad addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
            (addrs.tcCtx, envPtr, 1#32, ePtr, lpsPtr, errPtr, ()) m
            (fun (raw, ()) m1 =>
              Q (raw, ()) m1 ∧
              ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
                (∀ us, us.length = lps.length → okVal us →
                  P (fun i => us.getD i 0) (raw, ()) m1) ∧
                (∀ H' rE r', BorrowStepH S H H' → LiveExprIn H' raw rE →
                  TrExprS env lkenv lps .empty rE r' → den.denVExpr m1 raw r') ∧
                den.denEnv m1 envPtr lkenv ∧
                den.denOwn m1 envPtr lkenv (raw :: os) ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
            (fun _ _ _ _ => False)) ∧
     (∀ {lps : List LkName} {eE : LkExpr} {sortE' : VExpr}
        {sortEPtr tyPtr errPtr : BitVec 64} {m : Mem 64}
        {os : List (BitVec 64)} {Q : Post [i64]},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denVExpr m sortEPtr sortE' → den.denExpr m tyPtr eE →
      Ψ_ad addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
        (addrs.tcCtx, envPtr, 1#32, sortEPtr, tyPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ H S Fr k sE,
        (∀ us, us.length = lps.length → okVal us →
          k ≤ 128 ∧ invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
        LiveFootprint H S ∧ S sortEPtr ∧ (tyPtr = 0#64 ∨ S tyPtr) ∧
        LiveExprIn H sortEPtr sE ∧ lkExprLC sE ∧ TrExprS env lkenv lps .empty sE sortE' ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty sE) ∧
        ∀ (P : (Nat → Nat) → Post [i64]),
          (∀ us, us.length = lps.length → okVal us →
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
              "lk_tc_ensure_sort" [i64, i64, i64] [i64] (tc, sortEPtr, tyPtr, ()) m
              (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
          Ψ_ad addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
            (addrs.tcCtx, envPtr, 1#32, sortEPtr, tyPtr, errPtr, ()) m
            (fun (raw, ()) m1 =>
              Q (raw, ()) m1 ∧
              ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
                (∀ us, us.length = lps.length → okVal us →
                  P (fun i => us.getD i 0) (raw, ()) m1) ∧
                (∀ H' uE u', BorrowStepH S H H' → LiveExprIn H' raw (.sort uE) →
                  lkLevelToVLevel lps uE = some u' → den.denVExpr m1 raw (.sort u')) ∧
                den.denEnv m1 envPtr lkenv ∧
                den.denOwn m1 envPtr lkenv (raw :: os) ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
            (fun _ _ _ _ => False)) ∧
     (∀ {lps : List LkName} {tyE : LkExpr} {tyPtr errPtr : BitVec 64} {m : Mem 64}
        {Q : Post [i32]},
      den.denEnv m envPtr lkenv → den.denExpr m tyPtr tyE →
      Ψ_ad addrs.isPropFn [i64, i64, i32, i64, i64] [i32]
        (addrs.tcCtx, envPtr, 1#32, tyPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ H S Fr k,
        (∀ us, us.length = lps.length → okVal us →
          k ≤ 128 ∧ invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
        LiveFootprint H S ∧ S tyPtr ∧ LiveExprIn H tyPtr tyE ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty tyE) ∧
        ∀ (P : (Nat → Nat) → Post [i32]),
          (∀ us, us.length = lps.length → okVal us →
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
              "lk_tc_is_prop" [i64, i64] [i32] (tc, tyPtr, ()) m
              (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
          Ψ_ad addrs.isPropFn [i64, i64, i32, i64, i64] [i32]
            (addrs.tcCtx, envPtr, 1#32, tyPtr, errPtr, ()) m
            (fun (r, ()) m1 =>
              Q (r, ()) m1 ∧
              ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
                (∀ us, us.length = lps.length → okVal us →
                  P (fun i => us.getD i 0) (1#32, ()) m1) ∧
                den.denEnv m1 envPtr lkenv ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e)))
            (fun _ _ _ _ => False)) ∧
     (∀ {lps : List LkName} {t' s' : VExpr} {tPtr sPtr errPtr : BitVec 64}
        {m : Mem 64} {os : List (BitVec 64)} {Q : Post [i32]},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denVExpr m tPtr t' → den.denVExpr m sPtr s' →
      Ψ_ad addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
        (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ H S Fr k tE sE,
        (∀ us, us.length = lps.length → okVal us →
          k ≤ 128 ∧ invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
        LiveFootprint H S ∧ S tPtr ∧ S sPtr ∧
        LiveExprIn H tPtr tE ∧ LiveExprIn H sPtr sE ∧ lkExprLC tE ∧ lkExprLC sE ∧
        TrExprS env lkenv lps .empty tE t' ∧ TrExprS env lkenv lps .empty sE s' ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty tE ∧
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty sE) ∧
        ∀ (P : (Nat → Nat) → Post [i32]),
          (∀ us, us.length = lps.length → okVal us →
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
              "lk_tc_is_def_eq" [i64, i64, i64] [i32] (tc, tPtr, sPtr, ()) m
              (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
          Ψ_ad addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
            (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m
            (fun (r, ()) m1 =>
              Q (r, ()) m1 ∧
              ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
                (∀ us, us.length = lps.length → okVal us →
                  P (fun i => us.getD i 0) (1#32, ()) m1) ∧
                den.denEnv m1 envPtr lkenv ∧
                den.denOwn m1 envPtr lkenv os ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
            (fun _ _ _ _ => False)))
    (hPre0 : sfEnvAddDecl0Spec Ψ_ad (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun _ _ => True) (fun _ _ _ _ => False))
    (hPre3 : lkCps (lkEnvAddDeclExtSpec Ψ_ad lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
      (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) Q3 m3) :
    let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw
      (blk + 400#64) ctxRaw opsRaw RoFrame
    foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 =>
        Q3 (rc, ()) m4 ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧
            env.LE env' ∧
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
      (fun _ _ _ _ => False) := by
  intro ExtFrame
  have hTcOps := sfV2Capstone_mv_dyn12pin_tcSoundOpsBCast deps api hL2Sub Ψexec ro hL1Le hΨtcM
    hΨtcLe hB hInv3.2.1 hΨm hmE hNonEmpty hDet hCfgOf hAdRo hBridge.1 hBridge.2.1 hBridge.2.2.1
    hBridge.2.2.2
  exact sfV2Leaf_addDecl_nonInd_sound ro Ψ_ad hxb hΨm hL1 hShortNm hGd hΨM hΨA hM0 hA0
    hNotInd hGate hRef hSup hDecl2 hRootDecl hInv3 hOpsAl addrs hAddrsEq hZone3
    ⟨okVal, hOk0Ax, hLvlB, hTcOps⟩ hPre0 hPre3

end

#assert_std3 sfV2Leaf_addDecl_nonInd_sound
#assert_std3 sfV2Leaf_addDecl_ind_sound
#assert_std3 sfV2Leaf_addDecl_nonInd_mvDyn12Pin_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseAddDecl
