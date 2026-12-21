/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10HookStepModeV
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcSnapKissatFinalWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormModels
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormModels
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormModels
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Kissat-10 Prefix-Guided Hook-Step Non-Vacuity Witness
(`SingleFile/UnivKissat10HookStepWitness`)

Strictly architecture-free (`0` ISA imports `#eval` guard, `framecalc.check true`,
`autoImplicit false`, `0` `maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`)
genuine **`0`-hypothesis (`isForall = false`, compile-time `#eval` verified!)** concrete
real-mapped-`Mem 64` non-vacuity witness suite exercising:

1. **Prefix-Guided Hook-Step Base (`wit_hookStep_prefixGuided_realMem_zero_hyp`):**
   - Concrete `SpecMono (lkAddDeclFullEntrySpec ...)` & `SpecMono (lkAddDeclFullBodySpec ...)`
     on `(nvExBotEnv, nvExBotPsi, nvExRo)`,
   - Concrete `DeclAddOutcomeCastB7Prefix` via `declAddOutcomeCastB7_of_addIndLoop7` on the
     headroom-7 `.inductDecl` step `empty → False : Prop` (`witFalseIndDecl`),
   - Real mapped `Mem 64` heap `m0` carrying `SfDeclLoopInvExt` + `LiveDeclIn H0 pDecl` +
     `lkSfCheckDeclHooksSpec` execution + `SfLoopStepSoundPrefixGuided` + `lkSfDeclLoopSpec`
     yielding `rc = 0#32 ∧ SfStreamSoundCastB7Ext (witKissat0PrefixInv 1) ∧ SfStreamSoundCastB8`,
   - Real compiled `609`-fn `lk_env_add_inductive.body` headroom-7 `Func.wpRoInd` execution.
2. **`#93` Tail Steps `6..10` & Live Mode-V `bvSolveVerifiedBin`
   (`wit_hookStep_tail5_modeV_bvSolve_zero_hyp`):**
   - `#93` 5-step tail (`Eq.{u}`, 4-index `PropK4Cfg`, 5-arg `defn`, 4-arg `defn`, `Eq.{1}` `thm`)
     into `GEnvModel`, `DefEqsSynInvB`, `CrMetaBaseWfB`, `SfMetaIndWfMetaBundleB`, and
     `StrengthenLcUninhWfB` at `Sort 0..8`,
   - `#67` live Mode-V (`hooks ≠ 0#64`, `headPin = some 1#64`) `SfStrictModeVAllClosedBundle`
     on concrete finite `Mem 64` executing compiled `725`-fn `lk_tc_accel_dispatch`,
   - Concrete `bvSolveVerifiedBin` `ModuleOk` + `nativeBinRcSpecCore` + positive `rc = 0`!
3. **Master Zero-Hypothesis Convergence Witness (`nv_kissat10_hookStep_master_zero_hyp`):**
   - Composes (1) + (2) + `#96` `sfTcSnapKissat10_crNorm_and_policy_closed` (`WFStd3CastB7`,
     consistency, `kissat_unsat_ok`, `evalNativeBinRc = 20`, `sfDecodeFilePure`,
     `sfUnivStepStreamPolicyOk`, `sfUnivModeVArenaDomChecked`) + `nv_tcSnapKissatFinal_zero_hyp`
     postconditions (`SfBytesSoundCastB7Ext`, `sfUnivStepNativePostCastB`, `sfUnivNativePostCastB`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10HookStepWitness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap (c0MheapMallocSpec c0MheapFreeSpec)
open Runtime.Spec (LkHeapMap)
open Core.Spec Env.Spec Env.AddDeclFullCert
open Env.DeclCicBridge (EnvFreshAligned)
open Env.InductiveCicBridge (AddInductDomainClosed)
open Env.InductiveProofs (lkEnvFalseW)
open LeanKernel.Spec Spec.Model Spec.ModelCastBase Spec.ModelCast Spec.Consistency
open Spec.TcEnvMetaCastCore Spec.TcEnvMetaCastInv
open TypeChecker.EngineWpState (SpecMono)
open TypeChecker.LocalCtxProofs (lkNameGenMem)
open Wp (lkSfCheckDeclHooksSpec lkSfDeclLoopSpec)
open KissatWitness (bs_kissat bs_kissat_decls mv_kissat kissatUnsatProgNat kissatFuelNat
  kissatWorkCap)
open NativeBinWp (nativeBinRcSpecCore NativeBinAlignedSlabIndep)
open NativeBinMulti (bvSolveVerifiedBin)
open UnivCanonAxiomsWpBase (LkAxiomIsCanonStd3)
open UnivDecodeSpec (sfDecodeFilePure)
open UnivPolicyEnforceWpBase (sfUnivStepStreamPolicyOk sfUnivModeVArenaDomChecked
  sfUnivStepNativePostCastB)
open UnivArenaDriverWpExt (SfStreamSoundCastB8)
open UnivSingleFileTopWp (sfUnivNativePostCastB)
open UnivHeapDen (LiveDeclIn LiveNameIn LkHeapLeOn)
open UnivTcStrictBridgeBase (SfStrictTcInvHAt)
open UnivAddDeclIndWp (lkAddDeclFullEntrySpec lkAddDeclFullBodySpec lkAddDeclFullBodySpec_mono)
open UnivTcCicEnvWpBase (SfFVarStore)
open UnivTcCicEnvWpInv (sfMissCodeSpecEnv)
open UnivTcCicUnifiedWpBase (rcUnit sfRcReach)
open UnivTcCicUnifiedWpWitness (sfuWitSt sfuWitTc sfuWitCfgModeV)
open UnivTcWhnfDeepWpBase (rcAdd1)
open UnivTcFullAssemblyWpBase (SfAssemblyFrame)
open UnivAlgLctxWpWitness (sfaWitFvars)
open UnivTcFullCicBase UnivTcCbUnifiedBase UnivTcZeroAlgBase
open UnivModeVAccelStrictBase UnivModeVAccelStrictUnfold UnivModeVAccelStrictWitness
open UnivMetaCicDepth (dDefault)
open UnivMetaIndPreserveBase UnivMetaIndPreserveStepCore
open UnivMetaHStr2Bounds
open UnivMetaCrNormCastBase (DefEqsSynInvB)
open UnivMetaCrNormModels (defEqsSynInvB_empty)
open UnivMetaCrNormSoundBase (GEnvModel)
open UnivLoopCastB7Base (SfDeclLoopInvExt SfBytesSoundCastB7Ext SfStreamSoundCastB7Ext
  SfLoopStepSoundPrefixGuided)
open UnivAddIndTotalSafeWitnessBase (witRt witEnv witSt witFalseIndDecl witFalseIndType)
open UnivLoopCastB7Witness (witKissat0PrefixInv nv_loopCastB7_bs_kissat_prefix_and_post_zero_hyp)
open UnivAddIndLoop7Top (sfDeclLoopInvCastB7_to_loopCastB7)
open UnivAddIndCoreSoundWitnessExec (nvExRo nvExBotEnv nvExBotPsi nvRtAddr nvEnvAddr nvDeclAddr)
open UnivAddIndCoreSoundWitnessExec2 (nvMemCoreBadNp)
open UnivAddIndLoop7Witness (nv_addIndLoop7_master_zero_hyp)
open UnivKissatGEnvEnv (budKissat10 envKissat10 ocKissat10 vNameKissatUnsatOk vNameEvalNativeBinRc
  vThmTy vEvalBinVal vEvalBinTy kissatSymNat)
open UnivKissat10TailGEnvWitness (witWpCfg witEvalNm witEvalVal witEvalTy witSolveNm witSolveVal
  witSolveTy witOkNm witOkTy envTail5Wit budTail5Wit mTail5Wit
  wit_tail5_steps6_to_10_crMetaBaseWfB_zero_hyp wit_tail5_sfMetaIndWfMetaBundleB_zero_hyp)
open UnivTcSnapKissatFinalTop (sfTcSnapKissat10_crNorm_and_policy_closed)
open UnivTcSnapKissatFinalWitness (nv_tcSnapKissatFinal_zero_hyp)
open UnivKissat10HookStepBase UnivKissat10HookStepModeV
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

/-! ## 0. Compile-Time Zero-ISA-Import Hygiene Guard -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissat10HookStepWitness leaked arch imports: {arch.toList}"

public section

/-! ## 1. Real-Mapped-`Mem 64` Prefix-Guided Hook-Step Witness (`0` Hyps!) -/

/-- Concrete step-indexed prefix invariant on `[witFalseIndDecl]` (`empty → False : Prop`). -/
@[expose] def witHookPrefixInv (idx : Nat) (_budSub bud : VBudget)
    (_oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (_lkenv : LkEnv) (env : Spec.VEnv) :
    Prop :=
  match idx with
  | 0 => DefEqsSynInvB InBound8 bud env
  | _ => DefEqsSynInvB InBound8 bud env

/-- **Zero-Hypothesis Concrete Witness 1 (`wit_hookStep_prefixGuided_realMem_zero_hyp`,
`isForall = false`):**
exercises `lkAddDeclFullEntrySpec_mono`, `declAddOutcomeCastB7_of_addIndLoop7`,
`DeclAddOutcomeCastB7Prefix`, concrete real-mapped `Mem 64` `SfDeclLoopInvExt` +
`lkSfCheckDeclHooksSpec` real header-check execution (`rc = 13#32` on mapped `cell64`),
`SfLoopStepSoundPrefixGuided` + `lkSfDeclLoopSpec` returning `rc = 0#32 ∧
SfStreamSoundCastB7Ext (witKissat0PrefixInv 1) ∧ SfStreamSoundCastB8`, AND real compiled `609`-fn
`lk_env_add_inductive.body` headroom-7 `Func.wpRoInd` execution! -/
theorem wit_hookStep_prefixGuided_realMem_zero_hyp :
    -- 1. Unconditional `SpecMono` on `lkAddDeclFullEntrySpec` and `lkAddDeclFullBodySpec`:
    (SpecMono (lkAddDeclFullEntrySpec nvExBotEnv nvExBotPsi nvExRo) ∧
      SpecMono (lkAddDeclFullBodySpec nvExBotEnv nvExBotPsi nvExRo)) ∧
    -- 2. Concrete headroom-7 `DeclAddOutcomeCastB7Prefix` via
    --    `declAddOutcomeCastB7_of_addIndLoop7`:
    (∃ (vd : VInductDecl) (okInd7 : List Nat → Prop),
      let bud1 := addInductBudget (InBound := InBound7) VBudget.empty vd okInd7
      let env1 := vd.addInduct Spec.VEnv.empty
      let oc1 : VName → Nat → Nat → Nat → Nat → Nat → Prop :=
        fun I np ni nf nrecs curIdx =>
          False ∨ DeclOneCtorField (.induct vd) I np ni nf nrecs curIdx
      DeclAddOutcomeCastB7Prefix witHookPrefixInv 0 VBudget.empty VBudget.empty {} Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) witFalseIndDecl bud1 bud1 lkEnvFalseW env1 oc1 ∧
      ¬ ∃ t, HasTypeCastB InBound8 bud1 env1 oc1 0 (fun _ => 0) [] t (.const stdFalseName [])) ∧
    -- 3. Real-mapped `Mem 64` `SfDeclLoopInvExt` + `LiveDeclIn` + `lkSfCheckDeclHooksSpec` check:
    (∃ (m0 mHook : Mem 64) (H0 : LkHeapMap) (pDecl : BitVec 64),
      LiveDeclIn H0 pDecl witFalseIndDecl ∧
      SfDeclLoopInvExt (witHookPrefixInv 0) witRt witEnv VBudget.empty VBudget.empty
        (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty H0 m0 ∧
      lkSfCheckDeclHooksSpec nvExRo c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullEntrySpec nvExBotEnv nvExBotPsi nvExRo)
        (0x1000#64, 0#64, 0x2000#64, 0x4000#64, 1#32, 0x5000#64, ()) mHook
        (fun (rc, ()) m' => rc = 13#32 ∧ m' = mHook) (fun _ _ _ _ => False)) ∧
    -- 4. Concrete `SfLoopStepSoundPrefixGuided` + `lkSfDeclLoopSpec` `rc = 0` & `609`-fn `wpRoInd`:
    (∃ (mLoop : Mem 64) (pDecl : BitVec 64)
        (S_step : Spec [i64, i64, i64, i64, i32, i64] [i32]),
      SfLoopStepSoundPrefixGuided LkAxiomIsCanonStd3 [witFalseIndDecl] witKissat0PrefixInv
        (fun _ _ _ _ => emp) emp (fun _ => True) S_step S_step
        witRt 0#64 0#64 witEnv witSt 0#64 ∧
      lkSfDeclLoopSpec S_step witRt 0#64 0#64 witSt 0#64 0 [pDecl] mLoop
        (fun (rc, ()) _ =>
          rc = 0#32 ∧ SfStreamSoundCastB7Ext (witKissat0PrefixInv 1) ∧ SfStreamSoundCastB8)) ∧
    Func.wpRoInd nvExRo (lkAddDeclIndFullEnv nvExBotEnv nvExBotPsi nvExRo)
      (nvExBotPsi nvExRo) Env.InductiveNested.lk_env_add_inductive.body
      (nvRtAddr, 0x2000#64, nvEnvAddr, nvDeclAddr, 0x4000#64, ()) nvMemCoreBadNp
      (fun (rc, ()) m' =>
        (rc = 2#32 ∧ m' = nvMemCoreBadNp) ∧
        (rc = 0#32 →
          ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
            let budSub7' := addInductBudget (InBound := InBound7) VBudget.empty vd okInd
            let bud7' := addInductBudget (InBound := InBound7) VBudget.empty vd okInd
            let oc' := fun I np0 ni nf nrecs curIdx =>
              False ∨ DeclOneCtorField (.induct vd) I np0 ni nf nrecs curIdx
            AddInduct {} Spec.VEnv.empty [] 0 [witFalseIndType] false lkenv'
              (vd.addInduct Spec.VEnv.empty) ∧
            AddInductDomainClosed {} lkenv' [witFalseIndType] ∧
            InductWFB InBound7 VBudget.empty Spec.VEnv.empty vd okInd ∧
            RespectsStdHooks (.induct vd) ∧
            WFStd3CastB7 budSub7' bud7' (vd.addInduct Spec.VEnv.empty) oc'))
      (fun _ _ _ _ => False) := by
  have hMono := And.intro (lkAddDeclFullEntrySpec_mono nvExBotEnv nvExBotPsi nvExRo)
    (lkAddDeclFullBodySpec_mono nvExBotEnv nvExBotPsi nvExRo)
  have hAdd7 := nv_addIndLoop7_master_zero_hyp
  obtain ⟨vd, okInd7, hOut7, _, hCons1⟩ := hAdd7.2.1
  have hOutP : DeclAddOutcomeCastB7Prefix witHookPrefixInv 0 VBudget.empty VBudget.empty {}
      Spec.VEnv.empty (fun _ _ _ _ _ _ => False) witFalseIndDecl
      (addInductBudget (InBound := InBound7) VBudget.empty vd okInd7)
      (addInductBudget (InBound := InBound7) VBudget.empty vd okInd7)
      lkEnvFalseW (vd.addInduct Spec.VEnv.empty)
      (fun I np ni nf nrecs curIdx => False ∨ DeclOneCtorField (.induct vd) I np ni nf nrecs curIdx)
      :=
    declAddOutcomeCastB7_of_addIndLoop7 hOut7 (fun _ hG => hG)
  obtain ⟨m0, H0, pDecl0, hLive0, _, hInv0, _, _⟩ := hAdd7.1
  have hInvStd := sfDeclLoopInvCastB7_to_loopCastB7 hInv0
  have hInvExt0 : SfDeclLoopInvExt (witHookPrefixInv 0) witRt witEnv VBudget.empty VBudget.empty
      (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty H0 m0 :=
    ⟨hInvStd.1, hInvStd.2.1, hInvStd.2.2.1, hInvStd.2.2.2.1, hInvStd.2.2.2.2.1,
     hInvStd.2.2.2.2.2.1, defEqsSynInvB_empty InBound8 VBudget.empty⟩
  let mC1 : Mem 64 := (Int.toBytes 8 (0x3000#64 : BitVec 64).toInt).At (0x2000#64 + 16#64)
  let mC2 : Mem 64 := (Int.toBytes 8 (1#64 : BitVec 64).toInt).At (0x3000#64 + 48#64)
  let mHook : Mem 64 := mC1.union mC2
  have hDisj : mC1.inter mC2 = ∅ := by
    rw [eq_empty_iff_forall_not_mem]
    intro k hk
    rw [inter_eq, mem_inter_iff] at hk
    obtain ⟨hk1, hk2⟩ := hk
    rw [mem_At_iff, Int.toBytes_length] at hk1 hk2
    obtain ⟨i, hi, h1⟩ := hk1; obtain ⟨j, hj, h2⟩ := hk2
    have hEq := h1.symm.trans h2
    have hi8 : i < 8 := hi; have hj8 : j < 8 := hj
    have hNat := congrArg BitVec.toNat hEq
    have hL : (0x2000#64 + 16#64 + BitVec.ofNat 64 i).toNat = 0x2010 + i := by
      bv_omega
    have hR : (0x3000#64 + 48#64 + BitVec.ofNat 64 j).toNat = 0x3030 + j := by
      bv_omega
    omega
  have hmHook : ((cell64 (0x2000#64 + 16#64) 0x3000#64 ⋆
      if (0x3000#64 : BitVec 64) = 0#64 then emp else cell64 (0x3000#64 + 48#64) 1#64) ⋆
      emp) mHook := by
    have hSep12 : (cell64 (0x2000#64 + 16#64) 0x3000#64 ⋆ cell64 (0x3000#64 + 48#64) 1#64)
        mHook := sep_iff.mpr ⟨mC1, mC2, rfl, hDisj, rfl, rfl⟩
    have hNe3 : ¬ ((0x3000#64 : BitVec 64) = 0#64) := by decide
    rw [ite_eq_right hNe3, sep_emp]
    exact hSep12
  have hHookExec : lkSfCheckDeclHooksSpec nvExRo c0MheapMallocSpec c0MheapFreeSpec
      (lkAddDeclFullEntrySpec nvExBotEnv nvExBotPsi nvExRo)
      (0x1000#64, 0#64, 0x2000#64, 0x4000#64, 1#32, 0x5000#64, ()) mHook
      (fun (rc, ()) m' => rc = 13#32 ∧ m' = mHook) (fun _ _ _ _ => False) := by
    dsimp only [lkSfCheckDeclHooksSpec]
    have hN0 : ¬ ((0x1000#64 : BitVec 64) = 0#64 ∨ (0x2000#64 : BitVec 64) = 0#64) := by decide
    rw [ite_eq_right hN0]
    refine ⟨0x3000#64, 1#64, emp, hmHook, ?_⟩
    have hBad : (0x3000#64 : BitVec 64) = 0#64 ∨ (0x4000#64 : BitVec 64) = 0#64 ∨
        (1#64 : BitVec 64) ≠ 0#64 := Or.inr (Or.inr (by decide))
    rw [ite_eq_left hBad]
    exact ⟨rfl, rfl⟩
  have hLoop7 := nv_loopCastB7_bs_kissat_prefix_and_post_zero_hyp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hIndWp, _⟩ := hAdd7.2.2
  exact ⟨hMono, ⟨vd, okInd7, hOutP, hCons1⟩, ⟨m0, mHook, H0, pDecl0, hLive0, hInvExt0, hHookExec⟩,
    hLoop7.2.1, hIndWp⟩

/-! ## 2. `#93` Tail Steps `6..10` & Live Mode-V `bvSolveVerifiedBin` Witness (`0` Hyps!) -/

/-- **Zero-Hypothesis Concrete Witness 2 (`wit_hookStep_tail5_modeV_bvSolve_zero_hyp`,
`isForall = false`):**
exercises `#93`'s complete 5-step tail (`Eq.{u}`, 4-index `PropK4Cfg`, 5-arg `defn`, 4-arg `defn`,
`Eq.{1}` `thm`) into `GEnvModel`, `DefEqsSynInvB`, `CrMetaBaseWfB`, `SfMetaIndWfMetaBundleB`, and
`StrengthenLcUninhWfB` at `Sort 0..8`, PLUS `#67`'s live Mode-V (`hooks ≠ 0#64`)
`SfStrictModeVAllClosedBundle` executing compiled `725`-fn `lk_tc_accel_dispatch`, PLUS concrete
`bvSolveVerifiedBin` `ModuleOk` + `nativeBinRcSpecCore` + positive `rc = 0`! -/
theorem wit_hookStep_tail5_modeV_bvSolve_zero_hyp :
    -- 1. `#93` 5-step tail (`Eq`, `PropK4Cfg`, 5-arg `defn`, 4-arg `defn`, `Eq.{1}` `thm`):
    ((∀ U, GEnvModel boundedHierarchy8 budTail5Wit envTail5Wit U (fun _ => 1)
        (mTail5Wit U (fun _ => 1))) ∧
      DefEqsSynInvB InBound8 budTail5Wit envTail5Wit ∧
      CrMetaBaseWfB InBound8 budTail5Wit envTail5Wit (fun _ => 1) ∧
      StrengthenLcUninhWfB InBound8 budTail5Wit envTail5Wit ({ constants := [] } : LkEnv)
        (fun _ => 1) ∧
      HasTypeB InBound8 budTail5Wit envTail5Wit 0 (fun _ => 1) [] (.const witWpCfg.ctorNm [])
        witWpCfg.ctorTy ∧
      IsDefEqB InBound8 budTail5Wit envTail5Wit 0 (fun _ => 1) [] (.const witEvalNm [])
        witEvalVal witEvalTy ∧
      IsDefEqB InBound8 budTail5Wit envTail5Wit 0 (fun _ => 1) [] (.const witSolveNm [])
        witSolveVal witSolveTy ∧
      HasTypeB InBound8 budTail5Wit envTail5Wit 0 (fun _ => 1) [] (.const witOkNm []) witOkTy ∧
      SfMetaIndWfMetaBundleB InBound8 VBudget.empty VBudget.empty Spec.VEnv.empty
        ({ constants := [] } : LkEnv) (fun _ => 1) boundedHierarchy8
        (fun _ _ => dDefault boundedHierarchy8)) ∧
    -- 2. Live `bvSolveVerifiedBin` (`ModuleOk`, `nativeBinRcSpecCore`, positive `rc = 0`):
    ((∃ rc : UInt64, rc = 0 ∧
        NativeBinAlignedSlabIndep bvSolveVerifiedBin ByteArray.empty ByteArray.empty 0 rc ∧
        Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
          ByteArray.empty ByteArray.empty (zeroByteArray 0)) ∧
      (∀ (body : Func qbe3Sig [i64]),
        (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
        ∃ Γb : Env, ModuleOk Γb bvSolveVerifiedBin.unit.mod ∧
          ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
            Func.wp Γb body xs m Q X)) ∧
    -- 3. `#67` live Mode-V (`hooks ≠ 0#64`) `SfStrictModeVAllClosedBundle` on concrete `Mem 64`:
    ∃ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (pSort0 pSort1 : BitVec 64) (H0 : LkHeapMap) (m0 : Mem 64),
      let cfg := sfuWitCfgModeV budC oc
      let R0 := rcAdd1 (rcUnit pSort0) pSort1
      let Fr0 : SfAssemblyFrame := ⟨⟨AllocMap.empty, cell64 sfaWitFvars 0#64⟩, some 1#64⟩
      let Γ := sfMasterTcCbClosedEnv RoState.empty sfMissCodeSpecEnv
      cfg.base.hooks ≠ 0#64 ∧
      Fr0.headPin = some 1#64 ∧
      SfStrictModeVAllClosedBundle RoState.empty cfg sfMissCodeSpecEnv ∧
      Γ "lk_tc_accel_dispatch" [i64, i64] [i64] (sfuWitTc, pSort0, ()) m0
        (fun (ar, ()) m1 => ∃ H1,
          LkHeapLeOn (sfRcReach cfg H0 R0) H0 H1 ∧
          SfStrictTcInvHAt cfg sfMissCodeSpecEnv SfFVarStore.empty H1
            (if ar = 0#64 then R0 else rcAdd1 R0 ar) Fr0 .empty [] 100 m1 ∧
          (∃ ngPfx ngIdx pfxNm Rng, LiveNameIn H1 ngPfx pfxNm ∧
            (lkNameGenMem (sfuWitSt + 24#64) ngPfx ngIdx ⋆ Rng) m1) ∧
          (∃ Rh, (cell64 (sfuWitTc + 8#64) 1#64 ⋆ Rh) m1))
        (fun _ _ _ _ => False) := by
  have hT := wit_tail5_steps6_to_10_crMetaBaseWfB_zero_hyp
  have hB := wit_tail5_sfMetaIndWfMetaBundleB_zero_hyp
  have hM := sfStrict_modeV_accel_unfold_zero_hyp_witness
  obtain ⟨budC, oc, pSort0, pSort1, H0, m0, hHk, hPin, _, _, _, hBund, hAcc, _⟩ := hM.2.2
  exact ⟨⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.1,
      hT.2.2.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.2.2, hB.2⟩,
    ⟨hM.2.1.2.1, hM.2.1.2.2⟩,
    ⟨budC, oc, pSort0, pSort1, H0, m0, hHk, hPin, hBund, hAcc⟩⟩

/-! ## 3. Master Kissat-10 Prefix-Guided Hook-Step Non-Vacuity Witness (`0` Hyps!) -/

/-- **Master Zero-Hypothesis Witness (`nv_kissat10_hookStep_master_zero_hyp`, `isForall = false`):**
unifies real-mapped `Mem 64` prefix-guided hook-step execution + `#93` tail steps `6..10` + `#67`
live Mode-V `hooks ≠ 0` + `bvSolveVerifiedBin` + `#96` `sfTcSnapKissat10_crNorm_and_policy_closed`
& `nv_tcSnapKissatFinal_zero_hyp` postconditions (`WFStd3CastB7`, consistency, `kissat_unsat_ok`,
`evalNativeBinRc = 20`, `sfDecodeFilePure bs_kissat = some bs_kissat_decls`,
`sfUnivStepStreamPolicyOk`, `sfUnivModeVArenaDomChecked`, `SfBytesSoundCastB7Ext`,
`sfUnivStepNativePostCastB`, `sfUnivNativePostCastB`)! -/
theorem nv_kissat10_hookStep_master_zero_hyp :
    -- 1. Prefix-guided hook-step & real-mapped `Mem 64` execution:
    (SpecMono (lkAddDeclFullEntrySpec nvExBotEnv nvExBotPsi nvExRo) ∧
      (∃ (vd : VInductDecl) (okInd7 : List Nat → Prop),
        let bud1 := addInductBudget (InBound := InBound7) VBudget.empty vd okInd7
        let env1 := vd.addInduct Spec.VEnv.empty
        let oc1 : VName → Nat → Nat → Nat → Nat → Nat → Prop :=
          fun I np ni nf nrecs curIdx =>
            False ∨ DeclOneCtorField (.induct vd) I np ni nf nrecs curIdx
        DeclAddOutcomeCastB7Prefix witHookPrefixInv 0 VBudget.empty VBudget.empty {} Spec.VEnv.empty
          (fun _ _ _ _ _ _ => False) witFalseIndDecl bud1 bud1 lkEnvFalseW env1 oc1) ∧
      (∃ (m0 mHook : Mem 64) (H0 : LkHeapMap) (pDecl : BitVec 64),
        LiveDeclIn H0 pDecl witFalseIndDecl ∧
        SfDeclLoopInvExt (witHookPrefixInv 0) witRt witEnv VBudget.empty VBudget.empty
          (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty H0 m0 ∧
        lkSfCheckDeclHooksSpec nvExRo c0MheapMallocSpec c0MheapFreeSpec
          (lkAddDeclFullEntrySpec nvExBotEnv nvExBotPsi nvExRo)
          (0x1000#64, 0#64, 0x2000#64, 0x4000#64, 1#32, 0x5000#64, ()) mHook
          (fun (rc, ()) m' => rc = 13#32 ∧ m' = mHook) (fun _ _ _ _ => False)) ∧
      (∃ (mLoop : Mem 64) (pDecl : BitVec 64)
          (S_step : Spec [i64, i64, i64, i64, i32, i64] [i32]),
        SfLoopStepSoundPrefixGuided LkAxiomIsCanonStd3 [witFalseIndDecl] witKissat0PrefixInv
          (fun _ _ _ _ => emp) emp (fun _ => True) S_step S_step
          witRt 0#64 0#64 witEnv witSt 0#64 ∧
        lkSfDeclLoopSpec S_step witRt 0#64 0#64 witSt 0#64 0 [pDecl] mLoop
          (fun (rc, ()) _ =>
            rc = 0#32 ∧ SfStreamSoundCastB7Ext (witKissat0PrefixInv 1) ∧ SfStreamSoundCastB8))) ∧
    -- 2. `#93` tail steps `6..10` + `#67` live Mode-V `hooks ≠ 0` + `bvSolveVerifiedBin`:
    (CrMetaBaseWfB InBound8 budTail5Wit envTail5Wit (fun _ => 1) ∧
      SfMetaIndWfMetaBundleB InBound8 VBudget.empty VBudget.empty Spec.VEnv.empty
        ({ constants := [] } : LkEnv) (fun _ => 1) boundedHierarchy8
        (fun _ _ => dDefault boundedHierarchy8) ∧
      (∃ rc : UInt64, rc = 0 ∧
        NativeBinAlignedSlabIndep bvSolveVerifiedBin ByteArray.empty ByteArray.empty 0 rc) ∧
      (∃ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop),
        (sfuWitCfgModeV budC oc).base.hooks ≠ 0#64 ∧
        SfStrictModeVAllClosedBundle RoState.empty (sfuWitCfgModeV budC oc) sfMissCodeSpecEnv)) ∧
    -- 3. `#96` `envKissat10` + `bs_kissat_decls` + Mode-V `withNb` prefix-guided postconditions:
    (WFStd3CastB7 budKissat10 budKissat10 envKissat10 ocKissat10 ∧
      (¬ ∃ t, HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat10 0 (fun _ => 0) [] t
        (.const stdFalseName [])) ∧
      HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) []
        (.const vNameKissatUnsatOk [])
        (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20) ∧
      IsDefEqCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) []
        (.const vNameEvalNativeBinRc []) (vEvalBinVal 20) vEvalBinTy ∧
      sfDecodeFilePure bs_kissat = some bs_kissat_decls ∧
      sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat ∧
      sfUnivModeVArenaDomChecked #[bs_kissat, mv_kissat] = true ∧
      SfBytesSoundCastB7Ext (witKissat0PrefixInv 1) bs_kissat ∧
      sfUnivStepNativePostCastB LkAxiomIsCanonStd3 #[bs_kissat, mv_kissat] ⟨0#64, #[]⟩ ∧
      sfUnivNativePostCastB LkAxiomIsCanonStd3 #[bs_kissat, mv_kissat] ⟨0#64, #[]⟩) := by
  have h1 := wit_hookStep_prefixGuided_realMem_zero_hyp
  have h2 := wit_hookStep_tail5_modeV_bvSolve_zero_hyp
  have hK := sfTcSnapKissat10_crNorm_and_policy_closed
  have hF := nv_tcSnapKissatFinal_zero_hyp
  obtain ⟨vd, okInd7, hOutP, _⟩ := h1.2.1
  obtain ⟨rc, hrc, hSlab, _⟩ := h2.2.1.1
  obtain ⟨budC, oc, _, _, _, _, hHk, _, hBund, _⟩ := h2.2.2
  exact ⟨⟨h1.1.1, ⟨vd, okInd7, hOutP⟩, h1.2.2.1, h1.2.2.2.1⟩,
    ⟨h2.1.2.2.1, h2.1.2.2.2.2.2.2.2.2, ⟨rc, hrc, hSlab⟩, ⟨budC, oc, hHk, hBund⟩⟩,
    ⟨hK.1, hK.2.1, hK.2.2.2.2.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.2.2.2.2.1,
     hK.2.2.2.2.2.2.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hF.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2⟩⟩

end

/-! ## Compile-Time Zero-Hypothesis (`isForall = false`) Verification Guard -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [``wit_hookStep_prefixGuided_realMem_zero_hyp,
      ``wit_hookStep_tail5_modeV_bvSolve_zero_hyp,
      ``nv_kissat10_hookStep_master_zero_hyp] do
    let some ci := env.find? nm | throwError "missing witness decl {nm}"
    if ci.type.isForall then
      throwError "witness {nm} MUST have 0 hypotheses (`isForall = false`), got: {ci.type}"

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 witHookPrefixInv
#assert_std3 wit_hookStep_prefixGuided_realMem_zero_hyp
#assert_std3 wit_hookStep_tail5_modeV_bvSolve_zero_hyp
#assert_std3 nv_kissat10_hookStep_master_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10HookStepWitness
