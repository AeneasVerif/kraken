/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfMetaBTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Witness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `0`-Hypothesis (`isForall = false`) `MetaB` + `StructEta` Closed `725`-Fn Witness
(`SingleFile/UnivTcCtxWfMetaBWitness`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`, `0` hypotheses!) concrete
non-vacuity certification for Wave-E6 `SF-E6-TcCtxWfMetaB`:

1. **`sfCtxWfMetaB_master_zero_hyp_witness` (`0` hypotheses, `isForall = false`, compile-time
   `#eval` verified!):**
   - **(0) Closed `725`-Fn `sfMasterTcCbClosedEnv` Soundness & Zero-Shadowing:**
     Proves `sfMasterTcCbEnv_sound`, `sfCbWrapperFns_disjoint_fullTc`,
     `sfMasterAll34Targets_mem_lkSfFullMod`, and unshadowed `EnvSub (sfFullCompiledTcEnv ...)
     (sfMasterTcCbClosedEnv ...)`.
   - **(1) Live Zero-`hStr2`-Residual `GEnvModel` + `SfMetaIndState7` → `CrMetaBaseWfB` +
     `SfCtxWfTcMetaBundleB` + `#72` `SfCtxWfWaveDPackB` + Unconditional `47/47`
     `SfStrictCtxWfAll47Discharged` + Literal `TcSoundOpsBCast InBound8`:**
     Instantiates `sfMetaIndState7_to_ctxWfTcMetaB_and_waveDPackB_of_gEnvModel`,
     `sfStrictCtxWf_all47_of_cicMetaWfB_noNat`, `sfMetaIndState7_to_wf8_trEnvCastB`, AND
     `sfCtxWf_tcSoundOpsBCast_of_state7` on concrete `mB : Mem 64` + `budCB` + `Spec.VEnv.empty`
     (**ZERO `hStr2`**, **ZERO `CrMetaBaseWf` hyp**, **ZERO unguarded-`Γ` `→ False`**!) plus live
     `¬ ΨB 0xDEAD#64` and `ΨB {checkFn, ensureSortFn, isDefEqFn}` non-vacuity!
   - **(2) `#69 HStr2` Live `SfMetaIndWfMetaBundleB → SfCtxWfTcMetaBundleB` + `Bool/myId` +
     Sharpness Obstructions + Regime B Unbounded:**
     Discharges `SfCtxWfTcMetaBundleB` & `WhnfRecCicRulesCastBWf` directly from
     `wit_hStr2_empty_bounded8_zero_hyp`, carries live `Bool + Bool.rec + myId` `CrMetaBaseWfB` +
     `StrengthenLcUninhWfB`, BOTH sharpness obstructions (`envBadHStr2` & `Sort 9` vs `Sort 0..8`),
     AND Regime B unbounded `SfCtxWfTcMetaBundleB (fun _ => True)`!
   - **(3) `#73 StructEta` `10`-Decl `bs_kissat` (`ocKissat6 ≠ False`, `hasEta = true`,
     `hasProjections = true`, `¬ NoMultiFieldStruct lkenvKissat10`) →
     `SfCtxWfStructEtaTcMetaBundleB` + unguarded-`Γ` obstructions!**
   - **(4) Real Compiled `725`-Fn Callback Execution** on concrete `Mem 64`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfMetaBWitness

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec (LkHeapMap)
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency (boundedHierarchy8)
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore (EnvSub)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec (lkTcFullRecMod)
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen (LiveExprIn)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned (sfOpsLkHeapDenFramedWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (sfMissCodeSpecEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp (lkEnvEmpty)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
  (sfuWitTc sfuWitSt sfuWitRt sfuWitEnvP sfuWitHooks)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
  (TcDefEqStructCastBMetaCore)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpWitnessBase
  (sfCbWitRo sfCbWitAddrs sfCbWitCtx sfCbWitErr sfCbWitOps)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpWitness
  (sfCbWit_bridges_and_tcSoundOpsBCast_inhabited)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth (dDefault DEnvModel)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicWitness
  (budBoolId envBoolId lkenvBoolId)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRec (WhnfRecCicRulesCastBLinked)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase (GEnvModel)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormModels
  (gEnvModel_empty defEqsSynInvB_empty)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepth (DOneCtorProjSem)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
  (SfMetaIndState7 sfMetaIndCore_empty)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness (ocKissat6)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Bounds
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Witness
  (wit_hStr2_empty_bounded8_zero_hyp wit_hStr2_boolId_bounded8_zero_hyp
   wit_hStr2_sharpness_and_kissat_zero_hyp wit_hStr2_regimeB_unbounded)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWhnfBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaCore
  hiding TcDefEqStructCastBMetaCoreWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaWitnessHelpers
  (budKissat10 envKissat10 lkenvKissat10)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaWitness
  (nv_structEta_bs_kissat_full10_zero_hyp)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfWitness
  (sfCtxWf_master_zero_hyp_witness)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfMetaBBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfMetaBTop
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCtxWfMetaBWitness leaked arch imports: {arch.toList}"

public section

/-- **WAVE-E6 MASTER `0`-HYPOTHESIS (`isForall = false`) ZERO-`hStr2`-RESIDUAL `MetaB` + `StructEta`
CLOSED `725`-FN WITNESS (`sfCtxWfMetaB_master_zero_hyp_witness`):**
Zero hypotheses, `<= std3`, `0` ISA imports, `0` `sorry`, compile-time `#eval` verified
`isForall = false`! -/
theorem sfCtxWfMetaB_master_zero_hyp_witness :
    -- (0) Closed `725`-fn `sfMasterTcCbClosedEnv` soundness, zero-shadowing, & `EnvSub`:
    (∀ nm as bs xs m Q X, sfMasterTcCbClosedEnv sfCbWitRo sfMissCodeSpecEnv nm as bs xs m Q X →
      ∃ f ∈ sfMasterTcCbMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd sfCbWitRo (sfMasterTcCbClosedEnv sfCbWitRo sfMissCodeSpecEnv)
          sfMissCodeSpecEnv f.body (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X) ∧
    ((∀ f ∈ sfCbWrapperFns, f.name ∉ sfFullCompiledTcMod.fns.map Fn.name) ∧
     (∀ f ∈ sfCbWrapperFns, f.name ∉ lkTcFullRecMod.fns.map Fn.name) ∧
     (∀ fn ∈ sfFullCompiledTcMod.fns, fn.name ∉ lkTcFullRecMod.fns.map Fn.name) ∧
     (sfCbWrapperFns.map Fn.name).Nodup) ∧
    (∀ f ∈ sfMasterAll34TargetFns, f ∈ lkSfFullMod.fns) ∧
    EnvSub (sfFullCompiledTcEnv sfMissCodeSpecEnv)
      (sfMasterTcCbClosedEnv sfCbWitRo sfMissCodeSpecEnv) ∧
    -- (1) Concrete `SfMetaIndState7` + `GEnvModel` + `DefEqsSynInvB` → `CrMetaBaseWfB` +
    -- `SfCtxWfTcMetaBundleB` + `#72` `SfCtxWfWaveDPackB` + unconditional `47/47` +
    -- `TcSoundOpsBCast InBound8` (ZERO `hStr2`, ZERO `CrMetaBaseWf` hyp!) on real `Mem 64`:
    (∃ (pLp pSort pPi : BitVec 64) (H : LkHeapMap) (mB : Mem 64)
        (budCB : VBudget) (ΨB : CodeSpecEnv) (ΓcbB : Env),
      let oc0 : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
      let cfgOf : (v : Nat → Nat) →
          SfUnifiedTcCfg InBound8 budCB Spec.VEnv.empty oc0 lkEnvEmpty v
            (fun lps => ∃ us : List Nat, us.length = lps.length ∧ (fun _ => True) us ∧
              v = fun i => us.getD i 0) := fun _ =>
        { base :=
            { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
              envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
              rtNe := by decide, tc8Ne := by decide }
          R_env := rcUnit pLp
          envPNe := by decide }
      let ExtF := sfCbStaticExtFrame sfuWitRt 0#64 sfuWitSt sfuWitTc sfuWitEnvP 0#64 sfCbWitCtx
        sfuWitHooks 100#64 100#64 0#32 1024#64
        (SfUnifiedHooksMem (cfgOf (fun _ => 0)) ΨB) emp
      let den := sfOpsLkHeapDenFramedWf sfuWitRt sfCbWitAddrs sfCbWitOps H (fun _ => True)
        ExtF sfCbKeepMeta Spec.VEnv.empty lkEnvEmpty [] false
      SfMetaIndState7 budCB budCB Spec.VEnv.empty oc0 lkEnvEmpty
        (fun _ _ => dDefault boundedHierarchy8) ∧
      (∀ v0, (∀ i, 1 ≤ v0 i) → CrMetaBaseWfB InBound8 budCB Spec.VEnv.empty v0) ∧
      SfCtxWfTcMetaBundleB InBound8 budCB Spec.VEnv.empty lkEnvEmpty (fun _ => 1) ∧
      SfCtxWfWaveDPackB InBound8 budCB Spec.VEnv.empty lkEnvEmpty (fun _ => 1) ∧
      (∃ budSub8 bud8, budCB.LE budSub8 ∧ budCB.LE bud8 ∧
        TrEnvCastB InBound8 budSub8 bud8 Spec.VEnv.empty oc0 lkEnvEmpty) ∧
      (∀ v, SfStrictCtxWfAll47Discharged (cfgOf v) ΨB) ∧
      SfCtxWfCbBridgeH InBound8 budCB Spec.VEnv.empty oc0 (fun _ => True) sfCbWitRo ΨB ΓcbB
        sfuWitRt 0#64 sfuWitSt sfuWitEnvP sfCbWitOps sfCbWitAddrs H (fun _ => True) ExtF
        sfCbKeepMeta lkEnvEmpty [] false ∧
      TcSoundOpsBCast InBound8 budCB Spec.VEnv.empty oc0 (fun _ => True) den sfCbWitAddrs
        ΨB lkEnvEmpty sfuWitEnvP ∧
      (¬ ΨB 0xDEAD#64 [] [] () mB (fun _ _ => True) (fun _ _ _ _ => False)) ∧
      (ΨB sfCbWitAddrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
        (sfCbWitCtx, sfuWitEnvP, 1#32, pSort, 1#64, sfCbWitErr, ()) mB
        (fun _ _ => True) (fun _ _ _ _ => False)) ∧
      (ΨB sfCbWitAddrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
        (sfCbWitCtx, sfuWitEnvP, 1#32, pSort, pPi, sfCbWitErr, ()) mB
        (fun _ _ => True) (fun _ _ _ _ => False)) ∧
      (ΨB sfCbWitAddrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
        (sfCbWitCtx, sfuWitEnvP, 1#32, pSort, pSort, sfCbWitErr, ()) mB
        (fun _ _ => True) (fun _ _ _ _ => False))) ∧
    -- (2) `#69 HStr2` `SfMetaIndWfMetaBundleB → SfCtxWfTcMetaBundleB` + `WhnfRecCicRulesCastBWf` +
    -- `Bool/myId` `CrMetaBaseWfB` + sharpness obstructions + Regime B unbounded `MetaB`:
    (SfCtxWfTcMetaBundleB InBound8 VBudget.empty Spec.VEnv.empty ({ constants := [] } : LkEnv)
        (fun _ => 1) ∧
     WhnfRecCicRulesCastBWf InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
        ({ constants := [] } : LkEnv) (fun _ => 1) ∧
     CrMetaBaseWfB InBound8 budBoolId envBoolId (fun _ => 1) ∧
     StrengthenLcUninhWfB InBound8 budBoolId envBoolId lkenvBoolId (fun _ => 1) ∧
     (envBadHStr2.Closed ∧
      ¬ HasTypeB InBound8 VBudget.top envBadHStr2 0 (fun _ => 1) []
        vBadTrueProof (.const vNameBadA [])) ∧
     (¬ ∃ T, HasTypeB InBound8 VBudget.empty Spec.VEnv.empty 0 (fun _ => 1) []
        (.sort vLevel9) T) ∧
     (∀ _ : SemHierarchy.{0} (fun _ => True),
       SfCtxWfTcMetaBundleB (fun _ => True) VBudget.top Spec.VEnv.empty
         ({ constants := [] } : LkEnv) (fun _ => 1) ∧
       CrMetaBaseWfB (fun _ => True) VBudget.top envBoolId (fun _ => 1))) ∧
    -- (3) `#73 StructEta` `10`-decl `bs_kissat` (`ocKissat6 ≠ False`, `¬ NoMultiFieldStruct`) →
    -- `SfCtxWfStructEtaTcMetaBundleB` + unguarded-`Γ` obstructions:
    (TrEnvCastB InBound8 budKissat10 budKissat10 envKissat10 ocKissat6 lkenvKissat10 ∧
     ¬ NoMultiFieldStruct lkenvKissat10 ∧
     (∃ M10 : VName → List Nat → boundedHierarchy8.Val,
       DEnvModel boundedHierarchy8 budKissat10 envKissat10 M10 ∧
       DOneCtorProjSem boundedHierarchy8 M10 ocKissat6 ∧
       (∀ v, (∀ v0, CrMetaStructEtaWf InBound8 budKissat10 envKissat10 ocKissat6 v0) →
         SfCtxWfStructEtaTcMetaBundleB InBound8 budKissat10 envKissat10 ocKissat6
           lkenvKissat10 v)) ∧
     (¬ TcDefEqStructCastBMetaCore InBound8 budKissat10 envKissat10 ocKissat6 lkenvKissat10
        (fun _ => 0) ∧
      ¬ WhnfRecCicRulesCastBLinked InBound8 budKissat10 envKissat10 ocKissat6 lkenvKissat10
        (fun _ => 0))) ∧
    -- (4) Concrete `725`-fn compiled callback execution on concrete `Mem 64`:
    (∃ (pSortCb : BitVec 64) (mCb : Mem 64),
      sfMasterTcCbClosedEnv sfCbWitRo sfMissCodeSpecEnv "lk_sf_ad_check"
        [i64, i64, i32, i64, i64, i64] [i64]
        (sfCbWitCtx, sfuWitEnvP, 1#32, pSortCb, 1#64, sfCbWitErr, ()) mCb
        (fun (r, ()) m1 =>
          r = 0#64 ∨ (r ≠ 0#64 ∧ ∃ H' R, LiveExprIn H' r (.sort (.succ .zero)) ∧
            (cell (t := i32) sfCbWitErr 0#32 ⋆ R) m1))
        (fun _ _ _ _ => False) ∧
      sfMasterTcCbClosedEnv sfCbWitRo sfMissCodeSpecEnv "lk_sf_ad_is_def_eq"
        [i64, i64, i32, i64, i64, i64] [i32]
        (sfCbWitCtx, sfuWitEnvP, 1#32, pSortCb, pSortCb, sfCbWitErr, ()) mCb
        (fun (r, ()) m1 =>
          r = 0#32 ∨ (r = 1#32 ∧ ∃ R, (cell (t := i32) sfCbWitErr 0#32 ⋆ R) m1))
        (fun _ _ _ _ => False)) := by
  -- (0) & (4) from `#75` closed `725`-fn witness:
  obtain ⟨hSound, hDisj, h34, hLiftTc, ⟨pSortCb, _, mCb, hChkCb, _, hDefEqCb, _, _⟩,
    _, _, _⟩ := sfCtxWf_master_zero_hyp_witness.{0}
  -- (1) Concrete `SfMetaIndState7` + `GEnvModel` + `DefEqsSynInvB` → zero-`hStr2` `MetaB`:
  obtain ⟨pLpB, pSortB, pPiB, HB, mB, budCB, ΨB, ΓcbB, _, _, _, _,
    hNotDeadB, _, hPsiChkB, hPsiEnsB, _, hPsiDefEqB, hBridgeB, _, _⟩ :=
    sfCbWit_bridges_and_tcSoundOpsBCast_inhabited
  have hS7Empty : SfMetaIndState7 budCB budCB Spec.VEnv.empty (fun _ _ _ _ _ _ => False) lkEnvEmpty
      (fun _ _ => dDefault boundedHierarchy8) :=
    ⟨sfMetaIndCore_empty boundedHierarchy8 inBoundWf_le8 rfl (fun _ _ h => h),
     .empty rfl (fun _ _ h => h)⟩
  have hMGEmpty : ∀ v0, (∀ i, 1 ≤ v0 i) → ∀ U,
      ∃ M, GEnvModel boundedHierarchy8 budCB Spec.VEnv.empty U v0 M :=
    fun v0 _ U => ⟨_, gEnvModel_empty boundedHierarchy8 budCB U v0⟩
  have hSynEmpty := defEqsSynInvB_empty InBound8 budCB
  obtain ⟨hCrBAll, hMetaB1, hWaveD1⟩ :=
    sfMetaIndState7_to_ctxWfTcMetaB_and_waveDPackB_of_gEnvModel hS7Empty
      (fun _ => Nat.le_refl 1) hMGEmpty hSynEmpty
      (fun _ _ ⟨_, _, _, _, hc⟩ => by cases hc)
      (fun _ _ ⟨_, _, _, _, hc⟩ => by cases hc)
      (fun _ _ hq => by have h := hq.1; cases h)
      (fun _ _ _ hc => by cases hc)
      (fun _ _ _ _ hf => by simp [lkEnvEmpty, LkEnv.find?] at hf)
      (fun _ _ _ hf => by simp [lkEnvEmpty, LkEnv.find?] at hf)
      (fun _ _ hf => by simp [lkEnvEmpty, LkEnv.find?] at hf)
      (fun hf => by simp [lkEnvEmpty, LkEnv.find?] at hf)
      (fun {_ df} hAll hSome => hAll df (by simp [VInductDecl.allDefEqs, hSome]))
  have hWf8Empty := sfMetaIndState7_to_wf8_trEnvCastB hS7Empty
  have hCbBridge := SfCtxWfCbBridgeH.of_compiled hBridgeB
  have hTcOps7 := sfCtxWf_tcSoundOpsBCast_of_state7 hS7Empty hCbBridge
  -- (2) `#69 HStr2` witnesses:
  obtain ⟨_, _, hBundleBEmpty, _, _⟩ := wit_hStr2_empty_bounded8_zero_hyp
  obtain ⟨hCrBBool, hUninhBool, _, _⟩ := wit_hStr2_boolId_bounded8_zero_hyp
  obtain ⟨⟨hBadCl, _, _, _, hBadNot⟩, ⟨_, _, _, hNoSort9, _⟩, _, _⟩ :=
    wit_hStr2_sharpness_and_kissat_zero_hyp
  -- (3) `#73 StructEta` 10-decl `bs_kissat` witness (`ocKissat6 ≠ False`!):
  obtain ⟨⟨_, _, hTrK10, _, _, _, hNotNoMulti⟩,
    ⟨M10, hDM10, hD1c10, _, _, _, _, _, _, hMkEta10⟩, _, hObs10⟩ :=
    nv_structEta_bs_kissat_full10_zero_hyp
  exact
    ⟨hSound, hDisj, h34, hLiftTc,
     ⟨pLpB, pSortB, pPiB, HB, mB, budCB, ΨB, ΓcbB,
      hS7Empty, hCrBAll, hMetaB1, hWaveD1, hWf8Empty,
      fun v => sfStrictCtxWf_all47_of_cicMetaWfB_noNat
        { base :=
            { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
              envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
              rtNe := by decide, tc8Ne := by decide }
          R_env := rcUnit pLpB
          envPNe := by decide }
        ΨB hMetaB1.cicMetaWfB rfl,
      hCbBridge, hTcOps7, hNotDeadB, hPsiChkB, hPsiEnsB, hPsiDefEqB⟩,
     ⟨SfMetaIndWfMetaBundleB.to_ctxWfTcMetaB hBundleBEmpty,
      (SfMetaIndWfMetaBundleB.to_whnfRecCicRulesCastBWf hBundleBEmpty).1,
      hCrBBool, hUninhBool, ⟨hBadCl, hBadNot⟩, hNoSort9,
      fun H =>
        let ⟨hCrBReg, _, hBndReg, _, _⟩ := wit_hStr2_regimeB_unbounded.{0} H
        ⟨SfMetaIndWfMetaBundleB.to_ctxWfTcMetaB hBndReg, hCrBReg⟩⟩,
     ⟨hTrK10, hNotNoMulti,
      ⟨M10, hDM10, hD1c10, fun v hCr =>
        SfMetaStructEtaWfMetaBundle.to_ctxWfStructEtaTcMetaB (hMkEta10 v hCr).1⟩,
      hObs10⟩,
     ⟨pSortCb, mCb, hChkCb, hDefEqCb⟩⟩

end

-- Compile-time `isForall = false` (0-hypothesis!) verification on our master witness!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let nm := ``sfCtxWfMetaB_master_zero_hyp_witness
  let some info := env.find? nm | throwError "missing {nm}"
  if info.type.isForall then
    throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

/-! ## `#assert_std3` Axiom Hygiene Guard (100% Direct Public Coverage) -/

#assert_std3 sfCtxWfMetaB_master_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfMetaBWitness
