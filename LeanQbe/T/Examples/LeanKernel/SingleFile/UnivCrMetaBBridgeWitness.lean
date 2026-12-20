/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCrMetaBBridgeTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Witness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfWitness
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Concrete `0`-Hypothesis (`isForall = false`) `CrMetaBaseWfB` → `LkTc` Witnesses
(`SingleFile/UnivCrMetaBBridgeWitness`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) concrete **`0`-hypothesis**
(`!ci.type.isForall`, compile-time `#eval`-verified!) witnesses certifying the complete Wave-E6
`MR 69` (`SfMetaIndWfMetaBundleB`, ZERO `hStr2`!) → `LkTc` bridge at finite `Sort 0..8` AND in
Regime B unbounded:

1. **`wit_crMetaBBridge_empty_bounded8_zero_hyp`** (`0` hypotheses, `Sort 0..8`, `<= std3`):
   - Unconditionally discharges `SfMetaIndWfMetaBundleB`, ALL `5/5` verbatim Wave-D `CtxWfCastB`
     contracts (`WhnfRecCicRulesCastBWf`, `BetaOneSoundCastBWf`, `TcDefEqStructCastBMetaCoreWf`,
     `TcDeltaCastMeta`, `TcInferCastBMetaWf`), `.letE`-inclusive `TcDefEqStructCastBMetaFullWfB`,
     verbatim `SfUnifiedCicMetaWf`, `SfUnifiedCicMetaWfPos`, AND `SfCtxWfTcMetaBundleB`!
   - Unconditionally discharges **`47/47` (`51/51`) `SfStrictCtxWfAll47Discharged`** AND literal
     **`TcSoundOpsBCast`** on concrete `SF-3a` `sfOpsLkHeapDenFramedWf` + `mB : Mem 64` + `ΨB`
     (eliminating the `CrMetaBaseWf → ...` conditional from `UnivTcCtxWfWitness` — ZERO `hStr2`!).
   - Live `UnivCrMetaBBridgeBase` derivations at `Sort 0..8`: `trExprSB_instantiate1_lam_noProj`,
     `trExprSB_instantiate1_let_noProj`, `trExprSB_abstract_fvars` + `trExprSB_instantiateRev_fvars`
     round-trip, `trExprSB_lowerLooseBVars_deadLet`, `strengthenLcUninhWfB_drop_outer_lam_let`
     across uninhabited `vFalseH`, `trExprSB_iff_trExprCastB_noProj_wf`, and
     `trExprSB_consistent_bounded7`.
2. **`wit_crMetaBBridge_boolId_bounded8_zero_hyp`** (`0` hypotheses, inductive `envBoolId` +
   `Bool.rec.{u}` iota rules + universe-polymorphic `def myId.{u}`, `Sort 0..8`, `<= std3`):
   - Live **`strengthenLcUninhWfB_trExprCastB`** dropping uninhabited `vFalseH := ∀ P : Prop, P`
     from a live 19-rule `TrExprCastB`-translated `.letE` wrapping `Bool.true` into
     `TrExprCastB ∧ TrExprSB ∧ TrExprS ∧ HasTypeCastB ∧ IsDefEqCastB`!
   - Live `trExprSB_instantiate1_let_noProj` AND `trExprSB_instantiateLParamsRaw_noProj`
     (universe-polymorphic `myId.{u} ↦ myId.{1}`!), jointly certified with ALL `5/5` Wave-D
     contracts on `lkenvBoolIdRules` + compiled `isDefEqBinding_castB_coreWf_noLet_realizes`!
3. **`wit_crMetaBBridge_live_lctx_725fn_zero_hyp`** (`0` hypotheses, concrete finite `Mem 64` +
   closed `725`-fn `sfMasterTcCbClosedEnv`, `Sort 0..8`, `<= std3`):
   - Exercises live-heap `LiveVLCtxChainWfCastB → CtxWfCastB + CtxWfB + LiveVLCtxChainWfSB` AND
     `sfStrictTcInvH_to_ctxWfCastB` + `sfStrictTcInvH_to_ctxWfB` on concrete `m0 : Mem 64` (both
     `.empty` AND non-empty pushed `VLCtx.empty.pushLam (some fid) (.sort .zero)` from real
     compiled `lk_lctx_mk_cdecl_fresh`!), plus real compiled `lk_sf_ad_{check,ensure_sort,is_def_eq,
     is_prop}`, `lk_sf_ind_is_def_eq`, and `lk_tc_is_nat_succ`!
4. **`wit_crMetaBBridge_regimeB_unbounded`** (Regime B over ANY `H : SemHierarchy (fun _ => True)`
   at `VBudget.top`, NO `Sort 8` ceiling!):
   - Directly upgrades `SfMetaIndWfMetaBundleB` via `to_wfMetaBundle_unbounded`,
     `to_structMetaFullWf_unbounded`, `to_ctxWfTcMetaB`, `sfCrMetaB_all47_of_bundleB_noNat`, and
     `sfCrMetaB_tcLowerDefEqInvH_unbounded_of_bundleB`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCrMetaBBridgeWitness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency (boundedHierarchy8)
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound (lkExprNoProj)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore (EnvSub)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq (leanTcIsDefEqBindingSpec)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec (lkTcFullRecMod)
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned (sfOpsLkHeapDenFramedWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv (TcSoundOpsBCast)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic3
  (TcLowerDefEqInvH TcCalleeDefEqH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase (SfFVarStore)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (sfMissCodeSpecEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp (lkEnvEmpty)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
  (sfuWitRt sfuWitSt sfuWitTc sfuWitEnvP sfuWitHooks sfuWitCfgModeV)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (rcAdd1 rcFull rcSupp LkRcInv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase (lkExprInstantiateLParamsRaw)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
  (vLCtxOfBinders vLCtxAnonOfBinders)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpBase (TcDeltaCastMeta)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase (vLCtxFreshFVar)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
  (LkLctxPushBagSafeH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpLower
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
  (SfAssemblyFrame SfUnifiedTcBodyAt)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpWitness
  (sfAsmWit_nonempty_5obj_inv_top)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpWitness (sfaWitFvars)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpBase (sfCbWrapperFns)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpOps
  (sfCbKeepMeta sfCbStaticExtFrame)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpWitnessBase
  (sfCbWitRo sfCbWitAddrs sfCbWitCtx sfCbWitErr sfCbWitOps)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpWitness
  (sfCbWit_bridges_and_tcSoundOpsBCast_inhabited)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth (dDefault)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop (isDefEqB_to_isDefEqCastB)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormModels
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBool
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBoolId
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Bounds
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Witness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWhnfBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWhnfRules
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCrMetaBBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCrMetaBBridgeTop

open scoped LeanQbe.T.FC LeanQbe.T.BvHom

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivCrMetaBBridgeWitness leaked arch imports: {arch.toList}"

private theorem vEnv_empty_closed_w : Spec.VEnv.empty.Closed :=
  ⟨(fun _ _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem empty_bundleB_of_bud (bud : VBudget) (v : Nat → Nat) (hvPos : ∀ i, 1 ≤ v i) :
    SfMetaIndWfMetaBundleB InBound8 bud bud Spec.VEnv.empty lkEnvEmpty v boundedHierarchy8
      (fun _ _ => dDefault boundedHierarchy8) :=
  sfMetaIndState_to_wfMetaBundleB_of_crMetaBaseWfB
    (sfMetaIndState_empty boundedHierarchy8 inBoundWf_le8 (budSub := bud) (bud := bud) rfl
      (fun _ _ h => h))
    hvPos
    (fun U => ⟨_, gEnvModel_empty boundedHierarchy8 bud U v⟩)
    (defEqsSynInvB_empty InBound8 bud)
    (fun _ _ _ _ h => by simp [lkEnvEmpty, LkEnv.find?] at h)
    (fun _ _ _ h => by simp [lkEnvEmpty, LkEnv.find?] at h)
    (fun _ _ h => by simp [lkEnvEmpty, LkEnv.find?] at h)
    (fun h => by simp [lkEnvEmpty, LkEnv.find?] at h)
    (fun {_ df} hAll hSome => hAll df (by simp [VInductDecl.allDefEqs, hSome]))
    (fun v0 hvPos0 =>
      crMetaBaseWfB_of_gEnvModel boundedHierarchy8 vEnv_empty_closed_w hvPos0
        (fun U => ⟨_, gEnvModel_empty boundedHierarchy8 bud U v0⟩)
        (defEqsSynInvB_empty InBound8 bud)
        (fun _ ⟨_, _, _, _, hc⟩ => by cases hc)
        (fun _ ⟨_, _, _, _, hc⟩ => by cases hc)
        (fun _ hQ => by have h := hQ.1; cases h)
        (fun _ _ hc => by cases hc))

private theorem sfUnifiedTcBodyAt_empty_to_strict {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R k m}
    (hb : SfUnifiedTcBodyAt cfg Ψ fvSt H R AllocMap.empty emp .empty [] k m) :
    SfStrictTcInvH cfg Ψ H ⟨⟨AllocMap.empty, emp⟩, none⟩ .empty [] k m := by
  obtain ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hwf, hnd, htc, hmpz, hmpzB, hcsSz,
    hRc, hSupp, hCwf, hfl, hCompat, hNodup, hch, _, _, hlp, hng, hmem⟩ := hb
  have hhead : dyn.head = 1#64 := hch
  have hlp1 : dyn.lpP = 1#64 := hlp
  have hRc' : LkRcInv H (fun p =>
      (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) +
        rcFull cfg.R_env R p) := by
    obtain ⟨addrs, hndA, hdomA, hacc⟩ := hRc
    refine ⟨addrs, hndA, hdomA, fun p o hp => ?_⟩
    have hp1 : p ≠ 1#64 := fun h => by
      have ht := (hwf p o hp).2; rw [h] at ht; exact absurd ht (by decide)
    simpa [hhead, rcUnit, hp1] using hacc p o hp
  have hSupp' : ∀ p, rcSupp (fun q =>
      (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q + rcUnit ngPfx q) +
        rcFull cfg.R_env R q) p → LkLiveObjAtH H p := by
    intro p hp
    by_cases hp1 : p = 1#64
    · subst hp1; exact Or.inr (Or.inl (by decide))
    · exact hSupp p (by simpa [rcSupp, hhead, rcUnit, hp1] using hp)
  exact ⟨fvSt, R, ⟨⟨(fun _ _ h => nomatch h),
    ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj,
      ⟨hwf, hnd, htc, hmpz, hmpzB, hcsSz, hRc', hSupp'⟩,
      hCwf, hfl, hCompat, hNodup, hch, hlp, Or.inl hlp1, hng, hmem⟩⟩,
    (fun _ h => nomatch h)⟩⟩

public section

/-- **Witness 1 (`0` hypotheses, `Sort 0..8`, `<= std3`)**:
Unconditionally inhabits `SfMetaIndWfMetaBundleB`, ALL `5/5` Wave-D `CtxWfCastB` contracts,
`.letE`-inclusive `TcDefEqStructCastBMetaFullWfB`, verbatim `SfUnifiedCicMetaWf`,
`SfCtxWfTcMetaBundleB`, **unconditional `47/47` `SfStrictCtxWfAll47Discharged`**, AND literal
**`TcSoundOpsBCast`** on concrete `SF-3a` `sfOpsLkHeapDenFramedWf` + `mB : Mem 64` + `ΨB`
(ZERO `CrMetaBaseWf` / ZERO `hStr2` residual!), PLUS live `TrExprSB` substitution, abstract/
instantiate round-trip, dead-let drop, outer-binder `.letE` drop across uninhabited `vFalseH`,
`TrExprSB ↔ TrExprCastB` equivalence, and headroom-7 consistency! -/
theorem wit_crMetaBBridge_empty_bounded8_zero_hyp :
    let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
    let lke : LkEnv := ({ constants := [] } : LkEnv)
    let v1 : Nat → Nat := fun _ => 1
    let lkIdP : LkExpr := .forallE .anonymous (.sort .zero) (.bvar 0) .default
    let lkLet : LkExpr := .letE .anonymous (.sort .zero) lkIdP (.bvar 0) false
    let vFalse : VExpr := .forallE (.sort .zero) (.bvar 0)
    -- (1) Full zero-residual meta bundle + ALL 5 Wave-D contracts + FullWfB + CicMetaWf + TcMetaB:
    SfMetaIndWfMetaBundleB InBound8 VBudget.empty VBudget.empty Spec.VEnv.empty lke v1
      boundedHierarchy8 (fun _ _ => dDefault boundedHierarchy8) ∧
    (WhnfRecCicRulesCastBWf InBound8 VBudget.empty Spec.VEnv.empty oc lke v1 ∧
     BetaOneSoundCastBWf InBound8 VBudget.empty Spec.VEnv.empty oc v1 ∧
     TcDefEqStructCastBMetaCoreWf InBound8 VBudget.empty Spec.VEnv.empty oc lke v1 ∧
     TcDeltaCastMeta InBound8 VBudget.empty Spec.VEnv.empty oc lke ∧
     TcInferCastBMetaWf InBound8 VBudget.empty Spec.VEnv.empty oc lke v1) ∧
    TcDefEqStructCastBMetaFullWfB InBound8 VBudget.empty Spec.VEnv.empty lke v1 ∧
    SfUnifiedCicMetaWf InBound8 VBudget.empty Spec.VEnv.empty oc lke ∧
    SfCtxWfTcMetaBundleB InBound8 VBudget.empty Spec.VEnv.empty lke v1 ∧
    -- (2) Concrete `SF-3a` `TcSoundOpsBCast` + UNCONDITIONAL `47/47` `SfStrictCtxWfAll47Discharged`
    -- (ZERO `CrMetaBaseWf` hypothesis!) + live `ΨB` firing + negative `0xDEAD#64` rejection:
    (∃ (pLp pSort pPi : BitVec 64) (H : LkHeapMap) (mB : Mem 64)
      (budCB : VBudget) (ΨB : CodeSpecEnv),
      let cfgOf : (v : Nat → Nat) →
          SfUnifiedTcCfg InBound8 budCB Spec.VEnv.empty oc lkEnvEmpty v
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
      SfMetaIndWfMetaBundleB InBound8 budCB budCB Spec.VEnv.empty lkEnvEmpty v1
        boundedHierarchy8 (fun _ _ => dDefault boundedHierarchy8) ∧
      (∀ v, SfStrictCtxWfAll47Discharged (cfgOf v) ΨB) ∧
      TcSoundOpsBCast InBound8 budCB Spec.VEnv.empty oc (fun _ => True) den sfCbWitAddrs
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
    -- (3) Live `UnivCrMetaBBridgeBase` derivations at `Sort 0..8`:
    ((TrExprSB InBound8 VBudget.empty Spec.VEnv.empty lke [] v1 .empty lkLet vFalse ↔
      TrExprCastB InBound8 VBudget.empty Spec.VEnv.empty oc lke [] v1 .empty lkLet vFalse) ∧
     TrExprSB InBound8 VBudget.empty Spec.VEnv.empty lke [] v1 .empty
       ((LkExpr.bvar 0).instantiatePure 0 [lkIdP] false) vFalse ∧
     TrExprSB InBound8 VBudget.empty Spec.VEnv.empty lke [] v1 .empty
       (lkLet.instantiatePure 0 [lkIdP] false) vFalse ∧
     TrExprSB InBound8 VBudget.empty Spec.VEnv.empty lke [] v1
       (VLCtx.empty.pushLam (some (.str .anonymous "x".toUTF8.toList)) (.sort .zero))
       (((LkExpr.fvar (.str .anonymous "x".toUTF8.toList)).abstractPure 0
           [.fvar (.str .anonymous "x".toUTF8.toList)]).instantiatePure
         0 [.fvar (.str .anonymous "x".toUTF8.toList)] true) (.bvar 0) ∧
     TrExprSB InBound8 VBudget.empty Spec.VEnv.empty lke [] v1 .empty
       ((LkExpr.sort .zero).lowerLooseBVarsPure 1 1) (.sort .zero) ∧
     (∃ e0' T0,
       TrExprSB InBound8 VBudget.empty Spec.VEnv.empty lke [] v1 .empty lkLet e0' ∧
       TrExprS Spec.VEnv.empty lke [] .empty lkLet e0' ∧
       TrExprCastB InBound8 VBudget.empty Spec.VEnv.empty oc lke [] v1 .empty lkLet e0' ∧
       HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty oc 0 v1 [] e0' T0 ∧
       IsDefEqCastB InBound8 VBudget.empty Spec.VEnv.empty oc 0 v1 [vFalse]
         vFalse (e0'.liftN 1 0) (.sort .zero)) ∧
     ¬ ∃ (e : LkExpr) (t : VExpr),
       TrExprSB InBound8 VBudget.empty Spec.VEnv.empty lke [] v1 .empty e t ∧
       HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty oc 0 v1 [] t vFalse) := by
  obtain ⟨_, _, hBundle, _, _⟩ := wit_hStr2_empty_bounded8_zero_hyp
  have hcl := vEnv_empty_closed_w
  have hSyn := defEqsSynInvB_empty InBound8 VBudget.empty
  have hMG : ∀ U, ∃ M, GEnvModel boundedHierarchy8 VBudget.empty Spec.VEnv.empty U (fun _ => 1) M :=
    fun U => ⟨_, gEnvModel_empty boundedHierarchy8 VBudget.empty U (fun _ => 1)⟩
  have hNoSucc : Spec.VEnv.empty.constants vNameNatSucc = none := rfl
  obtain ⟨pLpB, pSortB, pPiB, HB, mB, budCB, ΨB, _, _, _, _, _,
    hNotDeadB, _, hPsiChkB, hPsiEnsB, _, hPsiDefEqB, hBridgeB, _, _⟩ :=
    sfCbWit_bridges_and_tcSoundOpsBCast_inhabited
  have hBcb := empty_bundleB_of_bud budCB (fun _ => 1) (fun _ => Nat.le_refl 1)
  have hCbBridge := SfCtxWfCbBridgeH.of_compiled hBridgeB
  -- Live `.letE` derivations in `VEnv.empty`
  have hB0 : InBound8 ((VLevel.zero).eval (fun _ => 1)) := by simp [InBound8, VLevel.eval]
  have hB1 : InBound8 ((VLevel.succ .zero).eval (fun _ => 1)) := by simp [InBound8, VLevel.eval]
  have hSort0B : HasTypeB InBound8 VBudget.empty Spec.VEnv.empty 0 (fun _ => 1) []
      (.sort .zero) (.sort (.succ .zero)) := .sortDF trivial trivial (fun _ => rfl) hB1
  have hIm0 : IsDefEqB InBound8 VBudget.empty Spec.VEnv.empty 0 (fun _ => 1) []
      (.sort (.imax (.succ .zero) .zero)) (.sort .zero)
      (.sort (.succ (.imax (.succ .zero) .zero))) :=
    .sortDF ⟨trivial, trivial⟩ trivial (fun _ => rfl) (by simp [InBound8, VLevel.eval])
  have hIm01 : IsDefEqB InBound8 VBudget.empty Spec.VEnv.empty 0 (fun _ => 1)
      [.forallE (.sort .zero) (.bvar 0)]
      (.sort (.imax (.succ .zero) .zero)) (.sort .zero)
      (.sort (.succ (.imax (.succ .zero) .zero))) :=
    .sortDF ⟨trivial, trivial⟩ trivial (fun _ => rfl) (by simp [InBound8, VLevel.eval])
  have hBIm1 : InBound8 ((VLevel.succ (.imax (.succ .zero) .zero)).eval (fun _ => 1)) := by
    simp [InBound8, VLevel.eval]
  have hFalseB : HasTypeB InBound8 VBudget.empty Spec.VEnv.empty 0 (fun _ => 1) []
      (.forallE (.sort .zero) (.bvar 0)) (.sort .zero) :=
    .defeq hBIm1 hIm0 (.forallEDF hB1 hB0 hSort0B (.bvar .zero))
  have hSort0B1 : HasTypeB InBound8 VBudget.empty Spec.VEnv.empty 0 (fun _ => 1)
      [.forallE (.sort .zero) (.bvar 0)] (.sort .zero) (.sort (.succ .zero)) :=
    .sortDF trivial trivial (fun _ => rfl) hB1
  have hFalseB1 : HasTypeB InBound8 VBudget.empty Spec.VEnv.empty 0 (fun _ => 1)
      [.forallE (.sort .zero) (.bvar 0)] (.forallE (.sort .zero) (.bvar 0)) (.sort .zero) :=
    .defeq hBIm1 hIm01 (.forallEDF hB1 hB0 hSort0B1 (.bvar .zero))
  have hTrIdP : TrExprSB InBound8 VBudget.empty Spec.VEnv.empty
      ({ constants := [] } : LkEnv) [] (fun _ => 1) .empty
      (.forallE .anonymous (.sort .zero) (.bvar 0) .default)
      (.forallE (.sort .zero) (.bvar 0)) := .forallE (.sort rfl) (.bvar rfl)
  have hTrIdP1 : TrExprSB InBound8 VBudget.empty Spec.VEnv.empty
      ({ constants := [] } : LkEnv) [] (fun _ => 1)
      (VLCtx.empty.pushLam none (.forallE (.sort .zero) (.bvar 0)))
      (.forallE .anonymous (.sort .zero) (.bvar 0) .default)
      (.forallE (.sort .zero) (.bvar 0)) := .forallE (.sort rfl) (.bvar rfl)
  have hInstLam := trExprSB_instantiate1_lam_noProj (bodyE := .bvar 0) hcl trivial
    (show lkExprNoProj (.forallE .anonymous (.sort .zero) (.bvar 0) .default) from
      ⟨trivial, trivial⟩)
    (TrExprSB.bvar (Δ := VLCtx.empty.pushLam none (.sort .zero)) (i := 0) rfl) hTrIdP hFalseB
  have hTrLetInLet : TrExprSB InBound8 VBudget.empty Spec.VEnv.empty
      ({ constants := [] } : LkEnv) [] (fun _ => 1)
      (VLCtx.empty.pushLet none (.sort .zero) (.forallE (.sort .zero) (.bvar 0)))
      (.letE .anonymous (.sort .zero) (.forallE .anonymous (.sort .zero) (.bvar 0) .default)
        (.bvar 0) false)
      (.forallE (.sort .zero) (.bvar 0)) :=
    .letE (.sort rfl) (.forallE (.sort rfl) (.bvar rfl)) hB1 hSort0B hFalseB (.bvar rfl)
  have hInstLet := trExprSB_instantiate1_let_noProj hcl
    (show lkExprNoProj (.letE .anonymous (.sort .zero)
      (.forallE .anonymous (.sort .zero) (.bvar 0) .default) (.bvar 0) false) from
      ⟨trivial, ⟨trivial, trivial⟩, trivial⟩)
    (show lkExprNoProj (.forallE .anonymous (.sort .zero) (.bvar 0) .default) from
      ⟨trivial, trivial⟩)
    hTrLetInLet hTrIdP
  have hAbsFVar : TrExprSB InBound8 VBudget.empty Spec.VEnv.empty
      ({ constants := [] } : LkEnv) [] (fun _ => 1) (VLCtx.empty.pushLam none (.sort .zero))
      ((LkExpr.fvar (.str .anonymous "x".toUTF8.toList)).abstractPure 0
        [.fvar (.str .anonymous "x".toUTF8.toList)])
      (.bvar 0) := by
    have h1 := trExprSB_abstract_fvars
      (bs := [(.str .anonymous "x".toUTF8.toList, .vlam (.sort .zero))]) (Δ := .empty)
      (by simp) rfl
      (show TrExprSB InBound8 VBudget.empty Spec.VEnv.empty ({ constants := [] } : LkEnv) []
        (fun _ => 1)
        ⟨vLCtxOfBinders [(.str .anonymous "x".toUTF8.toList, .vlam (.sort .zero))] ++ []⟩
        (.fvar (.str .anonymous "x".toUTF8.toList)) (.bvar 0) from
        .fvar (by simp [vLCtxOfBinders, VLCtx.lookupFVar, vLCtxLookupFVar]))
    simpa [vLCtxAnonOfBinders, VLCtx.pushLam, VLCtx.empty] using h1
  have hInstFVar : TrExprSB InBound8 VBudget.empty Spec.VEnv.empty
      ({ constants := [] } : LkEnv) [] (fun _ => 1)
      (VLCtx.empty.pushLam (some (.str .anonymous "x".toUTF8.toList)) (.sort .zero))
      (((LkExpr.fvar (.str .anonymous "x".toUTF8.toList)).abstractPure 0
          [.fvar (.str .anonymous "x".toUTF8.toList)]).instantiatePure
        0 [.fvar (.str .anonymous "x".toUTF8.toList)] true) (.bvar 0) := by
    have hAbsEq : (LkExpr.fvar (.str .anonymous "x".toUTF8.toList)).abstractPure 0
        [.fvar (.str .anonymous "x".toUTF8.toList)] = .bvar 0 := by
      simp [LkExpr.abstractPure, lkAbstractScan]
    have h1 := trExprSB_instantiateRev_fvars
      (bs := [(.str .anonymous "x".toUTF8.toList, .vlam (.sort .zero))]) (Δ := .empty)
      (e := (LkExpr.fvar (.str .anonymous "x".toUTF8.toList)).abstractPure 0
        [.fvar (.str .anonymous "x".toUTF8.toList)])
      (by simp) (by rw [hAbsEq]; intro _ _; trivial) (by rw [hAbsEq]; decide)
      (by simpa [vLCtxAnonOfBinders, VLCtx.pushLam, VLCtx.empty] using hAbsFVar)
    simpa [vLCtxOfBinders, VLCtx.pushLam, VLCtx.empty] using h1
  have hDeadLet : TrExprSB InBound8 VBudget.empty Spec.VEnv.empty
      ({ constants := [] } : LkEnv) [] (fun _ => 1) .empty
      ((LkExpr.sort .zero).lowerLooseBVarsPure 1 1) (.sort .zero) :=
    (strengthenLcUninhWfB_drop_let_dead rfl
      (TrExprSB.sort
        (Δ := VLCtx.empty.pushLet none (.sort .zero) (.forallE (.sort .zero) (.bvar 0)))
        rfl)).1
  have hWfFalse : CtxWfCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [.forallE (.sort .zero) (.bvar 0)] :=
    .cons .nil hB0 (isDefEqB_to_isDefEqCastB hFalseB)
  have hOuterDrop := strengthenLcUninhWfB_drop_outer_lam_let hBundle.hUninhWfB
    (lps := []) (Δ := .empty) (nm := .anonymous) (ty := .sort .zero)
    (val := .forallE .anonymous (.sort .zero) (.bvar 0) .default) (body := .bvar 0) (nd := false)
    hWfFalse trivial ⟨trivial, trivial⟩ trivial rfl (.sort rfl) hTrIdP1 hB1 hSort0B1 hFalseB1
    (.bvar rfl) (isDefEqB_to_isDefEqCastB hFalseB1)
  have hNoFalse : ¬ ∃ (e : LkExpr) (t : VExpr),
      TrExprSB InBound8 VBudget.empty Spec.VEnv.empty ({ constants := [] } : LkEnv) []
        (fun _ => 1) .empty e t ∧
      HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False) 0
        (fun _ => 1) [] t (.forallE (.sort .zero) (.bvar 0)) := by
    rintro ⟨_, t, _, ht⟩
    let M0 : ConstInterp boundedHierarchy8 := ⟨fun _ _ => boundedHierarchy8.empty⟩
    have hUses : EnvUsesOnlyDeclared Spec.VEnv.empty :=
      ⟨(fun _ _ h => nomatch h), (fun _ h => nomatch h)⟩
    have hM0 : EnvModel boundedHierarchy8 VBudget.empty Spec.VEnv.empty M0 :=
      ⟨(fun _ _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
    obtain ⟨_, _, hEq, _, _⟩ := ht.sound hcl hUses hM0 (fun _ _ h => nomatch h) (fun h => nomatch h)
      (fun _ h => by cases h) .nil
    have hR : boundedHierarchy8.IsRespFam
        (boundedHierarchy8.USetoid 0 boundedHierarchy8.inBound_zero) (fun P => P) :=
      ⟨boundedHierarchy8.isSetoid_USetoid 0 _,
        fun _ hP => boundedHierarchy8.isSetoid_of_mem_USetoid hP,
        fun _ _ h => (boundedHierarchy8.sEq_USetoid.mp h).2⟩
    have hPF : boundedHierarchy8.mem boundedHierarchy8.propFalse
        (boundedHierarchy8.car (boundedHierarchy8.USetoid 0 boundedHierarchy8.inBound_zero)) :=
      boundedHierarchy8.mem_USetoid_zero.mpr (boundedHierarchy8.mem_propSet.mpr (Or.inl rfl))
    have hApp := boundedHierarchy8.sApp_sEq hR
      (by simpa [evalExpr, evalSort, VLevel.eval, boundedHierarchy8.inBound_zero] using hEq)
      ((boundedHierarchy8.isSetoid_USetoid 0 _).sEq_refl hPF)
    have hm := boundedHierarchy8.isSetoid_propFalse.sEq_mem_left hApp
    rw [SemHierarchy.propFalse, SemHierarchy.sDisc, boundedHierarchy8.car_mkSetoid] at hm
    exact boundedHierarchy8.not_mem_empty _ hm
  have hIff := trExprSB_iff_trExprCastB_noProj_wf boundedHierarchy8
    (lkenv := ({ constants := [] } : LkEnv)) hcl (fun _ _ => Nat.le_refl 1)
    (gEnvModel_empty boundedHierarchy8 VBudget.empty 0 (fun _ => 1)) hSyn (lps := []) (Δ := .empty)
    .nil
    (show lkExprNoProj (.letE .anonymous (.sort .zero)
      (.forallE .anonymous (.sort .zero) (.bvar 0) .default) (.bvar 0) false) from
      ⟨trivial, ⟨trivial, trivial⟩, trivial⟩)
    (isDefEqB_to_isDefEqCastB hFalseB)
  exact
    ⟨hBundle,
     SfMetaIndWfMetaBundleB.to_waveD_all_coreWf hBundle,
     SfMetaIndWfMetaBundleB.to_structMetaFullWfB hBundle (fun _ => Nat.le_refl 1) hMG hSyn,
     SfMetaIndWfMetaBundleB.to_cicMetaWf_of_noNat hBundle hNoSucc,
     SfMetaIndWfMetaBundleB.to_ctxWfTcMetaB hBundle,
     ⟨pLpB, pSortB, pPiB, HB, mB, budCB, ΨB,
      hBcb,
      fun v => sfStrictCtxWf_all47_of_cicMetaWf
        { base :=
            { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
              envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
              rtNe := by decide, tc8Ne := by decide }
          R_env := rcUnit pLpB
          envPNe := by decide }
        ΨB (SfMetaIndWfMetaBundleB.to_cicMetaWf_of_noNat hBcb hNoSucc),
      sfCrMetaB_tcSoundOpsBCast_of_bundleB hBcb hCbBridge,
      hNotDeadB, hPsiChkB, hPsiEnsB, hPsiDefEqB⟩,
     ⟨hIff, hInstLam, hInstLet, hInstFVar, hDeadLet, hOuterDrop, hNoFalse⟩⟩

/-- **Witness 2 (`0` hypotheses, inductive `envBoolId` + `Bool.rec.{u}` iota rules + `myId.{u}`,
`Sort 0..8`, `<= std3`)**:
Certifies `strengthenLcUninhWfB_trExprCastB` dropping uninhabited `vFalseH := ∀ P : Prop, P` from a
live 19-rule `TrExprCastB`-translated `.letE` wrapping `Bool.true`, live
`trExprSB_instantiate1_let_noProj`, universe-polymorphic `trExprSB_instantiateLParamsRaw_noProj`
(`myId.{u} ↦ myId.{1}`!), AND ALL `5/5` Wave-D contracts + real `Bool.rec` iota rules + compiled
`isDefEqBinding_castB_coreWf_noLet_realizes` on `lkenvBoolIdRules`! -/
theorem wit_crMetaBBridge_boolId_bounded8_zero_hyp :
    let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
    let v1 : Nat → Nat := fun _ => 1
    let lkBool : LkExpr := .const (.str .anonymous "Bool".toUTF8.toList) []
    let lkTrue : LkExpr :=
      .const (.str (.str .anonymous "Bool".toUTF8.toList) "true".toUTF8.toList) []
    let lkLetTrue : LkExpr := .letE .anonymous lkBool lkTrue (.bvar 0) false
    let vFalse : VExpr := .forallE (.sort .zero) (.bvar 0)
    let uNm : LkName := .str .anonymous "u".toUTF8.toList
    -- (1) Full `CrMetaBaseWfB` + `StrengthenLcUninhWfB` on inductive `envBoolId` (`0` `hStr2`!):
    CrMetaBaseWfB InBound8 budBoolId envBoolId v1 ∧
    StrengthenLcUninhWfB InBound8 budBoolId envBoolId lkenvBoolId v1 ∧
    -- (2) Live `strengthenLcUninhWfB_trExprCastB` dropping uninhabited `vFalse` from `TrExprCastB`
    -- `.letE` wrapping `Bool.true` at `Sort 0..8`:
    (∃ e0' T0,
      TrExprCastB InBound8 budBoolId envBoolId oc lkenvBoolId [] v1 .empty lkLetTrue e0' ∧
      TrExprSB InBound8 budBoolId envBoolId lkenvBoolId [] v1 .empty lkLetTrue e0' ∧
      TrExprS envBoolId lkenvBoolId [] .empty lkLetTrue e0' ∧
      HasTypeCastB InBound8 budBoolId envBoolId oc 0 v1 [] e0' T0 ∧
      IsDefEqCastB InBound8 budBoolId envBoolId oc 0 v1 [vFalse]
        (.const vNameBoolTrue []) (e0'.liftN 1 0) (.const vNameBool [])) ∧
    -- (3) Live `trExprSB_instantiate1_let_noProj` + `trExprSB_instantiateLParamsRaw_noProj`
    -- (`myId.{u}` instantiated at `.succ .zero`!):
    TrExprSB InBound8 budBoolId envBoolId lkenvBoolId [] v1 .empty
      ((LkExpr.bvar 0).instantiatePure 0 [lkTrue] false) (.const vNameBoolTrue []) ∧
    TrExprSB InBound8 budBoolId envBoolId lkenvBoolId [] v1 .empty
      (lkExprInstantiateLParamsRaw
        (.const (.str .anonymous "myId".toUTF8.toList) [.param uNm]) [uNm] [.succ .zero])
      (.const vNameMyId [.succ .zero]) ∧
    -- (4) ALL 5 Wave-D contracts + real `Bool.rec` iota rules on `lkenvBoolIdRules`:
    (WhnfRecCicRulesCastBWf InBound8 budBoolId envBoolId oc lkenvBoolIdRules v1 ∧
     BetaOneSoundCastBWf InBound8 budBoolId envBoolId oc v1 ∧
     TcDefEqStructCastBMetaCoreWf InBound8 budBoolId envBoolId oc lkenvBoolIdRules v1 ∧
     TcDeltaCastMeta InBound8 budBoolId envBoolId oc lkenvBoolIdRules ∧
     TcInferCastBMetaWf InBound8 budBoolId envBoolId oc lkenvBoolIdRules v1) := by
  obtain ⟨hCrB, hUninhB, _, _⟩ := wit_hStr2_boolId_bounded8_zero_hyp
  obtain ⟨hWhnfR, hBetaR, hCoreR, hDeltaR, hInferR, _, _⟩ :=
    wit_waveDCtxWf_boolId_withRules_bounded8_zero_hyp
  have hcl := envBoolId_closed
  have hIotaEq : vBoolDecl.iotaDefEqs = [boolIotaFalseDfB, boolIotaTrueDfB] := rfl
  have hB0 : InBound8 ((VLevel.zero).eval (fun _ => 1)) := by simp [InBound8, VLevel.eval]
  have hB1 : InBound8 ((VLevel.succ .zero).eval (fun _ => 1)) := by simp [InBound8, VLevel.eval]
  have hB2 : InBound8 2 := by simp [InBound8]
  have hokB : budBoolId.okConst vNameBool [] := Or.inl rfl
  have hokF : budBoolId.okConst vNameBoolFalse [] := Or.inr (Or.inl rfl)
  have hokT : budBoolId.okConst vNameBoolTrue [] := Or.inr (Or.inr (Or.inl rfl))
  have hneIdR : vNameMyId ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "myId" "Bool" "rec"
  have hneR_B : vNameBool.mkRec ≠ vNameBool := (VName.mkStr1_ne_mkStr2 "Bool" "Bool" "rec").symm
  have hneR_F : vNameBool.mkRec ≠ vNameBoolFalse := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
  have hneR_T : vNameBool.mkRec ≠ vNameBoolTrue := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
  have hneId_B : vNameMyId ≠ vNameBool := fun h => by
    injection h with _ h'; exact (by decide : "myId" ≠ "Bool") (String.toUTF8_toList_inj h')
  have hneId_F : vNameMyId ≠ vNameBoolFalse := VName.mkStr1_ne_mkStr2 "myId" "Bool" "false"
  have hneId_T : vNameMyId ≠ vNameBoolTrue := VName.mkStr1_ne_mkStr2 "myId" "Bool" "true"
  have hneIotaF_Id : boolIotaFalseDfB ≠ vMyIdDf := fun h => by
    have := congrArg VDefEq.lhs h; cases this
  have hneIotaT_Id : boolIotaTrueDfB ≠ vMyIdDf := fun h => by
    have := congrArg VDefEq.lhs h; cases this
  have hBRec : ∀ k, budBoolId.okConst vNameBool.mkRec [k] →
      InBound8 (k + 1) ∧ budBoolId.okDefEq boolIotaFalseDfB [k] ∧
      budBoolId.okDefEq boolIotaTrueDfB [k] := fun k h => by
    simp only [budBoolId, hneR_B, hneR_F, hneR_T, hneIdR.symm, false_or, false_and, or_false,
      true_and, List.getD_cons_zero] at h ⊢
    exact ⟨by simp [InBound8]; omega,
      Or.inl ⟨by rw [hIotaEq]; exact List.mem_cons_self .., h⟩,
      Or.inl ⟨by rw [hIotaEq]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..), h⟩⟩
  have hBIdC : ∀ k, budBoolId.okConst vNameMyId [k] →
      InBound8 (k + 1) ∧ budBoolId.okDefEq vMyIdDf [k] := fun k h => by
    simp only [budBoolId, hneId_B, hneId_F, hneId_T, hneIdR, false_or, false_and, true_and,
      List.getD_cons_zero] at h ⊢
    exact ⟨by simp [InBound8]; omega, Or.inr h⟩
  have hBIdD : ∀ k, budBoolId.okDefEq vMyIdDf [k] →
      InBound8 (k + 1) ∧ budBoolId.okConst vNameMyId [k] := fun k h => by
    simp only [budBoolId, hIotaEq, List.mem_cons, List.not_mem_nil, or_false,
      hneIotaF_Id.symm, hneIotaT_Id.symm, false_and, false_or, true_and,
      List.getD_cons_zero] at h ⊢
    exact ⟨by simp [InBound8]; omega, Or.inr (Or.inr (Or.inr (Or.inr h)))⟩
  have hBIotaF : ∀ k, budBoolId.okDefEq boolIotaFalseDfB [k] →
      InBound8 (k + 1) ∧ budBoolId.okConst vNameBool.mkRec [k] := fun k h => by
    simp only [budBoolId, hIotaEq, List.mem_cons, List.not_mem_nil, or_false, hneIotaF_Id,
      true_or, true_and, false_and, or_false, List.getD_cons_zero] at h ⊢
    exact ⟨by simp [InBound8]; omega, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
  have hBIotaT : ∀ k, budBoolId.okDefEq boolIotaTrueDfB [k] →
      InBound8 (k + 1) ∧ budBoolId.okConst vNameBool.mkRec [k] := fun k h => by
    simp only [budBoolId, hIotaEq, List.mem_cons, List.not_mem_nil, or_false, hneIotaT_Id,
      or_true, true_and, false_and, List.getD_cons_zero] at h ⊢
    exact ⟨by simp [InBound8]; omega, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
  have hM0 : GEnvModel boundedHierarchy8 budBoolId envBoolId 0 (fun _ => 1)
      (gBoolIdM boundedHierarchy8 budBoolId 0 (fun _ => 1)) :=
    gEnvModel_boolId boundedHierarchy8 (fun _ _ => Nat.le_refl 1) hB2 hokB hokF hokT
      hBRec hBIdC hBIdD (fun k h => (hBIotaF k h).1) (fun k h => (hBIotaT k h).1)
  have hSyn := defEqsSynInvB_boolId boundedHierarchy8 (bud := budBoolId) hB2 hokB hokF hokT
    (fun k h => (hBRec k h).1) (fun k h => (hBIdC k h).1) (fun k h => (hBIdD k h).1)
    hBIotaF hBIotaT
  have hSort0 : HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] (.sort .zero) (.sort (.succ .zero)) :=
    .sortDF trivial trivial (fun _ => rfl) hB1
  have hIm0B : IsDefEqCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] (.sort (.imax (.succ .zero) .zero)) (.sort .zero)
      (.sort (.succ (.imax (.succ .zero) .zero))) :=
    .sortDF ⟨trivial, trivial⟩ trivial (fun _ => rfl) (by simp [InBound8, VLevel.eval])
  have hBIm1 : InBound8 ((VLevel.succ (.imax (.succ .zero) .zero)).eval (fun _ => 1)) := by
    simp [InBound8, VLevel.eval]
  have hFalseT : HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] (.forallE (.sort .zero) (.bvar 0)) (.sort .zero) :=
    .defeq hBIm1 hIm0B (.forallEDF hB1 hB0 hSort0 (.bvar .zero))
  have hWfFalse : CtxWfCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [.forallE (.sort .zero) (.bvar 0)] := .cons .nil hB0 hFalseT
  have hConstEq : ∀ c, envBoolId.constants c =
      if c = vNameMyId then some ⟨1, vMyIdTy⟩
      else if c = vNameBool.mkRec then some ⟨1, boolRecTyB⟩
      else if c = vNameBoolTrue then some ⟨0, .const vNameBool []⟩
      else if c = vNameBoolFalse then some ⟨0, .const vNameBool []⟩
      else if c = vNameBool then some ⟨0, .sort (.succ .zero)⟩
      else none := fun _ => rfl
  have hCBool : envBoolId.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩ := by
    rw [hConstEq]
    simp only [hneId_B.symm, hneR_B.symm, ↓reduceIte]
    simp [vNameBool, vNameBoolTrue, vNameBoolFalse, VName.mkStr1, VName.mkStr2]
  have hCTrue : envBoolId.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩ := by
    rw [hConstEq]; simp [hneId_T.symm, hneR_T.symm]
  have hBoolTy1 : HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [.forallE (.sort .zero) (.bvar 0)]
      (.const vNameBool []) (.sort (.succ .zero)) :=
    .constDF hCBool rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil hokB
  have hTrueTy1 : HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [.forallE (.sort .zero) (.bvar 0)]
      (.const vNameBoolTrue []) (.const vNameBool []) :=
    .constDF hCTrue rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil hokT
  have hTrCastB : TrExprCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      lkenvBoolId [] (fun _ => 1)
      (VLCtx.empty.pushLam none (.forallE (.sort .zero) (.bvar 0)))
      (.letE .anonymous (.const (.str .anonymous "Bool".toUTF8.toList) [])
        (.const (.str (.str .anonymous "Bool".toUTF8.toList) "true".toUTF8.toList) [])
        (.bvar 0) false)
      (.const vNameBoolTrue []) :=
    .letE (.const rfl) (.const rfl) hB1 hBoolTy1 hTrueTy1 (.bvar rfl)
  have hDropCastB := strengthenLcUninhWfB_trExprCastB boundedHierarchy8 hcl
    (fun _ _ => Nat.le_refl 1) hM0 hSyn hUninhB (lps := []) (Δ := .empty) hWfFalse
    (show lkExprNoProj (.letE .anonymous (.const (.str .anonymous "Bool".toUTF8.toList) [])
      (.const (.str (.str .anonymous "Bool".toUTF8.toList) "true".toUTF8.toList) [])
      (.bvar 0) false) from ⟨trivial, trivial, trivial⟩)
    rfl hTrCastB hTrueTy1
  have hInstLetTrue := trExprSB_instantiate1_let_noProj (bodyE := .bvar 0)
    (valE := .const (.str (.str .anonymous "Bool".toUTF8.toList) "true".toUTF8.toList) [])
    hcl trivial trivial
    (TrExprSB.bvar (Δ := VLCtx.empty.pushLet none (.const vNameBool []) (.const vNameBoolTrue []))
      (i := 0) rfl)
    (TrExprSB.const (InBound := InBound8) (bud := budBoolId) (env := envBoolId)
      (lkenv := lkenvBoolId) (lps := []) (v := fun _ => 1) (Δ := .empty)
      (nm := .str (.str .anonymous "Bool".toUTF8.toList) "true".toUTF8.toList)
      (us := []) (us' := []) rfl)
  have hInstPoly : TrExprSB InBound8 budBoolId envBoolId lkenvBoolId [] (fun _ => 1) .empty
      (lkExprInstantiateLParamsRaw
        (.const (.str .anonymous "myId".toUTF8.toList)
          [.param (.str .anonymous "u".toUTF8.toList)])
        [.str .anonymous "u".toUTF8.toList] [.succ .zero])
      (.const vNameMyId [.succ .zero]) := by
    have h1 := trExprSB_instantiateLParamsRaw_noProj (InBound := InBound8) (bud := budBoolId)
      (env := envBoolId) (lkenv := lkenvBoolId) (ps := [.str .anonymous "u".toUTF8.toList])
      (lps := []) (v := fun _ => 1) (us := [.succ .zero]) (us' := [.succ .zero]) (Δ := .empty)
      (e := .const (.str .anonymous "myId".toUTF8.toList)
        [.param (.str .anonymous "u".toUTF8.toList)])
      rfl (by simp [lkLevelsToVLevels, lkLevelToVLevel]) trivial
      (TrExprSB.const (nm := .str .anonymous "myId".toUTF8.toList)
        (us := [.param (.str .anonymous "u".toUTF8.toList)])
        (us' := [.param 0]) (by simp [lkLevelsToVLevels, lkLevelToVLevel, lkLookupParamIdx]))
    have hmy : lkNameToVName (.str .anonymous "myId".toUTF8.toList) = vNameMyId := by
      simpa [lkStrName1, vNameMyId] using lkNameToVName_lkStrName1 "myId"
    rw [hmy] at h1; exact h1
  exact ⟨hCrB, hUninhB, hDropCastB, hInstLetTrue, hInstPoly,
    ⟨hWhnfR, hBetaR, hCoreR, hDeltaR, hInferR⟩⟩

/-- **Witness 3 (`0` hypotheses, concrete finite `Mem 64` + closed `725`-fn `sfMasterTcCbClosedEnv`,
`Sort 0..8`, `<= std3`)**:
Certifies live-heap `LiveVLCtxChainWfCastB → CtxWfCastB + CtxWfB + LiveVLCtxChainWfSB` AND
`sfStrictTcInvH_to_ctxWfCastB` + `sfStrictTcInvH_to_ctxWfB` on concrete `m0 : Mem 64` inside closed
`725`-fn `sfMasterTcCbClosedEnv` (including the non-empty pushed context produced by real compiled
`lk_lctx_mk_cdecl_fresh`), together with real compiled `lk_sf_ad_{check,ensure_sort,is_def_eq,
is_prop}`, `lk_sf_ind_is_def_eq`, and `lk_tc_is_nat_succ`! -/
theorem wit_crMetaBBridge_live_lctx_725fn_zero_hyp :
    let Γ := sfMasterTcCbClosedEnv sfCbWitRo sfMissCodeSpecEnv
    let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
    -- (1) Closed 725-fn soundness + zero-shadowing + 34/34 targets + unshadowed EnvSub:
    (∀ nm as bs xs m Q X, Γ nm as bs xs m Q X →
      ∃ f ∈ sfMasterTcCbMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd sfCbWitRo Γ sfMissCodeSpecEnv f.body
          (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X) ∧
    EnvSub (sfFullCompiledTcEnv sfMissCodeSpecEnv) Γ ∧
    -- (2a) Live `lk_lctx_mk_cdecl_fresh` directly in closed 725-fn `Γ` on concrete `m0 : Mem 64`:
    (∃ (budC : VBudget) (oc0 : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (pSort0 pSort1 : BitVec 64) (H0 : LkHeapMap) (m0 : Mem 64),
      let cfg := sfuWitCfgModeV budC oc0
      let Fr0 : SfAssemblyFrame := ⟨⟨AllocMap.empty, cell64 sfaWitFvars 0#64⟩, none⟩
      let R0 : BitVec 64 → Nat := rcAdd1 (rcUnit pSort0) pSort1
      let S0 : BitVec 64 → Prop := LkLiveObjAtH H0
      SfStrictTcInvH cfg sfMissCodeSpecEnv H0 Fr0 .empty [] 100 m0 ∧
      CtxWfCastB InBound8 budC Spec.VEnv.empty oc0 0 (fun _ => 0) VLCtx.empty.toVCtx ∧
      Γ "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] [i64]
        (sfuWitRt, sfuWitTc + 8#64, sfuWitSt + 24#64, 1#64, pSort0, 0#32, ()) m0
        (fun (fv, ()) m1 => ∃ H1, BorrowStepH S0 H0 H1 ∧
          ((fv = 0#64 ∧ SfStrictCtxWfInvH cfg sfMissCodeSpecEnv H1 Fr0 .empty [] 100 m1) ∨
           (fv ≠ 0#64 ∧ FreshOwnedH H0 H1 S0 fv ∧
             ∃ cur' R' fid, (cell64 (sfuWitTc + 8#64) cur' ⋆ R') m1 ∧
               LkLctxPushBagSafeH H1 S0 1#64 cur' fv ∧ vLCtxFreshFVar .empty fid ∧
               LiveExprIn H1 fv (.fvar fid) ∧
               LiveVLCtxChainWfCastB InBound8 budC Spec.VEnv.empty oc0 ({} : LkEnv) []
                 (fun _ => 0) H1 cur' (VLCtx.empty.pushLam (some fid) (.sort .zero)).entries ∧
               CtxWfCastB InBound8 budC Spec.VEnv.empty oc0 0 (fun _ => 0)
                 (VLCtx.empty.pushLam (some fid) (.sort .zero)).toVCtx ∧
               SfStrictCtxWfLctxInvH cfg sfMissCodeSpecEnv
                 (fun id => if id = fid then some (.cdecl (.sort .zero)) else none)
                 (lkNgenNextPure ⟨.anonymous, 0⟩).2 H1 (rcAdd1 R0 fv)
                 Fr0 (VLCtx.empty.pushLam (some fid) (.sort .zero)) [] 100 m1)))
        (fun _ _ _ _ => False)) ∧
    -- (2b) Concrete `oc := False` + `VBudget.top` 5-object `mTop : Mem 64` inhabiting
    -- `SfStrictTcInvH` + `sfStrictTcInvH_to_ctxWfCastB` + `sfStrictTcInvH_to_ctxWfB` +
    -- `liveVLCtxChainWfCastB_to_sb_noLetProj` + `liveVLCtxChainWfCastB_to_ctxWfB`!
    (∃ (pLp : BitVec 64) (HTop : LkHeapMap) (mTop : Mem 64),
      let cfgTop : SfUnifiedTcCfg InBound8 VBudget.top Spec.VEnv.empty oc lkEnvEmpty
          (fun _ => 0) (fun _ => True) :=
        { base :=
            { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
              envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
              rtNe := by decide, tc8Ne := by decide }
          R_env := rcUnit pLp
          envPNe := by decide }
      SfStrictTcInvH cfgTop sfMissCodeSpecEnv HTop ⟨⟨AllocMap.empty, emp⟩, none⟩ .empty [] 100
        mTop ∧
      CtxWfCastB InBound8 VBudget.top Spec.VEnv.empty oc 0 (fun _ => 0) VLCtx.empty.toVCtx ∧
      CtxWfB InBound8 VBudget.top Spec.VEnv.empty 0 (fun _ => 0) VLCtx.empty.toVCtx ∧
      LiveVLCtxChainWfSB InBound8 VBudget.top Spec.VEnv.empty lkEnvEmpty [] (fun _ => 0) HTop
        1#64 [] ∧
      (∀ (H1 : LkHeapMap) (cur' : BitVec 64) (fid : LkName),
        LiveVLCtxChainWfCastB InBound8 VBudget.top Spec.VEnv.empty oc lkEnvEmpty [] (fun _ => 0)
          H1 cur' (VLCtx.empty.pushLam (some fid) (.sort .zero)).entries →
        CtxWfB InBound8 VBudget.top Spec.VEnv.empty 0 (fun _ => 0)
          (VLCtx.empty.pushLam (some fid) (.sort .zero)).toVCtx ∧
        ((∀ p e, LiveExprIn H1 p e → lkExprNoLetProj e) →
          LiveVLCtxChainWfSB InBound8 VBudget.top Spec.VEnv.empty lkEnvEmpty [] (fun _ => 0)
            H1 cur' (VLCtx.empty.pushLam (some fid) (.sort .zero)).entries))) := by
  obtain ⟨hSound, _, _, hSub, _,
    ⟨budC, oc0, pSort0, pSort1, H0, m0, _, hCtxInv0, _, _, _, _, hMkCdecl, _⟩, _, _⟩ :=
    sfCtxWf_master_zero_hyp_witness.{0}
  have hcl := vEnv_empty_closed_w
  have hSynTop := defEqsSynInvB_empty InBound8 VBudget.top
  have hMTop := gEnvModel_empty boundedHierarchy8 VBudget.top 0 (fun _ => 0)
  obtain ⟨_, pLp, _, _, HTop, mTop, _, _, _, _, _, _, hBodyTop, _⟩ := sfAsmWit_nonempty_5obj_inv_top
  have hStrictTop := sfUnifiedTcBodyAt_empty_to_strict hBodyTop
  have hWfCastTop := sfStrictTcInvH_to_ctxWfCastB hStrictTop
  have hWfBTop := sfStrictTcInvH_to_ctxWfB boundedHierarchy8 hcl (fun _ h => by simp at h) hMTop
    hSynTop hStrictTop
  have hChSBTop : LiveVLCtxChainWfSB InBound8 VBudget.top Spec.VEnv.empty lkEnvEmpty []
      (fun _ => 0) HTop 1#64 [] := rfl
  refine ⟨hSound, hSub,
    ⟨budC, oc0, pSort0, pSort1, H0, m0, hCtxInv0.1, sfStrictTcInvH_to_ctxWfCastB hCtxInv0.1,
      hMkCdecl⟩,
    ⟨pLp, HTop, mTop, hStrictTop, hWfCastTop, hWfBTop, hChSBTop, ?_⟩⟩
  intro H1 cur' fid hch1
  exact ⟨liveVLCtxChainWfCastB_to_ctxWfB boundedHierarchy8 hcl (fun _ h => by simp at h) hMTop
      hSynTop hch1,
    fun hNLP => liveVLCtxChainWfCastB_to_sb_noLetProj boundedHierarchy8 hcl
      (fun _ h => by simp at h) hMTop hSynTop hNLP hch1⟩

/-- **Witness 4 (Regime B Unbounded over ANY `H : SemHierarchy (fun _ => True)` at `VBudget.top`)**:
Certifies verbatim upgrade of `SfMetaIndWfMetaBundleB` into `SfMetaIndWfMetaBundle`,
`TcDefEqStructCastBMetaFullWf`, `SfCtxWfTcMetaBundleB`, AND `47/47 SfStrictCtxWfAll47Discharged`
with ZERO `Sort 8` ceiling! -/
theorem wit_crMetaBBridge_regimeB_unbounded (H : SemHierarchy (fun _ => True)) :
    let lke : LkEnv := ({ constants := [] } : LkEnv)
    let v1 : Nat → Nat := fun _ => 1
    let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
    SfMetaIndWfMetaBundle (fun _ => True) VBudget.top VBudget.top Spec.VEnv.empty lke v1 H
      (fun _ _ => dDefault H) ∧
    TcDefEqStructCastBMetaFullWf (fun _ => True) VBudget.top Spec.VEnv.empty oc lke v1 ∧
    SfCtxWfTcMetaBundleB (fun _ => True) VBudget.top Spec.VEnv.empty lke v1 ∧
    (∀ okV (cfg : SfUnifiedTcCfg (fun _ => True) VBudget.top Spec.VEnv.empty oc lke v1 okV)
      (Ψ : CodeSpecEnv), SfStrictCtxWfAll47Discharged cfg Ψ) := by
  obtain ⟨_, _, hBundleTop, _, _⟩ := wit_hStr2_regimeB_unbounded H
  have hNoSucc : Spec.VEnv.empty.constants vNameNatSucc = none := rfl
  have hSuccAll : ∀ {U v0 Γ a A},
      CtxWfCastB (fun _ => True) VBudget.top Spec.VEnv.empty (fun _ _ _ _ _ _ => False) U v0 Γ →
      HasTypeCastB (fun _ => True) VBudget.top Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
        U v0 Γ (.app vNatSucc a) A →
      HasTypeCastB (fun _ => True) VBudget.top Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
        U v0 Γ a (.const vNameNat []) := fun _ h => by
    obtain ⟨_, _, hf, _⟩ :=
      isDefEqCastB_app_inv hBundleTop.htrEnv.wf_cast.closed hBundleTop.hApp
        (fun hc => False.elim hc) h
    obtain ⟨_, hci, _, _⟩ := isDefEqCastB_const_inv hBundleTop.hConst hf
    rw [hNoSucc] at hci; cases hci
  exact
    ⟨SfMetaIndWfMetaBundleB.to_wfMetaBundle_unbounded hBundleTop hSuccAll,
     SfMetaIndWfMetaBundleB.to_structMetaFullWf_unbounded hBundleTop,
     SfMetaIndWfMetaBundleB.to_ctxWfTcMetaB hBundleTop,
     fun _ cfg Ψ => sfCrMetaB_all47_of_bundleB_noNat cfg Ψ hBundleTop hNoSucc⟩

end

/-! ## Compile-Time Zero-Hypothesis (`isForall = false`) Verification Guard -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let nms := [
    ``wit_crMetaBBridge_empty_bounded8_zero_hyp,
    ``wit_crMetaBBridge_boolId_bounded8_zero_hyp,
    ``wit_crMetaBBridge_live_lctx_725fn_zero_hyp
  ]
  for nm in nms do
    let some ci := env.find? nm
      | throwError "missing witness declaration {nm}"
    if ci.type.isForall then
      throwError "witness {nm} MUST have 0 hypotheses (`isForall = false`), got: {ci.type}"

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 wit_crMetaBBridge_empty_bounded8_zero_hyp
#assert_std3 wit_crMetaBBridge_boolId_bounded8_zero_hyp
#assert_std3 wit_crMetaBBridge_live_lctx_725fn_zero_hyp
#assert_std3 wit_crMetaBBridge_regimeB_unbounded

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCrMetaBBridgeWitness
