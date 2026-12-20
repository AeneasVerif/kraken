/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCrMetaBBridgeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfBind
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfTop
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Zero-Residual `SfMetaIndWfMetaBundleB` → Compiled `LkTc` Soundness Adapter
(`SingleFile/UnivCrMetaBBridgeTop`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) top-level soundness adapter
closing the bridge between `MR 69`'s zero-residual `Sort 0..8`-complete `SfMetaIndWfMetaBundleB`
(ZERO `hStr2` residual!) and ALL compiled `LkTc` verification layers (`#72 WaveDCtxWf` +
`#75 TcBridgeCtxWf` + `725`-fn `sfMasterTcCbClosedEnv` + `TcSoundOpsBCast` + `lk_env_add_decl`):

1. **Zero-Residual Wave-D `CtxWfCastB` Meta Projections (`Sort 0..8`-Complete, `0` `hStr2`!):**
   - `SfMetaIndWfMetaBundleB.to_castMeta`, `to_deltaMeta`, `to_structMetaCore`,
     `to_whnfAndBeta` (`WhnfRecCicRulesCastBWf ∧ BetaOneSoundCastBWf`),
     `to_structMetaCoreWf` (`TcDefEqStructCastBMetaCoreWf`, discharging `strengthen_lc` directly
     from `B.hUninhWfB` via `trExprS_noLetProj_to_trExprSB`!), `to_inferMetaWf`, and joint
     `to_waveD_all_coreWf` (ALL 5 verbatim Wave-D `CtxWfCastB` contracts!).
   - **`TcDefEqStructCastBMetaFullWfB`** & `to_structMetaFullWfB`: extends
     `TcDefEqStructCastBMetaCoreWf` with `.letE`-inclusive `StrengthenLcUninhWfB` on BOTH
     `TrExprSB` and 19-rule `TrExprCastB` plus `tr_ctxConv_head_sb` at `Sort 0..8` (`0` `hStr2`!),
     upgrading verbatim to `TcDefEqStructCastBMetaFullWf` in Regime B.
2. **Zero-Residual `SfUnifiedCicMetaWfPos` / `SfUnifiedCicMetaWf` / `SfCtxWfTcMetaBundleB` /
   `47/47` (`51/51`) Strict Bridge:**
   - `SfUnifiedCicMetaWfPos` (`to_cicMetaWfPos`, unconditional on ALL `SfMetaIndWfMetaBundleB`
     including `Nat` / `bs_kissat` / `envW5`!), plus verbatim `SfUnifiedCicMetaWf` via
     `to_cicMetaWf_of_succArg` and unconditional `to_cicMetaWf_of_noNat` (when `Nat.succ` absent).
   - **`SfCtxWfTcMetaBundleB`** (`to_ctxWfTcMetaB`, ZERO `hStr2`!), Regime B verbatim upgrade
     `to_wfMetaBundle_unbounded`, and `47/47` (`51/51`) `SfStrictCtxWfAll47Discharged`
     (`sfCrMetaB_all47_of_bundleB`, `sfCrMetaB_all47_of_bundleB_noNat`).
3. **Direct Compiled `LkTc` WP Adapters Powered by `SfMetaIndWfMetaBundleB` (`0` `hStr2`!):**
   - `sfCrMetaB_isDefEqBinding_noLet_of_bundleB`, `sfCrMetaB_isUnitLikeLoop_noEta_of_bundleB`,
     `sfCrMetaB_whnfCoreApp_of_bundleB`, `sfCrMetaB_tcLowerDefEqDeltaPart_of_bundleB`,
     `sfCrMetaB_tcLowerDefEqInvH_unbounded_of_bundleB`, and compiled `infer_lam`/`infer_forall`/
     `infer_let` binder-drop adapter `sfCrMetaB_infer_binderDrops_of_bundleB`.
4. **Closed `725`-Fn `lkTcFullRecMod` + `TcSoundOpsBCast` + `lk_env_add_decl.body` Capstones:**
   - `sfCrMetaB_lkTcFullRec_of_bundleB`, unconditional `sfCrMetaB_tcSoundOpsBCast_of_bundleB`
     (`0` `hStr2`, `0` `hSuccArgAll`!), `sfCrMetaB_addDeclStep_castB_sound_of_bundleB`,
     and the headline zero-residual capstone `sfCrMetaB_master_lkTc_and_addDecl_of_bundleB`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCrMetaBBridgeTop

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl (lk_env_add_decl)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert hiding envOr
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic3
  (TcLowerDefEqInvH TcCalleeDefEqH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase (lkExprInstantiateLParamsRaw)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2 (lkExprNoFVar)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpLower
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeStruct
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Bounds
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWhnfBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWhnfRules
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWhnf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfBind
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCrMetaBBridgeBase

open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivCrMetaBBridgeTop leaked arch imports: {arch.toList}"

public section

/-! ## 1. Zero-Residual Wave-D `CtxWfCastB` Meta Projections from `SfMetaIndWfMetaBundleB` -/

/-- Direct `TcCastMeta` projection from `SfMetaIndWfMetaBundleB` (ZERO `hStr2` residual!). -/
theorem SfMetaIndWfMetaBundleB.to_castMeta {InBound budSub bud env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem) :
    TcCastMeta InBound bud env (fun _ _ _ _ _ _ => False) lkenv :=
  ⟨B.hIB, tcEnvMetaCastB_of_wfStd3CastB_exact B.htrEnv.wf_cast B.hPi B.hApp B.hConst,
   @B.htrEnv.wf_cast.curIdx_lt, fun h => isDefEqCastB_sort_inv B.hSort h⟩

/-- Direct `TcDeltaCastMeta` projection from `SfMetaIndWfMetaBundleB` (`0` Church-Rosser!). -/
theorem SfMetaIndWfMetaBundleB.to_deltaMeta {InBound budSub bud env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem) :
    TcDeltaCastMeta InBound bud env (fun _ _ _ _ _ _ => False) lkenv :=
  tcDeltaCastMeta_of_noMultiFieldStruct_exact B.hIB B.htrEnv.wf_cast B.hPi B.hApp B.hConst
    B.hSort B.hnm

/-- Direct `TcDefEqStructCastBMetaCore` projection from `SfMetaIndWfMetaBundleB`. -/
theorem SfMetaIndWfMetaBundleB.to_structMetaCore {InBound budSub bud env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem) :
    TcDefEqStructCastBMetaCore InBound bud env (fun _ _ _ _ _ _ => False) lkenv v :=
  tcDefEqStructCastBMetaCore_of_noEta_exact B.hIB B.htrEnv.wf_cast B.hPi B.hApp
    B.hConst B.hSort B.hLam B.hnm B.hnoEta

/-- Direct `WhnfRecCicRulesCastBWf` + `BetaOneSoundCastBWf` projection from
`SfMetaIndWfMetaBundleB` (**ZERO `hStr2` residual** at `Sort 0..8`!). -/
theorem SfMetaIndWfMetaBundleB.to_whnfAndBeta {InBound budSub bud env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem) :
    WhnfRecCicRulesCastBWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v ∧
    BetaOneSoundCastBWf InBound bud env (fun _ _ _ _ _ _ => False) v := by
  have hmE := SfMetaIndWfMetaBundleB.to_castMeta B
  have hL := whnfRecCicRulesCastBLinkedWf_of_wfStd3CastB B.hIB B.htrEnv hmE B.hApp B.hConst
    B.hQSync B.hEtaBud B.hNatOps B.hRecWf B.hProjAr B.hSpineWf
  exact ⟨whnfRecCicRulesCastBWf_of_linkedWf hL B.hKLink B.hNoEtaEnv, B.hBetaOneWf⟩

/-- Direct verbatim `TcDefEqStructCastBMetaCoreWf` projection from `SfMetaIndWfMetaBundleB`:
discharges `strengthen_lc` on `lkExprNoLetProj` directly from `B.hUninhWfB` via
`trExprS_noLetProj_to_trExprSB` (**ZERO `hStr2` residual** at `Sort 0..8`!). -/
theorem SfMetaIndWfMetaBundleB.to_structMetaCoreWf {InBound budSub bud env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem) :
    TcDefEqStructCastBMetaCoreWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v where
  toTcDefEqStructCastBMetaCore := SfMetaIndWfMetaBundleB.to_structMetaCore B
  tr_ctxConv_head := fun hWf hBu hdom htr hT =>
    trExprS_ctxConv_head_of_noMultiFieldStruct_wf B.htrEnv.wf_cast.closed B.hnm B.h13Wf hWf hBu
      hdom htr hT
  strengthen_lc := fun hWf hnlp hlc htr hT => by
    obtain ⟨e0', T0, _, htrS0, hT0, hEq⟩ :=
      B.hUninhWfB hWf (lkExprNoLetProj_to_noProj hnlp) hlc (trExprS_noLetProj_to_trExprSB hnlp htr)
        hT
    exact ⟨e0', T0, htrS0, hT0, hEq⟩
  pi_spine_bound := fun _ _ =>
    pi_spine_bound_of_dEnvModel_oc Hsem B.htrEnv.wf_cast.closed B.hDModel (fun h => False.elim h)

/-- Direct verbatim `TcInferCastBMetaWf` projection from `SfMetaIndWfMetaBundleB`. -/
theorem SfMetaIndWfMetaBundleB.to_inferMetaWf {InBound budSub bud env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem) :
    TcInferCastBMetaWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v where
  toTcCastMeta := SfMetaIndWfMetaBundleB.to_castMeta B
  const_inv := fun h => isDefEqCastB_const_inv B.hConst h
  tr_defeq_castB := fun h1 h2 hT => by
    have hnp := trExprCastB_noProj_of_noMultiFieldStruct B.hnm h1
    rw [trExprCastB_eq_of_noProj hnp h1 h2] at hT ⊢; exact hT
  lam_inv := fun h =>
    isDefEqCastB_lam_inv B.htrEnv.wf_cast.closed B.hLam (fun hc => False.elim hc) h
  pi_dom_transfer := B.hSpineWf.pi_dom_transfer

/-- **Joint All-5 Verbatim Wave-D `CtxWfCastB` Meta Projection from `SfMetaIndWfMetaBundleB`**:
simultaneously discharges `WhnfRecCicRulesCastBWf`, `BetaOneSoundCastBWf`,
`TcDefEqStructCastBMetaCoreWf`, `TcDeltaCastMeta`, and `TcInferCastBMetaWf` with **ZERO `hStr2`
residual** at `Sort 0..8` (`<= std3`)! -/
theorem SfMetaIndWfMetaBundleB.to_waveD_all_coreWf {InBound budSub bud env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem) :
    WhnfRecCicRulesCastBWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v ∧
    BetaOneSoundCastBWf InBound bud env (fun _ _ _ _ _ _ => False) v ∧
    TcDefEqStructCastBMetaCoreWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v ∧
    TcDeltaCastMeta InBound bud env (fun _ _ _ _ _ _ => False) lkenv ∧
    TcInferCastBMetaWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v :=
  let hWB := SfMetaIndWfMetaBundleB.to_whnfAndBeta B
  ⟨hWB.1, hWB.2, SfMetaIndWfMetaBundleB.to_structMetaCoreWf B,
   SfMetaIndWfMetaBundleB.to_deltaMeta B, SfMetaIndWfMetaBundleB.to_inferMetaWf B⟩

/-- **Zero-Residual `Sort 0..8`-Complete Structural Metatheory (`TcDefEqStructCastBMetaFullWfB`)**:
extends `TcDefEqStructCastBMetaCoreWf` with `.letE`-inclusive strengthening across ALL 10
non-`.proj` constructors on BOTH `TrExprSB` (`StrengthenLcUninhWfB`) AND 19-rule `TrExprCastB`,
plus `CtxWfCastB`-guarded `TrExprSB` head-binder conversion (`tr_ctxConv_head_sb`) — ZERO `hStr2`
residual at `Sort 0..8`! -/
structure TcDefEqStructCastBMetaFullWfB (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (lkenv : LkEnv) (v : Nat → Nat) : Prop
    extends TcDefEqStructCastBMetaCoreWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v where
  strengthen_lc_sb : StrengthenLcUninhWfB InBound bud env lkenv v
  strengthen_lc_castB : ∀ {lps : List LkName} {Δ : VLCtx} {A : VExpr} {e : LkExpr} {e' T : VExpr},
    CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v (A :: Δ.toVCtx) →
    lkExprNoProj e → lkExprLC e →
    TrExprCastB InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v (Δ.pushLam none A) e e' →
    HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v (A :: Δ.toVCtx) e' T →
    ∃ e0' T0,
      TrExprCastB InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ e e0' ∧
      TrExprSB InBound bud env lkenv lps v Δ e e0' ∧
      TrExprS env lkenv lps Δ e e0' ∧
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e0' T0 ∧
      IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v (A :: Δ.toVCtx)
        e' (e0'.liftN 1 0) T
  tr_ctxConv_head_sb : ∀ {lps : List LkName} {Δ : VLCtx} {onm : Option LkName} {A1 A2 e' : VExpr}
      {u : VLevel} {e : LkExpr},
    CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx →
    InBound (u.eval v) →
    IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx
      A1 A2 (.sort u) →
    lkExprNoProj e →
    TrExprSB InBound bud env lkenv lps v (Δ.pushLam onm A1) e e' →
    TrExprSB InBound bud env lkenv lps v (Δ.pushLam onm A2) e e'

/-- Discharges `TcDefEqStructCastBMetaFullWfB` directly from `SfMetaIndWfMetaBundleB` +
`GEnvModel` + `DefEqsSynInvB` at finite `Sort 0..8` (ZERO `hStr2` residual!). -/
theorem SfMetaIndWfMetaBundleB.to_structMetaFullWfB {InBound budSub bud env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem)
    (hvPos : ∀ i, 1 ≤ v i)
    (hMG : ∀ U, ∃ M, GEnvModel Hsem bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env) :
    TcDefEqStructCastBMetaFullWfB InBound bud env lkenv v where
  toTcDefEqStructCastBMetaCoreWf := SfMetaIndWfMetaBundleB.to_structMetaCoreWf B
  strengthen_lc_sb := B.hUninhWfB
  strengthen_lc_castB := fun {lps _ _ _ _ _} hWf hnp hlc htr hT => by
    obtain ⟨M, hM⟩ := hMG lps.length
    exact strengthenLcUninhWfB_trExprCastB Hsem B.htrEnv.wf_cast.closed
      (fun i _ => hvPos i) hM hSyn B.hUninhWfB hWf hnp hlc htr hT
  tr_ctxConv_head_sb := fun {lps _ _ _ _ _ _ _} hWf hBu hAA hnp htr => by
    obtain ⟨M, hM⟩ := hMG lps.length
    exact trExprSB_ctxConv_head_castB_wf Hsem B.htrEnv.wf_cast.closed
      (fun i _ => hvPos i) hM hSyn hWf hBu hAA hnp htr

/-- **Regime B Verbatim Upgrade (`SfMetaIndWfMetaBundleB → TcDefEqStructCastBMetaFullWf`)**:
at unbounded `InBound := fun _ => True` and `bud := VBudget.top`, `trExprS_to_trExprSB_unbounded`
upgrades `B.hUninhWfB` directly to unrestricted verbatim `TcDefEqStructCastBMetaFullWf`! -/
theorem SfMetaIndWfMetaBundleB.to_structMetaFullWf_unbounded
    {budSub env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundleB (fun _ => True) budSub VBudget.top env lkenv v Hsem Msem) :
    TcDefEqStructCastBMetaFullWf (fun _ => True) VBudget.top env (fun _ _ _ _ _ _ => False)
      lkenv v where
  toTcDefEqStructCastBMetaCoreWf := SfMetaIndWfMetaBundleB.to_structMetaCoreWf B
  strengthen_lc_all := fun hWf hlc htr hT => by
    have hnp := trExprS_noProj_of_noMultiFieldStruct B.hnm htr
    obtain ⟨e0', T0, _, htrS0, hT0, hEq⟩ :=
      B.hUninhWfB hWf hnp hlc (trExprS_to_trExprSB_unbounded htr) hT
    exact ⟨e0', T0, htrS0, hT0, hEq⟩

/-! ## 2. Zero-Residual `SfUnifiedCicMetaWfPos` / `SfCtxWfTcMetaBundleB` & `47/47` Strict Bridge -/

/-- Positive-valuation-guarded analogue of `SfUnifiedCicMetaWf` matching
`SfMetaIndWfMetaBundleB.hSuccArgWf` (`∀ i, 1 ≤ v i`), unconditionally inhabitable from ANY
`SfMetaIndWfMetaBundleB` (including `Nat` / `bs_kissat` / `envW5`!). -/
structure SfUnifiedCicMetaWfPos (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) : Prop where
  castMeta : TcCastMeta InBound bud env oc lkenv
  trEnv : TrEnv' lkenv env
  defEqs_const_inv : DefEqsConstInvB bud env
  safe_defns : ∀ nm dv, lkenv.findDefn? nm = some dv → dv.safety = .safeDef
  nat_const_of_lit : ∀ {U v Γ n A},
    HasTypeCastB InBound bud env oc U v Γ (trNatLit n) A → env.constants vNameNat ≠ none
  nat_const_of_succ : ∀ {U v Γ a A},
    HasTypeCastB InBound bud env oc U v Γ (.app vNatSucc a) A → env.constants vNameNat ≠ none
  nat_lit_ty : env.constants vNameNat ≠ none →
    ∀ n v, HasTypeCastB InBound bud env oc 0 v [] (trNatLit n) (.const vNameNat [])
  str_lit_ty : env.constants vNameString ≠ none →
    ∀ bs v, HasTypeCastB InBound bud env oc 0 v [] (trStrLit bs) (.const vNameString [])
  nat_type : env.constants vNameNat ≠ none →
    ∀ v, ∃ u, InBound (u.eval v) ∧
      HasTypeCastB InBound bud env oc 0 v [] (.const vNameNat []) (.sort u)
  str_type : env.constants vNameString ≠ none →
    ∀ v, ∃ u, InBound (u.eval v) ∧
      HasTypeCastB InBound bud env oc 0 v [] (.const vNameString []) (.sort u)
  nat_succ_ty : env.constants vNameNat ≠ none →
    ∀ v, HasTypeCastB InBound bud env oc 0 v [] vNatSucc
      (.forallE (.const vNameNat []) (.const vNameNat []))
  nat_succ_arg_ty_wf_pos : ∀ {U v Γ a A},
    (∀ i, 1 ≤ v i) →
    CtxWfCastB InBound bud env oc U v Γ →
    HasTypeCastB InBound bud env oc U v Γ (.app vNatSucc a) A →
    HasTypeCastB InBound bud env oc U v Γ a (.const vNameNat [])
  bool_true_no_us : ∀ {U v Γ us A},
    HasTypeCastB InBound bud env oc U v Γ (.const vNameBoolTrue us) A → us = []
  delta_defn_castB : ∀ {lps v nm dv us us' A},
    lkenv.find? nm = some (.defnInfo dv) →
    us.length = dv.toConstantVal.levelParams.length →
    lkLevelsToVLevels lps us = some us' →
    HasTypeCastB InBound bud env oc lps.length v [] (.const (lkNameToVName nm) us') A →
    ∃ r', lkExprLC (dv.value.instantiateLParamsPure dv.toConstantVal.levelParams us) ∧
      (∀ Δ, TrExprCohSub InBound bud env oc lkenv lps v Δ
        (dv.value.instantiateLParamsPure dv.toConstantVal.levelParams us)) ∧
      TrExprS env lkenv lps .empty
        (dv.value.instantiateLParamsPure dv.toConstantVal.levelParams us) r' ∧
      IsDefEqCastB InBound bud env oc lps.length v [] (.const (lkNameToVName nm) us') r' A

/-- Unconditional projection `SfMetaIndWfMetaBundleB → SfUnifiedCicMetaWfPos` (`0` extra hyps!). -/
theorem SfMetaIndWfMetaBundleB.to_cicMetaWfPos {InBound budSub bud env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem) :
    SfUnifiedCicMetaWfPos InBound bud env (fun _ _ _ _ _ _ => False) lkenv :=
  let hwf := B.htrEnv.wf_cast
  let hmE := SfMetaIndWfMetaBundleB.to_castMeta B
  { castMeta := hmE
  , trEnv := B.hTrEnv'
  , defEqs_const_inv := B.hConst
  , safe_defns := B.hSafe
  , nat_const_of_lit := fun h =>
      nat_const_of_lit_of_stdNat hwf.closed B.hApp B.hConst (@hwf.curIdx_lt) B.hLit.1 h
  , nat_const_of_succ := fun h =>
      nat_const_of_succ_of_stdNat hwf.closed B.hApp B.hConst (@hwf.curIdx_lt) B.hLit.1 h
  , nat_lit_ty := fun hne n v0 => nat_lit_ty_of_stdNat B.hLit.1 hne n v0
  , str_lit_ty := fun hne bs v0 => str_lit_ty_of_stdString B.hLit.2.1 hne bs v0
  , nat_type := fun hne v0 => nat_type_of_stdNat B.hIB B.hLit.1 hne v0
  , str_type := fun hne v0 => str_type_of_stdString B.hIB B.hLit.2.1 hne v0
  , nat_succ_ty := fun hne v0 => nat_succ_ty_of_stdNat B.hLit.1 hne v0
  , nat_succ_arg_ty_wf_pos := fun hv0 hWf h => B.hSuccArgWf hv0 hWf h
  , bool_true_no_us := fun h => bool_true_no_us_of_constInv B.hConst B.hLit.2.2 h
  , delta_defn_castB := fun hfind hlen hus hT =>
      delta_defn_castB_of_trEnvCastB hmE B.htrEnv B.hConst B.hLam B.hDefnBud B.hSafe B.hNoLP
        hfind hlen hus hT }

/-- Verbatim `SfUnifiedCicMetaWf` projection from `SfMetaIndWfMetaBundleB` when `nat_succ_arg_ty_wf`
holds for arbitrary valuations `v0`. -/
theorem SfMetaIndWfMetaBundleB.to_cicMetaWf_of_succArg {InBound budSub bud env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem)
    (hSuccAll : ∀ {U v0 Γ a A},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ (.app vNatSucc a) A →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ a (.const vNameNat [])) :
    SfUnifiedCicMetaWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv :=
  let P := SfMetaIndWfMetaBundleB.to_cicMetaWfPos B
  { castMeta := P.castMeta
  , trEnv := P.trEnv
  , defEqs_const_inv := P.defEqs_const_inv
  , safe_defns := P.safe_defns
  , nat_const_of_lit := P.nat_const_of_lit
  , nat_const_of_succ := P.nat_const_of_succ
  , nat_lit_ty := P.nat_lit_ty
  , str_lit_ty := P.str_lit_ty
  , nat_type := P.nat_type
  , str_type := P.str_type
  , nat_succ_ty := P.nat_succ_ty
  , nat_succ_arg_ty_wf := fun hWf h => hSuccAll hWf h
  , bool_true_no_us := P.bool_true_no_us
  , delta_defn_castB := P.delta_defn_castB }

/-- **Unconditional Verbatim `SfUnifiedCicMetaWf` when `Nat.succ` is Absent** (`VEnv.empty`,
`envMyIdOnly`, `envBoolId`, etc.): `isDefEqCastB_app_inv` + `isDefEqCastB_const_inv` discharge
`nat_succ_arg_ty_wf` vacuously for ALL `v0` (ZERO extra hypotheses!). -/
theorem SfMetaIndWfMetaBundleB.to_cicMetaWf_of_noNat {InBound budSub bud env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem)
    (hNoSucc : env.constants vNameNatSucc = none) :
    SfUnifiedCicMetaWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv :=
  SfMetaIndWfMetaBundleB.to_cicMetaWf_of_succArg B fun _ h => by
    obtain ⟨_, _, hf, _⟩ :=
      isDefEqCastB_app_inv B.htrEnv.wf_cast.closed B.hApp (fun hc => False.elim hc) h
    obtain ⟨ci, hci, _, _⟩ := isDefEqCastB_const_inv B.hConst hf
    rw [hNoSucc] at hci; cases hci

/-- **Wave-E6 Zero-Residual `CtxWfCastB` TypeChecker Metatheory Bundle (`SfCtxWfTcMetaBundleB`)**:
exact zero-residual `Sort 0..8`-complete upgrade of `SfCtxWfTcMetaBundle` replacing
`StrengthenLcUninhWf` with `StrengthenLcUninhWfB` (`MR 69`, ZERO `hStr2`!) and `SfUnifiedCicMetaWf`
with `SfUnifiedCicMetaWfPos`! -/
structure SfCtxWfTcMetaBundleB (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (lkenv : LkEnv) (v : Nat → Nat) : Prop where
  castMeta : TcCastMeta InBound bud env (fun _ _ _ _ _ _ => False) lkenv
  deltaMeta : TcDeltaCastMeta InBound bud env (fun _ _ _ _ _ _ => False) lkenv
  cicMetaWfPos : SfUnifiedCicMetaWfPos InBound bud env (fun _ _ _ _ _ _ => False) lkenv
  structMetaCore : TcDefEqStructCastBMetaCore InBound bud env (fun _ _ _ _ _ _ => False) lkenv v
  structMetaCoreWf :
    TcDefEqStructCastBMetaCoreWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v
  inferMetaWf : TcInferCastBMetaWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v
  spineWf : WhnfRecCicRulesCastBWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v
  betaOneWf : BetaOneSoundCastBWf InBound bud env (fun _ _ _ _ _ _ => False) v
  castBTypeTo13Wf : CastBTypeTo13Wf InBound bud env (fun _ _ _ _ _ _ => False) v
  strengthenLcUninhWfB : StrengthenLcUninhWfB InBound bud env lkenv v
  pi_spine_bound_wf : ∀ {U Γ T w},
    CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ →
    InBound (w.eval v) →
    HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ T (.sort w) →
    ∃ d : Nat, PiSpineBoundCastB InBound bud env (fun _ _ _ _ _ _ => False) U v d Γ T
  hnoEta : ∀ nm iv, lkenv.find? nm = some (.inductInfo iv) → iv.hasEta = false

/-- Unconditional zero-residual projection `SfMetaIndWfMetaBundleB → SfCtxWfTcMetaBundleB`
(**ZERO `hStr2` residual** at `Sort 0..8`!). -/
theorem SfMetaIndWfMetaBundleB.to_ctxWfTcMetaB {InBound budSub bud env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem) :
    SfCtxWfTcMetaBundleB InBound bud env lkenv v where
  castMeta := SfMetaIndWfMetaBundleB.to_castMeta B
  deltaMeta := SfMetaIndWfMetaBundleB.to_deltaMeta B
  cicMetaWfPos := SfMetaIndWfMetaBundleB.to_cicMetaWfPos B
  structMetaCore := SfMetaIndWfMetaBundleB.to_structMetaCore B
  structMetaCoreWf := SfMetaIndWfMetaBundleB.to_structMetaCoreWf B
  inferMetaWf := SfMetaIndWfMetaBundleB.to_inferMetaWf B
  spineWf := (SfMetaIndWfMetaBundleB.to_whnfAndBeta B).1
  betaOneWf := B.hBetaOneWf
  castBTypeTo13Wf := B.h13Wf
  strengthenLcUninhWfB := B.hUninhWfB
  pi_spine_bound_wf := fun _ _ _ =>
    pi_spine_bound_of_dEnvModel_oc Hsem B.htrEnv.wf_cast.closed B.hDModel (fun h => False.elim h)
  hnoEta := B.hnoEta

/-- **Regime B Verbatim Bundle Upgrade (`SfMetaIndWfMetaBundleB → SfMetaIndWfMetaBundle`)**:
at unbounded `InBound := fun _ => True` and `bud := VBudget.top`, upgrades `SfMetaIndWfMetaBundleB`
directly into verbatim `SfMetaIndWfMetaBundle` (plugging into EVERY existing `UnivTcCtxWfTop`
theorem verbatim)! -/
theorem SfMetaIndWfMetaBundleB.to_wfMetaBundle_unbounded {budSub env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundleB (fun _ => True) budSub VBudget.top env lkenv v Hsem Msem)
    (hSuccAll : ∀ {U v0 Γ a A},
      CtxWfCastB (fun _ => True) VBudget.top env (fun _ _ _ _ _ _ => False) U v0 Γ →
      HasTypeCastB (fun _ => True) VBudget.top env (fun _ _ _ _ _ _ => False)
        U v0 Γ (.app vNatSucc a) A →
      HasTypeCastB (fun _ => True) VBudget.top env (fun _ _ _ _ _ _ => False)
        U v0 Γ a (.const vNameNat [])) :
    SfMetaIndWfMetaBundle (fun _ => True) budSub VBudget.top env lkenv v Hsem Msem where
  hIB := B.hIB
  htrEnv := B.htrEnv
  hPi := B.hPi
  hApp := B.hApp
  hConst := B.hConst
  hSort := B.hSort
  hLam := B.hLam
  hLam13 := B.hLam13
  hDefnBud := B.hDefnBud
  hTrEnv' := B.hTrEnv'
  hSafe := B.hSafe
  hLit := B.hLit
  hNoLP := B.hNoLP
  hnm := B.hnm
  hnoEta := B.hnoEta
  hQSync := B.hQSync
  hEtaBud := B.hEtaBud
  hNatOps := B.hNatOps
  hRecWf := B.hRecWf
  hProjAr := B.hProjAr
  hKLink := B.hKLink
  hNoEtaEnv := B.hNoEtaEnv
  hDModel := B.hDModel
  hSpineWf := B.hSpineWf
  hBetaOneWf := B.hBetaOneWf
  hSuccArgWf := fun hWf h => hSuccAll hWf h
  h13Wf := B.h13Wf
  hUninhWf := fun hWf hlc _ htr hT => by
    have hnp := trExprS_noProj_of_noMultiFieldStruct B.hnm htr
    obtain ⟨e0', T0, _, htrS0, hT0, hEq⟩ :=
      B.hUninhWfB hWf hnp hlc (trExprS_to_trExprSB_unbounded htr) hT
    exact ⟨e0', T0, htrS0, hT0, hEq⟩

/-- Direct **`47/47` (`51/51`) `SfStrictCtxWfAll47Discharged`** from `SfMetaIndWfMetaBundleB` +
`hSuccAll` (ZERO `hStr2` residual!). -/
theorem sfCrMetaB_all47_of_bundleB {InBound budSub bud env lkenv v okV Hsem Msem}
    (cfg : SfUnifiedTcCfg InBound bud env (fun _ _ _ _ _ _ => False) lkenv v okV) (Ψ : CodeSpecEnv)
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem)
    (hSuccAll : ∀ {U v0 Γ a A},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ (.app vNatSucc a) A →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ a (.const vNameNat [])) :
    SfStrictCtxWfAll47Discharged cfg Ψ :=
  sfStrictCtxWf_all47_of_cicMetaWf cfg Ψ (SfMetaIndWfMetaBundleB.to_cicMetaWf_of_succArg B hSuccAll)

/-- Unconditional **`47/47` (`51/51`) `SfStrictCtxWfAll47Discharged`** from `SfMetaIndWfMetaBundleB`
when `Nat.succ` is absent (`VEnv.empty`, `envMyIdOnly`, `envBoolId`, ZERO `hStr2`, ZERO extra
hyps!). -/
theorem sfCrMetaB_all47_of_bundleB_noNat {InBound budSub bud env lkenv v okV Hsem Msem}
    (cfg : SfUnifiedTcCfg InBound bud env (fun _ _ _ _ _ _ => False) lkenv v okV) (Ψ : CodeSpecEnv)
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem)
    (hNoSucc : env.constants vNameNatSucc = none) :
    SfStrictCtxWfAll47Discharged cfg Ψ :=
  sfStrictCtxWf_all47_of_cicMetaWf cfg Ψ (SfMetaIndWfMetaBundleB.to_cicMetaWf_of_noNat B hNoSucc)

/-- **Zero-Residual Wave-D Body Contract (`SfCtxWfWaveDBridgeHB`)**:
parameterizes cleanly over `SfCtxWfTcMetaBundleB` (ZERO `hStr2`!) + `47/47` zero-`Γrem`
`SfStrictCtxWfAll47Discharged` → `SfCtxWfLowerTriadH` on `SfStrictCtxWfInvH` + closed
`sfFullTcExtEnv Ψ sfMasterBotRemEnv`! -/
abbrev SfCtxWfWaveDBridgeHB {InBound bud env lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env (fun _ _ _ _ _ _ => False) lkenv v okV)
    (Ψ : CodeSpecEnv) : Prop :=
  SfCtxWfTcMetaBundleB InBound bud env lkenv v →
  SfStrictCtxWfAll47Discharged cfg Ψ →
  SfCtxWfLowerTriadH cfg Ψ

/-! ## 3. Direct Compiled `LkTc` WP Adapters Powered by `SfMetaIndWfMetaBundleB` (`0` `hStr2`) -/

/-- **Compiled `isDefEqBinding` Adapter (`lkExprNoLetProj`, `Sort 0..8`, ZERO `hStr2`!)**:
directly wires `SfMetaIndWfMetaBundleB` + `SfStrictTcInvH` (auto-discharging `hInvWf` via
`sfStrictTcInvH_to_ctxWfCastB`) into compiled `leanTcIsDefEqBindingSpec`! -/
theorem sfCrMetaB_isDefEqBinding_noLet_of_bundleB
    {InBound budSub bud env lkenv v okV Hsem Msem}
    {cfg : SfUnifiedTcCfg InBound bud env (fun _ _ _ _ _ _ => False) lkenv v okV}
    {Ψ : CodeSpecEnv} {fops Γext Γc}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem)
    (hl : TcDefEqStructCastBLowerH SfAssemblyFrame InBound bud env (fun _ _ _ _ _ _ => False)
      lkenv v cfg.base.tc cfg.base.rt cfg.base.st cfg.base.pool cfg.base.envP
      (SfStrictTcInvH cfg Ψ) fops Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps t s tE sE t' s' A m Q}
    (hinv : SfStrictTcInvH cfg Ψ H Fr Δ lps k m)
    (hS : LiveFootprint H S) (hSt : S t) (hSs : S s)
    (hdT : LiveExprIn H t tE) (hdS : LiveExprIn H s sE)
    (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hnlpT : lkExprNoLetProj tE) (hnlpS : lkExprNoLetProj sE)
    (hsameKind : ((∃ nm d b bi, tE = .lam nm d b bi) ∧ (∃ nm d b bi, sE = .lam nm d b bi)) ∨
      ((∃ nm d b bi, tE = .forallE nm d b bi) ∧ (∃ nm d b bi, sE = .forallE nm d b bi)))
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (hpair : TcDefEqPairCastB InBound bud env (fun _ _ _ _ _ _ => False) lps v Δ tE sE t' s' A)
    (hDefEq : TcCalleeDefEqH SfAssemblyFrame InBound bud env (fun _ _ _ _ _ _ => False)
      lkenv cfg.base.rt cfg.base.tc (SfStrictTcInvH cfg Ψ) Γc k lps v)
    (hQ : ∀ ok eq err H' m', BorrowStepH S H H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (ok = true → eq = true →
        IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    leanTcIsDefEqBindingSpec Γc (cfg.base.rt, cfg.base.tc, t, s, ()) m Q (fun _ _ _ _ => False) :=
  isDefEqBinding_castB_coreWf_noLet_realizes (SfMetaIndWfMetaBundleB.to_structMetaCoreWf B)
    (fun h => sfStrictTcInvH_to_ctxWfCastB h) hl hext hinv hS hSt hSs hdT hdS hlcT hlcS
    hnlpT hnlpS hsameKind htrT htrS hpair hDefEq hQ

/-- **Compiled `isUnitLikeLoop` Adapter (Verbatim `noEta`, `Sort 0..8`, ZERO `hStr2`!)**:
directly instantiates `UnivWaveDCtxWfDefEq.isUnitLikeLoop_castB_wf_verbatim_noEta` from
`SfMetaIndWfMetaBundleB`! -/
theorem sfCrMetaB_isUnitLikeLoop_noEta_of_bundleB
    {Frame InBound budSub bud env lkenv v Hsem Msem tc rt st pool envP invH fops Γext Γc}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env (fun _ _ _ _ _ _ => False)
      lkenv v tc rt st pool envP invH fops Γext)
    (hext : ExtSub Γext Γc) (henv0 : envP ≠ 0#64)
    {H0 H1 H2 S Fr k Δ lps t sh sn ind0 ty' ind' w m} {Q : Post tExpB}
    (hfp0 : LiveFootprint H0 S) (hSsh : S sh)
    (hfrSh : FreshOwnedH H0 H1 S sh) (hfrInd : FreshOwnedH H1 H2 S ind0)
    (hinv : invH H2 Fr Δ lps k m)
    (hdInd0 : denVOfHC InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v H2 Δ ind0 ind')
    (hBw : InBound (w.eval v))
    (htyEq : IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False)
      lps.length v Δ.toVCtx ty' ind' (.sort w))
    (hrestL :
      (∀ H' S' k' m', LiveFootprint H0 S' → S' sh → LkHeapLeOn S' H0 H' →
        invH H' Fr Δ lps k' m' →
        ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          LkLctxScopeExtH H' S' sh cur ∧
          ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
            invH H' Fr Δ lps k' m'') ∧
      (∀ H' S' Δ' k' m', LiveFootprint H0 S' → S' sh → LkHeapLeOn S' H0 H' →
        invH H' Fr Δ' lps k' m' →
        ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
            invH H' Fr Δ lps k' m''))
    (hWhnf : ∀ {H' S' Fr' Δ' k1 x x' A m' Q'}, k1 ≤ k → invH H' Fr' Δ' lps k1 m' →
      LiveFootprint H' S' → S' x →
      denVOfHC InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v H' Δ' x x' →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ'.toVCtx x' A →
      (∀ r H'' m'', BorrowStepH S' H' H'' → invH H'' Fr' Δ' lps k1 m'' →
        (r ≠ 0#64 → FreshOwnedH H' H'' S' r ∧
          ∃ r', denVOfHC InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v H'' Δ' r r' ∧
            IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False)
              lps.length v Δ'.toVCtx x' r' A) →
        Q' (r, ()) m'') →
      Γc "lk_tc_whnf" [i64, i64] [i64] (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ∀ ok res err H' m', BorrowStepH S H0 H' → invH H' Fr Δ lps k m' →
      (ok = true → res = true →
        IsUnitLikeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx ty') →
      Q (ok, res, err, ()) m') :
    ∃ n1 : Nat, leanTcUnitPiLoop Γc rt tc st pool t sh sn Q n1 ind0 m :=
  isUnitLikeLoop_castB_wf_verbatim_noEta (SfMetaIndWfMetaBundleB.to_structMetaCoreWf B)
    hl hext henv0 B.hnoEta hfp0 hSsh hfrSh hfrInd hinv hdInd0 hBw htyEq hrestL hWhnf hQ

/-- **Compiled `whnf_core_app` Adapter (`Sort 0..8`, ZERO `hStr2`!)**:
directly wires `SfMetaIndWfMetaBundleB` + `SfStrictTcInvH` (auto-discharging `hInvWf` via
`sfStrictTcInvH_to_ctxWfCastB`) into `UnivWaveDCtxWfWhnf.whnf_core_app_castB_wf_wp`! -/
theorem sfCrMetaB_whnfCoreApp_of_bundleB
    {InBound budSub bud env lkenv v okV Hsem Msem}
    {cfg : SfUnifiedTcCfg InBound bud env (fun _ _ _ _ _ _ => False) lkenv v okV}
    {Ψ : CodeSpecEnv} {Γext Γc}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem)
    (hl : WhnfCastBLowerExtH SfAssemblyFrame InBound bud env (fun _ _ _ _ _ _ => False)
      lkenv v okV cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfStrictTcInvH cfg Ψ) Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps e cr cp cache fE aE e' A m Q}
    (hv : okV lps) (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m)
    (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e (.app fE aE)) (hlc : lkExprLC (.app fE aE))
    (hcoh : TrExprCohSub InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ (.app fE aE))
    (htr : TrExprS env lkenv lps Δ (.app fE aE) e')
    (heT : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e' A)
    (hWhnfCore : ∀ {H0 S0 Fr0 x x' T cr' cp' m' Q'}, SfStrictTcInvH cfg Ψ H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x →
      denVOfHC InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx x' T →
      ExpDefEqPostH InBound bud env (fun _ _ _ _ _ _ => False) lkenv v (SfStrictTcInvH cfg Ψ)
        H0 S0 Fr0 k Δ lps x' T Q' →
      Γc "lean__tc_whnf_core" t3bb tExpE
        (cfg.base.rt, cfg.base.tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False))
    (hWhnfCoreC : ∀ {H0 S0 Fr0 x x' T cr' cp' ca' m' Q'},
      SfStrictTcInvH cfg Ψ H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
      denVOfHC InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx x' T →
      ExpDefEqPostH InBound bud env (fun _ _ _ _ _ _ => False) lkenv v (SfStrictTcInvH cfg Ψ)
        H0 S0 Fr0 k Δ lps x' T Q' →
      Γc "lean__tc_whnf_core_cached" t3bbb tExpE
        (cfg.base.rt, cfg.base.tc, x, cr', cp', ca', ()) m' Q' (fun _ _ _ _ => False))
    (hRedRec : ∀ {H0 S0 Fr0 x x' T cr' cp' m' Q'}, SfStrictTcInvH cfg Ψ H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x →
      denVOfHC InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx x' T →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → SfStrictTcInvH cfg Ψ H1 Fr0 Δ lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False)
              lps.length v Δ.toVCtx x' r' T) →
        Q' (r, ()) m'') →
      Γc "lk_tc_reduce_recursor" [i64, i64, i32, i32] [i64]
        (cfg.base.tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ExpDefEqPostH InBound bud env (fun _ _ _ _ _ _ => False) lkenv v (SfStrictTcInvH cfg Ψ)
      H S Fr k Δ lps e' A Q) :
    leanTcWhnfCoreApp Γc cfg.base.rt cfg.base.tc cfg.base.st cfg.base.pool e cr cp cache Q m :=
  whnf_core_app_castB_wf_wp (SfMetaIndWfMetaBundleB.to_castMeta B) B.hBetaOneWf
    (fun h => sfStrictTcInvH_to_ctxWfCastB h) hl hext hv hm hfp hSe hd hlc hcoh htr heT
    hWhnfCore hWhnfCoreC hRedRec hQ

/-- **ALL `8/8` Compiled `SF-D5b` (`DefEqDelta`) WPs Directly from `SfMetaIndWfMetaBundleB`**
(**ZERO `hStr2` residual** at `Sort 0..8`!)! -/
theorem sfCrMetaB_tcLowerDefEqDeltaPart_of_bundleB {Frame : Type}
    {InBound budSub bud env lkenv v okV Hsem Msem rt pool st tc invH Γext}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem)
    (hs : TcLowerCicDeltaCastOpsH Frame InBound bud env (fun _ _ _ _ _ _ => False)
      lkenv v okV rt pool st tc invH Γext)
    (ho : TcDeltaLowerOpsCastH Frame rt pool st tc invH Γext) :
    TcLowerDefEqDeltaPartCastH Frame InBound bud env (fun _ _ _ _ _ _ => False)
      lkenv v okV rt tc invH Γext :=
  tcLowerDefEqDeltaPartCastH_of_lower (SfMetaIndWfMetaBundleB.to_deltaMeta B) hs ho

/-- **ALL `15/15` Verbatim `TcLowerDefEqInvH` on `SfStrictTcInvH` in Regime B** directly from
`SfMetaIndWfMetaBundleB` (auto-discharging `hInvWf` via `sfStrictTcInvH_to_ctxWfCastB`)! -/
theorem sfCrMetaB_tcLowerDefEqInvH_unbounded_of_bundleB
    {budSub env lkenv v okV Hsem Msem}
    {cfg : SfUnifiedTcCfg (fun _ => True) VBudget.top env (fun _ _ _ _ _ _ => False) lkenv v okV}
    {Ψ : CodeSpecEnv} {fops Γext}
    (B : SfMetaIndWfMetaBundleB (fun _ => True) budSub VBudget.top env lkenv v Hsem Msem)
    (hl : TcDefEqStructCastBLowerH SfAssemblyFrame (fun _ => True) VBudget.top env
      (fun _ _ _ _ _ _ => False) lkenv v cfg.base.tc cfg.base.rt cfg.base.st cfg.base.pool
      cfg.base.envP (SfStrictTcInvH cfg Ψ) fops Γext)
    (hd : TcLowerDefEqDeltaPartCastH SfAssemblyFrame (fun _ => True) VBudget.top env
      (fun _ _ _ _ _ _ => False) lkenv v okV cfg.base.rt cfg.base.tc
      (SfStrictTcInvH cfg Ψ) Γext)
    (henv0 : cfg.base.envP ≠ 0#64) :
    TcLowerDefEqInvH SfAssemblyFrame (fun _ => True) VBudget.top env (fun _ _ _ _ _ _ => False)
      lkenv v okV cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfStrictTcInvH cfg Ψ) Γext :=
  mkTcLowerDefEqInvH_noEta_wf (SfMetaIndWfMetaBundleB.to_structMetaFullWf_unbounded B)
    (fun h => sfStrictTcInvH_to_ctxWfCastB h) hl hd henv0 B.hnoEta

/-- **Compiled `infer_lam` / `infer_forall` / `infer_let` Binder-Drop Adapter (`Sort 0..8`, ZERO
`hStr2`!)**: given any live `SfStrictTcInvH` state with pushed domain `A : Sort u` and
`SfMetaIndWfMetaBundleB`, directly drops unused (even uninhabited!) `.vlam` and `.letE`-wrapping
binders on BOTH `TrExprSB` and 19-rule `TrExprCastB`! -/
theorem sfCrMetaB_infer_binderDrops_of_bundleB
    {InBound budSub bud env lkenv v okV Hsem Msem}
    {cfg : SfUnifiedTcCfg InBound bud env (fun _ _ _ _ _ _ => False) lkenv v okV}
    {Ψ : CodeSpecEnv} {H : LkHeapMap} {Fr : SfAssemblyFrame} {Δ : VLCtx}
    {lps : List LkName} {k : Nat} {m : Mem 64}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem)
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m)
    {A : VExpr} {uA : VLevel} (hBuA : InBound (uA.eval v))
    (hASort : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False)
      lps.length v Δ.toVCtx A (.sort uA)) :
    (∀ {fid : LkName} {e : LkExpr} {e' T : VExpr},
      lkExprNoProj e → lkExprLC e → lkExprNoFVar fid e →
      TrExprSB InBound bud env lkenv lps v (Δ.pushLam (some fid) A) e e' →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v (A :: Δ.toVCtx) e' T →
      ∃ e0' T0,
        TrExprSB InBound bud env lkenv lps v Δ e e0' ∧
        TrExprS env lkenv lps Δ e e0' ∧
        TrExprCastB InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ e e0' ∧
        HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e0' T0 ∧
        IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v (A :: Δ.toVCtx)
          e' (e0'.liftN 1 0) T) ∧
    (∀ {nm : LkName} {ty val body : LkExpr} {nd : Bool} {ty' val' body' T : VExpr} {u : VLevel},
      lkExprNoProj (.letE nm ty val body nd) → lkExprLC (.letE nm ty val body nd) →
      TrExprSB InBound bud env lkenv lps v (Δ.pushLam none A) ty ty' →
      TrExprSB InBound bud env lkenv lps v (Δ.pushLam none A) val val' →
      InBound (u.eval v) →
      HasTypeB InBound bud env lps.length v (A :: Δ.toVCtx) ty' (.sort u) →
      HasTypeB InBound bud env lps.length v (A :: Δ.toVCtx) val' ty' →
      TrExprSB InBound bud env lkenv lps v ((Δ.pushLam none A).pushLet none ty' val') body body' →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False)
        lps.length v (A :: Δ.toVCtx) body' T →
      ∃ e0' T0,
        TrExprSB InBound bud env lkenv lps v Δ (.letE nm ty val body nd) e0' ∧
        TrExprS env lkenv lps Δ (.letE nm ty val body nd) e0' ∧
        TrExprCastB InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ
          (.letE nm ty val body nd) e0' ∧
        HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e0' T0 ∧
        IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v (A :: Δ.toVCtx)
          body' (e0'.liftN 1 0) T) := by
  have hWfA : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False)
      lps.length v (A :: Δ.toVCtx) :=
    .cons (sfStrictTcInvH_to_ctxWfCastB hm) hBuA hASort
  exact
    ⟨fun hnp hlc hnoF htr hT =>
       strengthenLcUninhWfB_drop_fvar_lam B.hUninhWfB hWfA hnp hlc hnoF htr hT,
     fun hnp hlc hty hval hBu htyB hvalB hbody hT =>
       strengthenLcUninhWfB_drop_outer_lam_let B.hUninhWfB hWfA hnp.1 hnp.2.1 hnp.2.2 hlc
         hty hval hBu htyB hvalB hbody hT⟩

/-! ## 4. Closed `725`-Fn `lkTcFullRecMod` + `TcSoundOpsBCast` + `lk_env_add_decl` Capstones -/

/-- Directly lifts ALL `6 + 2` cyclic `102`-fn TypeChecker entry points
(`SfCtxWfMasterClosedEntries`) inside closed zero-mock **`725`-fn `sfMasterTcCbClosedEnv ro Ψ`**
from **`SfMetaIndWfMetaBundleB`** + `SfCtxWfWaveDBridgeHB` (ZERO `hStr2` residual!). -/
theorem sfCrMetaB_lkTcFullRec_of_bundleB {ro : RoState}
    {InBound budSub bud env lkenv v okV Hsem Msem}
    {cfg : SfUnifiedTcCfg InBound bud env (fun _ _ _ _ _ _ => False) lkenv v okV}
    {Ψ : CodeSpecEnv}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem)
    (hSuccAll : ∀ {U v0 Γ a A},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ (.app vNatSucc a) A →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ a (.const vNameNat []))
    (hD : SfCtxWfWaveDBridgeHB cfg Ψ) :
    SfCtxWfMasterClosedEntries ro cfg Ψ :=
  sfCtxWf_lkTcFullRec_masterClosed_sound (ro := ro) (SfMetaIndWfMetaBundleB.to_castMeta B)
    (hD (SfMetaIndWfMetaBundleB.to_ctxWfTcMetaB B) (sfCrMetaB_all47_of_bundleB cfg Ψ B hSuccAll))

/-- **Unconditional `TcSoundOpsBCast` Directly from `SfMetaIndWfMetaBundleB`** (**ZERO `hStr2`**,
**ZERO `hSuccArgAll`**!) on `SF-3a`'s real `sfOpsLkHeapDenFramedWf` inside closed `725`-fn
`sfMasterTcCbClosedEnv`! -/
theorem sfCrMetaB_tcSoundOpsBCast_of_bundleB {InBound budSub bud env okVal ro Ψ Γcb rt pool st
    envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn v Hsem Msem}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem)
    (hB : SfCtxWfCbBridgeH InBound bud env (fun _ _ _ _ _ _ => False) okVal ro Ψ Γcb rt pool st
      envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn) :
    TcSoundOpsBCast InBound bud env (fun _ _ _ _ _ _ => False) okVal
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
      addrs Ψ lkenv envPtr := by
  obtain ⟨_, _, _, _, _, _, hUses, _⟩ := wfStd3CastB_to_cum B.htrEnv.wf_cast
  exact sfMaster_tcSoundOpsBCast_of_compiled hUses (SfMetaIndWfMetaBundleB.to_castMeta B) hB

/-- **Unconditional End-to-End `lk_env_add_decl.body` Soundness (`addDeclStep_castB_sound`)
Directly from `SfMetaIndWfMetaBundleB`** (`InBound8`, **ZERO `hStr2`**, **ZERO `hSuccArgAll`**!)! -/
theorem sfCrMetaB_addDeclStep_castB_sound_of_bundleB
    {budSub bud : VBudget} {Γext Γcb : Env} {Ψ : RoState → CodeSpecEnv}
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envPtr declPtr opsPtr : BitVec 64}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {decl : LkDecl} {lpsDecl : List LkName} {pinOn : Bool}
    {okVal : List Nat → Prop} {m : Mem 64} {Q : Post [i32]}
    {v : Nat → Nat} {Hsem : SemHierarchy InBound8} {Msem : VName → List Nat → Hsem.Val}
    (B : SfMetaIndWfMetaBundleB InBound8 budSub bud env lkenv v Hsem Msem)
    (hal : EnvFreshAligned lkenv env) (hpol : Std3DeclPolicy env lkenv decl)
    (hB : SfCtxWfCbBridgeH InBound8 bud env (fun _ _ _ _ _ _ => False) okVal ro (Ψ ro) Γcb
      rt pool st envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn)
    (hstepNoTc :
      TcSoundOpsBCast InBound8 bud env (fun _ _ _ _ _ _ => False) okVal
        (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
        addrs (Ψ ro) lkenv envPtr →
      AddDeclStepFaithfulCastB budSub bud (fun _ _ _ _ _ _ => False) Γext Ψ ro
        (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
        addrs env lkenv rt pool envPtr declPtr opsPtr decl m)
    (hDen : (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl
        pinOn).denEnv m envPtr lkenv)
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
            (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl
              pinOn).denEnv m' envPtr lkenv' ∧
            DeclAddOutcomeCastB budSub bud lkenv env (fun _ _ _ _ _ _ => False) decl
              budSub' bud' lkenv' env' oc'))
      (fun _ _ _ _ => False) :=
  addDeclStep_castB_sound hΨm hcs B.htrEnv hal hpol
    (hstepNoTc (sfCrMetaB_tcSoundOpsBCast_of_bundleB B hB)) hDen hPre

/-- **WAVE-E6 ZERO-RESIDUAL HEADLINE CAPSTONE (`sfCrMetaB_master_lkTc_and_addDecl_of_bundleB`)**:
consumes **`SfMetaIndWfMetaBundleB`** (`MR 69`, **ZERO `hStr2` residual** at `Sort 0..8`!) +
`SfCtxWfWaveDBridgeHB` + closed `725`-fn `SfCtxWfCbBridgeH`, jointly certifying:
1. Closed `725`-fn `sfMasterTcCbEnv_sound` (`0` mocks, `0` `Γrem`, `0` shadowing),
2. Three-way zero-shadowing disjointness (`sfCbWrapperFns_disjoint_fullTc`) & `34/34` targets
   in `lkSfFullMod.fns`,
3. Complete `47/47` (`51/51`) `SfStrictCtxWfAll47Discharged` + unshadowed `EnvSub` into
   `sfMasterTcCbClosedEnv`,
4. ALL `6 + 2` cyclic `102`-fn `lkTcFullRecMod` TypeChecker entry points
   (`SfCtxWfMasterClosedEntries`) for EVERY positive valuation `v` (`∀ i, 1 ≤ v i`),
5. Literal `TcSoundOpsBCast` on `SF-3a`'s real `sfOpsLkHeapDenFramedWf`, AND
6. End-to-end `lk_env_add_decl.body` (`addDeclStep_castB_sound` → `DeclAddOutcomeCastB`)! -/
theorem sfCrMetaB_master_lkTc_and_addDecl_of_bundleB
    {budSub bud : VBudget} {Γext Γcb : Env} {Ψ : RoState → CodeSpecEnv}
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ ro p as bs))
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envPtr declPtr opsPtr : BitVec 64}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {decl : LkDecl} {lpsDecl : List LkName} {pinOn : Bool}
    {okVal : List Nat → Prop} {m : Mem 64} {Q : Post [i32]}
    {Hsem : SemHierarchy InBound8} {Msem : VName → List Nat → Hsem.Val}
    (cfgOf : (v : Nat → Nat) →
      SfUnifiedTcCfg InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0))
    (hBndB : ∀ v, (∀ i, 1 ≤ v i) →
      SfMetaIndWfMetaBundleB InBound8 budSub bud env lkenv v Hsem Msem)
    (hSuccAll : ∀ {U v0 Γ a A},
      CtxWfCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ →
      HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ (.app vNatSucc a) A →
      HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ a (.const vNameNat []))
    (hWaveD : ∀ v, (∀ i, 1 ≤ v i) → SfCtxWfWaveDBridgeHB (cfgOf v) (Ψ ro))
    (hal : EnvFreshAligned lkenv env) (hpol : Std3DeclPolicy env lkenv decl)
    (hCb : SfCtxWfCbBridgeH InBound8 bud env (fun _ _ _ _ _ _ => False) okVal ro (Ψ ro) Γcb
      rt pool st envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn)
    (hstepNoTc :
      TcSoundOpsBCast InBound8 bud env (fun _ _ _ _ _ _ => False) okVal
        (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
        addrs (Ψ ro) lkenv envPtr →
      AddDeclStepFaithfulCastB budSub bud (fun _ _ _ _ _ _ => False) Γext Ψ ro
        (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
        addrs env lkenv rt pool envPtr declPtr opsPtr decl m)
    (hDen : (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl
        pinOn).denEnv m envPtr lkenv)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    (∀ nm as bs xs m0 Q0 X0, sfMasterTcCbClosedEnv ro (Ψ ro) nm as bs xs m0 Q0 X0 →
      ∃ f ∈ sfMasterTcCbMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd ro (sfMasterTcCbClosedEnv ro (Ψ ro)) (Ψ ro) f.body
          (has ▸ xs) m0 (fun r m' => Q0 (hrs ▸ r) m') X0) ∧
    ((∀ f ∈ sfCbWrapperFns, f.name ∉ sfFullCompiledTcMod.fns.map Fn.name) ∧
     (∀ f ∈ sfCbWrapperFns, f.name ∉ lkTcFullRecMod.fns.map Fn.name) ∧
     (∀ fn ∈ sfFullCompiledTcMod.fns, fn.name ∉ lkTcFullRecMod.fns.map Fn.name) ∧
     (sfCbWrapperFns.map Fn.name).Nodup) ∧
    (∀ f ∈ sfMasterAll34TargetFns, f ∈ lkSfFullMod.fns) ∧
    (∀ v, (∀ i, 1 ≤ v i) → SfStrictCtxWfAll47Discharged (cfgOf v) (Ψ ro)) ∧
    EnvSub (sfFullCompiledTcEnv (Ψ ro)) (sfMasterTcCbClosedEnv ro (Ψ ro)) ∧
    (∀ v, (∀ i, 1 ≤ v i) → SfCtxWfMasterClosedEntries ro (cfgOf v) (Ψ ro)) ∧
    TcSoundOpsBCast InBound8 bud env (fun _ _ _ _ _ _ => False) okVal
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
      addrs (Ψ ro) lkenv envPtr ∧
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
            (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop),
            (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl
              pinOn).denEnv m' envPtr lkenv' ∧
            DeclAddOutcomeCastB budSub bud lkenv env (fun _ _ _ _ _ _ => False) decl
              budSub' bud' lkenv' env' oc'))
      (fun _ _ _ _ => False) := by
  have B1 := hBndB (fun _ => 1) (fun _ => Nat.le_refl 1)
  exact
    ⟨sfMasterTcCbEnv_sound ro (Ψ ro) hΨM,
     sfCbWrapperFns_disjoint_fullTc,
     sfMasterAll34Targets_mem_lkSfFullMod,
     fun v hv => sfCrMetaB_all47_of_bundleB (cfgOf v) (Ψ ro) (hBndB v hv) hSuccAll,
     sfStrict_lift_masterCbClosed ro (Ψ ro) hΨM,
     fun v hv => sfCrMetaB_lkTcFullRec_of_bundleB (ro := ro) (hBndB v hv) hSuccAll (hWaveD v hv),
     sfCrMetaB_tcSoundOpsBCast_of_bundleB B1 hCb,
     sfCrMetaB_addDeclStep_castB_sound_of_bundleB hΨm hcs B1 hal hpol hCb hstepNoTc hDen hPre⟩

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 SfMetaIndWfMetaBundleB.to_castMeta
#assert_std3 SfMetaIndWfMetaBundleB.to_deltaMeta
#assert_std3 SfMetaIndWfMetaBundleB.to_structMetaCore
#assert_std3 SfMetaIndWfMetaBundleB.to_whnfAndBeta
#assert_std3 SfMetaIndWfMetaBundleB.to_structMetaCoreWf
#assert_std3 SfMetaIndWfMetaBundleB.to_inferMetaWf
#assert_std3 SfMetaIndWfMetaBundleB.to_waveD_all_coreWf
#assert_std3 TcDefEqStructCastBMetaFullWfB
#assert_std3 SfMetaIndWfMetaBundleB.to_structMetaFullWfB
#assert_std3 SfMetaIndWfMetaBundleB.to_structMetaFullWf_unbounded
#assert_std3 SfUnifiedCicMetaWfPos
#assert_std3 SfMetaIndWfMetaBundleB.to_cicMetaWfPos
#assert_std3 SfMetaIndWfMetaBundleB.to_cicMetaWf_of_succArg
#assert_std3 SfMetaIndWfMetaBundleB.to_cicMetaWf_of_noNat
#assert_std3 SfCtxWfTcMetaBundleB
#assert_std3 SfMetaIndWfMetaBundleB.to_ctxWfTcMetaB
#assert_std3 SfMetaIndWfMetaBundleB.to_wfMetaBundle_unbounded
#assert_std3 sfCrMetaB_all47_of_bundleB
#assert_std3 sfCrMetaB_all47_of_bundleB_noNat
#assert_std3 SfCtxWfWaveDBridgeHB
#assert_std3 sfCrMetaB_isDefEqBinding_noLet_of_bundleB
#assert_std3 sfCrMetaB_isUnitLikeLoop_noEta_of_bundleB
#assert_std3 sfCrMetaB_whnfCoreApp_of_bundleB
#assert_std3 sfCrMetaB_tcLowerDefEqDeltaPart_of_bundleB
#assert_std3 sfCrMetaB_tcLowerDefEqInvH_unbounded_of_bundleB
#assert_std3 sfCrMetaB_infer_binderDrops_of_bundleB
#assert_std3 sfCrMetaB_lkTcFullRec_of_bundleB
#assert_std3 sfCrMetaB_tcSoundOpsBCast_of_bundleB
#assert_std3 sfCrMetaB_addDeclStep_castB_sound_of_bundleB
#assert_std3 sfCrMetaB_master_lkTc_and_addDecl_of_bundleB

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCrMetaBBridgeTop
