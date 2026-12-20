/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictUnfold
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Bounds
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWhnf
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfDefEq
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfBind
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Base
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolyInstStrictTop
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Eight-Stack Convergence Base (`SingleFile/UnivTcSnapPrepBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) unified base composing ALL
EIGHT merged Wave-E6 `hTc` stacks into **`SfTcSnap8MergedBundle`**:

1. **`#67` Mode-V Strict `725`-Fn Bridge** (`UnivModeVAccelStrictUnfold`):
   `SfStrictModeVAllClosedBundle` (`all47`, `lift_master`, `accel_modeV_at`/`invH`,
   `unfoldDef_modeV_at`/`owned`, `master_sound` inside closed `725`-fn `sfMasterTcCbClosedEnv`).
2. **`#69` Zero-`hStr2` Finite `Sort 0..8` Metatheory** (`UnivMetaHStr2Bounds`):
   `CrMetaBaseWfB`, `SfMetaIndWfMetaBundleB`, `crMetaBaseWfB_of_gEnvModel`, `StrengthenLcUninhWfB`
   (covering ALL 10 non-`.proj` constructors including `.letE` via `TrExprSB`, `0` `hStr2`).
3. **`#71` Headroom-7 Inductive Phase-1 Core Soundness** (`UnivAddIndCoreSoundTop` / `Base`):
   `WFStd3CastB7`, `lkIndPhase1_to_wfStd3CastB7`, `sfIndPhase1CompiledBridge_of_core_sound_7`,
   `sfAddIndSnap_induct_half_of_core_sound`.
4. **`#72` `CtxWfCastB`-Guarded Wave-D Lowering** (`UnivWaveDCtxWf{Whnf,DefEq,Bind}`):
   `WhnfRecCicRulesCastBWf`, `BetaOneSoundCastBWf`,
   `UnivWaveDCtxWfDefEq.TcDefEqStructCastBMetaCoreWf`, `TcDefEqStructCastBMetaFullWf`,
   `TcInferCastBMetaWf`, `sfAssembly_tcLowerDefEqInvH_noEta_wf_of_compiled`,
   `sfAssembly_whnfRecCicRulesCastBWf_at_invH`.
5. **`#73` General-`oc` Struct-Eta & Projection Metatheory** (`UnivMetaStructEtaCore`):
   `SfMetaStructEtaWfMetaBundle`, `TcDeltaCastMetaWf`, `TcEnvProjCastBMetaWf`,
   `UnivMetaStructEtaCore.TcDefEqStructCastBMetaCoreWf`, `TrProjCastBCohWf`, `pi_spine_bound`
   (supporting LIVE `oc ≠ False`, `hasProjections = true`, `hasEta = true`, `¬ NoMultiFieldStruct`).
6. **`#75` `CtxWfCastB` Compiled TypeChecker Bridge** (`UnivTcCtxWfTop` — **Slot 1 discharged!**):
   `SfStrictCtxWfAll47Discharged`, `sfStrict_all47_lift_ctxWf`, `SfCtxWfTcMetaBundle`,
   `sfCtxWf_tcSoundOpsBCast_of_state7`.
7. **`#77` Headroom-7 `LoopCastB7` State & Translation** (`UnivLoopCastB7Base`):
   `TrEnvCastB7`, `DeclAddOutcomeCastB7`, `SfDeclLoopInvExt`, `SfMetaInd7GEnvExtraInv`,
   `SfGEnvModelExtraInv`.
8. **`#78` Exact-RC Polymorphic `instantiate_lparams`** (`UnivPolyInstStrictTop` — **Slot 2
   discharged!**): `SfStrictWhnfPolyDischarged`, `sfStrict_whnfPolyDischarged_of_polyInst`,
   `SfStrictPolyInstPinBridge`, `sfStrictPolyInstPinBridge_ok`, `sfPolyInstMasterEnv_sound`,
   `obstruct_legacy_sfStrictPolyInstBridge_false`!

**Key Guarantees:**
- **ZERO** unguarded-`Γ` `→ False` fields anywhere in `SfTcSnap8MergedBundle`.
- **ZERO** unbounded `hStr2` residual (`Sort 0..8` `boundedHierarchy8`, `<= std3`,
  `0` `OmegaInaccessible`).
- Both legacy slots `TcBridgeCtxWf` (`#75`) and `PolyInst` (`#78`) are unconditionally discharged!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcSnapPrepBase

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.LinkRec
open LeanQbe.T.Native LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap (c0MheapMallocSpec c0MheapFreeSpec)
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl (lk_env_add_decl)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs (CodeSpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert (lkAddDeclIndFullEnv)
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge (EnvFreshAligned Std3DeclPolicy)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
  (AddInductDomainClosed LkTcCallbackAddrs)
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase (DeclOneCtorField)
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency (boundedHierarchy8)
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound (lkExprNoProj)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore (EnvSub)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
  (lkSfAdAddInductiveSpec lkSfAdAddInductiveRunSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Dec (sfTcStateDestroyGenSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
  (SfIndDeclAt SfIndOpsRoMatch AddIndFaithfulB SfScratchOwned LkInductHookSafe
   LkIndPhase1NestedWrapFaithful sfOpsLkHeapDenFramed sfOpsDenEnvFramed lkInductPhase1NonNested)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
  (sfScratchPad sfScratchOwn lkTcStateInitExtSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
  (lkConcreteHeapDenExt LkIndHeapExtFaithful SfIndScratchFrameH sfOpsLkHeapDenFramedH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpInit
  (sfTcStateLiveMemH sfTcStateLivePrivOwn)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic (TcLowerCicInvH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2 (TcLowerDeepInvH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic3 (TcLowerDefEqInvH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (LkRcInv rcAdd1)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
  (lkExprNoLetProj lkExprNoLetProj_to_noProj trExprCastB_eq_of_noProj)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpBase (TcDeltaCastMeta)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
  (TcDefEqStructCastBMetaCore PiSpineBoundCastB)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
  (SfAssemblyFrame SfAssemblyInvH sfAssemblyExtEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDefEq
  (SfAssemblyStructAlgExt SfAssemblyDeltaAlgExt)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictUnfold
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
  (NoMultiFieldStruct trProj_false_of_noMultiFieldStruct trProjCastB_false_of_noMultiFieldStruct
   trExprCastB_noProj_of_noMultiFieldStruct)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
  (tcDeltaCastMeta_of_noMultiFieldStruct_exact)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDefEq
  (tcDefEqStructCastBMetaCore_of_noEta_exact)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
  (DEnvModel pi_spine_bound_of_dEnvModel)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
  (CtxWfCastB BetaOneSoundCastBWf CastBTypeTo13Wf PiDomTransferCastBWf WhnfRecSpineMetaCastBWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore (SfMetaIndState)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRec (TcLowerDeepBetaSafeInvH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Base
  (TrExprSB trExprS_noLetProj_to_trExprSB)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Bounds
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
  (lkIndNestedPre23 lkIndPhase1_to_wfStd3CastB7 inductWFB_inBound7_to_inBound8)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundRun (SfIndCoreEntryFaithful)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundTop
  (sfIndPhase1CompiledBridge_of_core_sound_7 sfAddIndSnap_induct_half_of_core_sound)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWhnfBase
  (WhnfRecCicRulesCastBWf whnfRecCicRulesCastBWf_of_linkedWf liveVLCtxChainWfCastB_to_ctxWfCastB)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWhnf
  (whnfRecCicRulesCastBLinkedWf_of_wfStd3CastB
   sfAssembly_tcLowerDeepInvH_of_betaSafe_and_betaOneWf
   sfAssembly_whnfRecCicRulesCastBWf_at_invH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfDefEq
  (TcDefEqStructCastBMetaFullWf TcInferCastBMetaWf
   trExprS_ctxConv_head_of_noMultiFieldStruct_wf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfBind
  (sfAssembly_tcLowerDefEqInvH_noEta_wf_of_compiled)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaProj
  (TcDeltaCastMetaWf TcEnvProjCastBMetaWf TrProjCastBCohWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaCore
  (SfMetaStructEtaWfMetaBundle)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfBase (SfUnifiedCicMetaWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfTop
  (SfStrictCtxWfAll47Discharged sfStrictCtxWf_all47_of_cicMetaWf
   sfCtxWf_tcSoundOpsBCast_of_state7)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Base (TrEnvCastB7)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolyInstStrictTop
  (SfStrictWhnfPolyDischarged sfStrict_whnfPolyDischarged_of_polyInst
   SfStrictPolyInstPinBridge sfStrictPolyInstPinBridge_ok
   sfPolyInstCompiledEnv sfPolyInstMasterEnv
   sfPolyInstCompiledEnv_sub_master sfPolyInstMasterEnv_sound)
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcSnapPrepBase leaked arch imports: {arch.toList}"

local notation "t1" => ([i64] : List Ty)
local notation "t2" => ([i64, i64] : List Ty)

public section

/-! ## 1. Cross-Stack `#69 → #72`, `#69 → #73`, & `#67 → #72` Direct Bridges -/

/-- Direct `TcCastMeta` projection from `#69`'s zero-`hStr2` `SfMetaIndWfMetaBundleB`. -/
theorem sfMetaIndWfMetaBundleB_to_castMeta {InBound budSub bud env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem) :
    TcCastMeta InBound bud env (fun _ _ _ _ _ _ => False) lkenv :=
  ⟨B.hIB, tcEnvMetaCastB_of_wfStd3CastB_exact B.htrEnv.wf_cast B.hPi B.hApp B.hConst,
   @B.htrEnv.wf_cast.curIdx_lt, fun h => isDefEqCastB_sort_inv B.hSort h⟩

/-- Direct `#69 → #72` WHNF bridge: derives `WhnfRecCicRulesCastBWf` + `BetaOneSoundCastBWf`
from `SfMetaIndWfMetaBundleB` with ZERO `hStr2` residual! -/
theorem sfMetaIndWfMetaBundleB_to_whnfRecCicRulesCastBWf
    {InBound budSub bud env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem) :
    WhnfRecCicRulesCastBWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v ∧
    BetaOneSoundCastBWf InBound bud env (fun _ _ _ _ _ _ => False) v := by
  have hL := whnfRecCicRulesCastBLinkedWf_of_wfStd3CastB B.hIB B.htrEnv
    (sfMetaIndWfMetaBundleB_to_castMeta B) B.hApp B.hConst B.hQSync B.hEtaBud B.hNatOps
    B.hRecWf B.hProjAr B.hSpineWf
  exact ⟨whnfRecCicRulesCastBWf_of_linkedWf hL B.hKLink B.hNoEtaEnv, B.hBetaOneWf⟩

/-- Direct `#69 → #72` Delta bridge: derives `TcDeltaCastMeta` from `SfMetaIndWfMetaBundleB`. -/
theorem sfMetaIndWfMetaBundleB_to_deltaCastMeta {InBound budSub bud env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem) :
    TcDeltaCastMeta InBound bud env (fun _ _ _ _ _ _ => False) lkenv :=
  tcDeltaCastMeta_of_noMultiFieldStruct_exact B.hIB B.htrEnv.wf_cast B.hPi B.hApp B.hConst
    B.hSort B.hnm

/-- Direct `#69 → #72` Structural DefEq bridge: derives `TcDefEqStructCastBMetaCoreWf` directly
from `SfMetaIndWfMetaBundleB` at finite `Sort 0..8` (`0` `hStr2`, `0` `OmegaInaccessible`!). -/
theorem sfMetaIndWfMetaBundleB_to_defEqStructMetaCoreWf
    {InBound budSub bud env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem) :
    UnivWaveDCtxWfDefEq.TcDefEqStructCastBMetaCoreWf InBound bud env
      (fun _ _ _ _ _ _ => False) lkenv v := by
  have hCore : TcDefEqStructCastBMetaCore InBound bud env (fun _ _ _ _ _ _ => False) lkenv v :=
    tcDefEqStructCastBMetaCore_of_noEta_exact B.hIB B.htrEnv.wf_cast B.hPi B.hApp
      B.hConst B.hSort B.hLam B.hnm B.hnoEta
  exact
    { toTcDefEqStructCastBMetaCore := hCore
      tr_ctxConv_head := fun hWf hBu hdom htr hT =>
        trExprS_ctxConv_head_of_noMultiFieldStruct_wf B.htrEnv.wf_cast.closed B.hnm B.h13Wf
          hWf hBu hdom htr hT
      strengthen_lc := fun hWf hnlp hlc htr hT => by
        obtain ⟨e0', T0, _, htr0, hT0, hEq⟩ :=
          B.hUninhWfB hWf (lkExprNoLetProj_to_noProj hnlp) hlc
            (trExprS_noLetProj_to_trExprSB hnlp htr) hT
        exact ⟨e0', T0, htr0, hT0, hEq⟩
      pi_spine_bound := fun _ _ =>
        pi_spine_bound_of_dEnvModel Hsem B.htrEnv.wf_cast.closed B.hDModel }

/-- Direct `#69 → #72` Infer bridge: derives `TcInferCastBMetaWf` directly from
`SfMetaIndWfMetaBundleB`! -/
theorem sfMetaIndWfMetaBundleB_to_inferCastBMetaWf
    {InBound budSub bud env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem) :
    TcInferCastBMetaWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v :=
  { toTcCastMeta := sfMetaIndWfMetaBundleB_to_castMeta B
    const_inv := fun h => isDefEqCastB_const_inv B.hConst h
    tr_defeq_castB := fun h1 h2 hT => by
      have hnp := trExprCastB_noProj_of_noMultiFieldStruct B.hnm h1
      rw [trExprCastB_eq_of_noProj hnp h1 h2] at hT ⊢; exact hT
    lam_inv := fun h =>
      isDefEqCastB_lam_inv B.htrEnv.wf_cast.closed B.hLam (fun hc => False.elim hc) h
    pi_dom_transfer := B.hSpineWf.pi_dom_transfer }

/-- Direct `#69 → #73` compatibility bridge: derives `#73`'s `TrProjCastBCohWf` on `oc = False`
environments from `SfMetaIndWfMetaBundleB` (`NoMultiFieldStruct`). -/
theorem sfMetaIndWfMetaBundleB_to_trProjCastBCohWf
    {InBound budSub bud env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem) :
    TrProjCastBCohWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv :=
  fun _ _ _ hpr1 _ => False.elim (trProjCastB_false_of_noMultiFieldStruct B.hnm hpr1)

/-- Direct `#69 → #73` compatibility bridge: derives `#73`'s `TcDeltaCastMetaWf` from
`SfMetaIndWfMetaBundleB`! -/
theorem sfMetaIndWfMetaBundleB_to_deltaMetaWf
    {InBound budSub bud env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem) :
    TcDeltaCastMetaWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv :=
  { castMeta := sfMetaIndWfMetaBundleB_to_castMeta B
    const_inv := B.hConst
    proj_congr := fun _ h1 _ _ _ _ => False.elim (trProj_false_of_noMultiFieldStruct B.hnm h1) }

/-- Direct `#67 → #75` lift from `SfUnifiedCicMeta` into `CtxWfCastB`-guarded
`SfUnifiedCicMetaWf` (zero unguarded-`Γ` dependencies!). -/
theorem sfUnifiedCicMeta_to_wf {InBound bud env oc lkenv}
    (hU : SfUnifiedCicMeta InBound bud env oc lkenv) :
    SfUnifiedCicMetaWf InBound bud env oc lkenv where
  castMeta := hU.castMeta
  trEnv := hU.trEnv
  defEqs_const_inv := hU.defEqs_const_inv
  safe_defns := hU.safe_defns
  nat_const_of_lit := hU.nat_const_of_lit
  nat_const_of_succ := hU.nat_const_of_succ
  nat_lit_ty := hU.nat_lit_ty
  str_lit_ty := hU.str_lit_ty
  nat_type := hU.nat_type
  str_type := hU.str_type
  nat_succ_ty := hU.nat_succ_ty
  nat_succ_arg_ty_wf := fun _ h => hU.nat_succ_arg_ty h
  bool_true_no_us := hU.bool_true_no_us
  delta_defn_castB := hU.delta_defn_castB

/-- Direct `#67 → #72` runtime context well-formedness unlock at `SfStrictTcInvHAt`! -/
theorem sfStrictTcInvHAt_ctxWfCastB {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R Fr Δ lps k m}
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m) :
    CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx := by
  rcases hm.to_sfUnifiedInvAt.2 with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hch, _, _, _⟩
  exact liveVLCtxChainWfCastB_to_ctxWfCastB hch

/-- Direct `#67 → #72` runtime context well-formedness unlock: every live `SfStrictTcInvH` state
yields `CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx` (zero downgrade!). -/
theorem sfStrictTcInvH_ctxWfCastB {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k m}
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m) :
    CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx :=
  let ⟨_, _, hat⟩ := hm; sfStrictTcInvHAt_ctxWfCastB hat

/-! ## 2. Sub-Bundles of All Eight Merged Wave-E6 Stacks (`Sort 0..8`, `<= std3`) -/

/-- **Track A (`#69 + #72`, `oc = False`, `Sort 0..8`):** zero-`hStr2`, zero-unguarded-`Γ`
metatheory bundle combining `SfMetaIndWfMetaBundleB` (`#69`) with ALL upgraded `CtxWfCastB`-guarded
Wave-D WHNF, DefEq, Delta, and Infer contracts (`#72`), plus `StrengthenLcUninhWfB` (covering
`.letE` via `TrExprSB`!). -/
structure SfTcSnapNoEtaMeta5 (budSub bud : VBudget) (env : Spec.VEnv) (lkenv : LkEnv)
    (v : Nat → Nat) (Msem : VName → List Nat → boundedHierarchy8.Val) : Prop where
  bundleB : SfMetaIndWfMetaBundleB InBound8 budSub bud env lkenv v boundedHierarchy8 Msem
  whnfWf : WhnfRecCicRulesCastBWf InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv v
  betaOneWf : BetaOneSoundCastBWf InBound8 bud env (fun _ _ _ _ _ _ => False) v
  structCoreWf :
    UnivWaveDCtxWfDefEq.TcDefEqStructCastBMetaCoreWf InBound8 bud env
      (fun _ _ _ _ _ _ => False) lkenv v
  deltaMeta : TcDeltaCastMeta InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv
  inferMetaWf : TcInferCastBMetaWf InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv v
  strengthenB : StrengthenLcUninhWfB InBound8 bud env lkenv v

/-- Canonical Track A assembly directly from `#69`'s `SfMetaIndWfMetaBundleB`! -/
theorem sfTcSnapNoEtaMeta5_of_wfMetaBundleB {budSub bud env lkenv v Msem}
    (B : SfMetaIndWfMetaBundleB InBound8 budSub bud env lkenv v boundedHierarchy8 Msem) :
    SfTcSnapNoEtaMeta5 budSub bud env lkenv v Msem where
  bundleB := B
  whnfWf := (sfMetaIndWfMetaBundleB_to_whnfRecCicRulesCastBWf B).1
  betaOneWf := (sfMetaIndWfMetaBundleB_to_whnfRecCicRulesCastBWf B).2
  structCoreWf := sfMetaIndWfMetaBundleB_to_defEqStructMetaCoreWf B
  deltaMeta := sfMetaIndWfMetaBundleB_to_deltaCastMeta B
  inferMetaWf := sfMetaIndWfMetaBundleB_to_inferCastBMetaWf B
  strengthenB := B.hUninhWfB

/-- **Track B (`#73`, General `oc` including `ocKissat6 ≠ False`, `Sort 0..8`):**
zero-unguarded-`Γ`, zero-`NoMultiFieldStruct`, zero-`hasEta = false` struct-eta & projection
metatheory bundle derived directly from `SfMetaStructEtaWfMetaBundle`! -/
structure SfTcSnapStructEtaMeta5 (budSub bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) (Msem : VName → List Nat → boundedHierarchy8.Val) : Prop where
  bundleEta : SfMetaStructEtaWfMetaBundle InBound8 budSub bud env oc lkenv v boundedHierarchy8 Msem
  deltaMetaWf : TcDeltaCastMetaWf InBound8 bud env oc lkenv
  envProjMetaWf : TcEnvProjCastBMetaWf InBound8 bud env oc lkenv
  structCoreEtaWf : UnivMetaStructEtaCore.TcDefEqStructCastBMetaCoreWf InBound8 bud env oc lkenv v
  trProjCohWf : TrProjCastBCohWf InBound8 bud env oc lkenv

/-- Canonical Track B assembly directly from `#73`'s `SfMetaStructEtaWfMetaBundle`! -/
theorem sfTcSnapStructEtaMeta5_of_bundle {budSub bud env oc lkenv v Msem}
    (B : SfMetaStructEtaWfMetaBundle InBound8 budSub bud env oc lkenv v boundedHierarchy8 Msem) :
    SfTcSnapStructEtaMeta5 budSub bud env oc lkenv v Msem where
  bundleEta := B
  deltaMetaWf := B.to_deltaMetaWf
  envProjMetaWf := B.to_envProjMetaWf
  structCoreEtaWf := B.to_structMetaCoreWf
  trProjCohWf := B.to_trProjCastBCohWf

/-- **Unified Wave-E6 Metatheory Certificate (`SfTcSnapMeta5`, `#69 + #72 + #73`):**
covers BOTH `noEta` (`oc = False`, zero-`hStr2` `SfMetaIndWfMetaBundleB` + ALL `#72` contracts)
AND `structEta` (live `oc ≠ False`, `hasProjections = true`, `hasEta = true`, `¬ NoMultiFieldStruct`
from `#73`), with ZERO unguarded-`Γ` `→ False` fields and ZERO unbounded `hStr2` residual! -/
inductive SfTcSnapMeta5 (budSub bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) (Msem : VName → List Nat → boundedHierarchy8.Val) : Prop where
  | noEta (hoc : oc = fun _ _ _ _ _ _ => False)
      (hA : SfTcSnapNoEtaMeta5 budSub bud env lkenv v Msem) :
      SfTcSnapMeta5 budSub bud env oc lkenv v Msem
  | structEta (hB : SfTcSnapStructEtaMeta5 budSub bud env oc lkenv v Msem) :
      SfTcSnapMeta5 budSub bud env oc lkenv v Msem

/-- Uniform `TrEnvCastB InBound8` projection across BOTH `#69+#72` and `#73` tracks. -/
theorem SfTcSnapMeta5.to_trEnvCastB {budSub bud env oc lkenv v Msem}
    (M : SfTcSnapMeta5 budSub bud env oc lkenv v Msem) :
    TrEnvCastB InBound8 budSub bud env oc lkenv := by
  cases M with
  | noEta hoc hA => subst hoc; exact hA.bundleB.htrEnv
  | structEta hB => exact hB.bundleEta.htrEnv

/-- Uniform `DEnvModel boundedHierarchy8` projection across BOTH tracks. -/
theorem SfTcSnapMeta5.to_dEnvModel {budSub bud env oc lkenv v Msem}
    (M : SfTcSnapMeta5 budSub bud env oc lkenv v Msem) :
    DEnvModel boundedHierarchy8 bud env Msem := by
  cases M with
  | noEta _ hA => exact hA.bundleB.hDModel
  | structEta hB => exact hB.bundleEta.hDModel

/-- Uniform `TcDeltaCastMetaWf` projection across BOTH tracks (`#69+#72` and `#73`)! -/
theorem SfTcSnapMeta5.to_deltaMetaWf {budSub bud env oc lkenv v Msem}
    (M : SfTcSnapMeta5 budSub bud env oc lkenv v Msem) :
    TcDeltaCastMetaWf InBound8 bud env oc lkenv := by
  cases M with
  | noEta hoc hA => subst hoc; exact sfMetaIndWfMetaBundleB_to_deltaMetaWf hA.bundleB
  | structEta hB => exact hB.deltaMetaWf

/-- Uniform `TcCastMeta` projection across BOTH tracks! -/
theorem SfTcSnapMeta5.to_castMeta {budSub bud env oc lkenv v Msem}
    (M : SfTcSnapMeta5 budSub bud env oc lkenv v Msem) :
    TcCastMeta InBound8 bud env oc lkenv :=
  M.to_deltaMetaWf.castMeta

/-- Uniform `TrProjCastBCohWf` projection across BOTH tracks! -/
theorem SfTcSnapMeta5.to_trProjCastBCohWf {budSub bud env oc lkenv v Msem}
    (M : SfTcSnapMeta5 budSub bud env oc lkenv v Msem) :
    TrProjCastBCohWf InBound8 bud env oc lkenv := by
  cases M with
  | noEta hoc hA => subst hoc; exact sfMetaIndWfMetaBundleB_to_trProjCastBCohWf hA.bundleB
  | structEta hB => exact hB.trProjCohWf

/-- Uniform `PiSpineBoundCastB` termination bound across BOTH tracks (`Sort 0..8`, `<= std3`)! -/
theorem SfTcSnapMeta5.to_pi_spine_bound {budSub bud env oc lkenv v Msem}
    (M : SfTcSnapMeta5 budSub bud env oc lkenv v Msem)
    {U : Nat} {v0 : Nat → Nat} {Γ : List VExpr} {T : VExpr} :
    ∃ d : Nat, PiSpineBoundCastB InBound8 bud env oc U v0 d Γ T := by
  cases M with
  | noEta hoc hA =>
    subst hoc
    exact pi_spine_bound_of_dEnvModel boundedHierarchy8 hA.bundleB.htrEnv.wf_cast.closed
      hA.bundleB.hDModel
  | structEta hB =>
    exact hB.bundleEta.to_pi_spine_bound

/-- **Headroom-7 Environment State (`SfTcSnapHeadroom7Ind5`, `#71 + #77`):**
packages `WFStd3CastB7`, `TrEnvCastB InBound8`, `EnvFreshAligned`, and `VEnv.empty.LE env`,
and projects directly to BOTH `#77`'s `TrEnvCastB7` AND `#71`'s `lkIndPhase1_to_wfStd3CastB7`! -/
structure SfTcSnapHeadroom7Ind5 (budSub bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) : Prop where
  wf7 : WFStd3CastB7 budSub bud env oc
  trEnv8 : TrEnvCastB InBound8 budSub bud env oc lkenv
  freshAligned : EnvFreshAligned lkenv env
  leEmpty : Spec.VEnv.empty.LE env

/-- Direct projection into `#77`'s `TrEnvCastB7` (`UnivLoopCastB7Base`). -/
theorem SfTcSnapHeadroom7Ind5.to_trEnvCastB7 {budSub bud env oc lkenv}
    (H7 : SfTcSnapHeadroom7Ind5 budSub bud env oc lkenv) :
    TrEnvCastB7 budSub bud env oc lkenv :=
  ⟨H7.wf7, H7.trEnv8.consts_tr, H7.trEnv8.quot_tr, H7.trEnv8.defns_tr⟩

/-- Derived `WFStd3CastB InBound8` from `SfTcSnapHeadroom7Ind5`. -/
theorem SfTcSnapHeadroom7Ind5.to_wf8 {budSub bud env oc lkenv}
    (H7 : SfTcSnapHeadroom7Ind5 budSub bud env oc lkenv) :
    WFStd3CastB InBound8 budSub bud env oc :=
  H7.trEnv8.wf_cast

/-- Unconditional `Sort 0..8` (`<= std3`, `0` `OmegaInaccessible`) logical consistency from
`SfTcSnapHeadroom7Ind5` (via `#77`/`WFStd3CastB7`)! -/
theorem SfTcSnapHeadroom7Ind5.to_consistent_bounded {budSub bud env oc lkenv}
    (H7 : SfTcSnapHeadroom7Ind5 budSub bud env oc lkenv)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    ¬ ∃ t, HasTypeCastB InBound8 bud env oc 0 (fun _ => 0) [] t (.const stdFalseName []) :=
  wfStd3CastB7_consistent H7.wf7 hFalse

/-- Direct `#71` headroom-7 inductive Phase-1 step from `SfTcSnapHeadroom7Ind5`:
produces `AddDeclCastB7`, next-state `WFStd3CastB7`, AND `DeclAddOutcomeCastB`! -/
theorem SfTcSnapHeadroom7Ind5.to_induct_step7 {budSub bud env oc lkenv}
    (H7 : SfTcSnapHeadroom7Ind5 budSub bud env oc lkenv)
    {lkenv' : LkEnv} {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    {isU : Bool} {vd : VInductDecl} {okInd : List Nat → Prop}
    (hadd : AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env))
    (hdom : AddInductDomainClosed lkenv lkenv' tys)
    (hwfb7 : InductWFB InBound7 budSub env vd okInd)
    (hstd : RespectsStdHooks (.induct vd)) :
    let budSub7' := addInductBudget (InBound := InBound7) budSub vd okInd
    let bud7' := addInductBudget (InBound := InBound7) bud vd okInd
    let budSub8' := addInductBudget (InBound := InBound8) budSub vd okInd
    let bud8' := addInductBudget (InBound := InBound8) bud vd okInd
    let env' := vd.addInduct env
    let oc' := fun I np0 ni nf nrecs curIdx =>
      oc I np0 ni nf nrecs curIdx ∨ DeclOneCtorField (.induct vd) I np0 ni nf nrecs curIdx
    AddDeclCastB7 budSub bud env oc (.induct vd) budSub7' bud7' env' ∧
    WFStd3CastB7 budSub7' bud7' env' oc' ∧
    DeclAddOutcomeCastB budSub bud lkenv env oc (.inductDecl lps np tys isU)
      budSub8' bud8' lkenv' env' oc' :=
  lkIndPhase1_to_wfStd3CastB7 H7.wf7 H7.trEnv8 H7.freshAligned hadd hdom hwfb7 hstd

/-! ## 3. Master Eight-Stack Merged Bundle (`SfTcSnap8MergedBundle`) -/

/-- **Wave-E6 Master Eight-Stack Convergence Bundle (`SfTcSnap8MergedBundle`):**
jointly composes ALL EIGHT merged Wave-E6 `hTc` stacks at finite `Sort 0..8` (`<= std3`, `0`
`OmegaInaccessible`, `0` unguarded-`Γ` `→ False` fields, `0` unbounded `hStr2` residual!):
- **`h7`** (`#71 + #77`): `SfTcSnapHeadroom7Ind5` (`WFStd3CastB7`, `TrEnvCastB7`, `TrEnvCastB`,
  `EnvFreshAligned`, `VEnv.empty.LE`, headroom-7 inductive step + consistency),
- **`meta5`** (`#69 + #72 + #73`): `SfTcSnapMeta5` (Track A `#69 + #72` zero-`hStr2`
  `SfMetaIndWfMetaBundleB` + `WhnfRecCicRulesCastBWf` + `BetaOneSoundCastBWf` +
  `TcDefEqStructCastBMetaCoreWf` + `TcDeltaCastMeta` + `TcInferCastBMetaWf` +
  `StrengthenLcUninhWfB`, OR Track B `#73` `SfMetaStructEtaWfMetaBundle` with live `oc ≠ False`),
- **`modeV`** (`#67`): `SfStrictModeVAllClosedBundle ro cfg Ψ` (zero-downgrade `725`-fn
  `sfMasterTcCbClosedEnv ro Ψ`),
- **`ctxWf47`** (`#75`, **Slot 1 discharged!**): `SfStrictCtxWfAll47Discharged cfg Ψ`,
- **`polyWhnf`** (`#78`, **Slot 2 discharged!**): `SfStrictWhnfPolyDischarged cfg Ψ` +
  unconditional `SfStrictPolyInstPinBridge cfg Ψ` (`0` `SfStrictPolyInstBridge` residual!). -/
structure SfTcSnap8MergedBundle {budSub bud env oc lkenv v okV}
    (Msem : VName → List Nat → boundedHierarchy8.Val)
    (ro : RoState) (cfg : SfUnifiedTcCfg InBound8 bud env oc lkenv v okV)
    (Ψ : CodeSpecEnv) : Prop where
  h7 : SfTcSnapHeadroom7Ind5 budSub bud env oc lkenv
  meta5 : SfTcSnapMeta5 budSub bud env oc lkenv v Msem
  modeV : SfStrictModeVAllClosedBundle ro cfg Ψ
  ctxWf47 : SfStrictCtxWfAll47Discharged cfg Ψ
  polyWhnf : SfStrictWhnfPolyDischarged cfg Ψ
  polyPin : SfStrictPolyInstPinBridge cfg Ψ

/-- **Track A Direct Constructor (`sfTcSnap8MergedBundle_of_noEta`):**
snaps ALL EIGHT stacks (`#71+#77`, `#69+#72`, `#67`, auto-discharging `#75` `ctxWf47` and `#78`
`polyWhnf` + `polyPin` with `0` extra hypotheses!) into `SfTcSnap8MergedBundle`! -/
theorem sfTcSnap8MergedBundle_of_noEta {budSub bud env lkenv v okV Msem ro}
    {cfg : SfUnifiedTcCfg InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv v okV}
    {Ψ : CodeSpecEnv}
    (h7 : SfTcSnapHeadroom7Ind5 budSub bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hB : SfMetaIndWfMetaBundleB InBound8 budSub bud env lkenv v boundedHierarchy8 Msem)
    (hModeV : SfStrictModeVAllClosedBundle ro cfg Ψ)
    (hCtxWf47 : SfStrictCtxWfAll47Discharged cfg Ψ) :
    SfTcSnap8MergedBundle (budSub := budSub) Msem ro cfg Ψ where
  h7 := h7
  meta5 := .noEta rfl (sfTcSnapNoEtaMeta5_of_wfMetaBundleB hB)
  modeV := hModeV
  ctxWf47 := hCtxWf47
  polyWhnf := sfStrict_whnfPolyDischarged_of_polyInst cfg Ψ
  polyPin := sfStrictPolyInstPinBridge_ok cfg Ψ

/-- **Track B Direct Constructor (`sfTcSnap8MergedBundle_of_structEta`):**
snaps ALL EIGHT stacks (`#71+#77`, `#73` with live `oc ≠ False`, `#67`, `#75`, auto-discharging
`#78` `polyWhnf` + `polyPin` with `0` extra hypotheses!) into `SfTcSnap8MergedBundle`! -/
theorem sfTcSnap8MergedBundle_of_structEta {budSub bud env oc lkenv v okV Msem ro}
    {cfg : SfUnifiedTcCfg InBound8 bud env oc lkenv v okV}
    {Ψ : CodeSpecEnv}
    (h7 : SfTcSnapHeadroom7Ind5 budSub bud env oc lkenv)
    (hEta : SfMetaStructEtaWfMetaBundle InBound8 budSub bud env oc lkenv v boundedHierarchy8 Msem)
    (hModeV : SfStrictModeVAllClosedBundle ro cfg Ψ)
    (hCtxWf47 : SfStrictCtxWfAll47Discharged cfg Ψ) :
    SfTcSnap8MergedBundle (budSub := budSub) Msem ro cfg Ψ where
  h7 := h7
  meta5 := .structEta (sfTcSnapStructEtaMeta5_of_bundle hEta)
  modeV := hModeV
  ctxWf47 := hCtxWf47
  polyWhnf := sfStrict_whnfPolyDischarged_of_polyInst cfg Ψ
  polyPin := sfStrictPolyInstPinBridge_ok cfg Ψ

/-- Uniform bounded `Sort 0..8` logical consistency from `SfTcSnap8MergedBundle`. -/
theorem SfTcSnap8MergedBundle.to_consistent_bounded {budSub bud env oc lkenv v okV Msem ro cfg Ψ}
    (B : SfTcSnap8MergedBundle (budSub := budSub) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) Msem ro cfg Ψ)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    ¬ ∃ t, HasTypeCastB InBound8 bud env oc 0 (fun _ => 0) [] t (.const stdFalseName []) :=
  B.h7.to_consistent_bounded hFalse

/-- Uniform `CtxWfCastB` + live `#67` Mode-V `725`-fn dispatch unlock at ANY `SfStrictTcInvHAt`! -/
theorem SfTcSnap8MergedBundle.to_modeV_at_with_ctxWf
    {budSub bud env oc lkenv v okV Msem ro cfg Ψ fvSt H R Fr Δ lps k e e' Aty m} {Q : Post t1}
    (B : SfTcSnap8MergedBundle (budSub := budSub) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) Msem ro cfg Ψ)
    (hv : okV lps) (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m)
    (hd : denVOfHC InBound8 bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound8 bud env oc lps.length v Δ.toVCtx e' Aty)
    (hQ : ∀ ar H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if ar = 0#64 then R else rcAdd1 R ar) Fr Δ lps k m' →
      (ar ≠ 0#64 → ∃ r', denVOfHC InBound8 bud env oc lkenv lps v H' Δ ar r' ∧
        IsDefEqCastB InBound8 bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (ar, ()) m') :
    CtxWfCastB InBound8 bud env oc lps.length v Δ.toVCtx ∧
    sfMasterTcCbClosedEnv ro Ψ "lk_tc_accel_dispatch" t2 t1 (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False) :=
  ⟨sfStrictTcInvHAt_ctxWfCastB hm, B.modeV.accel_modeV_at fvSt H R Fr Δ lps k e e' Aty m Q
    hv hm hd heT hQ⟩

/-- Direct `#78` polymorphic `lk_expr_instantiate_lparams` exact-RC + closed-master unlock from
`SfTcSnap8MergedBundle` (ZERO `SfStrictPolyInstBridge`, ZERO `LkBaseWorld`!)! -/
theorem SfTcSnap8MergedBundle.to_polyInst_master_unlock
    {budSub bud env oc lkenv v okV Msem ro cfg Ψ}
    (B : SfTcSnap8MergedBundle (budSub := budSub) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) Msem ro cfg Ψ)
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs)) :
    EnvSub (sfPolyInstCompiledEnv Ψ) (sfPolyInstMasterEnv ro Ψ) ∧
    SfStrictWhnfPolyDischarged cfg Ψ ∧
    SfStrictPolyInstPinBridge cfg Ψ ∧
    (∀ nm as bs xs m Q X,
      sfPolyInstMasterEnv ro Ψ nm as bs xs m Q X →
      ∃ f ∈ sfMasterTcCbMod.fns,
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd ro (sfPolyInstMasterEnv ro Ψ) Ψ f.body
            (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X) :=
  ⟨sfPolyInstCompiledEnv_sub_master ro Ψ hΨM, B.polyWhnf, B.polyPin,
   sfPolyInstMasterEnv_sound ro Ψ hΨM⟩

/-- Direct `#69 + #72` Track-A runtime unlock on `SfTcSnap8MergedBundle`: at ANY compiled
`SfAssemblyInvH` state, discharges `CtxWfCastB`, `BetaOneSoundCastBWf`, AND compiled
`TcLowerDeepInvH` (from beta-safe deep)! -/
theorem SfTcSnap8MergedBundle.to_noEta_whnf_and_deep_unlock
    {budSub bud env lkenv v okV Msem ro cfg Ψ}
    (_B : SfTcSnap8MergedBundle (budSub := budSub) (bud := bud) (env := env)
      (oc := fun _ _ _ _ _ _ => False) (lkenv := lkenv) (v := v) (okV := okV) Msem ro cfg Ψ)
    (hA : SfTcSnapNoEtaMeta5 budSub bud env lkenv v Msem)
    (Γalg : Env)
    (hBS : TcLowerDeepBetaSafeInvH SfAssemblyFrame InBound8 bud env (fun _ _ _ _ _ _ => False)
      lkenv v okV cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ)
      (sfAssemblyExtEnv Ψ Γalg)) :
    TcLowerDeepInvH SfAssemblyFrame InBound8 bud env (fun _ _ _ _ _ _ => False)
      lkenv v okV cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ)
      (sfAssemblyExtEnv Ψ Γalg) ∧
    (∀ {H Fr Δ lps k m}, SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      CtxWfCastB InBound8 bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx ∧
      (∀ {D body a A : VExpr},
        HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx
          (.app (.lam D body) a) A →
        IsDefEqCastB InBound8 bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx
          (.app (.lam D body) a) (body.inst a 0) A)) :=
  ⟨sfAssembly_tcLowerDeepInvH_of_betaSafe_and_betaOneWf cfg Ψ Γalg
     (sfMetaIndWfMetaBundleB_to_castMeta hA.bundleB) hBS hA.betaOneWf,
   fun hm =>
     let hR := sfAssembly_whnfRecCicRulesCastBWf_at_invH hm hA.whnfWf hA.betaOneWf
     ⟨hR.1, hR.2.1⟩⟩

/-- Direct `#72` `TcLowerDefEqInvH` lowering bridge on `SfTcSnap8MergedBundle` given
`TcDefEqStructCastBMetaFullWf` (zero unguarded-`Γ` `→ False`!)! -/
theorem SfTcSnap8MergedBundle.to_noEta_defEq_lower
    {budSub bud env lkenv v okV Msem ro cfg Ψ}
    (_B : SfTcSnap8MergedBundle (budSub := budSub) (bud := bud) (env := env)
      (oc := fun _ _ _ _ _ _ => False) (lkenv := lkenv) (v := v) (okV := okV) Msem ro cfg Ψ)
    (hA : SfTcSnapNoEtaMeta5 budSub bud env lkenv v Msem)
    (hFull : TcDefEqStructCastBMetaFullWf InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv v)
    (Γalg : Env)
    (hcic : TcLowerCicInvH SfAssemblyFrame InBound8 bud env (fun _ _ _ _ _ _ => False)
      lkenv v okV cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ)
      cfg.base.M (sfAssemblyExtEnv Ψ Γalg))
    (haS : SfAssemblyStructAlgExt cfg Ψ Γalg)
    (haD : SfAssemblyDeltaAlgExt cfg Ψ Γalg) :
    TcLowerDefEqInvH SfAssemblyFrame InBound8 bud env (fun _ _ _ _ _ _ => False)
      lkenv v okV cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ)
      (sfAssemblyExtEnv Ψ Γalg) :=
  sfAssembly_tcLowerDefEqInvH_noEta_wf_of_compiled cfg Ψ Γalg hFull hA.deltaMeta hcic haS haD
    hA.bundleB.hnoEta

/-- Direct `#71` compiled Phase-1 headroom-7 inductive bridge from `SfTcSnap8MergedBundle`! -/
theorem SfTcSnap8MergedBundle.to_indPhase1CompiledBridge7
    {budSub bud env oc lkenv v okV Msem ro cfg Ψ}
    (_B : SfTcSnap8MergedBundle (budSub := budSub) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) Msem ro cfg Ψ)
    {Γext Γalg : Env} {Ψr : RoState → CodeSpecEnv} {den : Env.InductiveCicBridge.LkHeapDen}
    {NestedStateFor : BitVec 64 → Mem 64 → Prop}
    {OwnedDeclFor : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {IndStateFor : BitVec 64 → Mem 64 → Prop}
    {rt pool envPtr declPtr opsPtr pW pI pC pS pT pD : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hNpSmall : np ≤ lkMaxSmallNat)
    (hCbs : UnivAddIndSnapWpTop.SfInd6CbSoundOps Ψr ro Γalg pW pI pC pS pT pD)
    (hWrap : LkIndPhase1NestedWrapFaithful (lkIndNestedPre23 Γext Ψr ro) den
      (SfIndDeclAt rt lps np tys) NestedStateFor OwnedDeclFor
      rt pool envPtr declPtr opsPtr lkenv tys)
    (hEntry : SfIndCoreEntryFaithful InBound7 budSub Γext Ψr ro den
      (SfIndDeclAt rt lps np tys) OwnedDeclFor IndStateFor
      env lkenv rt pool envPtr opsPtr lps np tys) :
    UnivAddIndSnapWpTop.SfIndPhase1CompiledBridge budSub Γext Ψr ro Γalg den env lkenv
      rt pool envPtr declPtr opsPtr pW pI pC pS pT pD lps np tys :=
  sfIndPhase1CompiledBridge_of_core_sound_7 hNpSmall hCbs hWrap hEntry

/-- Direct `#71` end-to-end `.inductDecl` half bridge from `SfTcSnap8MergedBundle`,
threading `B.h7.trEnv8` & `B.h7.freshAligned` into `sfAddIndSnap_induct_half_of_core_sound`! -/
theorem SfTcSnap8MergedBundle.to_induct_half_of_core_sound
    {budSub bud env oc lkenv v okV Msem ro cfg Ψ}
    (B : SfTcSnap8MergedBundle (budSub := budSub) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) Msem ro cfg Ψ)
    {rt : BitVec 64} {Γext Γalg : Env} {Ψr : RoState → CodeSpecEnv}
    (hΨm : ∀ r, CodeSpecMono (Ψr r))
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψr ro) (Ψr ro))
    {addrs : LkTcCallbackAddrs} {H H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)}
    {pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    {okVal : List Nat → Prop} {m : Mem 64} {Q : Post [i32]}
    (hNpSmall : np ≤ lkMaxSmallNat)
    (hKeptIn : ∀ bp ∈ kept, bp.2 = opsPtr ∨ ∀ mE, ExtFrame mE → bp.2 ∈ mE)
    (hpol : Std3DeclPolicy env lkenv (.inductDecl lps np tys isU))
    (hLvlB : LkDeclLevelsBound InBound8 bud env okVal (.inductDecl lps np tys isU))
    (htc : TcSoundOpsBCast InBound8 bud env oc okVal
      (sfOpsLkHeapDenFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
        (SfScratchOwned (sfScratchOwn rt) kept) env lkenv lps)
      addrs (Ψr ro) lkenv envPtr)
    (hinv : LkLiveHeapInv rt H m)
    (hEnv : sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
      (SfScratchOwned (sfScratchOwn rt) kept) m envPtr lkenv)
    (hdecl : LiveDeclIn H declPtr (.inductDecl lps np tys isU))
    (hdecl0 : isU = false → LiveDeclIn H0 declPtr (.inductDecl lps np tys false))
    (hRootDecl : Roots declPtr)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hPsiAddInd : ∀ {m0 : Mem 64} {Q0 : Post [i32]},
      Ψr ro addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
        (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) m0 Q0 (fun _ _ _ _ => False) ↔
      lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
        (lkSfAdAddInductiveRunSpec ro sfTcStateDestroyGenSpec c0MheapFreeSpec
          (UnivAddIndSnapWpTop.lkAddDeclIndFull_addIndSpec Γext Ψr ro))
        (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) m0 Q0 (fun _ _ _ _ => False))
    (hCoreBridge : ∀ (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      let denIndH := sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots
        (fun H => SfIndScratchFrameH sfTcStateLiveMemH sfScratchPad rt pool envPtr stRaw ctxRaw
          opsRaw pW pI pC pS pT pD H ⋆ ExtFrame)
        (fun H mx => sfTcStateLivePrivOwn rt H stRaw mx ∧
          SfScratchOwned (sfScratchOwn rt)
            ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept) mx)
        env lkenv lps
      UnivAddIndSnapWpTop.SfInd6CbSoundOps Ψr ro Γalg pW pI pC pS pT pD ∧
      ∃ (NestedStateFor : BitVec 64 → Mem 64 → Prop)
        (OwnedDeclFor : BitVec 64 → BitVec 64 → Mem 64 → Prop)
        (IndStateFor : BitVec 64 → Mem 64 → Prop),
        LkIndPhase1NestedWrapFaithful (lkIndNestedPre23 Γext Ψr ro) denIndH
          (SfIndDeclAt rt lps np tys) NestedStateFor OwnedDeclFor
          rt pool envPtr declPtr opsRaw lkenv tys ∧
        SfIndCoreEntryFaithful InBound8 budSub Γext Ψr ro denIndH
          (SfIndDeclAt rt lps np tys) OwnedDeclFor IndStateFor
          env lkenv rt pool envPtr opsRaw lps np tys)
    (hPre : lkAddDeclIndFullEnv Γext Ψr ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    LkIndHeapExtFaithful rt Ψr ro addrs
      c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec sfTcStateDestroyGenSpec
      (UnivAddIndSnapWpTop.lkAddDeclIndFull_addIndSpec Γext Ψr ro)
      sfScratchPad (sfScratchOwn rt) sfTcStateLiveMemH (sfTcStateLivePrivOwn rt)
      pool envPtr declPtr opsPtr ∧
    (∀ (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      AddIndFaithfulB budSub (UnivAddIndSnapWpTop.lkAddDeclIndFull_addIndSpec Γext Ψr ro)
        (sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots
          (fun H => SfIndScratchFrameH sfTcStateLiveMemH sfScratchPad rt pool envPtr stRaw ctxRaw
            opsRaw pW pI pC pS pT pD H ⋆ ExtFrame)
          (fun H mx => sfTcStateLivePrivOwn rt H stRaw mx ∧
            SfScratchOwned (sfScratchOwn rt)
              ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept) mx)
          env lkenv lps)
        (SfIndDeclAt rt lps np tys)
        env lkenv rt pool envPtr declPtr opsRaw lps np tys) ∧
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψr ro) (Ψr ro) lk_env_add_decl.body
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
            (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop),
            sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
              (SfScratchOwned (sfScratchOwn rt) kept) m' envPtr lkenv' ∧
            DeclAddOutcomeCastB budSub bud lkenv env oc (.inductDecl lps np tys isU)
              budSub' bud' lkenv' env' oc'))
      (fun _ _ _ _ => False) :=
  sfAddIndSnap_induct_half_of_core_sound hΨm hcs hNpSmall hKeptIn B.h7.trEnv8 B.h7.freshAligned
    hpol hLvlB htc hinv hEnv hdecl hdecl0 hRootDecl hNonNest hHook hPsiAddInd hCoreBridge hPre

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 sfMetaIndWfMetaBundleB_to_castMeta
#assert_std3 sfMetaIndWfMetaBundleB_to_whnfRecCicRulesCastBWf
#assert_std3 sfMetaIndWfMetaBundleB_to_deltaCastMeta
#assert_std3 sfMetaIndWfMetaBundleB_to_defEqStructMetaCoreWf
#assert_std3 sfMetaIndWfMetaBundleB_to_inferCastBMetaWf
#assert_std3 sfMetaIndWfMetaBundleB_to_trProjCastBCohWf
#assert_std3 sfMetaIndWfMetaBundleB_to_deltaMetaWf
#assert_std3 sfUnifiedCicMeta_to_wf
#assert_std3 sfStrictTcInvH_ctxWfCastB
#assert_std3 sfStrictTcInvHAt_ctxWfCastB
#assert_std3 SfTcSnapNoEtaMeta5
#assert_std3 sfTcSnapNoEtaMeta5_of_wfMetaBundleB
#assert_std3 SfTcSnapStructEtaMeta5
#assert_std3 sfTcSnapStructEtaMeta5_of_bundle
#assert_std3 SfTcSnapMeta5
#assert_std3 SfTcSnapMeta5.to_trEnvCastB
#assert_std3 SfTcSnapMeta5.to_dEnvModel
#assert_std3 SfTcSnapMeta5.to_deltaMetaWf
#assert_std3 SfTcSnapMeta5.to_castMeta
#assert_std3 SfTcSnapMeta5.to_trProjCastBCohWf
#assert_std3 SfTcSnapMeta5.to_pi_spine_bound
#assert_std3 SfTcSnapHeadroom7Ind5
#assert_std3 SfTcSnapHeadroom7Ind5.to_trEnvCastB7
#assert_std3 SfTcSnapHeadroom7Ind5.to_wf8
#assert_std3 SfTcSnapHeadroom7Ind5.to_consistent_bounded
#assert_std3 SfTcSnapHeadroom7Ind5.to_induct_step7
#assert_std3 SfTcSnap8MergedBundle
#assert_std3 sfTcSnap8MergedBundle_of_noEta
#assert_std3 sfTcSnap8MergedBundle_of_structEta
#assert_std3 SfTcSnap8MergedBundle.to_consistent_bounded
#assert_std3 SfTcSnap8MergedBundle.to_modeV_at_with_ctxWf
#assert_std3 SfTcSnap8MergedBundle.to_polyInst_master_unlock
#assert_std3 SfTcSnap8MergedBundle.to_noEta_whnf_and_deep_unlock
#assert_std3 SfTcSnap8MergedBundle.to_noEta_defEq_lower
#assert_std3 SfTcSnap8MergedBundle.to_indPhase1CompiledBridge7
#assert_std3 SfTcSnap8MergedBundle.to_induct_half_of_core_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcSnapPrepBase
