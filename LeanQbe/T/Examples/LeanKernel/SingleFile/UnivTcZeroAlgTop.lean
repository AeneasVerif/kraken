/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgWhnf
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgDefEq
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpCic
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDefEq
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRec
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E4 Master Unified Zero-Algebraic + Meta1 + Meta2 TypeChecker Capstone (`UnivTcZeroAlgTop`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) capstone wiring ALL SIX merged tracks
(`SF-E1` + `AlgNatRec` + `AlgExpr` + `AlgLctx` + `Meta1` + `Meta2`) into ONE unified zero-shadowing
`102 + 614`-unique-fn execution environment `sfFullTcEnv Ψ Γrem`:

1. **Zero-`BetaOneSoundCastB` Meta Package & `TcLowerDeepBetaSafeInvH` (Audit Fact 5!):**
   - `SfZeroAlgBetaSafeMeta` (ZERO `DefEqsLamInvCastB`, ZERO `BetaOneSoundCastB`, ZERO
     `PiDomTransferCastB`!), discharging `TcCastMeta`, `TcDeltaCastMeta`,
     `WhnfRecCicRulesCastBLinked`, verbatim `WhnfRecCicRulesCastB`, AND
   - `sfZeroAlg_tcLowerDeepBetaSafeInvH_of_compiled` (ALL 21/21 fields of `TcLowerDeepBetaSafeInvH`
     on `SfAssemblyInvH` + `sfFullTcExtEnv Ψ Γrem`, valid at full `Sort 0..8` WITH `Nat.rec.{8}`
     and `Eq.rec.{8,0}`!).
2. **Full Meta1 + Meta2 Discharge Package (`SfZeroAlgMetaInput`):**
   - Discharges ALL 6 meta structures (`SfUnifiedCicMeta`, `TcDeltaCastMeta`,
     `TcDefEqStructCastBMetaCore`, `TcDefEqStructCastBMeta` with **`pi_spine_bound` via
     `DepthModel`**, `WhnfRecCicRulesCastBLinked` / verbatim `WhnfRecCicRulesCastB`, AND
     `BetaOneSoundCastB` via `lam_inv` + `PiDomTransferCastB` with **0 `PiDomEqCastB`**!) directly
     from `WFStd3CastB` + `TrEnvCastB` + `DEnvModel` + `LkEnvRecWf` + minimal non-vacuous
     residuals!
3. **Master Soundness & `TcSoundOpsBCast` Capstones on `sfFullTcEnv Ψ Γrem`:**
   - `SfZeroAlgRemBoundary` & `sfZeroAlg_waveEBundle_of_meta`,
   - `sfZeroAlg_lkTcFullWithLive_sound` & `sfZeroAlg_lkTcFullWithLive_top_sound` (all 6 compiled
     entry points: `whnf`, `infer`, `isDefEq`, `check`, `ensureSort`, `isProp`),
   - `sfZeroAlg_tcSoundOpsBCast_of_compiled`, `sfZeroAlg_addDeclStep_castB_sound_of_compiled`,
     and `sfZeroAlg_fullStack_modeV_bounded8`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgTop

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec (LkHeapMap)
open LeanQbe.T.Examples.LeanKernel.Core.Spec (LkName)
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelSound
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl (lk_env_add_decl)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert hiding envOr
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy (lkTrSpecGateB8)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec (lkAccelHooksMem lkCpp0TryReduceAccelGatedSpec)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled (envOr)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  (LiveFootprint BorrowStepH FreshOwnedH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (rcAdd1 rcFull rcSupp)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase (lkExprNoLetProj)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpDefs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeepWhnf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgWhnf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgDefEq
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcZeroAlgTop leaked arch imports: {arch.toList}"

public section

/-! ## 1. Zero-`BetaOneSoundCastB` Meta Package & `TcLowerDeepBetaSafeInvH` (Audit Fact 5!) -/

/-- **Zero-`BetaOneSoundCastB` / Zero-`DefEqsLamInvCastB` Meta Package (`SfZeroAlgBetaSafeMeta`,
Audit Fact 5!):**
Valid even at finite `Sort 0..8` WITH large-eliminating inductives (`Nat.rec.{8}`, `Eq.rec.{8,0}`),
discharging `TcCastMeta`, `TcDeltaCastMeta`, `WhnfRecCicRulesCastBLinked`, verbatim
`WhnfRecCicRulesCastB`, AND `TcLowerDeepBetaSafeInvH` (`21/21` fields, **0 `BetaOneSoundCastB`**!)
directly from `TrEnvCastB` + `LkEnvRecWf` + `NatOpsEnvSoundCastB` + `WhnfRecSpineMetaCastB`! -/
structure SfZeroAlgBetaSafeMeta (InBound : Nat → Prop) (budSub bud : VBudget)
    (env : Spec.VEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (v : Nat → Nat) : Prop where
  hIB : InBoundWf InBound
  htrEnv : TrEnvCastB InBound budSub bud env oc lkenv
  hPi : DefEqsPiInvCastB InBound bud env oc
  hApp : DefEqsAppInvCastB InBound bud env oc
  hConst : DefEqsConstInvB bud env
  hSort : DefEqsSortInvCastB InBound bud env
  hnm : NoMultiFieldStruct lkenv
  hQSync : BudQuotSynced bud env
  hEtaBud : BudEtaSynced bud env
  hNatOps : NatOpsEnvSoundCastB InBound bud env oc
  hRecWf : LkEnvRecWf InBound bud env oc lkenv
  hProjAr : ProjArityOk env lkenv
  hSpine : WhnfRecSpineMetaCastB InBound bud env oc lkenv v
  hKLink : ∀ {ivVal : LkInductiveVal} {decl : VInductDecl} {df : VDefEq},
    lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal) →
    decl.numParams = ivVal.numParams → (∀ d ∈ decl.allDefEqs, env.defeqs d) →
    decl.kDefEq? = some df →
    ∃ it, decl.types = [it] ∧ it.name = lkNameToVName ivVal.toConstantVal.name
  hNoEtaEnv : ∀ {decl : VInductDecl} {df : VDefEq},
    (∀ d ∈ decl.allDefEqs, env.defeqs d) → decl.structEtaDefEq? = some df → False

theorem SfZeroAlgBetaSafeMeta.to_castMeta {InBound budSub bud env oc lkenv v}
    (M : SfZeroAlgBetaSafeMeta InBound budSub bud env oc lkenv v) :
    TcCastMeta InBound bud env oc lkenv :=
  ⟨M.hIB, tcEnvMetaCastB_of_wfStd3CastB_exact M.htrEnv.wf_cast M.hPi M.hApp M.hConst,
   M.htrEnv.wf_cast.curIdx_lt, fun h => isDefEqCastB_sort_inv M.hSort h⟩

theorem SfZeroAlgBetaSafeMeta.to_deltaMeta {InBound budSub bud env oc lkenv v}
    (M : SfZeroAlgBetaSafeMeta InBound budSub bud env oc lkenv v) :
    TcDeltaCastMeta InBound bud env oc lkenv :=
  tcDeltaCastMeta_of_noMultiFieldStruct_exact M.hIB M.htrEnv.wf_cast M.hPi M.hApp M.hConst M.hSort
    M.hnm

theorem SfZeroAlgBetaSafeMeta.to_whnfRecLinked {InBound budSub bud env oc lkenv v}
    (M : SfZeroAlgBetaSafeMeta InBound budSub bud env oc lkenv v) :
    WhnfRecCicRulesCastBLinked InBound bud env oc lkenv v :=
  whnfRecCicRulesCastBLinked_of_wfStd3CastB M.hIB M.htrEnv M.to_castMeta M.hApp M.hConst M.hQSync
    M.hEtaBud M.hNatOps M.hRecWf M.hProjAr M.hSpine

theorem SfZeroAlgBetaSafeMeta.to_whnfRec {InBound budSub bud env oc lkenv v}
    (M : SfZeroAlgBetaSafeMeta InBound budSub bud env oc lkenv v) :
    WhnfRecCicRulesCastB InBound bud env oc lkenv v :=
  whnfRecCicRulesCastB_of_linked M.to_whnfRecLinked M.hKLink M.hNoEtaEnv

/-- **Zero-`BetaOneSoundCastB` Assembly of ALL `21/21` `TcLowerDeepBetaSafeInvH` Fields**
directly on `SfAssemblyInvH` + zero-shadowing `sfFullTcExtEnv Ψ Γrem` (`0` `BetaOneSoundCastB`,
valid at FULL `Sort 0..8` with `Nat.rec.{8}` & `Eq.rec.{8,0}`!)! -/
theorem sfZeroAlg_tcLowerDeepBetaSafeInvH_of_compiled {InBound budSub bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γrem : Env)
    (M : SfZeroAlgBetaSafeMeta InBound budSub bud env oc lkenv v)
    (hcic : TcLowerCicInvH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ) cfg.base.M
      (sfFullTcExtEnv Ψ Γrem))
    (haW : SfAssemblyWhnfAlgExt cfg Ψ (envOr (sfAlgAllCompiledEnv Ψ) Γrem))
    (hInfPart : TcLowerDeepInferCastBPartH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ)
      (sfFullTcExtEnv Ψ Γrem)) :
    TcLowerDeepBetaSafeInvH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ)
      (sfFullTcExtEnv Ψ Γrem) :=
  tcLowerDeepBetaSafeInvH_of_infer_and_whnfCastB hInfPart M.to_castMeta M.to_whnfRec
    (sfAssembly_whnfLowerExtH_of_compiled cfg Ψ (envOr (sfAlgAllCompiledEnv Ψ) Γrem) hcic haW)

/-! ## 2. Full Unified Meta1 + Meta2 Discharge Package (`SfZeroAlgMetaInput`) -/

/-- **Unified Meta1 + Meta2 Input Package (`SfZeroAlgMetaInput`):**
Directly from `TrEnvCastB` + `DEnvModel` (`DepthModel`!) + `LkEnvRecWf` + minimal non-vacuous
residuals (at `oc := fun _ _ _ _ _ _ => False`), simultaneously discharges **ALL 6** meta contracts
of `SfAssemblyWaveEBundle` (`SfUnifiedCicMeta`, `TcDeltaCastMeta`, `TcDefEqStructCastBMetaCore`,
`TcDefEqStructCastBMeta` with **`pi_spine_bound` via `DepthModel`**, `WhnfRecCicRulesCastB`, AND
`BetaOneSoundCastB` with **0 `PiDomEqCastB`**)! -/
structure SfZeroAlgMetaInput (InBound : Nat → Prop) (budSub bud : VBudget)
    (env : Spec.VEnv) (lkenv : LkEnv) (v : Nat → Nat)
    (Hsem : SemHierarchy InBound) (Msem : VName → List Nat → Hsem.Val) : Prop where
  base : SfZeroAlgBetaSafeMeta InBound budSub bud env (fun _ _ _ _ _ _ => False) lkenv v
  hLam : DefEqsLamInvCastB InBound bud env (fun _ _ _ _ _ _ => False)
  hDefnBud : DefnConstImpliesDefEqB bud env
  hTrEnv' : TrEnv' lkenv env
  hSafe : ∀ nm dv, lkenv.findDefn? nm = some dv → dv.safety = .safeDef
  hLit : StdLitPreludeOk bud env
  hSuccArg : ∀ {U v0 Γ a A},
    HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ (.app vNatSucc a) A →
    HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ a (.const vNameNat [])
  hNoLP : ∀ nm dv, lkenv.find? nm = some (.defnInfo dv) → lkExprNoLetProj dv.value
  hnoEta : ∀ nm iv, lkenv.find? nm = some (.inductInfo iv) → iv.hasEta = false
  hDModel : DEnvModel Hsem bud env Msem
  h13 : CastBTypeTo13 InBound bud env (fun _ _ _ _ _ _ => False) v
  hUninh : StrengthenLcUninh InBound bud env (fun _ _ _ _ _ _ => False) lkenv v

theorem SfZeroAlgMetaInput.to_cicMeta {InBound budSub bud env lkenv v Hsem Msem}
    (I : SfZeroAlgMetaInput InBound budSub bud env lkenv v Hsem Msem) :
    SfUnifiedCicMeta InBound bud env (fun _ _ _ _ _ _ => False) lkenv :=
  sfUnifiedCicMeta_of_wfStd3CastB_exact I.base.hIB I.base.htrEnv I.base.hPi I.base.hApp
    I.base.hConst I.base.hSort I.hLam I.hDefnBud I.hTrEnv' I.hSafe I.hLit I.hSuccArg I.hNoLP

theorem SfZeroAlgMetaInput.to_deltaMeta {InBound budSub bud env lkenv v Hsem Msem}
    (I : SfZeroAlgMetaInput InBound budSub bud env lkenv v Hsem Msem) :
    TcDeltaCastMeta InBound bud env (fun _ _ _ _ _ _ => False) lkenv :=
  I.base.to_deltaMeta

theorem SfZeroAlgMetaInput.to_structMetaCore {InBound budSub bud env lkenv v Hsem Msem}
    (I : SfZeroAlgMetaInput InBound budSub bud env lkenv v Hsem Msem) :
    TcDefEqStructCastBMetaCore InBound bud env (fun _ _ _ _ _ _ => False) lkenv v :=
  tcDefEqStructCastBMetaCore_of_noEta_exact I.base.hIB I.base.htrEnv.wf_cast I.base.hPi I.base.hApp
    I.base.hConst I.base.hSort I.hLam I.base.hnm I.hnoEta

theorem SfZeroAlgMetaInput.to_structMeta {InBound budSub bud env lkenv v Hsem Msem}
    (I : SfZeroAlgMetaInput InBound budSub bud env lkenv v Hsem Msem) :
    TcDefEqStructCastBMeta InBound bud env (fun _ _ _ _ _ _ => False) lkenv v :=
  tcDefEqStructCastBMeta_of_dEnvModel Hsem I.to_structMetaCore I.hDModel I.base.hnm I.h13 I.hUninh

theorem SfZeroAlgMetaInput.to_whnfRec {InBound budSub bud env lkenv v Hsem Msem}
    (I : SfZeroAlgMetaInput InBound budSub bud env lkenv v Hsem Msem) :
    WhnfRecCicRulesCastB InBound bud env (fun _ _ _ _ _ _ => False) lkenv v :=
  I.base.to_whnfRec

theorem SfZeroAlgMetaInput.to_betaOne {InBound budSub bud env lkenv v Hsem Msem}
    (I : SfZeroAlgMetaInput InBound budSub bud env lkenv v Hsem Msem) :
    BetaOneSoundCastB InBound bud env (fun _ _ _ _ _ _ => False) v :=
  betaOneSoundCastB_of_lamInv_piDomTransfer I.base.htrEnv.wf_cast.closed I.base.hApp
    (@I.base.htrEnv.wf_cast.curIdx_lt)
    (fun hT => isDefEqCastB_lam_inv I.base.htrEnv.wf_cast.closed I.hLam
      (@I.base.htrEnv.wf_cast.curIdx_lt) hT)
    I.base.hSpine.pi_dom_transfer

/-! ## 3. Minimal Residual External Boundary & `SfAssemblyWaveEBundle` Construction -/

/-- **Minimal Residual External Boundary (`SfZeroAlgRemExt`):**
Runs over zero-shadowing `sfFullTcExtEnv Ψ Γrem` (`sfAssemblyExtEnv Ψ (envOr (sfAlgAllCompiledEnv
Ψ) Γrem)`), where ALL `23/23` merged real-C0 algebraic externs (`7` `AlgNatRec` + `11` `AlgExpr` +
`5` `AlgLctx`) are already compiled inside `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!), leaving only
the minimal residual `Γrem` externs (primarily `lk_level_is_equivalent` + `lk_tc_level_list_equiv`,
plus `SF-E1`'s fixed-`Fr` `SfAssemblyInvH` adapter boundaries)! -/
structure SfZeroAlgRemExt {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γrem : Env) : Prop
    where
  hrc : SfAssemblyCicRcBoundary cfg Ψ (envOr (sfAlgAllCompiledEnv Ψ) Γrem)
  haW : SfAssemblyWhnfAlgExt cfg Ψ (envOr (sfAlgAllCompiledEnv Ψ) Γrem)
  hInfPart : TcLowerDeepInferCastBPartH SfAssemblyFrame InBound bud env oc lkenv v okV
    cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ)
    (sfFullTcExtEnv Ψ Γrem)
  haS : SfAssemblyStructAlgExt cfg Ψ (envOr (sfAlgAllCompiledEnv Ψ) Γrem)
  haD : SfAssemblyDeltaAlgExt cfg Ψ (envOr (sfAlgAllCompiledEnv Ψ) Γrem)

/-- **Wave-E4 Master `SfAssemblyWaveEBundle` Construction (`sfZeroAlg_waveEBundle_of_meta`):**
Collapses ALL 6 meta fields of `SfAssemblyWaveEBundle` onto `SfZeroAlgMetaInput` (Meta1 + Meta2 +
`DepthModel`) and runs on zero-shadowing `sfFullTcExtEnv Ψ Γrem`! -/
theorem sfZeroAlg_waveEBundle_of_meta {InBound budSub bud env lkenv v okV Hsem Msem}
    (cfg : SfUnifiedTcCfg InBound bud env (fun _ _ _ _ _ _ => False) lkenv v okV)
    (Ψ : CodeSpecEnv) (Γrem : Env)
    (I : SfZeroAlgMetaInput InBound budSub bud env lkenv v Hsem Msem)
    (R : SfZeroAlgRemExt cfg Ψ Γrem) :
    SfAssemblyWaveEBundle cfg Ψ (envOr (sfAlgAllCompiledEnv Ψ) Γrem) where
  hMeta := I.to_cicMeta
  hr := I.to_whnfRec
  hbeta := I.to_betaOne
  hrc := R.hrc
  haW := R.haW
  hInfPart := R.hInfPart
  hmS := I.to_structMeta
  hdm := I.to_deltaMeta
  haS := R.haS
  haD := R.haD
  hnoEta := I.hnoEta

/-! ## 4. Master `102 + 614`-Unique-Fn Soundness & `TcSoundOpsBCast` Capstones -/

/-- **Wave-E4 Master TypeChecker Soundness (`sfZeroAlg_lkTcFullWithLive_sound`):**
Proves ALL 6 top-level compiled TypeChecker entry points (`lk_tc_whnf`, `lk_tc_infer`,
`lk_tc_is_def_eq`, `lk_tc_check`, `lk_tc_ensure_sort_core`, `lk_tc_is_prop`) inside zero-shadowing
**`sfFullTcEnv Ψ Γrem`** (`102` cyclic `lkTcFullRecMod` + `1,214`-entry / `614`-unique closed
`sfFullCompiledTcEnv Ψ` covering ALL `23/23` merged algebraic externs + minimal residual `Γrem`)
directly from `SfZeroAlgMetaInput` (`WFStd3CastB` + `TrEnvCastB` + `DEnvModel` + `LkEnvRecWf`) +
`SfZeroAlgRemExt`! -/
theorem sfZeroAlg_lkTcFullWithLive_sound {ro : RoState} {InBound budSub bud env lkenv v okV
    Hsem Msem}
    {cfg : SfUnifiedTcCfg InBound bud env (fun _ _ _ _ _ _ => False) lkenv v okV}
    {Ψ : CodeSpecEnv} {Γrem : Env}
    (I : SfZeroAlgMetaInput InBound budSub bud env lkenv v Hsem Msem)
    (R : SfZeroAlgRemExt cfg Ψ Γrem) :
    (∀ {H S Fr k Δ lps e e' A m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e →
      denVOfHC InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v H Δ e e' →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e' A →
      Func.wpRoInd ro (sfFullTcEnv Ψ Γrem) Ψ lk_tc_whnf.body (cfg.base.tc, e, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            ∃ r', denVOfHC InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v H' Δ r r' ∧
              IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False)
                lps.length v Δ.toVCtx e' r' A)) X) ∧
    (∀ {H S Fr k Δ lps e eE m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → LiveExprIn H e eE → UnivTcFullCicBase.lkExprLC eE →
      TcInferPreCastB InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ true eE →
      Func.wpRoInd ro (sfFullTcEnv Ψ Γrem) Ψ lk_tc_infer.body (cfg.base.tc, e, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            TcInferPostCastB InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v H' Δ eE r)) X) ∧
    (∀ {H S Fr k Δ lps t s tE sE t' s' A m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S t → S s → LiveExprIn H t tE → LiveExprIn H s sE →
      UnivTcFullCicBase.lkExprLC tE → UnivTcFullCicBase.lkExprLC sE →
      TrExprCohSub InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ tE →
      TrExprCohSub InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ sE →
      TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
      TcDefEqPairCastB InBound bud env (fun _ _ _ _ _ _ => False) lps v Δ tE sE t' s' A →
      Func.wpRoInd ro (sfFullTcEnv Ψ Γrem) Ψ lk_tc_is_def_eq.body (cfg.base.tc, t, s, ()) m
        (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (res = 1#32 → IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False)
            lps.length v Δ.toVCtx t' s' A)) X) ∧
    (∀ {H S Fr k Δ lpsOld lps e lp eE m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lpsOld k m →
      LiveFootprint H S → S e → LiveExprIn H e eE → LiveLpsIn H lp lps →
      lps = lpsOld → LkExprLevelsBound InBound bud env lps v eE →
      Func.wpRoInd ro (sfFullTcEnv Ψ Γrem) Ψ lk_tc_check.body (cfg.base.tc, e, lp, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lpsOld k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            TcInferPostCastB InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v H' Δ eE r)) X) ∧
    (∀ {H S Fr k Δ lps e s x' e' w m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → (s = 0#64 ∨ S s) →
      denVOfHC InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v H Δ e e' →
      InBound (w.eval v) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx x' e' →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e' (.sort w) →
      Func.wpRoInd ro (sfFullTcEnv Ψ Γrem) Ψ lk_tc_ensure_sort_core.body (cfg.base.tc, e, s, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
              lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
              HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False)
                lps.length v Δ.toVCtx x' (.sort u'))) X) ∧
    (∀ {H S Fr k Δ lps e eE m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → LiveExprIn H e eE → UnivTcFullCicBase.lkExprLC eE →
      (TcInferPreCastB InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ true eE ∨
        ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
      Func.wpRoInd ro (sfFullTcEnv Ψ Γrem) Ψ lk_tc_is_prop.body (cfg.base.tc, e, ()) m
        (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (res = 1#32 →
            (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
            ∃ e', TrExprS env lkenv lps Δ eE e' ∧
              HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False)
                lps.length v Δ.toVCtx e' (.sort .zero))) X) :=
  sfUnified_lkTcFullWithLive_sound (sfZeroAlg_waveEBundle_of_meta cfg Ψ Γrem I R)

/-- Unbounded (`InBound := fun _ => True`) specialization of `sfZeroAlg_lkTcFullWithLive_sound`! -/
theorem sfZeroAlg_lkTcFullWithLive_top_sound {ro : RoState} {budSub bud env lkenv v okV Hsem Msem}
    {cfg : SfUnifiedTcCfg (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lkenv v okV}
    {Ψ : CodeSpecEnv} {Γrem : Env}
    (I : SfZeroAlgMetaInput (fun _ => True) budSub bud env lkenv v Hsem Msem)
    (R : SfZeroAlgRemExt cfg Ψ Γrem) :
    (∀ {H S Fr k Δ lps e e' A m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e →
      denVOfHC (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lkenv lps v H Δ e e' →
      HasTypeCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e' A →
      Func.wpRoInd ro (sfFullTcEnv Ψ Γrem) Ψ lk_tc_whnf.body (cfg.base.tc, e, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            ∃ r',
              denVOfHC (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lkenv lps v H' Δ r r' ∧
              IsDefEqCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False)
                lps.length v Δ.toVCtx e' r' A)) X) ∧
    (∀ {H S Fr k Δ lps e eE m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → LiveExprIn H e eE → UnivTcFullCicBase.lkExprLC eE →
      TcInferPreCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ true eE →
      Func.wpRoInd ro (sfFullTcEnv Ψ Γrem) Ψ lk_tc_infer.body (cfg.base.tc, e, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            TcInferPostCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False)
              lkenv lps v H' Δ eE r)) X) ∧
    (∀ {H S Fr k Δ lps t s tE sE t' s' A m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S t → S s → LiveExprIn H t tE → LiveExprIn H s sE →
      UnivTcFullCicBase.lkExprLC tE → UnivTcFullCicBase.lkExprLC sE →
      TrExprCohSub (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ tE →
      TrExprCohSub (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ sE →
      TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
      TcDefEqPairCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lps v Δ tE sE t' s' A →
      Func.wpRoInd ro (sfFullTcEnv Ψ Γrem) Ψ lk_tc_is_def_eq.body (cfg.base.tc, t, s, ()) m
        (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (res = 1#32 → IsDefEqCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False)
            lps.length v Δ.toVCtx t' s' A)) X) ∧
    (∀ {H S Fr k Δ lpsOld lps e lp eE m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lpsOld k m →
      LiveFootprint H S → S e → LiveExprIn H e eE → LiveLpsIn H lp lps →
      lps = lpsOld → LkExprLevelsBound (fun _ => True) bud env lps v eE →
      Func.wpRoInd ro (sfFullTcEnv Ψ Γrem) Ψ lk_tc_check.body (cfg.base.tc, e, lp, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lpsOld k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            TcInferPostCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False)
              lkenv lps v H' Δ eE r)) X) ∧
    (∀ {H S Fr k Δ lps e s x' e' w m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → (s = 0#64 ∨ S s) →
      denVOfHC (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lkenv lps v H Δ e e' →
      HasTypeCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx x' e' →
      HasTypeCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e'
        (.sort w) →
      Func.wpRoInd ro (sfFullTcEnv Ψ Γrem) Ψ lk_tc_ensure_sort_core.body (cfg.base.tc, e, s, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
              lkLevelToVLevel lps uE = some u' ∧
              HasTypeCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False)
                lps.length v Δ.toVCtx x' (.sort u'))) X) ∧
    (∀ {H S Fr k Δ lps e eE m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → LiveExprIn H e eE → UnivTcFullCicBase.lkExprLC eE →
      (TcInferPreCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ true eE ∨
        ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
      Func.wpRoInd ro (sfFullTcEnv Ψ Γrem) Ψ lk_tc_is_prop.body (cfg.base.tc, e, ()) m
        (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (res = 1#32 →
            (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
            ∃ e', TrExprS env lkenv lps Δ eE e' ∧
              HasTypeCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False)
                lps.length v Δ.toVCtx e' (.sort .zero))) X) :=
  sfUnified_lkTcFullWithLive_top_sound (sfZeroAlg_waveEBundle_of_meta cfg Ψ Γrem I R)

/-- **Wave-E4 Master `TcSoundOpsBCast` Theorem (`sfZeroAlg_tcSoundOpsBCast_of_compiled`):**
Directly discharges ALL 4 declaration-checker callbacks (`check_cast`, `ensure_sort_cast`,
`is_prop_cast`, `is_def_eq_cast`) of `TcSoundOpsBCast` from zero-shadowing `sfFullTcEnv Ψ Γrem` +
`SfZeroAlgMetaInput` (Meta1 + Meta2 + `DepthModel`) + `SfZeroAlgRemExt`! -/
theorem sfZeroAlg_tcSoundOpsBCast_of_compiled {InBound budSub bud env lkenv okVal ro Ψ Γrem den
    addrs envPtr rt pool st tc M Hsem Msem}
    (cfgOf : (v : Nat → Nat) →
      SfUnifiedTcCfg InBound bud env (fun _ _ _ _ _ _ => False) lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0))
    (hBase : ∀ v, (cfgOf v).base.rt = rt ∧ (cfgOf v).base.pool = pool ∧
      (cfgOf v).base.st = st ∧ (cfgOf v).base.tc = tc ∧ (cfgOf v).base.M = M)
    (hI : ∀ v, SfZeroAlgMetaInput InBound budSub bud env lkenv v Hsem Msem)
    (hR : ∀ v, SfZeroAlgRemExt (cfgOf v) Ψ Γrem)
    (hcb : SfAssemblyCallbackBridgeH SfAssemblyFrame InBound bud env (fun _ _ _ _ _ _ => False)
      okVal ro Ψ (envOr (sfAlgAllCompiledEnv Ψ) Γrem) den addrs lkenv envPtr tc
      (fun v => SfAssemblyInvH (cfgOf v) Ψ)) :
    TcSoundOpsBCast InBound bud env (fun _ _ _ _ _ _ => False) okVal den addrs Ψ lkenv envPtr :=
  sfUnified_tcSoundOpsBCast_of_compiled cfgOf hBase (hI (fun _ => 0)).base.to_castMeta
    (fun v => sfZeroAlg_waveEBundle_of_meta (cfgOf v) Ψ Γrem (hI v) (hR v)) hcb

/-- **Wave-E4 End-to-End `AddDecl` Step Soundness (`Sort 0..8`)**:
snaps `sfZeroAlg_tcSoundOpsBCast_of_compiled` directly into `addDeclStep_castB_sound`! -/
theorem sfZeroAlg_addDeclStep_castB_sound_of_compiled
    {budSub bud : VBudget} {Γext Γrem : Env} {Ψ : RoState → CodeSpecEnv}
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st tc envPtr declPtr opsPtr : BitVec 64} {M : Nat}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {decl : LkDecl} {lpsDecl : List LkName} {pinOn : Bool}
    {okVal : List Nat → Prop} {m : Mem 64} {Q : Post [i32]}
    {Hsem : SemHierarchy (fun k => k ≤ 8)} {Msem : VName → List Nat → Hsem.Val}
    (hal : EnvFreshAligned lkenv env) (hpol : Std3DeclPolicy env lkenv decl)
    (cfgOf : (v : Nat → Nat) →
      SfUnifiedTcCfg (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0))
    (hBase : ∀ v, (cfgOf v).base.rt = rt ∧ (cfgOf v).base.pool = pool ∧
      (cfgOf v).base.st = st ∧ (cfgOf v).base.tc = tc ∧ (cfgOf v).base.M = M)
    (hI : ∀ v, SfZeroAlgMetaInput (fun k => k ≤ 8) budSub bud env lkenv v Hsem Msem)
    (hR : ∀ v, SfZeroAlgRemExt (cfgOf v) (Ψ ro) Γrem)
    (hcb : SfAssemblyCallbackBridgeH SfAssemblyFrame (fun k => k ≤ 8) bud env
      (fun _ _ _ _ _ _ => False) okVal ro (Ψ ro) (envOr (sfAlgAllCompiledEnv (Ψ ro)) Γrem)
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
      addrs lkenv envPtr tc (fun v => SfAssemblyInvH (cfgOf v) (Ψ ro)))
    (hstepNoTc :
      TcSoundOpsBCast (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) okVal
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
  sfUnified_addDeclStep_castB_sound_of_compiled hΨm hcs (hI (fun _ => 0)).base.htrEnv hal hpol
    cfgOf hBase (hI (fun _ => 0)).base.to_castMeta
    (fun v => sfZeroAlg_waveEBundle_of_meta (cfgOf v) (Ψ ro) Γrem (hI v) (hR v))
    hcb hstepNoTc hDen hPre

/-- **Wave-E4 Full-Stack Capstone (`sfZeroAlg_fullStack_modeV_bounded8`):**
Jointly proves on ONE shared `sfFullCompiledTcEnv Ψ` (`1,214` entries / `614` unique fns) +
`SfZeroAlgMetaInput` + `SfZeroAlgRemExt`:
1. `sfFullCompiledTcEnv_sound` (`0` mocks, `0` externs, `0` exits, `0` `Env.override` shadowing),
2. `sfFullCompiledTcEnv_disjoint_fullRec` (`0` overlap with `102`-fn cyclic `lkTcFullRecMod`),
3. `sfAlgAllTargets_mem_lkSfFullMod` (`23/23` merged real-C0 algebraic targets `∈ lkSfFullMod.fns`),
4. `SfZeroAlgStructExt` (exact real-C0 `LkLctxScopeExtPosH H' S`), AND
5. End-to-end `TcSoundOpsBCast` (`sfZeroAlg_tcSoundOpsBCast_of_compiled`)! -/
theorem sfZeroAlg_fullStack_modeV_bounded8 {budSub bud env lkenv okVal ro Ψ Γrem den addrs
    envPtr rt pool st tc M Hsem Msem}
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs))
    (cfgOf : (v : Nat → Nat) →
      SfUnifiedTcCfg (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0))
    (hBase : ∀ v, (cfgOf v).base.rt = rt ∧ (cfgOf v).base.pool = pool ∧
      (cfgOf v).base.st = st ∧ (cfgOf v).base.tc = tc ∧ (cfgOf v).base.M = M)
    (hI : ∀ v, SfZeroAlgMetaInput (fun k => k ≤ 8) budSub bud env lkenv v Hsem Msem)
    (hR : ∀ v, SfZeroAlgRemExt (cfgOf v) Ψ Γrem)
    (hcb : SfAssemblyCallbackBridgeH SfAssemblyFrame (fun k => k ≤ 8) bud env
      (fun _ _ _ _ _ _ => False) okVal ro Ψ (envOr (sfAlgAllCompiledEnv Ψ) Γrem)
      den addrs lkenv envPtr tc (fun v => SfAssemblyInvH (cfgOf v) Ψ)) :
    (∀ nm as bs xs m Q X, sfFullCompiledTcEnv Ψ nm as bs xs m Q X →
      ∃ f ∈ sfFullCompiledTcMod.fns,
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd ro (sfFullCompiledTcEnv Ψ) Ψ f.body (has ▸ xs) m
          (fun r m' => Q (hrs ▸ r) m') X) ∧
    (∀ fn ∈ sfFullCompiledTcMod.fns, fn.name ∉ lkTcFullRecMod.fns.map Fn.name) ∧
    (∀ f ∈ sfAlgAll23TargetFns, f ∈ lkSfFullMod.fns) ∧
    (∀ v, SfZeroAlgStructExt (cfgOf v) Ψ) ∧
    TcSoundOpsBCast (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) okVal den addrs Ψ lkenv
      envPtr :=
  ⟨sfFullCompiledTcEnv_sound ro Ψ hΨM, sfFullCompiledTcEnv_disjoint_fullRec,
   sfAlgAllTargets_mem_lkSfFullMod, fun v => sfZeroAlg_structExt_of_fullEnv (cfgOf v) Ψ,
   sfZeroAlg_tcSoundOpsBCast_of_compiled cfgOf hBase hI hR hcb⟩

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 SfZeroAlgBetaSafeMeta
#assert_std3 SfZeroAlgBetaSafeMeta.to_castMeta
#assert_std3 SfZeroAlgBetaSafeMeta.to_deltaMeta
#assert_std3 SfZeroAlgBetaSafeMeta.to_whnfRecLinked
#assert_std3 SfZeroAlgBetaSafeMeta.to_whnfRec
#assert_std3 sfZeroAlg_tcLowerDeepBetaSafeInvH_of_compiled
#assert_std3 SfZeroAlgMetaInput
#assert_std3 SfZeroAlgMetaInput.to_cicMeta
#assert_std3 SfZeroAlgMetaInput.to_deltaMeta
#assert_std3 SfZeroAlgMetaInput.to_structMetaCore
#assert_std3 SfZeroAlgMetaInput.to_structMeta
#assert_std3 SfZeroAlgMetaInput.to_whnfRec
#assert_std3 SfZeroAlgMetaInput.to_betaOne
#assert_std3 SfZeroAlgRemExt
#assert_std3 sfZeroAlg_waveEBundle_of_meta
#assert_std3 sfZeroAlg_lkTcFullWithLive_sound
#assert_std3 sfZeroAlg_lkTcFullWithLive_top_sound
#assert_std3 sfZeroAlg_tcSoundOpsBCast_of_compiled
#assert_std3 sfZeroAlg_addDeclStep_castB_sound_of_compiled
#assert_std3 sfZeroAlg_fullStack_modeV_bounded8

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgTop
