/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpCic
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeepWhnf
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeep
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDefEq
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E Master Unified `438`-Fn TypeChecker Soundness & `TcSoundOpsBCast` Capstone
(`SingleFile/UnivTcFullAssemblyWpTop`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) Wave-E Worker `SF-E1` capstone snapping
ALL FIVE merged Wave-D TypeChecker tracks (`SF-D3`, `SF-D4a`, `SF-D4b`, `SF-D5a`, `SF-D5b`) +
`SF-4a` Live Mode-V directly into `SF-C2`'s `438`-fn (`102` cyclic `lkTcFullRecMod` + `336` LIVE
`LiveAccelWp`) mutual-induction engine and `TcSoundOpsBCast` / `addDeclStep_castB_sound` on ONE
common `SfAssemblyInvH` + `sfAssemblyExtEnv Ψ Γalg` (= `lkTcFullLiveExtEnv Ψ
(Env.or (sfAssemblyCoreCompiledEnv Ψ) Γalg)` definitionally!) — eliminating ALL 9 Wave-B/C
intermediate bridge/edge-gap structures (`SfCastB13Bridge`, `Sf2a2MutCastEdgeAdapter`,
`SfC3CoreRcAllocBridge`, `Sf2b1ToSfC2Bridge`, `Sf2b2ToSfC2Bridge`, `SfDeepWaveBEdgeGaps`,
`Sf2cStructHToSfC2Bridge`, `Sf2dToSfC2Bridge`, `SfDefEqWaveBEdgeGaps`)!

1. **Unified Wave-E Assembly Bundles (`SfAssemblyWaveEBundle`, `SfAssemblyWaveETopBundle`)**:
   - Packs all 5 tracks on ONE common `SfUnifiedTcCfg` + `SfAssemblyInvH` + `sfAssemblyExtEnv`,
     isolating ONLY the candid minimal mathematical/uncompiled boundaries while discharging:
     - `804`-fn closed zero-mock `sfAssemblyCoreCompiledEnv_sound`
     - `66/66` `SF-D3` `SfUnifiedTcLowerCicBundle` + `SF-4a` Live Mode-V (`Sort 0..8`)
     - `36/54` `TcLowerCicInvH` fields directly from compiled C0
     - `41/58` `SF-D4b` Whnf/Nat/Recursor/Quot + `28/44` `SF-D4a` Infer/`instantiate1` fields
     - `39/56` `SF-D5a` structural `DefEq` + `13/15` `SF-D5b` delta/post-delta `DefEq` fields
     - `sfAssemblyInvH_expr_det` unconditionally discharging `LkTcCallbackBridgeH.invH_expr_det`!
2. **Unified `438`-Fn `Func.wpRoInd` Soundness (`sfUnified_lkTcFullWithLive_sound`)**:
   - `sfUnified_lkTcFullWithLive_{whnf,infer,isDefEq,check,ensureSort,isProp}_sound` + combined
     `sfUnified_lkTcFullWithLive_sound` & `sfUnified_lkTcFullWithLive_top_sound` + direct
     `SfUnifiedTcInvAt` (`SF-D3`) empty-frame entry point `sfUnified_check_of_sfUnifiedInvAt`!
3. **End-to-End `TcSoundOpsBCast` & `addDeclStep_castB_sound` (`Sort 0..8` & Unbounded)**:
   - `sfUnified_tcSoundOpsBCast_of_compiled` & `sfUnified_tcSoundOpsBCast_top_of_compiled`,
   - `sfUnified_addDeclStep_castB_sound_of_compiled` plugging directly into `SF-C2`'s
     `addDeclStep_castB_sound` on `SF-3a`'s `sfOpsLkHeapDenFramedWf`,
   - `sfUnified_fullStack_modeV_bounded8`: joint capstone theorem uniting `804`-fn closed core +
      `66/66` `SF-D3` + `SF-4a` Live Mode-V + `438`-fn TypeChecker + `TcSoundOpsBCast` at
      `Sort 0..8`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt (LkExtFramed lkExtFramed_empty)
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelSound
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl (lk_env_add_decl)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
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
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2 (ExtSub)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase hiding lkExprLC
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpMeta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpDefs (TcLowerDeepInferCastB)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (rcAdd1)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpLower
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeepWhnf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDefEq
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcFullAssemblyWpTop leaked arch imports: {arch.toList}"

local notation "t1" => ([i64] : List Ty)
local notation "t2" => ([i64, i64] : List Ty)
local notation "t3" => ([i64, i64, i64] : List Ty)

public section

/-! ## 1. Unified Wave-E Assembly Bundles & Closed `438 + 804`-Fn Environment -/

/-- Exact remainder environment pairing the `804`-fn closed compiled core
`sfAssemblyCoreCompiledEnv Ψ` with any algebraic extern fallback `Γalg`, so
`lkTcFullLiveExtEnv Ψ (sfAssemblyRemEnv Ψ Γalg) = sfAssemblyExtEnv Ψ Γalg` definitionally (`rfl`)!
-/
@[expose] def sfAssemblyRemEnv (Ψ : CodeSpecEnv) (Γalg : Env) : Env :=
  fun nm as bs xs m Q X => sfAssemblyCoreCompiledEnv Ψ nm as bs xs m Q X ∨ Γalg nm as bs xs m Q X

/-- Unified `438`-fn (`102` cyclic `lkTcFullRecMod` + `336` LIVE `LiveAccelWp`) + `804`-fn closed
compiled core execution environment! -/
@[expose] def sfAssemblyFullEnv (Ψ : CodeSpecEnv) (Γalg : Env) : Env :=
  lkTcFullWithLiveEnv Ψ (sfAssemblyRemEnv Ψ Γalg)

theorem sfAssemblyExtEnv_eq_liveExt (Ψ : CodeSpecEnv) (Γalg : Env) :
    sfAssemblyExtEnv Ψ Γalg = lkTcFullLiveExtEnv Ψ (sfAssemblyRemEnv Ψ Γalg) := rfl

/-- Complete Wave-E assembly bundle at general `InBound` (including **`Sort 0..8`**!) on ONE
common `SfUnifiedTcCfg` + `SfAssemblyInvH cfg Ψ` + `sfAssemblyExtEnv Ψ Γalg` (ZERO Wave-B/C
bridge structures!). -/
structure SfAssemblyWaveEBundle {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γalg : Env) : Prop
    where
  hMeta : SfUnifiedCicMeta InBound bud env oc lkenv
  hr : WhnfRecCicRulesCastB InBound bud env oc lkenv v
  hbeta : BetaOneSoundCastB InBound bud env oc v
  hrc : SfAssemblyCicRcBoundary cfg Ψ Γalg
  haW : SfAssemblyWhnfAlgExt cfg Ψ Γalg
  haI : SfAssemblyInferAlgExt cfg Ψ Γalg
  hmI : TcInferCastBMeta InBound bud env oc lkenv
    (sfAssembly_inferLowerExt_of_compiled cfg Ψ Γalg
      (sfAssembly_tcLowerCicInvH_of_compiled cfg Ψ Γalg hMeta hrc) haI).domExpr
  heP : TcEnvProjCastBMeta InBound bud env oc lkenv
  hInfPart : TcLowerDeepInferCastBPartH SfAssemblyFrame InBound bud env oc lkenv v okV
    cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ)
    (sfAssemblyExtEnv Ψ Γalg)
  hmS : TcDefEqStructCastBMeta InBound bud env oc lkenv v
  hdm : TcDeltaCastMeta InBound bud env oc lkenv
  haS : SfAssemblyStructAlgExt cfg Ψ Γalg
  haD : SfAssemblyDeltaAlgExt cfg Ψ Γalg
  hnoEta : ∀ nm iv, lkenv.find? nm = some (.inductInfo iv) → iv.hasEta = false
  hEtaExp : ∀ {Γc : Env}, ExtSub (sfAssemblyExtEnv Ψ Γalg) Γc →
    ∀ {H S Fr k Δ lps t s tE sE t' s' A m Q}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
    LiveFootprint H S → S t → S s → LiveExprIn H t tE → LiveExprIn H s sE →
    UnivTcFullCicBase.lkExprLC tE → UnivTcFullCicBase.lkExprLC sE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ tE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ sE →
    TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
    TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A →
    TcCalleeLkInferH SfAssemblyFrame InBound bud env oc lkenv cfg.base.tc (SfAssemblyInvH cfg Ψ)
      Γc k Δ lps v →
    TcCalleeLkInferSortH SfAssemblyFrame lps cfg.base.tc (SfAssemblyInvH cfg Ψ) Γc k Δ →
    TcCalleeLkWhnfH SfAssemblyFrame InBound bud env oc lkenv cfg.base.tc (SfAssemblyInvH cfg Ψ)
      Γc k Δ lps v →
    TcCalleeLkWhnfSortH SfAssemblyFrame lps cfg.base.tc (SfAssemblyInvH cfg Ψ) Γc k Δ →
    TcCalleeDefEqH SfAssemblyFrame InBound bud env oc lkenv cfg.base.rt cfg.base.tc
      (SfAssemblyInvH cfg Ψ) Γc k lps v →
    (∀ {H0 S0 Fr0 x x' T m' Q'}, SfAssemblyInvH cfg Ψ H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      (∀ ok hv r err H1 m'', BorrowStepH S0 H0 H1 → SfAssemblyInvH cfg Ψ H1 Fr0 Δ lps k m'' →
        (ok = true → hv = true → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_eta_expand_iota_reduce_recursor" t3 tExpOE
        (cfg.base.rt, cfg.base.tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok eq err H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (ok = true → eq = true →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') →
    leanTcTryEtaExpansionCoreSpec Γc (cfg.base.rt, cfg.base.tc, t, s, ()) m Q
      (fun _ _ _ _ => False)

/-- Unbounded (`InBound := fun _ => True`) Wave-E bundle: **ZERO** `hSB`, **ZERO** `hEtaExp`, and
**100% bit-for-bit verbatim `14/14` `TcLowerDefEqInvH`**! -/
structure SfAssemblyWaveETopBundle {bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg (fun _ => True) bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γalg : Env) :
    Prop where
  hMeta : SfUnifiedCicMeta (fun _ => True) bud env oc lkenv
  hr : WhnfRecCicRulesCastB (fun _ => True) bud env oc lkenv v
  hbeta : BetaOneSoundCastB (fun _ => True) bud env oc v
  hrc : SfAssemblyCicRcBoundary cfg Ψ Γalg
  haW : SfAssemblyWhnfAlgExt cfg Ψ Γalg
  haI : SfAssemblyInferAlgExt cfg Ψ Γalg
  hmI : TcInferCastBMeta (fun _ => True) bud env oc lkenv
    (sfAssembly_inferLowerExt_of_compiled cfg Ψ Γalg
      (sfAssembly_tcLowerCicInvH_of_compiled cfg Ψ Γalg hMeta hrc) haI).domExpr
  heP : TcEnvProjCastBMeta (fun _ => True) bud env oc lkenv
  hInfPart : TcLowerDeepInferCastBPartH SfAssemblyFrame (fun _ => True) bud env oc lkenv v okV
    cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ)
    (sfAssemblyExtEnv Ψ Γalg)
  hmS : TcDefEqStructCastBMeta (fun _ => True) bud env oc lkenv v
  hdm : TcDeltaCastMeta (fun _ => True) bud env oc lkenv
  haS : SfAssemblyStructAlgExt cfg Ψ Γalg
  haD : SfAssemblyDeltaAlgExt cfg Ψ Γalg
  hnoEta : ∀ nm iv, lkenv.find? nm = some (.inductInfo iv) → iv.hasEta = false

/-- Every `SfAssemblyWaveETopBundle` yields ALL 3 `SF-C2` lower-layer contracts (`TcLowerCicInvH`,
`TcLowerDeepInvH`, `TcLowerDefEqInvH`) PLUS pure 19-rule `SF-D4a` `TcLowerDeepInferCastB`
bit-for-bit verbatim (with ZERO `TrExprCastBSBridge` / `→ False` assumptions!). -/
theorem SfAssemblyWaveETopBundle.to_lower_triad {bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg (fun _ => True) bud env oc lkenv v okV} {Ψ Γalg}
    (B : SfAssemblyWaveETopBundle cfg Ψ Γalg) :
    TcLowerCicInvH SfAssemblyFrame (fun _ => True) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ) cfg.base.M
      (sfAssemblyExtEnv Ψ Γalg) ∧
    TcLowerDeepInvH SfAssemblyFrame (fun _ => True) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ)
      (sfAssemblyExtEnv Ψ Γalg) ∧
    TcLowerDefEqInvH SfAssemblyFrame (fun _ => True) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ)
      (sfAssemblyExtEnv Ψ Γalg) ∧
    TcLowerDeepInferCastB SfFrame4a (fun _ => True) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH4a cfg Ψ)
      (sfAssemblyExtEnv Ψ Γalg) := by
  have hcic := sfAssembly_tcLowerCicInvH_of_compiled cfg Ψ Γalg B.hMeta B.hrc
  have hdeep := sfAssembly_tcLowerDeepInvH_of_compiled cfg Ψ Γalg B.hMeta.castMeta B.hr B.hbeta hcic
    B.haW B.hInfPart
  have hdefeq := sfAssembly_tcLowerDefEqInvH_top_noEta_of_compiled cfg Ψ Γalg B.hmS B.hdm hcic
    B.haS B.haD B.hnoEta
  have h4a := sfAssembly_tcLowerDeepInferCastB_of_compiled cfg Ψ Γalg hcic B.haI B.hmI B.heP
  exact ⟨hcic, hdeep, hdefeq, h4a⟩

/-- Every `SfAssemblyWaveEBundle` (including `Sort 0..8`!) yields ALL 3 `SF-C2` lower-layer
contracts (`TcLowerCicInvH`, `TcLowerDeepInvH`, `TcLowerDefEqInvH`) PLUS pure 19-rule `SF-D4a`
`TcLowerDeepInferCastB` on ONE common `SfAssemblyInvH` + `sfAssemblyExtEnv Ψ Γalg`! -/
theorem SfAssemblyWaveEBundle.to_lower_triad {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg}
    (B : SfAssemblyWaveEBundle cfg Ψ Γalg) :
    TcLowerCicInvH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ) cfg.base.M
      (sfAssemblyExtEnv Ψ Γalg) ∧
    TcLowerDeepInvH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ)
      (sfAssemblyExtEnv Ψ Γalg) ∧
    TcLowerDefEqInvH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ)
      (sfAssemblyExtEnv Ψ Γalg) ∧
    TcLowerDeepInferCastB SfFrame4a InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH4a cfg Ψ)
      (sfAssemblyExtEnv Ψ Γalg) := by
  have hcic := sfAssembly_tcLowerCicInvH_of_compiled cfg Ψ Γalg B.hMeta B.hrc
  have hdeep := sfAssembly_tcLowerDeepInvH_of_compiled cfg Ψ Γalg B.hMeta.castMeta B.hr B.hbeta hcic
    B.haW B.hInfPart
  have hdefeq := sfAssembly_tcLowerDefEqInvH_noEta_of_compiled cfg Ψ Γalg B.hmS B.hdm hcic
    B.haS B.haD B.hnoEta B.hEtaExp
  have h4a := sfAssembly_tcLowerDeepInferCastB_of_compiled cfg Ψ Γalg hcic B.haI B.hmI B.heP
  exact ⟨hcic, hdeep, hdefeq, h4a⟩

/-! ## 2. Unified `438`-Fn (`102` Cyclic + `336` LIVE) + `804`-Fn Core Soundness -/

/-- **Wave-E Master `438`-Fn TypeChecker Soundness (`sfUnified_lkTcFullWithLive_sound`)**:
Proves ALL 6 top-level compiled TypeChecker entry points (`lk_tc_whnf`, `lk_tc_infer`,
`lk_tc_is_def_eq`, `lk_tc_check`, `lk_tc_ensure_sort_core`, `lk_tc_is_prop`) inside
`sfAssemblyFullEnv Ψ Γalg` (`102` cyclic `lkTcFullRecMod` + `336` LIVE `LiveAccelWp` + `804`-fn
closed core!) directly on ONE common `SfAssemblyInvH` over 19-rule `IsDefEqCastB`! -/
theorem sfUnified_lkTcFullWithLive_sound {ro : RoState} {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg}
    (B : SfAssemblyWaveEBundle cfg Ψ Γalg) :
    (∀ {H S Fr k Δ lps e e' A m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
      Func.wpRoInd ro (sfAssemblyFullEnv Ψ Γalg) Ψ lk_tc_whnf.body (cfg.base.tc, e, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
              IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A)) X) ∧
    (∀ {H S Fr k Δ lps e eE m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → LiveExprIn H e eE → UnivTcFullCicBase.lkExprLC eE →
      TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE →
      Func.wpRoInd ro (sfAssemblyFullEnv Ψ Γalg) Ψ lk_tc_infer.body (cfg.base.tc, e, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r)) X) ∧
    (∀ {H S Fr k Δ lps t s tE sE t' s' A m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S t → S s → LiveExprIn H t tE → LiveExprIn H s sE →
      UnivTcFullCicBase.lkExprLC tE → UnivTcFullCicBase.lkExprLC sE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ tE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ sE →
      TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
      TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A →
      Func.wpRoInd ro (sfAssemblyFullEnv Ψ Γalg) Ψ lk_tc_is_def_eq.body (cfg.base.tc, t, s, ()) m
        (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (res = 1#32 → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A)) X) ∧
    (∀ {H S Fr k Δ lpsOld lps e lp eE m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lpsOld k m →
      LiveFootprint H S → S e → LiveExprIn H e eE → LiveLpsIn H lp lps →
      (Δ = .empty ∨ lps = lpsOld) → LkExprLevelsBound InBound bud env lps v eE →
      Func.wpRoInd ro (sfAssemblyFullEnv Ψ Γalg) Ψ lk_tc_check.body (cfg.base.tc, e, lp, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lpsOld k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r)) X) ∧
    (∀ {H S Fr k Δ lps e s x' e' w m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → (s = 0#64 ∨ S s) →
      denVOfHC InBound bud env oc lkenv lps v H Δ e e' → InBound (w.eval v) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' e' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort w) →
      Func.wpRoInd ro (sfAssemblyFullEnv Ψ Γalg) Ψ lk_tc_ensure_sort_core.body
        (cfg.base.tc, e, s, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
              lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
              HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' (.sort u'))) X) ∧
    (∀ {H S Fr k Δ lps e eE m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → LiveExprIn H e eE → UnivTcFullCicBase.lkExprLC eE →
      (TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE ∨
        ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
      Func.wpRoInd ro (sfAssemblyFullEnv Ψ Γalg) Ψ lk_tc_is_prop.body (cfg.base.tc, e, ()) m
        (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (res = 1#32 →
            (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
            ∃ e', TrExprS env lkenv lps Δ eE e' ∧
              HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort .zero))) X) := by
  obtain ⟨hcic, hdeep, hdefeq, _⟩ := B.to_lower_triad
  exact
    ⟨fun hv hm hfp hSe hd heT =>
       lkTcFullWithLiveH_whnf_sound B.hMeta.castMeta hcic hdeep hdefeq hv hm hfp hSe hd heT,
     fun hv hm hfp hSe hd hlc hpre =>
       lkTcFullWithLiveH_infer_sound B.hMeta.castMeta hcic hdeep hdefeq hv hm hfp hSe hd hlc hpre,
     fun hv hm hfp hSt hSs hdt hds hlct hlcs hcoht hcohs htrt htrs hpair =>
       lkTcFullWithLiveH_isDefEq_sound B.hMeta.castMeta hcic hdeep hdefeq hv hm hfp hSt hSs hdt hds
         hlct hlcs hcoht hcohs htrt htrs hpair,
     fun hv hm hfp hSe hd hdlp hΔ hLvlB =>
       lkTcFullWithLiveH_check_sound B.hMeta.castMeta hcic hdeep hdefeq hv hm hfp hSe hd hdlp hΔ
         hLvlB,
     fun hv hm hfp hSe hSs hd hBw hx heT =>
       lkTcFullWithLiveH_ensureSort_sound B.hMeta.castMeta hcic hdeep hdefeq hv hm hfp hSe hSs hd
         hBw hx heT,
     fun hv hm hfp hSe hd hlc hpre =>
       lkTcFullWithLiveH_isProp_sound B.hMeta.castMeta hcic hdeep hdefeq hv hm hfp hSe hd hlc hpre⟩

/-- Unbounded (`InBound := fun _ => True`, **0** `hSB`, **0** `hEtaExp`, **100% verbatim `14/14`
`TcLowerDefEqInvH`**) `438`-fn TypeChecker soundness (`sfUnified_lkTcFullWithLive_top_sound`)! -/
theorem sfUnified_lkTcFullWithLive_top_sound {ro : RoState} {bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg (fun _ => True) bud env oc lkenv v okV} {Ψ Γalg}
    (B : SfAssemblyWaveETopBundle cfg Ψ Γalg) :
    (∀ {H S Fr k Δ lps e e' A m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → denVOfHC (fun _ => True) bud env oc lkenv lps v H Δ e e' →
      HasTypeCastB (fun _ => True) bud env oc lps.length v Δ.toVCtx e' A →
      Func.wpRoInd ro (sfAssemblyFullEnv Ψ Γalg) Ψ lk_tc_whnf.body (cfg.base.tc, e, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            ∃ r', denVOfHC (fun _ => True) bud env oc lkenv lps v H' Δ r r' ∧
              IsDefEqCastB (fun _ => True) bud env oc lps.length v Δ.toVCtx e' r' A)) X) ∧
    (∀ {H S Fr k Δ lps e eE m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → LiveExprIn H e eE → UnivTcFullCicBase.lkExprLC eE →
      TcInferPreCastB (fun _ => True) bud env oc lkenv lps v Δ true eE →
      Func.wpRoInd ro (sfAssemblyFullEnv Ψ Γalg) Ψ lk_tc_infer.body (cfg.base.tc, e, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            TcInferPostCastB (fun _ => True) bud env oc lkenv lps v H' Δ eE r)) X) ∧
    (∀ {H S Fr k Δ lps t s tE sE t' s' A m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S t → S s → LiveExprIn H t tE → LiveExprIn H s sE →
      UnivTcFullCicBase.lkExprLC tE → UnivTcFullCicBase.lkExprLC sE →
      TrExprCohSub (fun _ => True) bud env oc lkenv lps v Δ tE →
      TrExprCohSub (fun _ => True) bud env oc lkenv lps v Δ sE →
      TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
      TcDefEqPairCastB (fun _ => True) bud env oc lps v Δ tE sE t' s' A →
      Func.wpRoInd ro (sfAssemblyFullEnv Ψ Γalg) Ψ lk_tc_is_def_eq.body (cfg.base.tc, t, s, ()) m
        (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (res = 1#32 → IsDefEqCastB (fun _ => True) bud env oc lps.length v Δ.toVCtx t' s' A)) X) ∧
    (∀ {H S Fr k Δ lpsOld lps e lp eE m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lpsOld k m →
      LiveFootprint H S → S e → LiveExprIn H e eE → LiveLpsIn H lp lps →
      (Δ = .empty ∨ lps = lpsOld) → LkExprLevelsBound (fun _ => True) bud env lps v eE →
      Func.wpRoInd ro (sfAssemblyFullEnv Ψ Γalg) Ψ lk_tc_check.body (cfg.base.tc, e, lp, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lpsOld k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            TcInferPostCastB (fun _ => True) bud env oc lkenv lps v H' Δ eE r)) X) ∧
    (∀ {H S Fr k Δ lps e s x' e' w m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → (s = 0#64 ∨ S s) →
      denVOfHC (fun _ => True) bud env oc lkenv lps v H Δ e e' →
      HasTypeCastB (fun _ => True) bud env oc lps.length v Δ.toVCtx x' e' →
      HasTypeCastB (fun _ => True) bud env oc lps.length v Δ.toVCtx e' (.sort w) →
      Func.wpRoInd ro (sfAssemblyFullEnv Ψ Γalg) Ψ lk_tc_ensure_sort_core.body
        (cfg.base.tc, e, s, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
              lkLevelToVLevel lps uE = some u' ∧
              HasTypeCastB (fun _ => True) bud env oc lps.length v Δ.toVCtx x' (.sort u'))) X) ∧
    (∀ {H S Fr k Δ lps e eE m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → LiveExprIn H e eE → UnivTcFullCicBase.lkExprLC eE →
      (TcInferPreCastB (fun _ => True) bud env oc lkenv lps v Δ true eE ∨
        ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
      Func.wpRoInd ro (sfAssemblyFullEnv Ψ Γalg) Ψ lk_tc_is_prop.body (cfg.base.tc, e, ()) m
        (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (res = 1#32 →
            (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
            ∃ e', TrExprS env lkenv lps Δ eE e' ∧
              HasTypeCastB (fun _ => True) bud env oc lps.length v Δ.toVCtx e'
                (.sort .zero))) X) := by
  obtain ⟨hcic, hdeep, hdefeq, _⟩ := B.to_lower_triad
  exact
    ⟨fun hv hm hfp hSe hd heT =>
       lkTcFullWithLiveH_whnf_sound B.hMeta.castMeta hcic hdeep hdefeq hv hm hfp hSe hd heT,
     fun hv hm hfp hSe hd hlc hpre =>
       lkTcFullWithLiveH_infer_sound B.hMeta.castMeta hcic hdeep hdefeq hv hm hfp hSe hd hlc hpre,
     fun hv hm hfp hSt hSs hdt hds hlct hlcs hcoht hcohs htrt htrs hpair =>
       lkTcFullWithLiveH_isDefEq_sound B.hMeta.castMeta hcic hdeep hdefeq hv hm hfp hSt hSs hdt hds
         hlct hlcs hcoht hcohs htrt htrs hpair,
     fun hv hm hfp hSe hd hdlp hΔ hLvlB =>
       lkTcFullWithLiveH_check_sound B.hMeta.castMeta hcic hdeep hdefeq hv hm hfp hSe hd hdlp hΔ
         hLvlB,
     fun {_ _ _ _ _ _ _ _ _ _ _ m _} hv hm hfp hSe hSs hd hx heT =>
       wpRoInd_mono (fun (r, ()) m' ⟨H', hbr, hm', hr⟩ => ⟨H', hbr, hm', fun hr0 =>
         let ⟨hfr, uE, u', hwfU, hdu, huL, _, hT⟩ := hr hr0
         ⟨hfr, uE, u', hwfU, hdu, huL, hT⟩⟩) (fun _ _ _ _ hx' => hx') _ m
       (lkTcFullWithLiveH_ensureSort_sound B.hMeta.castMeta hcic hdeep hdefeq hv hm hfp hSe hSs hd
         trivial hx heT),
     fun hv hm hfp hSe hd hlc hpre =>
       lkTcFullWithLiveH_isProp_sound B.hMeta.castMeta hcic hdeep hdefeq hv hm hfp hSe hd hlc hpre⟩

/-- Direct top-level `lk_tc_check` soundness starting from **`SF-D3`'s EXACT `SfUnifiedTcInvAt`**
at empty scratch frame (`AllocMap.empty`, `F`), returning `SfUnifiedTcInvAt` back on exit via
`sfAssemblyInvH_emptyFrame_iff_unified`! -/
theorem sfUnified_check_of_sfUnifiedInvAt {ro : RoState} {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg}
    (B : SfAssemblyWaveEBundle cfg Ψ Γalg)
    {fvSt H R F S k Δ lpsOld lps e lp eE m X} (hv : okV lps)
    (hm : SfUnifiedTcInvAt cfg Ψ fvSt H (R, AllocMap.empty, F) Δ lpsOld k m)
    (hw : SfAssemblyHeapWf H) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e eE) (hdlp : LiveLpsIn H lp lps)
    (hΔ : Δ = .empty ∨ lps = lpsOld) (hLvlB : LkExprLevelsBound InBound bud env lps v eE) :
    Func.wpRoInd ro (sfAssemblyFullEnv Ψ Γalg) Ψ lk_tc_check.body (cfg.base.tc, e, lp, ()) m
      (fun (r, ()) m' => ∃ H' fvSt' R',
        BorrowStepH S H H' ∧
        SfUnifiedTcInvAt cfg Ψ fvSt' H' (R', AllocMap.empty, F) Δ lpsOld k m' ∧
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r)) X := by
  have hmA : SfAssemblyInvH cfg Ψ H ⟨⟨AllocMap.empty, F⟩, none⟩ Δ lpsOld k m :=
    sfAssemblyInvH_of_unified hm hw (fun _ h => by cases h)
  refine wpRoInd_mono (fun (r, ()) m' ⟨H', hbr, hm', hr⟩ => ?_) (fun _ _ _ _ hx => hx) _ m
    ((sfUnified_lkTcFullWithLive_sound (ro := ro) B).2.2.2.1 hv hmA hfp hSe hd hdlp hΔ hLvlB)
  obtain ⟨fvSt', R', hu', _⟩ := sfAssemblyInvH_to_unified (lkExtFramed_empty F) hm'
  exact ⟨H', fvSt', R', hbr, hu', hr⟩

/-! ## 3. End-to-End `TcSoundOpsBCast`, `addDeclStep_castB_sound`, & Live Mode-V Capstone -/

/-- Direct triad-parameterized `TcSoundOpsBCast` constructor on `SfAssemblyInvH` +
`sfAssemblyExtEnv Ψ Γalg` (directly discharging `TcSoundOpsBCast` from `TcLowerCicInvH`,
`TcLowerDeepInvH`, `TcLowerDefEqInvH`, and `LkTcCallbackBridgeH`, with `invH_expr_det` satisfied
unconditionally by `sfAssemblyInvH_expr_det`!). -/
theorem sfUnified_tcSoundOpsBCast_of_triad {InBound bud env oc lkenv okVal ro Ψ Γalg den addrs
    envPtr rt pool st tc M}
    (cfgOf : (v : Nat → Nat) →
      SfUnifiedTcCfg InBound bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0))
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hcic : ∀ v, TcLowerCicInvH SfAssemblyFrame InBound bud env oc lkenv v
      (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
      rt pool st tc (SfAssemblyInvH (cfgOf v) Ψ) M (sfAssemblyExtEnv Ψ Γalg))
    (hdeep : ∀ v, TcLowerDeepInvH SfAssemblyFrame InBound bud env oc lkenv v
      (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
      rt pool st tc (SfAssemblyInvH (cfgOf v) Ψ) (sfAssemblyExtEnv Ψ Γalg))
    (hdefeq : ∀ v, TcLowerDefEqInvH SfAssemblyFrame InBound bud env oc lkenv v
      (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
      rt pool st tc (SfAssemblyInvH (cfgOf v) Ψ) (sfAssemblyExtEnv Ψ Γalg))
    (hcb : LkTcCallbackBridgeH SfAssemblyFrame InBound bud env oc okVal ro Ψ
      (sfAssemblyRemEnv Ψ Γalg) den addrs lkenv envPtr tc (fun v => SfAssemblyInvH (cfgOf v) Ψ)) :
    TcSoundOpsBCast InBound bud env oc okVal den addrs Ψ lkenv envPtr :=
  tcSoundOpsBCast_of_lkTcFullH hmE hcic hdeep hdefeq hcb

/-- **Wave-E Master `TcSoundOpsBCast` Theorem (`sfUnified_tcSoundOpsBCast_of_compiled`)**:
Directly discharges ALL 4 declaration-checker callbacks (`check_cast`, `ensure_sort_cast`,
`is_prop_cast`, `is_def_eq_cast`) of `UnivTcFullCicCastEnv.TcSoundOpsBCast` from our assembled
`438`-fn + `804`-fn TypeChecker (with `invH_expr_det` discharged unconditionally by
`sfAssemblyInvH_expr_det`!). -/
theorem sfUnified_tcSoundOpsBCast_of_compiled {InBound bud env oc lkenv okVal ro Ψ Γalg den addrs
    envPtr rt pool st tc M}
    (cfgOf : (v : Nat → Nat) →
      SfUnifiedTcCfg InBound bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0))
    (hBase : ∀ v, (cfgOf v).base.rt = rt ∧ (cfgOf v).base.pool = pool ∧
      (cfgOf v).base.st = st ∧ (cfgOf v).base.tc = tc ∧ (cfgOf v).base.M = M)
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hB : ∀ v, SfAssemblyWaveEBundle (cfgOf v) Ψ Γalg)
    (hcb : LkTcCallbackBridgeH SfAssemblyFrame InBound bud env oc okVal ro Ψ
      (sfAssemblyRemEnv Ψ Γalg) den addrs lkenv envPtr tc (fun v => SfAssemblyInvH (cfgOf v) Ψ)) :
    TcSoundOpsBCast InBound bud env oc okVal den addrs Ψ lkenv envPtr := by
  have hTriad : ∀ v,
      TcLowerCicInvH SfAssemblyFrame InBound bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt pool st tc (SfAssemblyInvH (cfgOf v) Ψ) M (sfAssemblyExtEnv Ψ Γalg) ∧
      TcLowerDeepInvH SfAssemblyFrame InBound bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt pool st tc (SfAssemblyInvH (cfgOf v) Ψ) (sfAssemblyExtEnv Ψ Γalg) ∧
      TcLowerDefEqInvH SfAssemblyFrame InBound bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt pool st tc (SfAssemblyInvH (cfgOf v) Ψ) (sfAssemblyExtEnv Ψ Γalg) := fun v => by
    obtain ⟨hrt, hpool, hst, htc, hM⟩ := hBase v
    obtain ⟨hc, hd, hde, _⟩ := (hB v).to_lower_triad
    rw [hrt, hpool, hst, htc, hM] at hc; rw [hrt, hpool, hst, htc] at hd hde
    exact ⟨hc, hd, hde⟩
  exact tcSoundOpsBCast_of_lkTcFullH hmE (fun v => (hTriad v).1) (fun v => (hTriad v).2.1)
    (fun v => (hTriad v).2.2) hcb

/-- Unbounded (`InBound := fun _ => True`, **0** `hSB`, **0** `hEtaExp`, **100% verbatim `14/14`
`TcLowerDefEqInvH`**) specialization `sfUnified_tcSoundOpsBCast_top_of_compiled`! -/
theorem sfUnified_tcSoundOpsBCast_top_of_compiled {bud env oc lkenv okVal ro Ψ Γalg den addrs
    envPtr rt pool st tc M}
    (cfgOf : (v : Nat → Nat) →
      SfUnifiedTcCfg (fun _ => True) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0))
    (hBase : ∀ v, (cfgOf v).base.rt = rt ∧ (cfgOf v).base.pool = pool ∧
      (cfgOf v).base.st = st ∧ (cfgOf v).base.tc = tc ∧ (cfgOf v).base.M = M)
    (hmE : TcCastMeta (fun _ => True) bud env oc lkenv)
    (hB : ∀ v, SfAssemblyWaveETopBundle (cfgOf v) Ψ Γalg)
    (hcb : LkTcCallbackBridgeH SfAssemblyFrame (fun _ => True) bud env oc okVal ro Ψ
      (sfAssemblyRemEnv Ψ Γalg) den addrs lkenv envPtr tc (fun v => SfAssemblyInvH (cfgOf v) Ψ)) :
    TcSoundOpsBCast (fun _ => True) bud env oc okVal den addrs Ψ lkenv envPtr := by
  have hTriad : ∀ v,
      TcLowerCicInvH SfAssemblyFrame (fun _ => True) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt pool st tc (SfAssemblyInvH (cfgOf v) Ψ) M (sfAssemblyExtEnv Ψ Γalg) ∧
      TcLowerDeepInvH SfAssemblyFrame (fun _ => True) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt pool st tc (SfAssemblyInvH (cfgOf v) Ψ) (sfAssemblyExtEnv Ψ Γalg) ∧
      TcLowerDefEqInvH SfAssemblyFrame (fun _ => True) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt pool st tc (SfAssemblyInvH (cfgOf v) Ψ) (sfAssemblyExtEnv Ψ Γalg) := fun v => by
    obtain ⟨hrt, hpool, hst, htc, hM⟩ := hBase v
    obtain ⟨hc, hd, hde, _⟩ := (hB v).to_lower_triad
    rw [hrt, hpool, hst, htc, hM] at hc; rw [hrt, hpool, hst, htc] at hd hde
    exact ⟨hc, hd, hde⟩
  exact tcSoundOpsBCast_of_lkTcFullH hmE (fun v => (hTriad v).1) (fun v => (hTriad v).2.1)
    (fun v => (hTriad v).2.2) hcb

/-- **Wave-E End-to-End `AddDecl` Step Soundness (`Sort 0..8` + `SF-3a` `sfOpsLkHeapDenFramedWf`)**:
Snaps our unified Wave-E `438`-fn + `804`-fn TypeChecker (`sfUnified_tcSoundOpsBCast_of_compiled`)
directly into `SF-C2`'s `addDeclStep_castB_sound` on `SF-3a`'s framed `denOwn`-tracking heap
denotation `sfOpsLkHeapDenFramedWf`! -/
theorem sfUnified_addDeclStep_castB_sound_of_compiled
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {Γext Γalg : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st tc envPtr declPtr opsPtr : BitVec 64} {M : Nat}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {decl : LkDecl} {lpsDecl : List LkName} {pinOn : Bool}
    {okVal : List Nat → Prop} {m : Mem 64} {Q : Post [i32]}
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hal : EnvFreshAligned lkenv env) (hpol : Std3DeclPolicy env lkenv decl)
    (cfgOf : (v : Nat → Nat) →
      SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0))
    (hBase : ∀ v, (cfgOf v).base.rt = rt ∧ (cfgOf v).base.pool = pool ∧
      (cfgOf v).base.st = st ∧ (cfgOf v).base.tc = tc ∧ (cfgOf v).base.M = M)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hB : ∀ v, SfAssemblyWaveEBundle (cfgOf v) (Ψ ro) Γalg)
    (hcb : LkTcCallbackBridgeH SfAssemblyFrame (fun k => k ≤ 8) bud env oc okVal ro (Ψ ro)
      (sfAssemblyRemEnv (Ψ ro) Γalg)
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
      addrs lkenv envPtr tc (fun v => SfAssemblyInvH (cfgOf v) (Ψ ro)))
    (hstepNoTc :
      TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal
        (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
        addrs (Ψ ro) lkenv envPtr →
      AddDeclStepFaithfulCastB budSub bud oc Γext Ψ ro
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
            DeclAddOutcomeCastB budSub bud lkenv env oc decl budSub' bud' lkenv' env' oc'))
      (fun _ _ _ _ => False) := by
  have hOps := sfUnified_tcSoundOpsBCast_of_compiled cfgOf hBase hmE hB hcb
  exact addDeclStep_castB_sound hΨm hcs htr hal hpol (hstepNoTc hOps) hDen hPre

/-- **Wave-E Full-Stack `Sort 0..8` + Live Mode-V Capstone (`sfUnified_fullStack_modeV_bounded8`)**:
Jointly proves on ONE common `SfUnifiedTcCfg` + `SfAssemblyInvH` + `sfAssemblyExtEnv`:
1. `804`-fn closed zero-mock `sfAssemblyCoreCompiledEnv_sound`
   (`externs = 0`, `exits = 0`, `0` mocks),
2. `66/66` `SF-D3` `SfUnifiedTcLowerCicBundle`,
3. `SF-4a` Live Mode-V native binary acceleration (`SfUnifiedModeVAccelSound`),
4. End-to-end `TcSoundOpsBCast` (`sfUnified_tcSoundOpsBCast_of_compiled`)! -/
theorem sfUnified_fullStack_modeV_bounded8 {bud env oc lkenv okVal ro Ψ Γalg den addrs
    envPtr rt pool st tc M}
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs))
    (cfgOf : (v : Nat → Nat) →
      SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0))
    (hBase : ∀ v, (cfgOf v).base.rt = rt ∧ (cfgOf v).base.pool = pool ∧
      (cfgOf v).base.st = st ∧ (cfgOf v).base.tc = tc ∧ (cfgOf v).base.M = M)
    (hMetaU : SfUnifiedCicMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hwf : WFStd3B (fun k => k ≤ 8) bud env)
    (hB : ∀ v, SfAssemblyWaveEBundle (cfgOf v) Ψ Γalg)
    (hcb : LkTcCallbackBridgeH SfAssemblyFrame (fun k => k ≤ 8) bud env oc okVal ro Ψ
      (sfAssemblyRemEnv Ψ Γalg) den addrs lkenv envPtr tc (fun v => SfAssemblyInvH (cfgOf v) Ψ))
    {v0 : Nat → Nat} {ns : Qbe3KernelNames} {C : NativeBinSyntaxCodec}
    {bins : List VerifiedNativeBin}
    (hpin : LkEnvPinnedForNativeBins ns C bins (lkTrSpecGateB8 bud env lkenv) lkenv)
    (hfaith : VEnvFaithfulNativeBins.{10} (fun k => k ≤ 8) ns C bins bud env)
    (hCb : ∀ (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
      (Δ : VLCtx) (lps : List LkName) (k : Nat)
      (raw e : BitVec 64) (eE : LkExpr) (cb cbCtx : BitVec 64)
      (inHook wpMode : BitVec 32) (hits misses rej fuel0 : BitVec 64) (capRaw : Nat)
      (Fcall : Mem 64 → Prop) (m2 : Mem 64) (Q : Post [i64]),
      (∃ us, us.length = lps.length ∧ okVal us ∧ v0 = fun i => us.getD i 0) →
      LkExtFramed A Fcall → LiveExprIn H e eE →
      cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
      raw ≠ 0#64 → 96 ≤ capRaw → fuel0.toNat ≤ k →
      SfUnifiedCoreInv (cfgOf v0) fvSt H R A Δ lps k raw capRaw
        (lkAccelHooksMem (cfgOf v0).base.hooks cb cbCtx inHook wpMode hits misses rej ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem raw (cfgOf v0).base.envP 0#64 0#64 0#64 0#64 0#64
           0#64 fuel0 0#32 0#32 1#32 1#32 (cfgOf v0).base.envP (cfgOf v0).base.envVer ⋆
         region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m2 →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (cb' cbCtx' : BitVec 64) (ih' wm' : BitVec 32)
        (hi' mi' rj' : BitVec 64) (werr uc' pi' cpi' : BitVec 32)
        (ew' wcE wcC wcL dcE dcC dcL fuelN cenv' cver' : BitVec 64) (m3 : Mem 64),
        LkHeapLeOn (sfRcReach (cfgOf v0) H R) H H' → fuelN.toNat ≤ k →
        (werr ≠ 0#32 → r = 0#64) →
        (werr = 0#32 → r ≠ 0#64 →
          ∃ (bin : VerifiedNativeBin) (_ : bin ∈ bins) (b0 b1 : ByteArray) (workCap : Nat)
            (h : LkExpr) (rc : UInt64),
            eE = lkMkEvalNativeBinRcApp C bin b0 b1 workCap h ∧
            lkQbe3ProofGateB8 bud env lkenv true h
              (lkMkNbExpectedSingletonType ns C bin b0 b1 workCap) ∧
            (∀ hwpSem : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap),
              rc = evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwpSem) ∧
            (∀ h', TrExprS env lkenv [] .empty h h' → h'.WF 0 0) ∧
            LiveExprIn H' r (C.lkUInt64 rc) ∧
            UnivTcFullCicBase.lkExprLC (C.lkUInt64 rc) ∧
            TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v0 Δ (C.lkUInt64 rc) ∧
            TrExprS env lkenv lps Δ (C.lkUInt64 rc) (C.vUInt64 rc) ∧
            (∀ h', TrExprS env lkenv [] .empty h h' →
              TrExprS env lkenv lps Δ (lkMkEvalNativeBinRcApp C bin b0 b1 workCap h)
                (vMkEvalNativeBinRcApp C bin b0 b1 workCap h'))) →
        SfUnifiedCoreInv (cfgOf v0) fvSt H' (if werr = 0#32 ∧ r ≠ 0#64 then rcAdd1 R r else R) A
          Δ lps k raw capRaw
          (lkAccelHooksMem (cfgOf v0).base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem raw ew' wcE wcC wcL dcE dcC dcL fuelN werr uc' pi'
             cpi' cenv' cver' ⋆ region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m3 →
        Q (r, ()) m3) →
      lkCpp0TryReduceAccelGatedSpec Ψ ((cfgOf v0).base.rt, raw, (cfgOf v0).base.hooks, e, 1#32, ())
        m2 Q (fun _ _ _ _ => False)) :
    (∀ nm as bs xs m Q X, sfAssemblyCoreCompiledEnv Ψ nm as bs xs m Q X →
      ∃ f ∈ sfAssemblyCoreMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd ro (sfAssemblyCoreCompiledEnv Ψ) Ψ f.body (has ▸ xs) m
          (fun r m' => Q (hrs ▸ r) m') X) ∧
    (∀ v, SfUnifiedTcLowerCicBundle (cfgOf v) Ψ (sfAssemblyCoreCompiledEnv Ψ)) ∧
    SfUnifiedModeVAccelSound (cfgOf v0) Ψ ∧
    TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal den addrs Ψ lkenv envPtr :=
  ⟨sfAssemblyCoreCompiledEnv_sound ro Ψ hΨM,
   fun _ => sfAssembly_sfUnifiedBundle_compiled hMetaU,
   (sfAssembly_modeV_nativeBinCb8 (cfgOf v0) hMetaU hwf hpin hfaith hCb).2,
   sfUnified_tcSoundOpsBCast_of_compiled cfgOf hBase hMetaU.castMeta hB hcb⟩

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfAssemblyRemEnv
#assert_std3 sfAssemblyFullEnv
#assert_std3 sfAssemblyExtEnv_eq_liveExt
#assert_std3 SfAssemblyWaveEBundle
#assert_std3 SfAssemblyWaveETopBundle
#assert_std3 SfAssemblyWaveETopBundle.to_lower_triad
#assert_std3 SfAssemblyWaveEBundle.to_lower_triad
#assert_std3 sfUnified_lkTcFullWithLive_sound
#assert_std3 sfUnified_lkTcFullWithLive_top_sound
#assert_std3 sfUnified_check_of_sfUnifiedInvAt
#assert_std3 sfUnified_tcSoundOpsBCast_of_triad
#assert_std3 sfUnified_tcSoundOpsBCast_of_compiled
#assert_std3 sfUnified_tcSoundOpsBCast_top_of_compiled
#assert_std3 sfUnified_addDeclStep_castB_sound_of_compiled
#assert_std3 sfUnified_fullStack_modeV_bounded8

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
