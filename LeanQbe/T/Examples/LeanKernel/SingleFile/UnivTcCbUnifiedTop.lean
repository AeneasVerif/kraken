/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBetaSafe
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 Master Unified `725`-Fn TypeChecker + Callback Soundness Capstones
(`SingleFile/UnivTcCbUnifiedTop`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) Wave-E5 capstone snapping
together `SF-E4-TcZeroAlg` + `SF-E4-LctxScopeFix` + `SF-E3-CbBridge` onto ONE unified
zero-shadowing `725`-unique-fn execution environment `sfMasterTcCbEnv ro Ψ Γrem`:

1. **Master Unified TypeChecker & Callback Entry Points (`sfMasterTcCbEnv ro Ψ Γrem`):**
   - `sfMaster_lkTcFullWithLive_sound` & `sfMaster_lkTcFullWithLive_top_sound`: all `6 + 1`
     compiled TypeChecker entry points (`lk_tc_whnf`, `lk_tc_infer`, `lk_tc_is_def_eq`,
     `lk_tc_check`, `lk_tc_ensure_sort_core`, `lk_tc_is_prop`, plus `lk_tc_ensure_sort` and
     null-`lparams` `lk_tc_check` from `SfAssemblyInvLp0`) directly inside `sfMasterTcCbEnv ro Ψ
     Γrem` from `SfZeroAlgMetaInput` + `SfZeroAlgRemExt` (`4` verbatim `AlgNatRec` WHNF fields
     discharged with `0` `Γrem` + real-C0 `LkLctxPushBagSafeH`!).
   - `sfMaster_real_ad_check_of_bundle` & `sfMaster_real_ad_check_of_zeroAlg`: real compiled
     `lk_sf_ad_check ∈ lkSfFullMod.fns` inside `sfMasterTcCbEnv ro Ψ Γrem` with single-owned
     `HooksMem` and `SfAssemblyInvLp0Diag` (live Mode-V habitable!).
   - `sfMaster_ind_is_def_eq_of_compiled`: real compiled `SF-3b` `lk_sf_ind_is_def_eq ∈
     lkSfFullMod.fns` inside `sfMasterTcCbEnv ro Ψ Γrem`.
2. **Master Unified Callback Bridge (`SfMasterCbBridgeH`) & `TcSoundOpsBCast`:**
   - `SfMasterCbBridgeH`: lifts `SF-E3-CbBridge`'s habitable Track-1 `SfCompiledCbBridgeH`
     directly onto `sfMasterTcCbEnv ro Ψ Γrem` (`cb_sub_master : EnvSub Γcb (sfMasterTcCbEnv ro Ψ
     Γrem)`), replacing the refuted static-`tc` `SfAssemblyCallbackBridgeH` (Obstruction 4).
   - `SfMasterCbBridgeH.of_compiled` / `.of_compiled_alg`, `sfMaster_tcSoundOpsBCast_of_compiled`,
     `sfMaster_tcSoundOpsBCast_of_zeroAlg`, `sfMaster_addDeclStep_castB_sound_of_compiled`.
3. **Master Unified Capstones (`Sort 0..8` Bounded, Unbounded, & `BetaSafe`):**
   - **`sfMaster_tcSoundOpsBCast_and_addDeclStep_bounded8`**: headroom-guarded `Sort 0..8`
     (`uElim ≤ 7`, no struct-η inductives — candidly scoped per `SF-E4-TcZeroAlg-Aud` &
     `SF-E3-Meta2-Aud`; provably `→ False` on `budNat8`/`budEq8`/`budQuot8Top`/`Cert.envPrelude`),
     jointly proving `sfMasterTcCbEnv_sound` (`725` unique real C0 fns),
     `sfCbWrapperFns_disjoint_fullTc`, `34/34` `lkSfFullMod.fns`, `SfZeroAlgStructExt`
     (`LkLctxPushBagSafeH`), all `6 + 1` compiled TypeChecker entry points, literal
     `TcSoundOpsBCast`, AND end-to-end `lk_env_add_decl.body` (`addDeclStep_castB_sound`)!
   - **`sfMaster_tcSoundOpsBCast_and_addDeclStep_unbounded`**: unbounded `InBound := fun _ => True`
     (`0` `Sort 8` ceiling, no struct-η inductives), jointly proving `sfMasterTcCbEnv_sound`,
     `sfCbWrapperFns_disjoint_fullTc`, `34/34` `lkSfFullMod.fns`, `SfZeroAlgStructExt`, all `6 + 1`
     unbounded TypeChecker entry points, literal unbounded `TcSoundOpsBCast (fun _ => True)`, AND
     end-to-end unbounded `lk_env_add_decl.body` (`lk_env_add_decl_tr_cic_sound_unbounded`)!
   - **`sfMaster_betaSafe_fullStack`**: wires `SF-E4-LctxScopeFix`'s
     `sfZeroAlg_lkTcFullWithLive_betaSafe_sound` + `WhnfRecSpineMetaCastB`-free `21/21`
     `TcLowerDeepBetaSafeInvH` (`sfZeroAlg_tcLowerDeepBetaSafeInvH_of_rules`) + `LamBetaSafeCastB`
     + `SfMasterCbBridgeH` onto `sfMasterTcCbEnv ro Ψ Γrem`!
4. **Stage-2 X64 Capstone Adapter (`SfMasterTcIndBridge`):**
   - Bundles `SF-3a` (`addDeclStep_castB_sound` + `TcSoundOpsBCast` on `sfOpsLkHeapDenFramedWf`) +
     `SF-3b` (`lk_sf_ind_is_def_eq` in `sfMasterTcCbEnv`) + `725`-fn `sfMasterTcCbEnv_sound` +
     `34/34` `lkSfFullMod.fns` membership for direct Stage-2 X64 wiring!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedTop

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec (LkHeapMap LkPersistMap)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt (LkTwoZoneExtInv LkExtFramed)
open LeanQbe.T.Examples.LeanKernel.Core.Spec (LkName LkExpr LkLevel)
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
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkNameGenMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs (lkTypeCheckerMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore (EnvSub)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (lkTcEnvVerTag)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp (lkSfCtxMem)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled (envOr)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (SfTcCaches)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase (allocMapUnion)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  (LiveFootprint BorrowStepH FreshOwnedH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpBase (TcDeltaCastMeta)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase (TcDefEqStructCastBMeta)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRec (TcLowerDeepBetaSafeInvH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound (isDefEqCastB_wf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBetaSafe
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCbUnifiedTop leaked arch imports: {arch.toList}"

public section

/-! ## 1. Unified `725`-Fn TypeChecker & Callback Entry Points (`sfMasterTcCbEnv`) -/

/-- **Wave-E5 Master TypeChecker Soundness (`sfMaster_lkTcFullWithLive_sound`):**
Lifts ALL `6 + 1` top-level compiled TypeChecker entry points (`lk_tc_whnf`, `lk_tc_infer`,
`lk_tc_is_def_eq`, `lk_tc_check`, `lk_tc_ensure_sort_core`, `lk_tc_is_prop`, PLUS
`lk_tc_ensure_sort` and null-`lparams` `lk_tc_check` from `SfAssemblyInvLp0`) directly onto
zero-shadowing `725`-fn **`sfMasterTcCbEnv ro Ψ Γrem`** from `SfZeroAlgMetaInput` +
`SfZeroAlgRemExt`! -/
theorem sfMaster_lkTcFullWithLive_sound {ro : RoState} {InBound budSub bud env lkenv v okV
    Hsem Msem}
    {cfg : SfUnifiedTcCfg InBound bud env (fun _ _ _ _ _ _ => False) lkenv v okV}
    {Ψ : CodeSpecEnv} {Γrem : Env}
    (I : SfZeroAlgMetaInput InBound budSub bud env lkenv v Hsem Msem)
    (R : SfZeroAlgRemExt cfg Ψ Γrem) :
    let Γ := sfMasterTcCbEnv ro Ψ Γrem
    (∀ {H S Fr k Δ lps e e' A m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e →
      denVOfHC InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v H Δ e e' →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e' A →
      Func.wpRoInd ro Γ Ψ lk_tc_whnf.body (cfg.base.tc, e, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            ∃ r', denVOfHC InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v H' Δ r r' ∧
              IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False)
                lps.length v Δ.toVCtx e' r' A)) X) ∧
    (∀ {H S Fr k Δ lps e eE m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → LiveExprIn H e eE → UnivTcFullCicBase.lkExprLC eE →
      TcInferPreCastB InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ true eE →
      Func.wpRoInd ro Γ Ψ lk_tc_infer.body (cfg.base.tc, e, ()) m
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
      Func.wpRoInd ro Γ Ψ lk_tc_is_def_eq.body (cfg.base.tc, t, s, ()) m
        (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (res = 1#32 → IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False)
            lps.length v Δ.toVCtx t' s' A)) X) ∧
    (∀ {H S Fr k Δ lpsOld lps e lp eE m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lpsOld k m →
      LiveFootprint H S → S e → LiveExprIn H e eE → LiveLpsIn H lp lps →
      lps = lpsOld → LkExprLevelsBound InBound bud env lps v eE →
      Func.wpRoInd ro Γ Ψ lk_tc_check.body (cfg.base.tc, e, lp, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lpsOld k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            TcInferPostCastB InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v H' Δ eE r)) X) ∧
    (∀ {H S Fr k Δ lps e s x' e' w m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → (s = 0#64 ∨ S s) →
      denVOfHC InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v H Δ e e' →
      InBound (w.eval v) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx x' e' →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e' (.sort w) →
      Func.wpRoInd ro Γ Ψ lk_tc_ensure_sort_core.body (cfg.base.tc, e, s, ()) m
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
      Func.wpRoInd ro Γ Ψ lk_tc_is_prop.body (cfg.base.tc, e, ()) m
        (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (res = 1#32 →
            (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
            ∃ e', TrExprS env lkenv lps Δ eE e' ∧
              HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False)
                lps.length v Δ.toVCtx e' (.sort .zero))) X) ∧
    (∀ {H S Fr k Δ lps e s x' e' w m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → (s = 0#64 ∨ S s) →
      denVOfHC InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v H Δ e e' →
      InBound (w.eval v) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx x' e' →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e' (.sort w) →
      Γ "lk_tc_ensure_sort" [i64, i64, i64] [i64] (cfg.base.tc, e, s, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
              lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
              HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False)
                lps.length v Δ.toVCtx x' (.sort u'))) X) ∧
    (∀ {H S Fr k Δ lps e lp eE m X}, okV lps → SfAssemblyInvLp0 cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → LiveExprIn H e eE → LiveLpsIn H lp lps →
      LkExprLevelsBound InBound bud env lps v eE →
      Γ "lk_tc_check" [i64, i64, i64] [i64] (cfg.base.tc, e, lp, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvLp0 cfg Ψ H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            TcInferPostCastB InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v H' Δ eE r))
        X) := by
  have hB := sfZeroAlg_waveEBundle_of_meta cfg Ψ Γrem I R
  have h6 := sfZeroAlg_lkTcFullWithLive_sound (ro := ro) I R
  exact ⟨fun hv hm hfp hSe hd heT =>
      sfMasterTcCbEnv_lift_wpRoInd_fullTc (h6.1 hv hm hfp hSe hd heT),
    fun hv hm hfp hSe hd hlc hpre =>
      sfMasterTcCbEnv_lift_wpRoInd_fullTc (h6.2.1 hv hm hfp hSe hd hlc hpre),
    fun hv hm hfp hSt hSs hdt hds hlcT hlcS hcohT hcohS htrT htrS hpair =>
      sfMasterTcCbEnv_lift_wpRoInd_fullTc
        (h6.2.2.1 hv hm hfp hSt hSs hdt hds hlcT hlcS hcohT hcohS htrT htrS hpair),
    fun hv hm hfp hSe hd hdlp hΔ hLvlB =>
      sfMasterTcCbEnv_lift_wpRoInd_fullTc (h6.2.2.2.1 hv hm hfp hSe hd hdlp hΔ hLvlB),
    fun hv hm hfp hSe hSs hd hBw hx heT =>
      sfMasterTcCbEnv_lift_wpRoInd_fullTc (h6.2.2.2.2.1 hv hm hfp hSe hSs hd hBw hx heT),
    fun hv hm hfp hSe hd hlc hpre =>
      sfMasterTcCbEnv_lift_wpRoInd_fullTc (h6.2.2.2.2.2 hv hm hfp hSe hd hlc hpre),
    fun hv hm hfp hSe hSs hd hBw hx heT =>
      sfFullTcEnv_sub_master ro Ψ Γrem _ _ _ _ _ _ _
        (sfUnified_lk_tc_ensure_sort_sound hB hv hm hfp hSe hSs hd hBw hx heT),
    fun hv hm hfp hSe hd hdlp hLvlB =>
      sfFullTcEnv_sub_master ro Ψ Γrem _ _ _ _ _ _ _
        (sfCb_lk_tc_check_from_lp0_sound hB hv hm hfp hSe hd hdlp hLvlB)⟩

/-- Unbounded (`InBound := fun _ => True`, `0` `Sort 8` ceiling!) specialization of
`sfMaster_lkTcFullWithLive_sound` directly inside `sfMasterTcCbEnv ro Ψ Γrem`! -/
theorem sfMaster_lkTcFullWithLive_top_sound {ro : RoState} {budSub bud env lkenv v okV Hsem Msem}
    {cfg : SfUnifiedTcCfg (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lkenv v okV}
    {Ψ : CodeSpecEnv} {Γrem : Env}
    (I : SfZeroAlgMetaInput (fun _ => True) budSub bud env lkenv v Hsem Msem)
    (R : SfZeroAlgRemExt cfg Ψ Γrem) :
    let Γ := sfMasterTcCbEnv ro Ψ Γrem
    (∀ {H S Fr k Δ lps e e' A m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e →
      denVOfHC (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lkenv lps v H Δ e e' →
      HasTypeCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e' A →
      Func.wpRoInd ro Γ Ψ lk_tc_whnf.body (cfg.base.tc, e, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            ∃ r',
              denVOfHC (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lkenv lps v H' Δ r r' ∧
              IsDefEqCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False)
                lps.length v Δ.toVCtx e' r' A)) X) ∧
    (∀ {H S Fr k Δ lps e eE m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → LiveExprIn H e eE → UnivTcFullCicBase.lkExprLC eE →
      TcInferPreCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ true eE →
      Func.wpRoInd ro Γ Ψ lk_tc_infer.body (cfg.base.tc, e, ()) m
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
      Func.wpRoInd ro Γ Ψ lk_tc_is_def_eq.body (cfg.base.tc, t, s, ()) m
        (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (res = 1#32 → IsDefEqCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False)
            lps.length v Δ.toVCtx t' s' A)) X) ∧
    (∀ {H S Fr k Δ lpsOld lps e lp eE m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lpsOld k m →
      LiveFootprint H S → S e → LiveExprIn H e eE → LiveLpsIn H lp lps →
      lps = lpsOld → LkExprLevelsBound (fun _ => True) bud env lps v eE →
      Func.wpRoInd ro Γ Ψ lk_tc_check.body (cfg.base.tc, e, lp, ()) m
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
      Func.wpRoInd ro Γ Ψ lk_tc_ensure_sort_core.body (cfg.base.tc, e, s, ()) m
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
      Func.wpRoInd ro Γ Ψ lk_tc_is_prop.body (cfg.base.tc, e, ()) m
        (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (res = 1#32 →
            (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
            ∃ e', TrExprS env lkenv lps Δ eE e' ∧
              HasTypeCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False)
                lps.length v Δ.toVCtx e' (.sort .zero))) X) ∧
    (∀ {H S Fr k Δ lps e s x' e' w m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → (s = 0#64 ∨ S s) →
      denVOfHC (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lkenv lps v H Δ e e' →
      HasTypeCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx x' e' →
      HasTypeCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e'
        (.sort w) →
      Γ "lk_tc_ensure_sort" [i64, i64, i64] [i64] (cfg.base.tc, e, s, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
              lkLevelToVLevel lps uE = some u' ∧
              HasTypeCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False)
                lps.length v Δ.toVCtx x' (.sort u'))) X) ∧
    (∀ {H S Fr k Δ lps e lp eE m X}, okV lps → SfAssemblyInvLp0 cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → LiveExprIn H e eE → LiveLpsIn H lp lps →
      LkExprLevelsBound (fun _ => True) bud env lps v eE →
      Γ "lk_tc_check" [i64, i64, i64] [i64] (cfg.base.tc, e, lp, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvLp0 cfg Ψ H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            TcInferPostCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False)
              lkenv lps v H' Δ eE r)) X) := by
  have h := sfMaster_lkTcFullWithLive_sound (ro := ro) I R
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_, h.2.2.2.2.2.1, ?_, h.2.2.2.2.2.2.2⟩
  · intro H S Fr k Δ lps e s x' e' w m X hv hm hfp hSe hSs hd hx heT
    exact wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ hg => hg)
      (fun _ _ _ _ _ _ _ hp => hp)
      (fun (r, ()) m' ⟨H', hbr, hm', hr⟩ => ⟨H', hbr, hm', fun hr0 =>
        let ⟨hfr, uE, u', hwf, hdu, huL, _, hT⟩ := hr hr0
        ⟨hfr, uE, u', hwf, hdu, huL, hT⟩⟩)
      (fun _ _ _ _ hx' => hx') _ m (h.2.2.2.2.1 hv hm hfp hSe hSs hd trivial hx heT)
  · intro H S Fr k Δ lps e s x' e' w m X hv hm hfp hSe hSs hd hx heT
    exact sfCbFullEnv_alg_sub_master ro Ψ Γrem _ _ _ _ _ _ _
      (sfCbFullEnv_lift_assembly ro Ψ (envOr (sfAlgAllCompiledEnv Ψ) Γrem) (by decide)
        (sfAsmCallSpec_ensureSort_mono Ψ (envOr (sfAlgAllCompiledEnv Ψ) Γrem) _ _ _ _
          (fun _ _ _ _ => False) (fun _ _ _ _ => False)
          (sfUnified_lk_tc_ensure_sort_sound (sfZeroAlg_waveEBundle_of_meta cfg Ψ Γrem I R)
            hv hm hfp hSe hSs hd trivial hx heT)
          fun (r, ()) m' ⟨H', hbr, hm', hr⟩ => ⟨H', hbr, hm', fun hr0 =>
            let ⟨hfr, uE, u', hwf, hdu, huL, _, hT⟩ := hr hr0
            ⟨hfr, uE, u', hwf, hdu, huL, hT⟩⟩))

/-- **Master Real Compiled `lk_sf_ad_check` Theorem (`sfMaster_real_ad_check_of_bundle`):**
Lifts `SF-E3-CbBridge`'s `sfCb_real_ad_check_of_bundle` (single-owned `HooksMem`, live Mode-V
habitable, `SfAssemblyInvLp0Diag`) directly onto zero-shadowing `725`-fn
`sfMasterTcCbEnv ro Ψ Γrem`! -/
theorem sfMaster_real_ad_check_of_bundle {InBound bud env oc lkenv v okV ro Ψ Γrem}
    {rt pool st envP envVer ctx hooks mrd fuel outErr : BitVec 64}
    {le pad safety oldErr : BitVec 32} {natMax : BitVec 64} {M : Nat} {R_env : BitVec 64 → Nat}
    {H : LkHeapMap} {S : BitVec 64 → Prop} {A_base : AllocMap}
    {HooksMem F_base : Mem 64 → Prop}
    {lps : List LkName} {e lp : BitVec 64} {eE : LkExpr}
    {cs0 : SfTcCaches} {ngPfx0 ngIdx0 : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hctx : ctx ≠ 0#64) (hst : st ≠ 0#64) (henv : envP ≠ 0#64) (hrtNe : rt ≠ 0#64)
    (hout0 : outErr ≠ 0#64) (hFrBase : LkExtFramed A_base F_base)
    (hEnter : ∀ (tc : BitVec 64) (cap : Nat) (_htc0 : tc ≠ 0#64) (_htcAl : tc.toNat % 16 = 0)
        (_h120 : 120 ≤ cap) (_hfit : cap ≤ 2 ^ 64)
        (_hA0 : A_base tc = none) (_hCs0Tc : cs0.bufLive tc = none) (m2 : Mem 64),
      (LkTwoZoneExtInv rt H LkPersistMap.empty ((allocMapUnion cs0.bufLive A_base).insert tc cap) ⋆
       lkTypeCheckerMem tc st 1#64 0#64 pool safety 0#32 0#64 0#64
         (if mrd = 0#64 then 4096#64 else mrd)
         (if fuel = 0#64 then 100000000#64 else fuel)
         0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
       region (tc + 120#64) (cap - 120) ⋆
       cell (t := i32) outErr oldErr ⋆
       lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
       lkNameGenMem (st + 24#64) ngPfx0 ngIdx0 ⋆ cs0.mem st ⋆
       cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkEnvLiveMemVerCov H R_env envP envVer lkenv ⋆ HooksMem ⋆ F_base) m2 →
      ∃ (htc8 : tc + 8#64 ≠ 0#64) (k : Nat),
        let cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV :=
          { base := { tc, st, rt, pool, envP, envVer, hooks, defSafety := safety, natMax, M,
                      tc8Ne := htc8, rtNe := hrtNe },
            R_env, envPNe := henv }
        let Fr : SfAssemblyFrame :=
          ⟨⟨A_base.insert tc cap,
            region (tc + 120#64) (cap - 120) ⋆ cell (t := i32) outErr oldErr ⋆
            (lkSfCtxMem ctx st hooks mrd fuel le pad ⋆ F_base)⟩,
           none⟩
        SfAssemblyInvLp0Diag cfg Ψ H H Fr .empty lps k m2)
    (hCheck : ∀ (tc : BitVec 64) (cap : Nat) (_htc0 : tc ≠ 0#64) (_htcAl : tc.toNat % 16 = 0)
        (_h120 : 120 ≤ cap) (_hfit : cap ≤ 2 ^ 64)
        (_hA0 : A_base tc = none) (_hCs0Tc : cs0.bufLive tc = none)
        (htc8 : tc + 8#64 ≠ 0#64) (k : Nat) (m2 : Mem 64),
      let cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV :=
        { base := { tc, st, rt, pool, envP, envVer, hooks, defSafety := safety, natMax, M,
                    tc8Ne := htc8, rtNe := hrtNe },
          R_env, envPNe := henv }
      let Fr : SfAssemblyFrame :=
        ⟨⟨A_base.insert tc cap,
          region (tc + 120#64) (cap - 120) ⋆ cell (t := i32) outErr oldErr ⋆
          (lkSfCtxMem ctx st hooks mrd fuel le pad ⋆ F_base)⟩,
         none⟩
      (LkTwoZoneExtInv rt H LkPersistMap.empty ((allocMapUnion cs0.bufLive A_base).insert tc cap) ⋆
       lkTypeCheckerMem tc st 1#64 0#64 pool safety 0#32 0#64 0#64
         (if mrd = 0#64 then 4096#64 else mrd)
         (if fuel = 0#64 then 100000000#64 else fuel)
         0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
       region (tc + 120#64) (cap - 120) ⋆
       cell (t := i32) outErr oldErr ⋆
       lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
       lkNameGenMem (st + 24#64) ngPfx0 ngIdx0 ⋆ cs0.mem st ⋆
       cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkEnvLiveMemVerCov H R_env envP envVer lkenv ⋆ HooksMem ⋆ F_base) m2 →
      SfAssemblyInvLp0Diag cfg Ψ H H Fr .empty lps k m2 →
      sfFullTcEnv Ψ Γrem "lk_tc_check" [i64, i64, i64] [i64] (tc, e, lp, ()) m2
        (fun (r, ()) m' => ∃ H' H_cl, BorrowStepH S H H_cl ∧
          SfAssemblyInvLp0Diag cfg Ψ H' H_cl Fr .empty lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H_cl S r ∧
            TcInferPostCastB InBound bud env oc lkenv lps v H_cl .empty eE r))
        (fun _ _ _ _ => False))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMapUnion cs0.bufLive A_base) ⋆
      cell (t := i32) outErr oldErr ⋆
      lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
      lkNameGenMem (st + 24#64) ngPfx0 ngIdx0 ⋆ cs0.mem st ⋆
      cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      lkEnvLiveMemVerCov H R_env envP envVer lkenv ⋆ HooksMem ⋆ F_base) m)
    (hOomQ : ∀ m2,
      (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMapUnion cs0.bufLive A_base) ⋆
       cell (t := i32) outErr 15#32 ⋆
       lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
       lkNameGenMem (st + 24#64) ngPfx0 ngIdx0 ⋆ cs0.mem st ⋆
       cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkEnvLiveMemVerCov H R_env envP envVer lkenv ⋆ HooksMem ⋆ F_base) m2 → Q (0#64, ()) m2)
    (hQ : ∀ (raw : BitVec 64) (errW : BitVec 32) (H' : LkHeapMap) (cs : SfTcCaches)
        (ngP ngI : BitVec 64) (m4 : Mem 64),
      BorrowStepH S H H' →
      (raw ≠ 0#64 → FreshOwnedH H H' S raw ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' .empty eE raw) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A_base) ⋆
       cell (t := i32) outErr errW ⋆
       lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
       lkNameGenMem (st + 24#64) ngP ngI ⋆ cs.mem st ⋆
       cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkEnvLiveMemVerCov H' R_env envP envVer lkenv ⋆
       (fun mH => ∃ (tc : BitVec 64) (htc8 : tc + 8#64 ≠ 0#64),
         SfUnifiedHooksMem
           ({ base := { tc, st, rt, pool, envP, envVer, hooks, defSafety := safety, natMax, M,
                        tc8Ne := htc8, rtNe := hrtNe },
              R_env, envPNe := henv } : SfUnifiedTcCfg InBound bud env oc lkenv v okV) Ψ mH) ⋆
       F_base) m4 →
      Q (raw, ()) m4) :
    sfMasterTcCbEnv ro Ψ Γrem "lk_sf_ad_check" [i64, i64, i32, i64, i64, i64] [i64]
      (ctx, envP, safety, e, lp, outErr, ()) m Q X :=
  sfCbFullEnv_alg_sub_master ro Ψ Γrem _ _ _ _ _ _ _
    (sfCb_real_ad_check_of_bundle hctx hst henv hrtNe hout0 hFrBase hEnter hCheck hm hOomQ hQ)

/-- **Zero-Algebraic + Meta1 + Meta2 `lk_sf_ad_check` Composition
(`sfMaster_real_ad_check_of_zeroAlg`):**
Discharges `lk_tc_check`'s `SfAssemblyInvLp0` soundness directly from `SfZeroAlgMetaInput` +
`SfZeroAlgRemExt` via `sfCb_lk_tc_check_from_lp0_sound`, paired with a per-call
post-`lk_sf_alloc_tc` diagnostic drop-safety refinement `hCheckDiag` (matching
`SfLp0ReadOnlyTransfer`, NEVER quantifying over unconstrained `SfAssemblyInvLp0` diagnostic
fields!)! -/
theorem sfMaster_real_ad_check_of_zeroAlg {InBound budSub bud env lkenv v okV ro Ψ Γrem Hsem Msem}
    {rt pool st envP envVer ctx hooks mrd fuel outErr : BitVec 64}
    {le pad safety oldErr : BitVec 32} {natMax : BitVec 64} {M : Nat} {R_env : BitVec 64 → Nat}
    {H : LkHeapMap} {S : BitVec 64 → Prop} {A_base : AllocMap}
    {HooksMem F_base : Mem 64 → Prop}
    {lps : List LkName} {e lp : BitVec 64} {eE : LkExpr}
    {cs0 : SfTcCaches} {ngPfx0 ngIdx0 : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hctx : ctx ≠ 0#64) (hst : st ≠ 0#64) (henv : envP ≠ 0#64) (hrtNe : rt ≠ 0#64)
    (hout0 : outErr ≠ 0#64) (hFrBase : LkExtFramed A_base F_base)
    (hv : okV lps) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e eE) (hdlp : LiveLpsIn H lp lps)
    (hLvlB : LkExprLevelsBound InBound bud env lps v eE)
    (I : SfZeroAlgMetaInput InBound budSub bud env lkenv v Hsem Msem)
    (hR : ∀ (tc : BitVec 64) (htc8 : tc + 8#64 ≠ 0#64),
      SfZeroAlgRemExt
        ({ base := { tc, st, rt, pool, envP, envVer, hooks, defSafety := safety, natMax, M,
                     tc8Ne := htc8, rtNe := hrtNe },
           R_env, envPNe := henv } :
          SfUnifiedTcCfg InBound bud env (fun _ _ _ _ _ _ => False) lkenv v okV) Ψ Γrem)
    (hCheckDiag : ∀ (tc : BitVec 64) (cap : Nat) (_htc0 : tc ≠ 0#64) (_htcAl : tc.toNat % 16 = 0)
        (_h120 : 120 ≤ cap) (_hfit : cap ≤ 2 ^ 64)
        (_hA0 : A_base tc = none) (_hCs0Tc : cs0.bufLive tc = none)
        (htc8 : tc + 8#64 ≠ 0#64) (k : Nat) (m2 : Mem 64),
      let cfg : SfUnifiedTcCfg InBound bud env (fun _ _ _ _ _ _ => False) lkenv v okV :=
        { base := { tc, st, rt, pool, envP, envVer, hooks, defSafety := safety, natMax, M,
                    tc8Ne := htc8, rtNe := hrtNe },
          R_env, envPNe := henv }
      let Fr : SfAssemblyFrame :=
        ⟨⟨A_base.insert tc cap,
          region (tc + 120#64) (cap - 120) ⋆ cell (t := i32) outErr oldErr ⋆
          (lkSfCtxMem ctx st hooks mrd fuel le pad ⋆ F_base)⟩,
         none⟩
      (LkTwoZoneExtInv rt H LkPersistMap.empty ((allocMapUnion cs0.bufLive A_base).insert tc cap) ⋆
       lkTypeCheckerMem tc st 1#64 0#64 pool safety 0#32 0#64 0#64
         (if mrd = 0#64 then 4096#64 else mrd)
         (if fuel = 0#64 then 100000000#64 else fuel)
         0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
       region (tc + 120#64) (cap - 120) ⋆
       cell (t := i32) outErr oldErr ⋆
       lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
       lkNameGenMem (st + 24#64) ngPfx0 ngIdx0 ⋆ cs0.mem st ⋆
       cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkEnvLiveMemVerCov H R_env envP envVer lkenv ⋆ HooksMem ⋆ F_base) m2 →
      SfAssemblyInvLp0Diag cfg Ψ H H Fr .empty lps k m2 →
      sfFullTcEnv Ψ Γrem "lk_tc_check" [i64, i64, i64] [i64] (tc, e, lp, ()) m2
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
          SfAssemblyInvLp0 cfg Ψ H' Fr .empty lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            TcInferPostCastB InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v H' .empty eE r))
        (fun _ _ _ _ => False) →
      sfFullTcEnv Ψ Γrem "lk_tc_check" [i64, i64, i64] [i64] (tc, e, lp, ()) m2
        (fun (r, ()) m' => ∃ H' H_cl, BorrowStepH S H H_cl ∧
          SfAssemblyInvLp0Diag cfg Ψ H' H_cl Fr .empty lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H_cl S r ∧
            TcInferPostCastB InBound bud env (fun _ _ _ _ _ _ => False)
              lkenv lps v H_cl .empty eE r))
        (fun _ _ _ _ => False))
    (hEnter : ∀ (tc : BitVec 64) (cap : Nat) (_htc0 : tc ≠ 0#64) (_htcAl : tc.toNat % 16 = 0)
        (_h120 : 120 ≤ cap) (_hfit : cap ≤ 2 ^ 64)
        (_hA0 : A_base tc = none) (_hCs0Tc : cs0.bufLive tc = none) (m2 : Mem 64),
      (LkTwoZoneExtInv rt H LkPersistMap.empty ((allocMapUnion cs0.bufLive A_base).insert tc cap) ⋆
       lkTypeCheckerMem tc st 1#64 0#64 pool safety 0#32 0#64 0#64
         (if mrd = 0#64 then 4096#64 else mrd)
         (if fuel = 0#64 then 100000000#64 else fuel)
         0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
       region (tc + 120#64) (cap - 120) ⋆
       cell (t := i32) outErr oldErr ⋆
       lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
       lkNameGenMem (st + 24#64) ngPfx0 ngIdx0 ⋆ cs0.mem st ⋆
       cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkEnvLiveMemVerCov H R_env envP envVer lkenv ⋆ HooksMem ⋆ F_base) m2 →
      ∃ (htc8 : tc + 8#64 ≠ 0#64) (k : Nat),
        let cfg : SfUnifiedTcCfg InBound bud env (fun _ _ _ _ _ _ => False) lkenv v okV :=
          { base := { tc, st, rt, pool, envP, envVer, hooks, defSafety := safety, natMax, M,
                      tc8Ne := htc8, rtNe := hrtNe },
            R_env, envPNe := henv }
        let Fr : SfAssemblyFrame :=
          ⟨⟨A_base.insert tc cap,
            region (tc + 120#64) (cap - 120) ⋆ cell (t := i32) outErr oldErr ⋆
            (lkSfCtxMem ctx st hooks mrd fuel le pad ⋆ F_base)⟩,
           none⟩
        SfAssemblyInvLp0Diag cfg Ψ H H Fr .empty lps k m2)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMapUnion cs0.bufLive A_base) ⋆
      cell (t := i32) outErr oldErr ⋆
      lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
      lkNameGenMem (st + 24#64) ngPfx0 ngIdx0 ⋆ cs0.mem st ⋆
      cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      lkEnvLiveMemVerCov H R_env envP envVer lkenv ⋆ HooksMem ⋆ F_base) m)
    (hOomQ : ∀ m2,
      (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMapUnion cs0.bufLive A_base) ⋆
       cell (t := i32) outErr 15#32 ⋆
       lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
       lkNameGenMem (st + 24#64) ngPfx0 ngIdx0 ⋆ cs0.mem st ⋆
       cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkEnvLiveMemVerCov H R_env envP envVer lkenv ⋆ HooksMem ⋆ F_base) m2 → Q (0#64, ()) m2)
    (hQ : ∀ (raw : BitVec 64) (errW : BitVec 32) (H' : LkHeapMap) (cs : SfTcCaches)
        (ngP ngI : BitVec 64) (m4 : Mem 64),
      BorrowStepH S H H' →
      (raw ≠ 0#64 → FreshOwnedH H H' S raw ∧
        TcInferPostCastB InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v H' .empty eE raw) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A_base) ⋆
       cell (t := i32) outErr errW ⋆
       lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
       lkNameGenMem (st + 24#64) ngP ngI ⋆ cs.mem st ⋆
       cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkEnvLiveMemVerCov H' R_env envP envVer lkenv ⋆
       (fun mH => ∃ (tc : BitVec 64) (htc8 : tc + 8#64 ≠ 0#64),
         SfUnifiedHooksMem
           ({ base := { tc, st, rt, pool, envP, envVer, hooks, defSafety := safety, natMax, M,
                        tc8Ne := htc8, rtNe := hrtNe },
              R_env, envPNe := henv } :
             SfUnifiedTcCfg InBound bud env (fun _ _ _ _ _ _ => False) lkenv v okV) Ψ mH) ⋆
       F_base) m4 →
      Q (raw, ()) m4) :
    sfMasterTcCbEnv ro Ψ Γrem "lk_sf_ad_check" [i64, i64, i32, i64, i64, i64] [i64]
      (ctx, envP, safety, e, lp, outErr, ()) m Q X := by
  refine sfMaster_real_ad_check_of_bundle hctx hst henv hrtNe hout0 hFrBase hEnter ?_ hm hOomQ hQ
  intro tc cap htc0 htcAl h120 hfit hA0 hCs0Tc htc8 k m2 cfg _ hm2 hLp0D
  have hB := sfZeroAlg_waveEBundle_of_meta cfg Ψ Γrem I (hR tc htc8)
  have hChk := sfCb_lk_tc_check_from_lp0_sound (X := fun _ _ _ _ => False) hB hv hLp0D.1 hfp hSe hd
    hdlp hLvlB
  exact hCheckDiag tc cap htc0 htcAl h120 hfit hA0 hCs0Tc htc8 k m2 hm2 hLp0D hChk

/-- **Master Real Compiled `SF-3b` `lk_sf_ind_is_def_eq` Soundness
(`sfMaster_ind_is_def_eq_of_compiled`):**
Lifts `sfCb_ind_is_def_eq_of_compiled_wrapper` directly onto zero-shadowing `725`-fn
`sfMasterTcCbEnv ro Ψ Γrem`! -/
theorem sfMaster_ind_is_def_eq_of_compiled {InBound bud env oc lkenv v okV ro Ψ Γrem}
    {rt pool st envP envVer ctx hooks mrd fuel : BitVec 64} {le pad safety : BitVec 32}
    {natMax : BitVec 64} {M : Nat} {R_env : BitVec 64 → Nat}
    {H : LkHeapMap} {S : BitVec 64 → Prop} {A_base : AllocMap}
    {HooksMem F_base : Mem 64 → Prop}
    {lps : List LkName} {t s : BitVec 64} {tE sE : LkExpr} {t' s' A : VExpr}
    {cs0 : SfTcCaches} {ngPfx0 ngIdx0 : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hctx : ctx ≠ 0#64) (hst : st ≠ 0#64) (henv : envP ≠ 0#64) (hrtNe : rt ≠ 0#64)
    (hFrBase : LkExtFramed A_base F_base)
    (hv : okV lps) (hfp : LiveFootprint H S) (hSt : S t) (hSs : S s)
    (hdtE : LiveExprIn H t tE) (hdsE : LiveExprIn H s sE)
    (hlcT : UnivTcFullCicBase.lkExprLC tE) (hlcS : UnivTcFullCicBase.lkExprLC sE)
    (hcohT : TrExprCohSub InBound bud env oc lkenv lps v .empty tE)
    (hcohS : TrExprCohSub InBound bud env oc lkenv lps v .empty sE)
    (htrT : TrExprS env lkenv lps .empty tE t') (htrS : TrExprS env lkenv lps .empty sE s')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v .empty tE sE t' s' A)
    (hLp0 : ∀ (tc : BitVec 64) (htc8 : tc + 8#64 ≠ 0#64),
      SfLp0ReadOnlyTransfer
        ({ base := { tc, st, rt, pool, envP, envVer, hooks, defSafety := safety, natMax, M,
                     tc8Ne := htc8, rtNe := hrtNe },
           R_env, envPNe := henv } : SfUnifiedTcCfg InBound bud env oc lkenv v okV)
        Ψ (envOr (sfAlgAllCompiledEnv Ψ) Γrem))
    (hEnter : ∀ (tc : BitVec 64) (cap : Nat) (_htc0 : tc ≠ 0#64) (_htcAl : tc.toNat % 16 = 0)
        (_h120 : 120 ≤ cap) (_hfit : cap ≤ 2 ^ 64)
        (_hA0 : A_base tc = none) (_hCs0Tc : cs0.bufLive tc = none) (m2 : Mem 64),
      (LkTwoZoneExtInv rt H LkPersistMap.empty ((allocMapUnion cs0.bufLive A_base).insert tc cap) ⋆
       lkTypeCheckerMem tc st 1#64 0#64 pool safety 0#32 0#64 0#64
         (if mrd = 0#64 then 4096#64 else mrd)
         (if fuel = 0#64 then 100000000#64 else fuel)
         0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
       region (tc + 120#64) (cap - 120) ⋆
       lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
       lkNameGenMem (st + 24#64) ngPfx0 ngIdx0 ⋆ cs0.mem st ⋆
       cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkEnvLiveMemVerCov H R_env envP envVer lkenv ⋆ HooksMem ⋆ F_base) m2 →
      ∃ (htc8 : tc + 8#64 ≠ 0#64) (k : Nat),
        let cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV :=
          { base := { tc, st, rt, pool, envP, envVer, hooks, defSafety := safety, natMax, M,
                      tc8Ne := htc8, rtNe := hrtNe },
            R_env, envPNe := henv }
        let Fr : SfAssemblyFrame :=
          ⟨⟨A_base.insert tc cap,
            region (tc + 120#64) (cap - 120) ⋆ lkSfCtxMem ctx st hooks mrd fuel le pad ⋆ F_base⟩,
           none⟩
        SfAssemblyInvLp0Diag cfg Ψ H H Fr .empty lps k m2)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMapUnion cs0.bufLive A_base) ⋆
      lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
      lkNameGenMem (st + 24#64) ngPfx0 ngIdx0 ⋆ cs0.mem st ⋆
      cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      lkEnvLiveMemVerCov H R_env envP envVer lkenv ⋆ HooksMem ⋆ F_base) m)
    (hOomQ : ∀ m2,
      (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMapUnion cs0.bufLive A_base) ⋆
       lkSfCtxMem ctx st hooks mrd fuel 15#32 pad ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
       lkNameGenMem (st + 24#64) ngPfx0 ngIdx0 ⋆ cs0.mem st ⋆
       cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkEnvLiveMemVerCov H R_env envP envVer lkenv ⋆ HooksMem ⋆ F_base) m2 → Q (2#32, ()) m2)
    (hQ : ∀ (res leW : BitVec 32) (H' : LkHeapMap) (cs : SfTcCaches) (ngP ngI : BitVec 64)
        (m4 : Mem 64),
      BorrowStepH S H H' →
      (res = 1#32 → IsDefEqCastB InBound bud env oc lps.length v [] t' s' A) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A_base) ⋆
       lkSfCtxMem ctx st hooks mrd fuel leW pad ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
       lkNameGenMem (st + 24#64) ngP ngI ⋆ cs.mem st ⋆
       cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkEnvLiveMemVerCov H' R_env envP envVer lkenv ⋆
       (fun mH => ∃ (tc : BitVec 64) (htc8 : tc + 8#64 ≠ 0#64),
         SfUnifiedHooksMem
           ({ base := { tc, st, rt, pool, envP, envVer, hooks, defSafety := safety, natMax, M,
                        tc8Ne := htc8, rtNe := hrtNe },
              R_env, envPNe := henv } : SfUnifiedTcCfg InBound bud env oc lkenv v okV) Ψ mH) ⋆
       F_base) m4 →
      Q (res, ()) m4) :
    sfMasterTcCbEnv ro Ψ Γrem "lk_sf_ind_is_def_eq" [i64, i64, i64, i32, i64, i64] [i32]
      (ctx, envP, 0#64, safety, t, s, ()) m Q X :=
  sfCbFullEnv_alg_sub_master ro Ψ Γrem _ _ _ _ _ _ _
    (sfCb_ind_is_def_eq_of_compiled_wrapper hctx hst henv hrtNe hFrBase hv hfp hSt hSs hdtE hdsE
      hlcT hlcS hcohT hcohS htrT htrS hpair hLp0 hEnter hm hOomQ hQ)

/-! ## 2. Master Unified Callback Bridge (`SfMasterCbBridgeH`) & `TcSoundOpsBCast` -/

/-- **Unified `725`-Fn Compiled Callback Bridge (`SfMasterCbBridgeH`):**
Lifts `SF-E3-CbBridge`'s habitable Track-1 `SfCompiledCbBridgeH` directly onto zero-shadowing
`sfMasterTcCbEnv ro Ψ Γrem` (`cb_sub_master : EnvSub Γcb (sfMasterTcCbEnv ro Ψ Γrem)`), decoupling
`TcCastMeta` / `EnvUsesOnlyDeclared` so `SfZeroAlgMetaInput` discharges both automatically while
still allowing direct `0`-hypothesis instantiation on `VEnv.empty`! -/
structure SfMasterCbBridgeH (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (okVal : List Nat → Prop)
    (ro : RoState) (Ψ : CodeSpecEnv) (Γcb Γrem : Env)
    (rt pool st envPtr opsPtr : BitVec 64) (addrs : LkTcCallbackAddrs)
    (H0 : LkHeapMap) (Roots : BitVec 64 → Prop) (ExtFrame KeepMeta : Mem 64 → Prop)
    (lkenv : LkEnv) (lpsDecl : List LkName) (pinOn : Bool) : Prop where
  codeSpec_mono : CodeSpecMono Ψ
  codeSpec_all : CodeSpecAll Ψ
  cb_sub_master : EnvSub Γcb (sfMasterTcCbEnv ro Ψ Γrem)
  codeSpec_conforms : CodeSpec.Conforms ro Γcb Ψ
  okVal_nonempty : ∀ lps : List LkName, ∃ us, us.length = lps.length ∧ okVal us
  ro_check : ro.codeAddr "lk_sf_ad_check" = some addrs.checkFn
  ro_ensureSort : ro.codeAddr "lk_sf_ad_ensure_sort" = some addrs.ensureSortFn
  ro_isProp : ro.codeAddr "lk_sf_ad_is_prop" = some addrs.isPropFn
  ro_isDefEq : ro.codeAddr "lk_sf_ad_is_def_eq" = some addrs.isDefEqFn
  check_compiled :
    ∀ {lps : List LkName} {eE : LkExpr} {ePtr lpsPtr errPtr : BitVec 64}
      {m : Mem 64} {os : List (BitVec 64)} {Q : Post [i64]},
      let den := sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv
        lpsDecl pinOn
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denLps m lpsPtr lps → den.denExpr m ePtr eE →
      lps.Nodup → lkCheckNoMVarNoFVarPure eE = 0 → lkCheckNoLooseBVarsPure eE = true →
      (∀ us, us.length = lps.length → okVal us →
        LkExprLevelsBound InBound bud env lps (fun i => us.getD i 0) eE) →
      Ψ addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
        (addrs.tcCtx, envPtr, 1#32, ePtr, lpsPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ (H : LkHeapMap) (S : BitVec 64 → Prop),
        LiveFootprint H S ∧ S ePtr ∧ LiveExprIn H ePtr eE ∧ LiveLpsIn H lpsPtr lps ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub InBound bud env oc lkenv lps (fun i => us.getD i 0) .empty eE) ∧
        ∀ us, us.length = lps.length → okVal us →
          Γcb "lk_sf_ad_check" [i64, i64, i32, i64, i64, i64] [i64]
            (addrs.tcCtx, envPtr, 1#32, ePtr, lpsPtr, errPtr, ()) m
            (fun (raw, ()) m1 =>
              (∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
                ∃ H' rE, BorrowStepH S H H' ∧ LiveExprIn H' raw rE ∧
                  (∀ H'' rE', BorrowStepH S H H'' → LiveExprIn H'' raw rE' →
                    (lkConcreteHeapDen rt).cvalHeapOf opsPtr m1 H'' → rE' = rE) ∧
                  (lkConcreteHeapDen rt).cvalHeapOf opsPtr m1 H' ∧
                  (∀ r', TrExprS env lkenv lps .empty rE r' → den.denVExpr m1 raw r') ∧
                  TcInferPostCastB InBound bud env oc lkenv lps
                    (fun i => us.getD i 0) H' .empty eE raw ∧
                  den.denEnv m1 envPtr lkenv ∧
                  den.denOwn m1 envPtr lkenv (raw :: os) ∧
                  (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
                  (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v))
            (fun _ _ _ _ => False)
  ensureSort_compiled :
    ∀ {lps : List LkName} {eE : LkExpr} {e' sortE' : VExpr}
      {sortEPtr tyPtr errPtr : BitVec 64} {m : Mem 64} {os : List (BitVec 64)} {Q : Post [i64]},
      let den := sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv
        lpsDecl pinOn
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denVExpr m sortEPtr sortE' → den.denExpr m tyPtr eE →
      TrExprS env lkenv lps .empty eE e' →
      (∀ us, us.length = lps.length → okVal us →
        HasTypeCastB InBound bud env oc lps.length (fun i => us.getD i 0) [] e' sortE' ∧
        ∃ w, InBound (w.eval (fun i => us.getD i 0)) ∧
          HasTypeCastB InBound bud env oc lps.length
            (fun i => us.getD i 0) [] sortE' (.sort w)) →
      Ψ addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
        (addrs.tcCtx, envPtr, 1#32, sortEPtr, tyPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∀ us, us.length = lps.length → okVal us →
        Γcb "lk_sf_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
          (addrs.tcCtx, envPtr, 1#32, sortEPtr, tyPtr, errPtr, ()) m
          (fun (raw, ()) m1 =>
            (∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
              ∃ H' uE u', u'.WF lps.length ∧
                LiveExprIn H' raw (.sort uE) ∧
                (∀ H'' uE', LiveExprIn H'' raw (.sort uE') →
                  (lkConcreteHeapDen rt).cvalHeapOf opsPtr m1 H'' → uE' = uE) ∧
                (lkConcreteHeapDen rt).cvalHeapOf opsPtr m1 H' ∧
                lkLevelToVLevel lps uE = some u' ∧
                InBound (u'.eval (fun i => us.getD i 0)) ∧
                HasTypeCastB InBound bud env oc lps.length
                  (fun i => us.getD i 0) [] e' (.sort u') ∧
                den.denVExpr m1 raw (.sort u') ∧
                den.denEnv m1 envPtr lkenv ∧
                den.denOwn m1 envPtr lkenv (raw :: os) ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v))
          (fun _ _ _ _ => False)
  isProp_compiled :
    ∀ {lps : List LkName} {tyE : LkExpr} {ty' : VExpr} {u : VLevel}
      {tyPtr errPtr : BitVec 64} {m : Mem 64} {Q : Post [i32]},
      let den := sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv
        lpsDecl pinOn
      den.denEnv m envPtr lkenv → den.denExpr m tyPtr tyE →
      UnivTcFullCicBase.lkExprLC tyE → TrExprS env lkenv lps .empty tyE ty' →
      (∀ us, us.length = lps.length → okVal us →
        InBound (u.eval (fun i => us.getD i 0)) ∧
        HasTypeCastB InBound bud env oc lps.length (fun i => us.getD i 0) [] ty' (.sort u)) →
      Ψ addrs.isPropFn [i64, i64, i32, i64, i64] [i32]
        (addrs.tcCtx, envPtr, 1#32, tyPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∀ us, us.length = lps.length → okVal us →
        Γcb "lk_sf_ad_is_prop" [i64, i64, i32, i64, i64] [i32]
          (addrs.tcCtx, envPtr, 1#32, tyPtr, errPtr, ()) m
          (fun (r, ()) m1 =>
            (∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
              HasTypeCastB InBound bud env oc lps.length
                (fun i => us.getD i 0) [] ty' (.sort .zero) ∧
              den.denEnv m1 envPtr lkenv ∧
              (∀ p e, den.denExpr m p e → den.denExpr m1 p e))
          (fun _ _ _ _ => False)
  isDefEq_compiled :
    ∀ {lps : List LkName} {val' t' s' : VExpr} {u : VLevel}
      {tPtr sPtr errPtr : BitVec 64} {m : Mem 64} {os : List (BitVec 64)} {Q : Post [i32]},
      let den := sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv
        lpsDecl pinOn
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denVExpr m tPtr t' → den.denVExpr m sPtr s' →
      (∀ us, us.length = lps.length → okVal us →
        HasTypeCastB InBound bud env oc lps.length (fun i => us.getD i 0) [] val' t' ∧
        ∃ w, InBound (w.eval (fun i => us.getD i 0)) ∧
          HasTypeCastB InBound bud env oc lps.length (fun i => us.getD i 0) [] t' (.sort w)) →
      (∀ us, us.length = lps.length → okVal us →
        InBound (u.eval (fun i => us.getD i 0)) ∧
        HasTypeCastB InBound bud env oc lps.length (fun i => us.getD i 0) [] s' (.sort u)) →
      Ψ addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
        (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∀ us, us.length = lps.length → okVal us →
        Γcb "lk_sf_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
          (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m
          (fun (r, ()) m1 =>
            (∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
              IsDefEqCastB InBound bud env oc lps.length (fun i => us.getD i 0) [] t' s' (.sort u) ∧
              den.denEnv m1 envPtr lkenv ∧
              den.denOwn m1 envPtr lkenv os ∧
              (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v))
          (fun _ _ _ _ => False)

/-- Zero-friction lift of any `SF-E3-CbBridge` `SfCompiledCbBridgeH ... Γrem` directly into
`SfMasterCbBridgeH` on `sfMasterTcCbEnv ro Ψ Γrem`! -/
theorem SfMasterCbBridgeH.of_compiled {InBound bud env oc okVal ro Ψ Γcb Γrem rt pool st envPtr
    opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn}
    (hB : SfCompiledCbBridgeH InBound bud env oc okVal ro Ψ Γcb Γrem rt pool st envPtr opsPtr addrs
      H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn) :
    SfMasterCbBridgeH InBound bud env oc okVal ro Ψ Γcb Γrem rt pool st envPtr opsPtr addrs H0
      Roots ExtFrame KeepMeta lkenv lpsDecl pinOn where
  codeSpec_mono := hB.codeSpec_mono
  codeSpec_all := hB.codeSpec_all
  cb_sub_master := fun f as bs xs m Q X h =>
    sfCbFullEnv_sub_master ro Ψ Γrem f as bs xs m Q X (hB.cb_sub_compiled f as bs xs m Q X h)
  codeSpec_conforms := hB.codeSpec_conforms
  okVal_nonempty := hB.okVal_nonempty
  ro_check := hB.ro_check
  ro_ensureSort := hB.ro_ensureSort
  ro_isProp := hB.ro_isProp
  ro_isDefEq := hB.ro_isDefEq
  check_compiled := hB.check_compiled
  ensureSort_compiled := hB.ensureSort_compiled
  isProp_compiled := hB.isProp_compiled
  isDefEq_compiled := hB.isDefEq_compiled

/-- Zero-friction lift of any `SfCompiledCbBridgeH ... (envOr (sfAlgAllCompiledEnv Ψ) Γrem)`
directly into `SfMasterCbBridgeH` on `sfMasterTcCbEnv ro Ψ Γrem`! -/
theorem SfMasterCbBridgeH.of_compiled_alg {InBound bud env oc okVal ro Ψ Γcb Γrem rt pool st envPtr
    opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn}
    (hB : SfCompiledCbBridgeH InBound bud env oc okVal ro Ψ Γcb (envOr (sfAlgAllCompiledEnv Ψ) Γrem)
      rt pool st envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn) :
    SfMasterCbBridgeH InBound bud env oc okVal ro Ψ Γcb Γrem rt pool st envPtr opsPtr addrs H0
      Roots ExtFrame KeepMeta lkenv lpsDecl pinOn where
  codeSpec_mono := hB.codeSpec_mono
  codeSpec_all := hB.codeSpec_all
  cb_sub_master := fun f as bs xs m Q X h =>
    sfCbFullEnv_alg_sub_master ro Ψ Γrem f as bs xs m Q X (hB.cb_sub_compiled f as bs xs m Q X h)
  codeSpec_conforms := hB.codeSpec_conforms
  okVal_nonempty := hB.okVal_nonempty
  ro_check := hB.ro_check
  ro_ensureSort := hB.ro_ensureSort
  ro_isProp := hB.ro_isProp
  ro_isDefEq := hB.ro_isDefEq
  check_compiled := hB.check_compiled
  ensureSort_compiled := hB.ensureSort_compiled
  isProp_compiled := hB.isProp_compiled
  isDefEq_compiled := hB.isDefEq_compiled

/-- **Master `TcSoundOpsBCast` Theorem (`sfMaster_tcSoundOpsBCast_of_compiled`):**
Directly discharges ALL `4` declaration-checker callbacks (`check_cast`, `ensure_sort_cast`,
`is_prop_cast`, `is_def_eq_cast`) of `TcSoundOpsBCast` on `SF-3a`'s real `sfOpsLkHeapDenFramedWf`
from `SfMasterCbBridgeH` (`Γcb ≤ sfMasterTcCbEnv ro Ψ Γrem`) for ANY `InBound` (both bounded
`Sort 0..8` AND unbounded `InBound := fun _ => True`!)! -/
theorem sfMaster_tcSoundOpsBCast_of_compiled {InBound bud env oc okVal ro Ψ Γcb Γrem rt pool st
    envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn}
    (hUses : EnvUsesOnlyDeclared env) (hmE : TcCastMeta InBound bud env oc lkenv)
    (hB : SfMasterCbBridgeH InBound bud env oc okVal ro Ψ Γcb Γrem rt pool st envPtr opsPtr addrs H0
      Roots ExtFrame KeepMeta lkenv lpsDecl pinOn) :
    TcSoundOpsBCast InBound bud env oc okVal
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
      addrs Ψ lkenv envPtr where
  codeSpec_mono := hB.codeSpec_mono
  check_cast := fun {lps eE ePtr lpsPtr errPtr m os Q}
      hEnv hOwn hLps hExpr hnd hmv hlb hLvlB hSpec => by
    obtain ⟨H, S, _, _, _, _, hcohE, hRunAll⟩ :=
      hB.check_compiled hEnv hOwn hLps hExpr hnd hmv hlb hLvlB hSpec
    obtain ⟨us0, hlen0, hok0⟩ := hB.okVal_nonempty lps
    let ValIx := { us : List Nat // us.length = lps.length ∧ okVal us }
    haveI : Nonempty ValIx := ⟨⟨us0, hlen0, hok0⟩⟩
    let den := sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv
      lpsDecl pinOn
    have hPsiAll : ∀ i : ValIx,
        Ψ addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
          (addrs.tcCtx, envPtr, 1#32, ePtr, lpsPtr, errPtr, ()) m
          (fun (raw, ()) m1 =>
            (∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
              ∃ H' rE, BorrowStepH S H H' ∧ LiveExprIn H' raw rE ∧
                (∀ H'' rE', BorrowStepH S H H'' → LiveExprIn H'' raw rE' →
                  (lkConcreteHeapDen rt).cvalHeapOf opsPtr m1 H'' → rE' = rE) ∧
                (lkConcreteHeapDen rt).cvalHeapOf opsPtr m1 H' ∧
                (∀ r', TrExprS env lkenv lps .empty rE r' → den.denVExpr m1 raw r') ∧
                TcInferPostCastB InBound bud env oc lkenv lps
                  (fun j => i.1.getD j 0) H' .empty eE raw ∧
                den.denEnv m1 envPtr lkenv ∧
                den.denOwn m1 envPtr lkenv (raw :: os) ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v))
          (fun _ _ _ _ => False) := fun ⟨us, hlen, hok⟩ =>
      hB.codeSpec_conforms "lk_sf_ad_check" addrs.checkFn hB.ro_check _ _ _ m _ _
        (hRunAll us hlen hok)
    refine hB.codeSpec_mono _ _ _ _ _ _ _ (codeSpecAll_pair_forall hB.codeSpec_mono hB.codeSpec_all
      hSpec hPsiAll) ?_
    rintro ⟨raw, ⟨⟩⟩ m1 ⟨hQ, hAll⟩
    refine ⟨hQ, fun herr hraw => ?_⟩
    obtain ⟨H0', rE0, hbr0, _, hdet0, hcval0, hDenR0, hpost0, hEnv1, hOwn1, hExpr1, hVExpr1⟩ :=
      hAll ⟨us0, hlen0, hok0⟩ herr hraw
    obtain ⟨rE0', e', ty', _, hdr0', _, _, _, htrE, htrR, hT0, _, hty0S⟩ := hpost0
    have hr0Eq : rE0' = rE0 := hdet0 H0' rE0' hbr0 hdr0' hcval0
    subst hr0Eq
    have hwfE := (isDefEqCastB_wf hmE.metaCast.closed hT0).1
    have hwfTy := (isDefEqCastB_wf hmE.metaCast.closed hty0S).1
    have huseE :=
      (IsDefEqCastB.usesOnlyDeclared hUses (fun _ h => (List.not_mem_nil h).elim) hT0).1
    have huseTy :=
      (IsDefEqCastB.usesOnlyDeclared hUses (fun _ h => (List.not_mem_nil h).elim) hty0S).1
    refine ⟨e', ty', htrE, hDenR0 ty' htrR, hwfE, hwfTy, huseE, huseTy, ?_,
      hEnv1, hOwn1, hExpr1, hVExpr1⟩
    intro us hlen hok
    obtain ⟨H1', _, hbr1, _, _, hcval1, _, hpost1, _, _, _, _⟩ := hAll ⟨us, hlen, hok⟩ herr hraw
    obtain ⟨rE1', e1', ty1', u1, hdr1', _, hcohR1, _, htrE1, htrR1, hT1, hBu1, hty1S⟩ := hpost1
    have hrEq : rE1' = rE0' := hdet0 H1' rE1' hbr1 hdr1' hcval1
    have htrR' : TrExprS env lkenv lps .empty rE1' ty' := hrEq ▸ htrR
    have hEqE := hmE.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl .empty)
      htrE1 htrE ((hcohE us hlen hok).top e1' e' htrE1 htrE) hT1
    have hEqR := hmE.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl .empty)
      htrR1 htrR' (hcohR1.top ty1' ty' htrR1 htrR') hty1S
    exact ⟨.defeq hBu1 hEqR (IsDefEqCastB.refl_r hEqE), u1, hBu1, IsDefEqCastB.refl_r hEqR⟩
  ensure_sort_cast := fun {lps eE e' sortE' sortEPtr tyPtr errPtr m os Q} hEnv hOwn hSort hTy
      htrE hHasT hSpec => by
    obtain ⟨us0, hlen0, hok0⟩ := hB.okVal_nonempty lps
    let ValIx := { us : List Nat // us.length = lps.length ∧ okVal us }
    haveI : Nonempty ValIx := ⟨⟨us0, hlen0, hok0⟩⟩
    let den := sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv
      lpsDecl pinOn
    have hPsiAll : ∀ i : ValIx,
        Ψ addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
          (addrs.tcCtx, envPtr, 1#32, sortEPtr, tyPtr, errPtr, ()) m
          (fun (raw, ()) m1 =>
            (∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
              ∃ H' uE u', u'.WF lps.length ∧
                LiveExprIn H' raw (.sort uE) ∧
                (∀ H'' uE', LiveExprIn H'' raw (.sort uE') →
                  (lkConcreteHeapDen rt).cvalHeapOf opsPtr m1 H'' → uE' = uE) ∧
                (lkConcreteHeapDen rt).cvalHeapOf opsPtr m1 H' ∧
                lkLevelToVLevel lps uE = some u' ∧
                InBound (u'.eval (fun j => i.1.getD j 0)) ∧
                HasTypeCastB InBound bud env oc lps.length
                  (fun j => i.1.getD j 0) [] e' (.sort u') ∧
                den.denVExpr m1 raw (.sort u') ∧
                den.denEnv m1 envPtr lkenv ∧
                den.denOwn m1 envPtr lkenv (raw :: os) ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v))
          (fun _ _ _ _ => False) := fun ⟨us, hlen, hok⟩ =>
      hB.codeSpec_conforms "lk_sf_ad_ensure_sort" addrs.ensureSortFn hB.ro_ensureSort _ _ _ m _ _
        (hB.ensureSort_compiled hEnv hOwn hSort hTy htrE hHasT hSpec us hlen hok)
    refine hB.codeSpec_mono _ _ _ _ _ _ _ (codeSpecAll_pair_forall hB.codeSpec_mono hB.codeSpec_all
      hSpec hPsiAll) ?_
    rintro ⟨raw, ⟨⟩⟩ m1 ⟨hQ, hAll⟩
    refine ⟨hQ, fun herr hraw => ?_⟩
    obtain ⟨_, uE0, u', hwfU, _, hdet0, _, huL0, _, _, hDenS, hEnv1, hOwn1, hExpr1, hVExpr1⟩ :=
      hAll ⟨us0, hlen0, hok0⟩ herr hraw
    refine ⟨u', hwfU, fun us hlen hok => ?_, hDenS, hEnv1, hOwn1, hExpr1, hVExpr1⟩
    obtain ⟨H1', uE1, u1', _, hdu1, _, hcval1, huL1, hBu1, hT1, _, _, _, _, _⟩ :=
      hAll ⟨us, hlen, hok⟩ herr hraw
    have huEq : uE1 = uE0 := hdet0 H1' uE1 hdu1 hcval1
    subst huEq; rw [huL0] at huL1; injection huL1 with hEqU; subst hEqU
    exact ⟨hBu1, hT1⟩
  is_prop_cast := fun {lps tyE ty' u tyPtr errPtr m Q} hEnv hTy hlcTy htrTy hTySort hSpec => by
    obtain ⟨us0, hlen0, hok0⟩ := hB.okVal_nonempty lps
    let ValIx := { us : List Nat // us.length = lps.length ∧ okVal us }
    haveI : Nonempty ValIx := ⟨⟨us0, hlen0, hok0⟩⟩
    let den := sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv
      lpsDecl pinOn
    have hPsiAll : ∀ i : ValIx,
        Ψ addrs.isPropFn [i64, i64, i32, i64, i64] [i32]
          (addrs.tcCtx, envPtr, 1#32, tyPtr, errPtr, ()) m
          (fun (r, ()) m1 =>
            (∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
              HasTypeCastB InBound bud env oc lps.length
                (fun j => i.1.getD j 0) [] ty' (.sort .zero) ∧
              den.denEnv m1 envPtr lkenv ∧
              (∀ p e, den.denExpr m p e → den.denExpr m1 p e))
          (fun _ _ _ _ => False) := fun ⟨us, hlen, hok⟩ =>
      hB.codeSpec_conforms "lk_sf_ad_is_prop" addrs.isPropFn hB.ro_isProp _ _ _ m _ _
        (hB.isProp_compiled hEnv hTy hlcTy htrTy hTySort hSpec us hlen hok)
    refine hB.codeSpec_mono _ _ _ _ _ _ _ (codeSpecAll_pair_forall hB.codeSpec_mono hB.codeSpec_all
      hSpec hPsiAll) ?_
    rintro ⟨r, ⟨⟩⟩ m1 ⟨hQ, hAll⟩
    refine ⟨hQ, fun herr hr0 => ?_⟩
    obtain ⟨_, hEnv1, hExpr1⟩ := hAll ⟨us0, hlen0, hok0⟩ herr hr0
    exact ⟨fun us hlen hok => (hAll ⟨us, hlen, hok⟩ herr hr0).1, hEnv1, hExpr1⟩
  is_def_eq_cast := fun {lps val' t' s' u tPtr sPtr errPtr m os Q} hEnv hOwn hT hS hvalT hsSort
      hSpec => by
    obtain ⟨us0, hlen0, hok0⟩ := hB.okVal_nonempty lps
    let ValIx := { us : List Nat // us.length = lps.length ∧ okVal us }
    haveI : Nonempty ValIx := ⟨⟨us0, hlen0, hok0⟩⟩
    let den := sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv
      lpsDecl pinOn
    have hPsiAll : ∀ i : ValIx,
        Ψ addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
          (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m
          (fun (r, ()) m1 =>
            (∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
              IsDefEqCastB InBound bud env oc lps.length
                (fun j => i.1.getD j 0) [] t' s' (.sort u) ∧
              den.denEnv m1 envPtr lkenv ∧
              den.denOwn m1 envPtr lkenv os ∧
              (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v))
          (fun _ _ _ _ => False) := fun ⟨us, hlen, hok⟩ =>
      hB.codeSpec_conforms "lk_sf_ad_is_def_eq" addrs.isDefEqFn hB.ro_isDefEq _ _ _ m _ _
        (hB.isDefEq_compiled hEnv hOwn hT hS hvalT hsSort hSpec us hlen hok)
    refine hB.codeSpec_mono _ _ _ _ _ _ _ (codeSpecAll_pair_forall hB.codeSpec_mono hB.codeSpec_all
      hSpec hPsiAll) ?_
    rintro ⟨r, ⟨⟩⟩ m1 ⟨hQ, hAll⟩
    refine ⟨hQ, fun herr hr0 => ?_⟩
    obtain ⟨_, hEnv1, hOwn1, hVExpr1⟩ := hAll ⟨us0, hlen0, hok0⟩ herr hr0
    exact ⟨fun us hlen hok => ⟨u, (hsSort us hlen hok).1, (hAll ⟨us, hlen, hok⟩ herr hr0).1⟩,
      hEnv1, hOwn1, hVExpr1⟩

/-- Direct `SfZeroAlgMetaInput` corollary discharging BOTH `EnvUsesOnlyDeclared env` (via
`wfStd3CastB_to_cum`) AND `TcCastMeta` (via `I.base.to_castMeta`) automatically! -/
theorem sfMaster_tcSoundOpsBCast_of_zeroAlg {InBound budSub bud env okVal ro Ψ Γcb Γrem rt pool st
    envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn v Hsem Msem}
    (I : SfZeroAlgMetaInput InBound budSub bud env lkenv v Hsem Msem)
    (hB : SfMasterCbBridgeH InBound bud env (fun _ _ _ _ _ _ => False) okVal ro Ψ Γcb Γrem rt pool
      st envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn) :
    TcSoundOpsBCast InBound bud env (fun _ _ _ _ _ _ => False) okVal
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
      addrs Ψ lkenv envPtr := by
  obtain ⟨_, _, _, _, _, _, hUses, _⟩ := wfStd3CastB_to_cum I.base.htrEnv.wf_cast
  exact sfMaster_tcSoundOpsBCast_of_compiled hUses I.base.to_castMeta hB

/-- End-to-end `AddDecl` step soundness from `SfZeroAlgMetaInput` + `SfMasterCbBridgeH` on `SF-3a`'s
real `sfOpsLkHeapDenFramedWf` (`Sort 0..8`, headroom-guarded `uElim ≤ 7`, no struct-η inductives)!
-/
theorem sfMaster_addDeclStep_castB_sound_of_compiled
    {budSub bud : VBudget} {Γext Γcb Γrem : Env} {Ψ : RoState → CodeSpecEnv}
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envPtr declPtr opsPtr : BitVec 64}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {decl : LkDecl} {lpsDecl : List LkName} {pinOn : Bool}
    {okVal : List Nat → Prop} {m : Mem 64} {Q : Post [i32]}
    {v : Nat → Nat} {Hsem : SemHierarchy (fun k => k ≤ 8)} {Msem : VName → List Nat → Hsem.Val}
    (I : SfZeroAlgMetaInput (fun k => k ≤ 8) budSub bud env lkenv v Hsem Msem)
    (hal : EnvFreshAligned lkenv env) (hpol : Std3DeclPolicy env lkenv decl)
    (hB : SfMasterCbBridgeH (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) okVal ro (Ψ ro)
      Γcb Γrem rt pool st envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn)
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
  addDeclStep_castB_sound hΨm hcs I.base.htrEnv hal hpol
    (hstepNoTc (sfMaster_tcSoundOpsBCast_of_zeroAlg I hB)) hDen hPre

/-! ## 3. Master Unified Capstones (Bounded `Sort 0..8`, Unbounded, & `BetaSafe`) -/

/-- **Wave-E5 Master Bounded `Sort 0..8` Capstone
(`sfMaster_tcSoundOpsBCast_and_addDeclStep_bounded8`):**
Composes ALL `725` unique real compiled C0 functions (`sfMasterTcCbEnv`), `34/34` Wave-E3 targets
(`25` algebraic externs + `9` callback wrappers in `lkSfFullMod.fns`), `4` verbatim `AlgNatRec`
WHNF fields (`0` `Γrem`), real-C0 `LkLctxPushBagSafeH` (`SfZeroAlgStructExt`), `Meta1` + `Meta2` +
`DepthModel` (`SfZeroAlgMetaInput`), ALL `6 + 1` compiled TypeChecker entry points, literal
**`TcSoundOpsBCast`** on `SF-3a`'s real `sfOpsLkHeapDenFramedWf` (via habitable
`SfMasterCbBridgeH`, replacing refuted `SfAssemblyCallbackBridgeH`!), AND end-to-end
**`addDeclStep_castB_sound`** in ONE theorem!

**Candid scope (`SF-E4-TcZeroAlg-Aud` & `SF-E3-Meta2-Aud`):** because `SfZeroAlgMetaInput` requires
`WhnfRecSpineMetaCastB` + `DefEqsLamInvCastB` + `hNoEtaEnv`, at finite `Sort 0..8` it requires
headroom-guarded budgets (`uElim ≤ 7`, no struct-η inductives, e.g., `budMyIdOnly`/`budBoolId`/
`budNat7`) and is provably `→ False` on `budNat8`, `budEq8`, `budQuot8Top`, and `Cert.envPrelude`.
For unbounded `InBound := fun _ => True` (`0` `Sort 8` ceiling), see
`sfMaster_tcSoundOpsBCast_and_addDeclStep_unbounded`. -/
theorem sfMaster_tcSoundOpsBCast_and_addDeclStep_bounded8
    {budSub bud : VBudget} {Γext Γcb Γrem : Env} {Ψ : RoState → CodeSpecEnv}
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ ro p as bs))
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envPtr declPtr opsPtr : BitVec 64}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {decl : LkDecl} {lpsDecl : List LkName} {pinOn : Bool}
    {okVal : List Nat → Prop} {m : Mem 64} {Q : Post [i32]}
    {Hsem : SemHierarchy (fun k => k ≤ 8)} {Msem : VName → List Nat → Hsem.Val}
    (cfgOf : (v : Nat → Nat) →
      SfUnifiedTcCfg (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0))
    (hI : ∀ v, SfZeroAlgMetaInput (fun k => k ≤ 8) budSub bud env lkenv v Hsem Msem)
    (hR : ∀ v, SfZeroAlgRemExt (cfgOf v) (Ψ ro) Γrem)
    (hal : EnvFreshAligned lkenv env) (hpol : Std3DeclPolicy env lkenv decl)
    (hB : SfMasterCbBridgeH (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) okVal ro (Ψ ro)
      Γcb Γrem rt pool st envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn)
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
    (∀ nm as bs xs m0 Q0 X0, sfMasterTcCbClosedEnv ro (Ψ ro) nm as bs xs m0 Q0 X0 →
      ∃ f ∈ sfMasterTcCbMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd ro (sfMasterTcCbClosedEnv ro (Ψ ro)) (Ψ ro) f.body
          (has ▸ xs) m0 (fun r m' => Q0 (hrs ▸ r) m') X0) ∧
    ((∀ f ∈ sfCbWrapperFns, f.name ∉ sfFullCompiledTcMod.fns.map Fn.name) ∧
     (∀ f ∈ sfCbWrapperFns, f.name ∉ lkTcFullRecMod.fns.map Fn.name) ∧
     (∀ fn ∈ sfFullCompiledTcMod.fns, fn.name ∉ lkTcFullRecMod.fns.map Fn.name) ∧
     (sfCbWrapperFns.map Fn.name).Nodup) ∧
    (∀ f ∈ sfMasterAll34TargetFns, f ∈ lkSfFullMod.fns) ∧
    (∀ v, SfZeroAlgStructExt (cfgOf v) (Ψ ro)) ∧
    (∀ v,
      let Γ := sfMasterTcCbEnv ro (Ψ ro) Γrem
      (∀ {H S Fr k Δ lps e e' A m0 X0},
        (∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0) →
        SfAssemblyInvH (cfgOf v) (Ψ ro) H Fr Δ lps k m0 → LiveFootprint H S → S e →
        denVOfHC (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v H Δ e e' →
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx
          e' A →
        Func.wpRoInd ro Γ (Ψ ro) lk_tc_whnf.body ((cfgOf v).base.tc, e, ()) m0
          (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
            SfAssemblyInvH (cfgOf v) (Ψ ro) H' Fr Δ lps k m' ∧
            (r ≠ 0#64 → FreshOwnedH H H' S r ∧
              ∃ r', denVOfHC (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v H' Δ
                r r' ∧ IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                  lps.length v Δ.toVCtx e' r' A)) X0) ∧
      (∀ {H S Fr k Δ lps e eE m0 X0},
        (∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0) →
        SfAssemblyInvH (cfgOf v) (Ψ ro) H Fr Δ lps k m0 → LiveFootprint H S → S e →
        LiveExprIn H e eE → UnivTcFullCicBase.lkExprLC eE →
        TcInferPreCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ true
          eE →
        Func.wpRoInd ro Γ (Ψ ro) lk_tc_infer.body ((cfgOf v).base.tc, e, ()) m0
          (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
            SfAssemblyInvH (cfgOf v) (Ψ ro) H' Fr Δ lps k m' ∧
            (r ≠ 0#64 → FreshOwnedH H H' S r ∧
              TcInferPostCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                lkenv lps v H' Δ eE r)) X0) ∧
      (∀ {H S Fr k Δ lps t s tE sE t' s' A m0 X0},
        (∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0) →
        SfAssemblyInvH (cfgOf v) (Ψ ro) H Fr Δ lps k m0 → LiveFootprint H S → S t → S s →
        LiveExprIn H t tE → LiveExprIn H s sE →
        UnivTcFullCicBase.lkExprLC tE → UnivTcFullCicBase.lkExprLC sE →
        TrExprCohSub (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ tE →
        TrExprCohSub (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ sE →
        TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
        TcDefEqPairCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps v Δ tE sE t'
          s' A →
        Func.wpRoInd ro Γ (Ψ ro) lk_tc_is_def_eq.body ((cfgOf v).base.tc, t, s, ()) m0
          (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧
            SfAssemblyInvH (cfgOf v) (Ψ ro) H' Fr Δ lps k m' ∧
            (res = 1#32 → IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
              lps.length v Δ.toVCtx t' s' A)) X0) ∧
      (∀ {H S Fr k Δ lpsOld lps e lp eE m0 X0},
        (∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0) →
        SfAssemblyInvH (cfgOf v) (Ψ ro) H Fr Δ lpsOld k m0 → LiveFootprint H S → S e →
        LiveExprIn H e eE → LiveLpsIn H lp lps → lps = lpsOld →
        LkExprLevelsBound (fun k => k ≤ 8) bud env lps v eE →
        Func.wpRoInd ro Γ (Ψ ro) lk_tc_check.body ((cfgOf v).base.tc, e, lp, ()) m0
          (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
            SfAssemblyInvH (cfgOf v) (Ψ ro) H' Fr Δ lpsOld k m' ∧
            (r ≠ 0#64 → FreshOwnedH H H' S r ∧
              TcInferPostCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                lkenv lps v H' Δ eE r)) X0) ∧
      (∀ {H S Fr k Δ lps e s x' e' w m0 X0},
        (∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0) →
        SfAssemblyInvH (cfgOf v) (Ψ ro) H Fr Δ lps k m0 → LiveFootprint H S → S e →
        (s = 0#64 ∨ S s) →
        denVOfHC (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v H Δ e e' →
        w.eval v ≤ 8 →
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx
          x' e' →
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx
          e' (.sort w) →
        Func.wpRoInd ro Γ (Ψ ro) lk_tc_ensure_sort_core.body ((cfgOf v).base.tc, e, s, ()) m0
          (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
            SfAssemblyInvH (cfgOf v) (Ψ ro) H' Fr Δ lps k m' ∧
            (r ≠ 0#64 → FreshOwnedH H H' S r ∧
              ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
                lkLevelToVLevel lps uE = some u' ∧ u'.eval v ≤ 8 ∧
                HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                  lps.length v Δ.toVCtx x' (.sort u'))) X0) ∧
      (∀ {H S Fr k Δ lps e eE m0 X0},
        (∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0) →
        SfAssemblyInvH (cfgOf v) (Ψ ro) H Fr Δ lps k m0 → LiveFootprint H S → S e →
        LiveExprIn H e eE → UnivTcFullCicBase.lkExprLC eE →
        (TcInferPreCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ true
            eE ∨
          ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
        Func.wpRoInd ro Γ (Ψ ro) lk_tc_is_prop.body ((cfgOf v).base.tc, e, ()) m0
          (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧
            SfAssemblyInvH (cfgOf v) (Ψ ro) H' Fr Δ lps k m' ∧
            (res = 1#32 →
              (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
              ∃ e', TrExprS env lkenv lps Δ eE e' ∧
                HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                  lps.length v Δ.toVCtx e' (.sort .zero))) X0) ∧
      (∀ {H S Fr k Δ lps e s x' e' w m0 X0},
        (∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0) →
        SfAssemblyInvH (cfgOf v) (Ψ ro) H Fr Δ lps k m0 → LiveFootprint H S → S e →
        (s = 0#64 ∨ S s) →
        denVOfHC (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v H Δ e e' →
        w.eval v ≤ 8 →
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx
          x' e' →
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx
          e' (.sort w) →
        Γ "lk_tc_ensure_sort" [i64, i64, i64] [i64] ((cfgOf v).base.tc, e, s, ()) m0
          (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
            SfAssemblyInvH (cfgOf v) (Ψ ro) H' Fr Δ lps k m' ∧
            (r ≠ 0#64 → FreshOwnedH H H' S r ∧
              ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
                lkLevelToVLevel lps uE = some u' ∧ u'.eval v ≤ 8 ∧
                HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                  lps.length v Δ.toVCtx x' (.sort u'))) X0) ∧
      (∀ {H S Fr k Δ lps e lp eE m0 X0},
        (∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0) →
        SfAssemblyInvLp0 (cfgOf v) (Ψ ro) H Fr Δ lps k m0 → LiveFootprint H S → S e →
        LiveExprIn H e eE → LiveLpsIn H lp lps →
        LkExprLevelsBound (fun k => k ≤ 8) bud env lps v eE →
        Γ "lk_tc_check" [i64, i64, i64] [i64] ((cfgOf v).base.tc, e, lp, ()) m0
          (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
            SfAssemblyInvLp0 (cfgOf v) (Ψ ro) H' Fr Δ lps k m' ∧
            (r ≠ 0#64 → FreshOwnedH H H' S r ∧
              TcInferPostCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                lkenv lps v H' Δ eE r)) X0)) ∧
    TcSoundOpsBCast (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) okVal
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
      (fun _ _ _ _ => False) :=
  ⟨sfMasterTcCbEnv_sound ro (Ψ ro) hΨM, sfCbWrapperFns_disjoint_fullTc,
   sfMasterAll34Targets_mem_lkSfFullMod, fun v => sfZeroAlg_structExt_of_fullEnv (cfgOf v) (Ψ ro),
   fun v => sfMaster_lkTcFullWithLive_sound (ro := ro) (hI v) (hR v),
   sfMaster_tcSoundOpsBCast_of_zeroAlg (hI (fun _ => 0)) hB,
   sfMaster_addDeclStep_castB_sound_of_compiled hΨm hcs (hI (fun _ => 0)) hal hpol hB hstepNoTc
     hDen hPre⟩

/-- **Wave-E5 Master Unbounded Capstone
(`sfMaster_tcSoundOpsBCast_and_addDeclStep_unbounded`, `InBound := fun _ => True`,
`0` `Sort 8` ceiling!):**
Unbounded counterpart over ANY `Hsem : SemHierarchy (fun _ => True)` (no `uElim ≤ 7` ceiling;
requires no struct-η inductives), jointly proving `sfMasterTcCbEnv_sound` (`725` unique fns),
`sfCbWrapperFns_disjoint_fullTc`, `34/34` `lkSfFullMod.fns`, `SfZeroAlgStructExt`
(`LkLctxPushBagSafeH`), all `6 + 1` unbounded compiled TypeChecker entry points (+ null-`lparams`
`lk_tc_check` from `SfAssemblyInvLp0`) in `sfMasterTcCbEnv`, literal unbounded
**`TcSoundOpsBCast (fun _ => True)`** on `SF-3a`'s `sfOpsLkHeapDenFramedWf`, AND end-to-end
unbounded **`lk_env_add_decl.body`** (`DeclAddOutcomeUnbounded`)! -/
theorem sfMaster_tcSoundOpsBCast_and_addDeclStep_unbounded
    {budSub bud : VBudget} {Γext Γcb Γrem : Env} {Ψ : RoState → CodeSpecEnv}
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ ro p as bs))
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envPtr declPtr opsPtr : BitVec 64}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {decl : LkDecl} {lpsDecl : List LkName} {pinOn : Bool}
    {okVal : List Nat → Prop} {m : Mem 64} {Q : Post [i32]}
    {Hsem : SemHierarchy (fun _ => True)} {Msem : VName → List Nat → Hsem.Val}
    (cfgOf : (v : Nat → Nat) →
      SfUnifiedTcCfg (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0))
    (hI : ∀ v, SfZeroAlgMetaInput (fun _ => True) budSub bud env lkenv v Hsem Msem)
    (hR : ∀ v, SfZeroAlgRemExt (cfgOf v) (Ψ ro) Γrem)
    (htrStd3 : TrEnvStd3 lkenv env) (hhooks : WFStd3StdHooks env)
    (hal : EnvFreshAligned lkenv env) (hpol : Std3DeclPolicy env lkenv decl)
    (hB : SfMasterCbBridgeH (fun _ => True) bud env (fun _ _ _ _ _ _ => False) okVal ro (Ψ ro)
      Γcb Γrem rt pool st envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn)
    (hstepNoTc :
      TcSoundOpsBCast (fun _ => True) bud env (fun _ _ _ _ _ _ => False) okVal
        (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
        addrs (Ψ ro) lkenv envPtr →
      AddDeclStepFaithful false Γext Ψ ro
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
    (∀ v, SfZeroAlgStructExt (cfgOf v) (Ψ ro)) ∧
    (∀ v,
      let Γ := sfMasterTcCbEnv ro (Ψ ro) Γrem
      (∀ {H S Fr k Δ lps e e' A m0 X0},
        (∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0) →
        SfAssemblyInvH (cfgOf v) (Ψ ro) H Fr Δ lps k m0 → LiveFootprint H S → S e →
        denVOfHC (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lkenv lps v H Δ e e' →
        HasTypeCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx
          e' A →
        Func.wpRoInd ro Γ (Ψ ro) lk_tc_whnf.body ((cfgOf v).base.tc, e, ()) m0
          (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
            SfAssemblyInvH (cfgOf v) (Ψ ro) H' Fr Δ lps k m' ∧
            (r ≠ 0#64 → FreshOwnedH H H' S r ∧
              ∃ r', denVOfHC (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lkenv lps v H' Δ
                r r' ∧ IsDefEqCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False)
                  lps.length v Δ.toVCtx e' r' A)) X0) ∧
      (∀ {H S Fr k Δ lps e eE m0 X0},
        (∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0) →
        SfAssemblyInvH (cfgOf v) (Ψ ro) H Fr Δ lps k m0 → LiveFootprint H S → S e →
        LiveExprIn H e eE → UnivTcFullCicBase.lkExprLC eE →
        TcInferPreCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ true
          eE →
        Func.wpRoInd ro Γ (Ψ ro) lk_tc_infer.body ((cfgOf v).base.tc, e, ()) m0
          (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
            SfAssemblyInvH (cfgOf v) (Ψ ro) H' Fr Δ lps k m' ∧
            (r ≠ 0#64 → FreshOwnedH H H' S r ∧
              TcInferPostCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False)
                lkenv lps v H' Δ eE r)) X0) ∧
      (∀ {H S Fr k Δ lps t s tE sE t' s' A m0 X0},
        (∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0) →
        SfAssemblyInvH (cfgOf v) (Ψ ro) H Fr Δ lps k m0 → LiveFootprint H S → S t → S s →
        LiveExprIn H t tE → LiveExprIn H s sE →
        UnivTcFullCicBase.lkExprLC tE → UnivTcFullCicBase.lkExprLC sE →
        TrExprCohSub (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ tE →
        TrExprCohSub (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ sE →
        TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
        TcDefEqPairCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lps v Δ tE sE t'
          s' A →
        Func.wpRoInd ro Γ (Ψ ro) lk_tc_is_def_eq.body ((cfgOf v).base.tc, t, s, ()) m0
          (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧
            SfAssemblyInvH (cfgOf v) (Ψ ro) H' Fr Δ lps k m' ∧
            (res = 1#32 → IsDefEqCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False)
              lps.length v Δ.toVCtx t' s' A)) X0) ∧
      (∀ {H S Fr k Δ lpsOld lps e lp eE m0 X0},
        (∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0) →
        SfAssemblyInvH (cfgOf v) (Ψ ro) H Fr Δ lpsOld k m0 → LiveFootprint H S → S e →
        LiveExprIn H e eE → LiveLpsIn H lp lps → lps = lpsOld →
        LkExprLevelsBound (fun _ => True) bud env lps v eE →
        Func.wpRoInd ro Γ (Ψ ro) lk_tc_check.body ((cfgOf v).base.tc, e, lp, ()) m0
          (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
            SfAssemblyInvH (cfgOf v) (Ψ ro) H' Fr Δ lpsOld k m' ∧
            (r ≠ 0#64 → FreshOwnedH H H' S r ∧
              TcInferPostCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False)
                lkenv lps v H' Δ eE r)) X0) ∧
      (∀ {H S Fr k Δ lps e s x' e' w m0 X0},
        (∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0) →
        SfAssemblyInvH (cfgOf v) (Ψ ro) H Fr Δ lps k m0 → LiveFootprint H S → S e →
        (s = 0#64 ∨ S s) →
        denVOfHC (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lkenv lps v H Δ e e' →
        HasTypeCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx
          x' e' →
        HasTypeCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx
          e' (.sort w) →
        Func.wpRoInd ro Γ (Ψ ro) lk_tc_ensure_sort_core.body ((cfgOf v).base.tc, e, s, ()) m0
          (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
            SfAssemblyInvH (cfgOf v) (Ψ ro) H' Fr Δ lps k m' ∧
            (r ≠ 0#64 → FreshOwnedH H H' S r ∧
              ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
                lkLevelToVLevel lps uE = some u' ∧
                HasTypeCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False)
                  lps.length v Δ.toVCtx x' (.sort u'))) X0) ∧
      (∀ {H S Fr k Δ lps e eE m0 X0},
        (∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0) →
        SfAssemblyInvH (cfgOf v) (Ψ ro) H Fr Δ lps k m0 → LiveFootprint H S → S e →
        LiveExprIn H e eE → UnivTcFullCicBase.lkExprLC eE →
        (TcInferPreCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ true
            eE ∨
          ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
        Func.wpRoInd ro Γ (Ψ ro) lk_tc_is_prop.body ((cfgOf v).base.tc, e, ()) m0
          (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧
            SfAssemblyInvH (cfgOf v) (Ψ ro) H' Fr Δ lps k m' ∧
            (res = 1#32 →
              (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
              ∃ e', TrExprS env lkenv lps Δ eE e' ∧
                HasTypeCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False)
                  lps.length v Δ.toVCtx e' (.sort .zero))) X0) ∧
      (∀ {H S Fr k Δ lps e s x' e' w m0 X0},
        (∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0) →
        SfAssemblyInvH (cfgOf v) (Ψ ro) H Fr Δ lps k m0 → LiveFootprint H S → S e →
        (s = 0#64 ∨ S s) →
        denVOfHC (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lkenv lps v H Δ e e' →
        HasTypeCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx
          x' e' →
        HasTypeCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx
          e' (.sort w) →
        Γ "lk_tc_ensure_sort" [i64, i64, i64] [i64] ((cfgOf v).base.tc, e, s, ()) m0
          (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
            SfAssemblyInvH (cfgOf v) (Ψ ro) H' Fr Δ lps k m' ∧
            (r ≠ 0#64 → FreshOwnedH H H' S r ∧
              ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
                lkLevelToVLevel lps uE = some u' ∧
                HasTypeCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False)
                  lps.length v Δ.toVCtx x' (.sort u'))) X0) ∧
      (∀ {H S Fr k Δ lps e lp eE m0 X0},
        (∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0) →
        SfAssemblyInvLp0 (cfgOf v) (Ψ ro) H Fr Δ lps k m0 → LiveFootprint H S → S e →
        LiveExprIn H e eE → LiveLpsIn H lp lps →
        LkExprLevelsBound (fun _ => True) bud env lps v eE →
        Γ "lk_tc_check" [i64, i64, i64] [i64] ((cfgOf v).base.tc, e, lp, ()) m0
          (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
            SfAssemblyInvLp0 (cfgOf v) (Ψ ro) H' Fr Δ lps k m' ∧
            (r ≠ 0#64 → FreshOwnedH H H' S r ∧
              TcInferPostCastB (fun _ => True) bud env (fun _ _ _ _ _ _ => False)
                lkenv lps v H' Δ eE r)) X0)) ∧
    TcSoundOpsBCast (fun _ => True) bud env (fun _ _ _ _ _ _ => False) okVal
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
      addrs (Ψ ro) lkenv envPtr ∧
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (lkenv' : LkEnv) (env' : Spec.VEnv),
            (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl
              pinOn).denEnv m' envPtr lkenv' ∧
            DeclAddOutcomeUnbounded lkenv env decl lkenv' env'))
      (fun _ _ _ _ => False) :=
  let hTc := sfMaster_tcSoundOpsBCast_of_zeroAlg (hI (fun _ => 0)) hB
  ⟨sfMasterTcCbEnv_sound ro (Ψ ro) hΨM, sfCbWrapperFns_disjoint_fullTc,
   sfMasterAll34Targets_mem_lkSfFullMod, fun v => sfZeroAlg_structExt_of_fullEnv (cfgOf v) (Ψ ro),
   fun v => sfMaster_lkTcFullWithLive_top_sound (ro := ro) (hI v) (hR v),
   hTc, lk_env_add_decl_tr_cic_sound_unbounded hΨm hcs htrStd3 hhooks hal hpol
     (hstepNoTc hTc) hDen hPre⟩

/-- **Wave-E5 `BetaSafe` Full-Stack Capstone (`sfMaster_betaSafe_fullStack`):**
Wires `SF-E4-LctxScopeFix`'s `sfZeroAlg_lkTcFullWithLive_betaSafe_sound` + `WhnfRecSpineMetaCastB`-
free `21/21` `TcLowerDeepBetaSafeInvH` (`sfZeroAlg_tcLowerDeepBetaSafeInvH_of_rules`, `0`
`BetaOneSoundCastB`!) + minimal `.lam`-only `LamBetaSafeCastB` + `SfMasterCbBridgeH` directly onto
zero-shadowing `725`-fn `sfMasterTcCbEnv ro Ψ Γrem`!
(Note: `lamBetaSafeCastB_iff_betaOneSoundCastB` and `obstruct_lamBetaSafeCastB_quot_sort8` prove
`LamBetaSafeCastB` is mathematically sharp on `lean__tc_whnf_core_cached`'s `tag = 6#32` branch!)
-/
theorem sfMaster_betaSafe_fullStack {ro : RoState} {InBound bud env oc lkenv okVal Ψ Γcb Γrem}
    {rt pool st envPtr opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lpsDecl : List LkName} {pinOn : Bool}
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs))
    (hcl : env.Closed) (hUses : EnvUsesOnlyDeclared env)
    (happ : DefEqsAppInvCastB InBound bud env oc)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (cfgOf : (v : Nat → Nat) →
      SfUnifiedTcCfg InBound bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0))
    (hr : ∀ v, WhnfRecCicRulesCastB InBound bud env oc lkenv v)
    (hmS : ∀ v, TcDefEqStructCastBMeta InBound bud env oc lkenv v)
    (hdm : TcDeltaCastMeta InBound bud env oc lkenv)
    (hnoEta : ∀ nm iv, lkenv.find? nm = some (.inductInfo iv) → iv.hasEta = false)
    (hLamBS : ∀ v, LamBetaSafeCastB InBound bud env oc v)
    (hR : ∀ v, SfZeroAlgRemExt (cfgOf v) Ψ Γrem)
    (hB : SfMasterCbBridgeH InBound bud env oc okVal ro Ψ Γcb Γrem rt pool st envPtr opsPtr addrs H0
      Roots ExtFrame KeepMeta lkenv lpsDecl pinOn) :
    let Γ := sfMasterTcCbEnv ro Ψ Γrem
    (∀ nm as bs xs m0 Q0 X0, sfMasterTcCbClosedEnv ro Ψ nm as bs xs m0 Q0 X0 →
      ∃ f ∈ sfMasterTcCbMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd ro (sfMasterTcCbClosedEnv ro Ψ) Ψ f.body
          (has ▸ xs) m0 (fun r m' => Q0 (hrs ▸ r) m') X0) ∧
    (∀ f ∈ sfMasterAll34TargetFns, f ∈ lkSfFullMod.fns) ∧
    (∀ v, SfZeroAlgStructExt (cfgOf v) Ψ) ∧
    (∀ v, TcLowerDeepBetaSafeInvH SfAssemblyFrame InBound bud env oc lkenv v
      (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
      (cfgOf v).base.rt (cfgOf v).base.pool (cfgOf v).base.st (cfgOf v).base.tc
      (SfAssemblyInvH (cfgOf v) Ψ) (sfFullTcExtEnv Ψ Γrem)) ∧
    (∀ v,
      (∀ {H S Fr k Δ lps e e' A m X},
        (∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0) →
        SfAssemblyInvH (cfgOf v) Ψ H Fr Δ lps k m → LiveFootprint H S → S e →
        denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
        HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
        Func.wpRoInd ro Γ Ψ lk_tc_whnf.body ((cfgOf v).base.tc, e, ()) m
          (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
            SfAssemblyInvH (cfgOf v) Ψ H' Fr Δ lps k m' ∧
            (r ≠ 0#64 → FreshOwnedH H H' S r ∧
              ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
                IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A)) X) ∧
      (∀ {H S Fr k Δ lps e eE m X},
        (∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0) →
        SfAssemblyInvH (cfgOf v) Ψ H Fr Δ lps k m → LiveFootprint H S → S e →
        LiveExprIn H e eE → UnivTcFullCicBase.lkExprLC eE →
        TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE →
        Func.wpRoInd ro Γ Ψ lk_tc_infer.body ((cfgOf v).base.tc, e, ()) m
          (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
            SfAssemblyInvH (cfgOf v) Ψ H' Fr Δ lps k m' ∧
            (r ≠ 0#64 → FreshOwnedH H H' S r ∧
              TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r)) X) ∧
      (∀ {H S Fr k Δ lps t s tE sE t' s' A m X},
        (∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0) →
        SfAssemblyInvH (cfgOf v) Ψ H Fr Δ lps k m → LiveFootprint H S → S t → S s →
        LiveExprIn H t tE → LiveExprIn H s sE →
        UnivTcFullCicBase.lkExprLC tE → UnivTcFullCicBase.lkExprLC sE →
        TrExprCohSub InBound bud env oc lkenv lps v Δ tE →
        TrExprCohSub InBound bud env oc lkenv lps v Δ sE →
        TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
        TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A →
        Func.wpRoInd ro Γ Ψ lk_tc_is_def_eq.body ((cfgOf v).base.tc, t, s, ()) m
          (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧
            SfAssemblyInvH (cfgOf v) Ψ H' Fr Δ lps k m' ∧
            (res = 1#32 → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A)) X) ∧
      (∀ {H S Fr k Δ lpsOld lps e lp eE m X},
        (∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0) →
        SfAssemblyInvH (cfgOf v) Ψ H Fr Δ lpsOld k m → LiveFootprint H S → S e →
        LiveExprIn H e eE → LiveLpsIn H lp lps → lps = lpsOld →
        LkExprLevelsBound InBound bud env lps v eE →
        Func.wpRoInd ro Γ Ψ lk_tc_check.body ((cfgOf v).base.tc, e, lp, ()) m
          (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
            SfAssemblyInvH (cfgOf v) Ψ H' Fr Δ lpsOld k m' ∧
            (r ≠ 0#64 → FreshOwnedH H H' S r ∧
              TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r)) X) ∧
      (∀ {H S Fr k Δ lps e s x' e' w m X},
        (∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0) →
        SfAssemblyInvH (cfgOf v) Ψ H Fr Δ lps k m → LiveFootprint H S → S e → (s = 0#64 ∨ S s) →
        denVOfHC InBound bud env oc lkenv lps v H Δ e e' → InBound (w.eval v) →
        HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' e' →
        HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort w) →
        Func.wpRoInd ro Γ Ψ lk_tc_ensure_sort_core.body ((cfgOf v).base.tc, e, s, ()) m
          (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
            SfAssemblyInvH (cfgOf v) Ψ H' Fr Δ lps k m' ∧
            (r ≠ 0#64 → FreshOwnedH H H' S r ∧
              ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
                lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
                HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' (.sort u'))) X) ∧
      (∀ {H S Fr k Δ lps e eE m X},
        (∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0) →
        SfAssemblyInvH (cfgOf v) Ψ H Fr Δ lps k m → LiveFootprint H S → S e →
        LiveExprIn H e eE → UnivTcFullCicBase.lkExprLC eE →
        (TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE ∨
          ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
        Func.wpRoInd ro Γ Ψ lk_tc_is_prop.body ((cfgOf v).base.tc, e, ()) m
          (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧
            SfAssemblyInvH (cfgOf v) Ψ H' Fr Δ lps k m' ∧
            (res = 1#32 →
              (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
              ∃ e', TrExprS env lkenv lps Δ eE e' ∧
                HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort .zero))) X)) ∧
    TcSoundOpsBCast InBound bud env oc okVal
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
      addrs Ψ lkenv envPtr := by
  refine ⟨sfMasterTcCbEnv_sound ro Ψ hΨM, sfMasterAll34Targets_mem_lkSfFullMod,
    fun v => sfZeroAlg_structExt_of_fullEnv (cfgOf v) Ψ,
    fun v => sfZeroAlg_tcLowerDeepBetaSafeInvH_of_rules (cfgOf v) Ψ Γrem hMeta.castMeta (hr v)
      (sfAssembly_tcLowerCicInvH_of_compiled (cfgOf v) Ψ (envOr (sfAlgAllCompiledEnv Ψ) Γrem)
        hMeta (hR v).hrc)
      (hR v).haW (hR v).hInfPart,
    fun v => ?_,
    sfMaster_tcSoundOpsBCast_of_compiled hUses hMeta.castMeta hB⟩
  have h6 := sfZeroAlg_lkTcFullWithLive_betaSafe_sound (ro := ro) hcl happ hcur hMeta (hr v)
    (hmS v) hdm hnoEta (hLamBS v) (hR v)
  exact ⟨fun hv hm hfp hSe hd heT =>
      sfMasterTcCbEnv_lift_wpRoInd_fullTc (h6.1 hv hm hfp hSe hd heT),
    fun hv hm hfp hSe hd hlc hpre =>
      sfMasterTcCbEnv_lift_wpRoInd_fullTc (h6.2.1 hv hm hfp hSe hd hlc hpre),
    fun hv hm hfp hSt hSs hdt hds hlcT hlcS hcohT hcohS htrT htrS hpair =>
      sfMasterTcCbEnv_lift_wpRoInd_fullTc
        (h6.2.2.1 hv hm hfp hSt hSs hdt hds hlcT hlcS hcohT hcohS htrT htrS hpair),
    fun hv hm hfp hSe hd hdlp hΔ hLvlB =>
      sfMasterTcCbEnv_lift_wpRoInd_fullTc (h6.2.2.2.1 hv hm hfp hSe hd hdlp hΔ hLvlB),
    fun hv hm hfp hSe hSs hd hBw hx heT =>
      sfMasterTcCbEnv_lift_wpRoInd_fullTc (h6.2.2.2.2.1 hv hm hfp hSe hSs hd hBw hx heT),
    fun hv hm hfp hSe hd hlc hpre =>
      sfMasterTcCbEnv_lift_wpRoInd_fullTc (h6.2.2.2.2.2 hv hm hfp hSe hd hlc hpre)⟩

/-! ## 4. Stage-2 X64 Capstone Adapter (`SfMasterTcIndBridge`) -/

/-- **Stage-2 X64 Ready `SF-3a` + `SF-3b` Unified Bridge Adapter (`SfMasterTcIndBridge`):**
Bundles ALL `SF-3a` (`addDeclStep_castB_sound` + `TcSoundOpsBCast` on `sfOpsLkHeapDenFramedWf`) AND
`SF-3b` (`lk_sf_ind_is_def_eq` in zero-shadowing `725`-fn `sfMasterTcCbEnv`) contracts together
with `sfMasterTcCbEnv_sound` (`725` unique real C0 fns), `sfCbWrapperFns_disjoint_fullTc`, and
`34/34` `lkSfFullMod.fns` membership, ready for Stage-2 X64 capstone wiring! -/
structure SfMasterTcIndBridge (budSub bud : VBudget) (Γext Γrem : Env)
    (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (addrs : LkTcCallbackAddrs) (env : Spec.VEnv) (lkenv : LkEnv)
    (rt pool st envPtr opsPtr : BitVec 64)
    (H0 : LkHeapMap) (Roots : BitVec 64 → Prop) (ExtFrame KeepMeta : Mem 64 → Prop)
    (lpsDecl : List LkName) (pinOn : Bool) (okVal : List Nat → Prop) : Prop where
  master_sound :
    ∀ nm as bs xs m0 Q0 X0, sfMasterTcCbClosedEnv ro (Ψ ro) nm as bs xs m0 Q0 X0 →
      ∃ f ∈ sfMasterTcCbMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd ro (sfMasterTcCbClosedEnv ro (Ψ ro)) (Ψ ro) f.body
          (has ▸ xs) m0 (fun r m' => Q0 (hrs ▸ r) m') X0
  disjoint :
    (∀ f ∈ sfCbWrapperFns, f.name ∉ sfFullCompiledTcMod.fns.map Fn.name) ∧
    (∀ f ∈ sfCbWrapperFns, f.name ∉ lkTcFullRecMod.fns.map Fn.name) ∧
    (∀ fn ∈ sfFullCompiledTcMod.fns, fn.name ∉ lkTcFullRecMod.fns.map Fn.name) ∧
    (sfCbWrapperFns.map Fn.name).Nodup
  targets34_mem : ∀ f ∈ sfMasterAll34TargetFns, f ∈ lkSfFullMod.fns
  ro_ad_ops :
    ro.codeAddr "lk_sf_ad_check" = some addrs.checkFn ∧
    ro.codeAddr "lk_sf_ad_ensure_sort" = some addrs.ensureSortFn ∧
    ro.codeAddr "lk_sf_ad_is_prop" = some addrs.isPropFn ∧
    ro.codeAddr "lk_sf_ad_is_def_eq" = some addrs.isDefEqFn
  ro_ind_defEq : ro.codeAddr "lk_sf_ind_is_def_eq" = some addrs.indIsDefEqFn
  tcSoundOps :
    TcSoundOpsBCast (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) okVal
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
      addrs (Ψ ro) lkenv envPtr
  addDecl_sound :
    ∀ {declPtr : BitVec 64} {decl : LkDecl} {m : Mem 64} {Q : Post [i32]},
      Std3DeclPolicy env lkenv decl →
      (TcSoundOpsBCast (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) okVal
        (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
        addrs (Ψ ro) lkenv envPtr →
       AddDeclStepFaithfulCastB budSub bud (fun _ _ _ _ _ _ => False) Γext Ψ ro
        (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
        addrs env lkenv rt pool envPtr declPtr opsPtr decl m) →
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl
        pinOn).denEnv m envPtr lkenv →
      lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
        [i64, i64, i64, i64, i32, i64] [i32]
        (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False) →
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
        (fun _ _ _ _ => False)
  ind_is_def_eq_sound :
    ∀ {v : Nat → Nat} {okV : List LkName → Prop}
      {envVer ctx hooks mrd fuel : BitVec 64} {le pad safety : BitVec 32}
      {natMax : BitVec 64} {M : Nat} {R_env : BitVec 64 → Nat}
      {H : LkHeapMap} {S : BitVec 64 → Prop} {A_base : AllocMap}
      {HooksMem F_base : Mem 64 → Prop}
      {lps : List LkName} {t s : BitVec 64} {tE sE : LkExpr} {t' s' A : VExpr}
      {cs0 : SfTcCaches} {ngPfx0 ngIdx0 : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost},
      (hctx : ctx ≠ 0#64) → (hst : st ≠ 0#64) → (henv : envPtr ≠ 0#64) → (hrtNe : rt ≠ 0#64) →
      LkExtFramed A_base F_base →
      okV lps → LiveFootprint H S → S t → S s →
      LiveExprIn H t tE → LiveExprIn H s sE →
      UnivTcFullCicBase.lkExprLC tE → UnivTcFullCicBase.lkExprLC sE →
      TrExprCohSub (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v .empty tE →
      TrExprCohSub (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v .empty sE →
      TrExprS env lkenv lps .empty tE t' → TrExprS env lkenv lps .empty sE s' →
      TcDefEqPairCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps v .empty
        tE sE t' s' A →
      (∀ (tc : BitVec 64) (htc8 : tc + 8#64 ≠ 0#64),
        SfLp0ReadOnlyTransfer
          ({ base := { tc, st, rt, pool, envP := envPtr, envVer, hooks, defSafety := safety,
                       natMax, M, tc8Ne := htc8, rtNe := hrtNe },
             R_env, envPNe := henv } :
            SfUnifiedTcCfg (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv v okV)
          (Ψ ro) (envOr (sfAlgAllCompiledEnv (Ψ ro)) Γrem)) →
      (∀ (tc : BitVec 64) (cap : Nat) (_htc0 : tc ≠ 0#64) (_htcAl : tc.toNat % 16 = 0)
          (_h120 : 120 ≤ cap) (_hfit : cap ≤ 2 ^ 64)
          (_hA0 : A_base tc = none) (_hCs0Tc : cs0.bufLive tc = none) (m2 : Mem 64),
        (LkTwoZoneExtInv rt H LkPersistMap.empty
           ((allocMapUnion cs0.bufLive A_base).insert tc cap) ⋆
         lkTypeCheckerMem tc st 1#64 0#64 pool safety 0#32 0#64 0#64
           (if mrd = 0#64 then 4096#64 else mrd)
           (if fuel = 0#64 then 100000000#64 else fuel)
           0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
         region (tc + 120#64) (cap - 120) ⋆
         lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
         cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envPtr ⋆
         lkNameGenMem (st + 24#64) ngPfx0 ngIdx0 ⋆ cs0.mem st ⋆
         cell64 (st + 208#64) (lkTcEnvVerTag envPtr envVer) ⋆
         lkEnvLiveMemVerCov H R_env envPtr envVer lkenv ⋆ HooksMem ⋆ F_base) m2 →
        ∃ (htc8 : tc + 8#64 ≠ 0#64) (k : Nat),
          let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
              lkenv v okV :=
            { base := { tc, st, rt, pool, envP := envPtr, envVer, hooks, defSafety := safety,
                        natMax, M, tc8Ne := htc8, rtNe := hrtNe },
              R_env, envPNe := henv }
          let Fr : SfAssemblyFrame :=
            ⟨⟨A_base.insert tc cap,
              region (tc + 120#64) (cap - 120) ⋆
              lkSfCtxMem ctx st hooks mrd fuel le pad ⋆ F_base⟩, none⟩
          SfAssemblyInvLp0Diag cfg (Ψ ro) H H Fr .empty lps k m2) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMapUnion cs0.bufLive A_base) ⋆
        lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
        cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envPtr ⋆
        lkNameGenMem (st + 24#64) ngPfx0 ngIdx0 ⋆ cs0.mem st ⋆
        cell64 (st + 208#64) (lkTcEnvVerTag envPtr envVer) ⋆
        lkEnvLiveMemVerCov H R_env envPtr envVer lkenv ⋆ HooksMem ⋆ F_base) m →
      (∀ m2,
        (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMapUnion cs0.bufLive A_base) ⋆
         lkSfCtxMem ctx st hooks mrd fuel 15#32 pad ⋆
         cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envPtr ⋆
         lkNameGenMem (st + 24#64) ngPfx0 ngIdx0 ⋆ cs0.mem st ⋆
         cell64 (st + 208#64) (lkTcEnvVerTag envPtr envVer) ⋆
         lkEnvLiveMemVerCov H R_env envPtr envVer lkenv ⋆ HooksMem ⋆ F_base) m2 →
        Q (2#32, ()) m2) →
      (∀ (res leW : BitVec 32) (H' : LkHeapMap) (cs : SfTcCaches) (ngP ngI : BitVec 64)
          (m4 : Mem 64),
        BorrowStepH S H H' →
        (res = 1#32 → IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
          lps.length v [] t' s' A) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A_base) ⋆
         lkSfCtxMem ctx st hooks mrd fuel leW pad ⋆
         cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envPtr ⋆
         lkNameGenMem (st + 24#64) ngP ngI ⋆ cs.mem st ⋆
         cell64 (st + 208#64) (lkTcEnvVerTag envPtr envVer) ⋆
         lkEnvLiveMemVerCov H' R_env envPtr envVer lkenv ⋆
         (fun mH => ∃ (tc : BitVec 64) (htc8 : tc + 8#64 ≠ 0#64),
           SfUnifiedHooksMem
             ({ base := { tc, st, rt, pool, envP := envPtr, envVer, hooks, defSafety := safety,
                          natMax, M, tc8Ne := htc8, rtNe := hrtNe },
                R_env, envPNe := henv } :
               SfUnifiedTcCfg (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv v okV)
             (Ψ ro) mH) ⋆ F_base) m4 →
        Q (res, ()) m4) →
      sfMasterTcCbEnv ro (Ψ ro) Γrem "lk_sf_ind_is_def_eq" [i64, i64, i64, i32, i64, i64] [i32]
        (ctx, envPtr, 0#64, safety, t, s, ()) m Q X

/-- **Canonical Constructor for `SfMasterTcIndBridge` (`sfMasterTcIndBridge_of_compiled`):**
Directly snaps `sfMaster_tcSoundOpsBCast_of_zeroAlg`,
`sfMaster_addDeclStep_castB_sound_of_compiled`, and `sfMaster_ind_is_def_eq_of_compiled` into
`SfMasterTcIndBridge`, ready for Stage-2 X64 capstone wiring!

**Candid scope (`SF-E4-TcZeroAlg-Aud` & `SF-E3-Meta2-Aud`):** because `I : SfZeroAlgMetaInput`
carries `WhnfRecSpineMetaCastB` + `DefEqsLamInvCastB` + `hNoEtaEnv` at `Sort 0..8`, it requires
headroom-guarded budgets (`uElim ≤ 7`, no struct-η inductives, e.g., `budMyIdOnly`/`budBoolId`/
`budNat7`) and is provably `→ False` on `budNat8`, `budEq8`, `budQuot8Top`, and `Cert.envPrelude`.
-/
theorem sfMasterTcIndBridge_of_compiled
    {budSub bud : VBudget} {Γext Γcb Γrem : Env} {Ψ : RoState → CodeSpecEnv}
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ ro p as bs))
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envPtr opsPtr : BitVec 64}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lpsDecl : List LkName} {pinOn : Bool} {okVal : List Nat → Prop}
    {v0 : Nat → Nat} {Hsem : SemHierarchy (fun k => k ≤ 8)} {Msem : VName → List Nat → Hsem.Val}
    (I : SfZeroAlgMetaInput (fun k => k ≤ 8) budSub bud env lkenv v0 Hsem Msem)
    (hal : EnvFreshAligned lkenv env)
    (hRoInd : ro.codeAddr "lk_sf_ind_is_def_eq" = some addrs.indIsDefEqFn)
    (hB : SfMasterCbBridgeH (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) okVal ro (Ψ ro)
      Γcb Γrem rt pool st envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn) :
    SfMasterTcIndBridge budSub bud Γext Γrem Ψ ro addrs env lkenv rt pool st envPtr opsPtr H0 Roots
      ExtFrame KeepMeta lpsDecl pinOn okVal where
  master_sound := sfMasterTcCbEnv_sound ro (Ψ ro) hΨM
  disjoint := sfCbWrapperFns_disjoint_fullTc
  targets34_mem := sfMasterAll34Targets_mem_lkSfFullMod
  ro_ad_ops := ⟨hB.ro_check, hB.ro_ensureSort, hB.ro_isProp, hB.ro_isDefEq⟩
  ro_ind_defEq := hRoInd
  tcSoundOps := sfMaster_tcSoundOpsBCast_of_zeroAlg I hB
  addDecl_sound := fun hpol hstepNoTc hDen hPre =>
    sfMaster_addDeclStep_castB_sound_of_compiled hΨm hcs I hal hpol hB hstepNoTc hDen hPre
  ind_is_def_eq_sound := fun hctx hst henv hrtNe hFrBase hv hfp hSt hSs hdtE hdsE hlcT hlcS
      hcohT hcohS htrT htrS hpair hLp0 hEnter hm hOomQ hQ =>
    sfMaster_ind_is_def_eq_of_compiled hctx hst henv hrtNe hFrBase hv hfp hSt hSs hdtE hdsE
      hlcT hlcS hcohT hcohS htrT htrS hpair hLp0 hEnter hm hOomQ hQ

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfMaster_lkTcFullWithLive_sound
#assert_std3 sfMaster_lkTcFullWithLive_top_sound
#assert_std3 sfMaster_real_ad_check_of_bundle
#assert_std3 sfMaster_real_ad_check_of_zeroAlg
#assert_std3 sfMaster_ind_is_def_eq_of_compiled
#assert_std3 SfMasterCbBridgeH
#assert_std3 SfMasterCbBridgeH.of_compiled
#assert_std3 SfMasterCbBridgeH.of_compiled_alg
#assert_std3 sfMaster_tcSoundOpsBCast_of_compiled
#assert_std3 sfMaster_tcSoundOpsBCast_of_zeroAlg
#assert_std3 sfMaster_addDeclStep_castB_sound_of_compiled
#assert_std3 sfMaster_tcSoundOpsBCast_and_addDeclStep_bounded8
#assert_std3 sfMaster_tcSoundOpsBCast_and_addDeclStep_unbounded
#assert_std3 sfMaster_betaSafe_fullStack
#assert_std3 SfMasterTcIndBridge
#assert_std3 sfMasterTcIndBridge_of_compiled

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedTop
