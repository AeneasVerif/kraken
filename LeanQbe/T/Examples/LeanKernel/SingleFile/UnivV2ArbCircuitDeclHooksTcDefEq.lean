/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksTcCheck
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatFileTcDefEq
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3a
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3b
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3c
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart4
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqInfer
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqOps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqSteps
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arbitrary-Circuit Live Kissat `lk_sf_v2_check_decl_hooks` — Shard 6:
  `Nat =?= UInt64` & `UInt64 =?= Nat` Live DefEq & `ensure_pi` Helpers
  (`SingleFile/UnivV2ArbCircuitDeclHooksTcDefEq`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `XPost := False`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Proves:
1. **`akf_isDefEq_natU64_ok`**: real compiled `lk_tc_is_def_eq(tc, Nat, UInt64)` under LIVE Kissat
   `SfV2KissatSoundExtInv` (`hooks ≠ 0#64`), returning `1#32` (`AkfTcInv` preserved!) or
   `0#32`/`2#32` (`SfTcMemSafeInvAtMemReachEx`).
2. **DefEq & `ensure_pi` helpers**: `kf_rcReachMs_step`, `kf_hasFVar_zero_ok`,
   `kf_isBoolTrue_nonConst_zero_ok`, `kf_isBoolTrue_str1_zero_ok`, `kf_isDelta_induct_zero_ok`,
   `kf_tryStrLit_nonLit_ok`, `kf_isDefEqApp_nonApp_ok`, and `akf_lkEnsurePiCore_pi_ok`.
-/

set_option autoImplicit false
set_option framecalc.check true

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2ArbCircuitDeclHooksTcDefEq leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksTcDefEq

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.Native.NatBytes
open LeanQbe.T.Std.Alloc.Spec
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Core.ProofsCoreAlgReplace (lkExprAppNumArgs)
open Env.Spec Env.ProofsWhnf
open Spec Spec.Model Spec.TcEnvMetaCastCore
open TypeChecker.Spec TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq TypeChecker.Engine
open TypeChecker.EngineProofs (lkTypeCheckerMem)
open TypeChecker.EngineWpCore (leanTcEnsurePiCoreSpec lkTcEnsurePiCoreSpec lkTcIsDefEqSpec
  leanTcIsDefEqSpec cWrapExpE cWrapExpB mAdoptTcOptRes mTcRt)
open TypeChecker.EngineWpCore2 (lkTcCoreRecFns)
open TypeChecker.EngineWpDefEq (cDec1N mTcUnfoldWhnfCore leanTcTryEtaExpansionCoreSpec
  leanTcTryEtaExpFallback leanTcEtaExpandIotaReduceRecSpec leanTcTryEtaStructCoreSpec)
open TypeChecker.EngineWpDefEq2
  (leanTcDeltaStepQuick leanTcLazyDeltaReductionStepSpec leanTcLazyDeltaLoop
   leanTcLazyDeltaReductionSpec)
open TypeChecker.EngineWpDefEq3
  (lkTcDefEqExtFns leanTcIsDefEqCoreSpec leanTcDefEqCoreAfterBool leanTcDefEqCoreAfterDelta
   leanTcDefEqCoreFallbacks leanTcDefEqCoreClean)
open TypeChecker.EngineWpFullRec (lkTcFullRecMod lkTcFullRecExterns lkTcFullRecEnv
  lkTcFullRecBelow_iff lkTcFullStepPrev lkTcFullRecEnv_core_intro lkTcFullRecEnv_defEqExt_intro
  lkTcFullRecMod_mem_core lkTcFullRecMod_mem_defEqExt lkTcFullRecMod_mem_whnfRem)
open TypeChecker.EngineWpWhnf (lkTcWhnfRemFns)
open TypeChecker.EngineWpState (SpecMono)
open Kernel Wp Wp2 FullWpCanon FullWpL2Api NativeBinMulti KissatWitness
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp (UnivModeVBlob Bag)
open UnivDecodeHelpersWp7 (PinEntryTuple)
open UnivTcCicRuntimeWpBase (lkLiveHeapInv_extract_expr_data)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull)
open UnivTcDefEqDeltaWpBase (LkLiveObjAtH liveExprIn_liveObjAtH liveExprIn_lkObjTagSpec
  liveCtor_ctorGetSpec lkExprTag)
open UnivTcTotalTermBase (SfTcMemSafeCfg MsStep msStep_refl msStep_of_heapExt msStep_weaken_add1
  RcReachMs liveExprIn_msStep liveExprIn_ne_zero)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv sfAssemblyCore_extraCompiledSpecs)
open UnivMpzBoundLeBase
open UnivMpzBoundLeReach
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm)
open UnivMpzBoundLePart3a (msReach_getAppNumArgs_ok)
open UnivMpzBoundLePart3b (msReach_isDelta_spec)
open UnivV2Layer1bGlue (sfMpzBoundLe_lift_clean_externs_Γ1b)
open UnivV2PinDynSem UnivV2PinDynKissat UnivV2KissatSoundCb
open UnivV2ArbCircuitKissatPin (kwPinSpecsArb)
open UnivV2ArbCircuitKissatBase (V2ArbKissatPinnedEnvRecsOk)
open UnivV2LiveKissatHitDefEqBase
  (khd_extInv_mono khd_extInv_framed khd_msStep_mask_trans khd_msStep_mask_trans_add1 khd_rdErr)
open UnivV2LiveKissatHitDefEqInfer (khds_tcStPool khds_tcStRt khds_recExit_inv khds_decObj_inv)
open UnivV2LiveKissatHitDefEqOps (khd_envFind_ok)
open UnivV2LiveKissatHitDefEqSteps (khd_reduceNatNone_ok)
open UnivV2LiveKissatFileBase (KfEqEnvOk)
open UnivV2LiveKissatFileOps (kf_dec1_ok kf_dec1N_ok)
open UnivV2LiveKissatFileTcDefEq (kf_rcReachMs_step kf_dataHasFVar_const kf_hasFVar_zero_ok
  kf_isBoolTrue_str1_zero_ok kf_isDelta_induct_zero_ok kf_tryStrLit_nonLit_ok
  kf_isDefEqApp_nonApp_ok)
open UnivV2ArbCircuitDeclHooksBase
open UnivV2ArbCircuitDeclHooksCache
open UnivV2ArbCircuitDeclHooksOps
open UnivV2ArbCircuitDeclHooksTcCore
open UnivV2ArbCircuitDeclHooksTcCheck
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

local macro "mfn" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

local macro "mext" : tactic =>
  `(tactic| (dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mfn))

private theorem kfd_dec1N {Γext Ψ} {cfgMs : SfTcMemSafeCfg} {m0 Q0} (n : Nat)
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m1 Q1}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False))
    (hK : Q0 m0) : cDec1N Γext cfgMs.rt n Q0 m0 :=
  kf_dec1N_ok hLiftExt n hK

private theorem kfd_msStep_mask_trans_sub {cfg rawBase extInv H0 H1 H2 R R' A F d k m0}
    (hm0 : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H0 R' A F d k m0)
    (hsub : ∀ q, rcSupp (rcFull cfg.R_env R) q → rcSupp (rcFull cfg.R_env R') q)
    (h01 : MsStep cfg.R_env R (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1))
    (h12 : MsStep cfg.R_env R (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H2)) :
    MsStep cfg.R_env R (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H2) :=
  let ⟨hnd, hL⟩ := UnivV2LiveKissatHitDefEqBase.khd_msReach_live_mask hm0
  UnivTcTotalTermBase.msStep_trans hnd (fun q hq => hL q (hsub q hq)) h01 h12

private theorem lkStr1_ne_1 {a b : String} (hne : a ≠ b) : lkStrName1 a ≠ lkStrName1 b := by
  intro h; unfold lkStrName1 at h; injection h with _ hs
  exact hne (String.toUTF8_toList_inj hs)

public theorem akf_lkEnsurePiCore_pi_ok {progNat fuelNat workCap bud env oc lkenv Γext Ψ cfgMs
    rawBase
    extInv H R A F d kf
    e nm dom body bi orig m} {Q : Post [i64]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    (he : LiveExprIn H e (.forallE nm dom body bi))
    (hQ : ∀ H' m', MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H' (rcAdd1 R e) A F d
        kf m' →
      Q (e, ()) m') :
    lkTcFullRecEnv Γext 2 "lk_tc_ensure_pi_core" [i64, i64, i64] [i64]
      (cfgMs.tc, e, orig, ()) m Q (fun _ _ _ _ => False) := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hFnLk : lk_tc_ensure_pi_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnLn : lean__tc_ensure_pi_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  refine lkTcFullRecEnv_core_intro hFnLk ?_
  change lkTcEnsurePiCoreSpec (lkTcFullStepPrev Γext 1) (cfgMs.tc, e, orig, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [lkTcEnsurePiCoreSpec, cWrapExpE, mTcRt]
  obtain ⟨R1, R2, hm1, hm2⟩ := khds_tcStRt (akf_inv_to_ms hm)
  refine ⟨cfgMs.st, R1, hm1, cfgMs.rt, R2, hm2, ?_⟩
  let Qln : Post [.bool, i64, i32] := fun (ok, r, _, ()) m1 =>
    ok = true ∧ r = e ∧ ∃ H1,
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) ∧
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H1 (rcAdd1 R e) A F d
        kf m1
  refine ⟨Qln, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnLn),
    (lkTcFullRecBelow_iff Γext 2 _ _ _ _ _ _ _).mpr ⟨1, by omega,
      lkTcFullRecEnv_core_intro hFnLn ?_⟩⟩, ?_⟩
  · change leanTcEnsurePiCoreSpec (lkTcFullStepPrev Γext 0) (cfgMs.rt, cfgMs.tc, e, orig, ()) m
      Qln (fun _ _ _ _ => False)
    dsimp only [leanTcEnsurePiCoreSpec]
    have hTg := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide)
      (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
        (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 7#32 ∧ m' = m)
          (msReach_to_liveHeapInv (akf_inv_to_ms hm)) he ⟨rfl, rfl⟩))
    refine ⟨_, Or.inr ⟨List.mem_map_of_mem (a := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext),
    hTg⟩, ?_⟩
    rintro ⟨_, ⟨⟩⟩ m0 ⟨rfl, hm0⟩; subst hm0; rw [ite_eq_left rfl]
    refine ⟨_, Or.inr ⟨List.mem_map_of_mem (a := Extern.mk "lk_inc" [i64] []) (by mext),
      hLiftExt (ex := Extern.mk "lk_inc" [i64] []) (by mext) (by decide) (by decide)
        (akf_inc_ok (extInv := extInv) (fun hle h => extMono hle h) hm (liveExprIn_liveObjAtH he)
          fun H1 m1 hMs1 hI1 => ⟨rfl, rfl, H1, hMs1, hI1⟩)⟩, fun _ _ hp => hp⟩
  · rintro ⟨_, _, _, ⟨⟩⟩ m1 ⟨rfl, rfl, H1, hMs1, hI1⟩
    simp only [Bool.true_eq_false, ↓reduceIte]
    exact kf_dec1_ok (fun {_} hex h1 h2 {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex,
      hLiftExt hex h1 h2 h⟩) (hQ H1 m1 hMs1 hI1)

private theorem kfd_etaExp_kf_ok
    {progNat fuelNat workCap bud env oc lkenv Γext Ψ cfgMs rawBase extInv H R A F d kf t s sNm m}
    {Q : Post [.bool, .bool, i32]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    {tNm : LkName} (ht : LiveExprIn H t (.const tNm [])) (hs : LiveExprIn H s (.const sNm []))
    (hNotRec : ∀ cinfo, cfgMs.lkenv.find? sNm = some cinfo → ∀ rv, cinfo ≠ .recInfo rv)
    (hQ : ∀ ok eq ec H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m') →
      (ok = true → eq = false ∧ H' = H ∧ m' = m) →
      Q (ok, eq, ec, ()) m') :
    lkTcFullRecEnv Γext 2 "lean__tc_try_eta_expansion_core" [i64, i64, i64, i64]
      [.bool, .bool, i32] (cfgMs.rt, cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hEnvOps := UnivMpzBoundLePart4.sfMpzBoundLe_envOps_compiled_rawExt cfgMs rawBase extInv Ψ
  have hInv := akf_inv_to_ms hm
  have hLiftP : ∀ {n : Nat} {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext n ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {_ ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnEta : lean__tc_try_eta_expansion_core ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mfn
  have hFnIota : lean__tc_eta_expand_iota_reduce_recursor ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mfn
  refine lkTcFullRecEnv_defEqExt_intro hFnEta ?_
  change leanTcTryEtaExpansionCoreSpec (lkTcFullStepPrev Γext 1) (cfgMs.rt, cfgMs.tc, t, s, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [leanTcTryEtaExpansionCoreSpec]
  have hTagT := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide)
    (by decide)
    (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
      (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 4#32 ∧ m' = m)
        (msReach_to_liveHeapInv hInv) ht ⟨rfl, rfl⟩))
  refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTagT, ?_⟩
  rintro ⟨_, ⟨⟩⟩ m0 ⟨rfl, hm0⟩; subst m0; rw [ite_eq_right (by decide)]
  dsimp only [leanTcTryEtaExpFallback]
  let Qi : Post [.bool, .bool, i64, i32] := fun (ok, hv, _, ec, ()) m1 => ∃ H1,
    MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) ∧
    (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R A F d kf m1) ∧
    (ok = true → hv = false ∧ H1 = H ∧ m1 = m)
  refine ⟨Qi, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_defEqExt hFnIota),
    (lkTcFullRecBelow_iff Γext 2 _ _ _ _ _ _ _).mpr ⟨1, by omega,
      lkTcFullRecEnv_defEqExt_intro hFnIota ?_⟩⟩, ?_⟩
  · change leanTcEtaExpandIotaReduceRecSpec (lkTcFullStepPrev Γext 0) (cfgMs.rt, cfgMs.tc, s, ()) m
      Qi (fun _ _ _ _ => False)
    dsimp only [leanTcEtaExpandIotaReduceRecSpec]
    obtain ⟨Rst, _, hmSt, _⟩ := khds_tcStPool hInv
    refine ⟨cfgMs.st, Rst, hmSt, ?_⟩
    dsimp only [TypeChecker.EngineWpCore.collectAppArgsSpec]
    have hNum := hLiftExt (ex := Extern.mk "lk_expr_get_app_num_args" [i64] [i64]) (by mext)
      (by decide) (by decide)
      (msReach_getAppNumArgs_ok (Q := fun (n, ()) m' => m' = m ∧ n = 0#64) hInv hs
        fun n hn _ _ _ => ⟨rfl, BitVec.eq_of_toNat_eq (by simpa [lkExprAppNumArgs] using hn)⟩)
    refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_get_app_num_args" [i64] [i64]) (by mext) hNum, ?_⟩
    rintro ⟨_, ⟨⟩⟩ m1 ⟨hm1, rfl⟩; subst m1
    rw [ite_eq_left rfl, ite_eq_right (liveExprIn_ne_zero hs)]
    have hFree0 : ∀ {m1 res}, Qi res m1 →
        TypeChecker.EngineWpCore.cCall0 (lkTcFullStepPrev Γext 0) "lk_tc_u64_vec_free" [i64, i64]
          (cfgMs.rt, 0#64, ()) (fun m' => Qi res m') m1 := fun {m1 res} hq =>
      ⟨fun () m' => m' = m1, hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
        (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext) (by decide)
          (by decide) (sfMpzBoundLe_lift_asm
            (UnivTcFullAssemblyWpBase.sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFree
            _ _ _ _ (by dsimp only [TypeChecker.EngineWpState.lkTcU64VecFreeSpec]
                        rw [ite_eq_left rfl]))),
        fun () m' hm' => hm' ▸ hq⟩
    have hTagS := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide)
      (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
        (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 4#32 ∧ m' = m)
          (msReach_to_liveHeapInv hInv) hs ⟨rfl, rfl⟩))
    refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTagS, ?_⟩
    rintro ⟨_, ⟨⟩⟩ m1a ⟨rfl, hm1a⟩; subst m1a; rw [ite_eq_right (by decide)]
    have hhsLive : LkLiveObjAtH H s := liveExprIn_liveObjAtH hs
    rcases hs with ⟨nmP, _, hcS, hnm, _⟩
    have hGet0 := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext) (by decide)
      (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
        (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = nmP ∧ m' = m)
          (msReach_to_liveHeapInv hInv) hcS (i := 0) (by simp) (by decide) ⟨rfl, rfl⟩))
    refine ⟨_, hLiftP (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext) hGet0, ?_⟩
    rintro ⟨nmP', ⟨⟩⟩ m1b ⟨hnmEq, hm1b⟩; dsimp only at hnmEq; subst nmP'; subst m1b
    have hEnvCells : ∃ R1 R2 R3 R4, (cell64 cfgMs.tc cfgMs.st ⋆ R1) m ∧
        (cell64 (cfgMs.st + 16#64) cfgMs.envP ⋆ R2) m ∧ (cell64 cfgMs.st cfgMs.rt ⋆ R3) m ∧
        (cell64 (cfgMs.st + 8#64) cfgMs.pool ⋆ R4) m ∧ cfgMs.envP ≠ 0#64 := by
      rcases hInv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmEnv, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
      unfold msTcFixedMem lkTypeCheckerMem at hmem
      exact ⟨_, _, _, _, by fperm hmem, by fperm hmem, by fperm hmem, by fperm hmem, hmEnv.1.1.1⟩
    obtain ⟨Re1, Re2, Re3, Re4, hme1, hme2, hme3, hme4, henvNe0⟩ := hEnvCells
    refine ⟨cfgMs.st, Re1, hme1, cfgMs.envP, Re2, hme2, ?_⟩; dsimp only; rw [ite_eq_right henvNe0]
    refine ⟨cfgMs.rt, Re3, hme3, cfgMs.pool, Re4, hme4, ?_⟩
    refine ⟨_, hLiftP (ex := Extern.mk "lk_env_find_rt" [i64, i64, i64, i64] [i64]) (by mext)
      (hLiftExt (ex := Extern.mk "lk_env_find_rt" [i64, i64, i64, i64] [i64]) (by mext) (by decide)
        (by decide) (khd_envFind_ok hInv ⟨Re2, hme2⟩ hnm fun ci hci => ?_)), fun _ _ hp => hp⟩
    dsimp only
    by_cases hci0 : ci = 0#64
    · rw [ite_eq_left hci0]
      dsimp only [TypeChecker.EngineWpCore.mTcFail]
      refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] []) (by mext)
        (hLiftExt (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] []) (by mext)
          (by decide) (by decide)
          (sfMpzBoundLe_lift_asm hC.hLower.hSetErr _ _ _ _
            (msReach_setErr_spec (extInv := extInv) hInv (fun hle h => extMono hle h) (by decide)
              hhsLive (Or.inl rfl)
              (by cases sNm with
                  | anonymous => exact Or.inr (Or.inl (by rw [hnm]; decide))
                  | str _ _ =>
                    rcases hnm with ⟨_, _, hc, _⟩
                    exact hc.2.2.elim (fun ⟨o, ho, _⟩ => Or.inr (Or.inr ⟨o, ho⟩))
                      (fun ⟨_, hp, _⟩ => nomatch hp)
                  | num _ _ =>
                    rcases hnm with ⟨_, _, hc, _⟩
                    exact hc.2.2.elim (fun ⟨o, ho, _⟩ => Or.inr (Or.inr ⟨o, ho⟩))
                      (fun ⟨_, hp, _⟩ => nomatch hp))
              fun H1 m1 hext hI1 => khd_rdErr hI1 fun ec =>
                hFree0 (res := (false, false, 0#64, if ec ≠ 0#32 then ec else 1#32, ()))
                  ⟨H1, msStep_mask (msStep_of_heapExt hext), fun _ => hI1,
                    (fun h => by cases h)⟩))),
        fun _ _ hp => hp⟩
    · rw [ite_eq_right hci0]
      obtain ⟨cinfo, hciL, _, _, hfind⟩ := hci hci0
      have hIsR := hLiftExt (ex := Extern.mk "lk_cinfo_is_rec" [i64] [i32]) (by mext) (by decide)
        (by decide) (hEnvOps.cinfoIsRec_ok ⟨H, hInv, rfl⟩
          (UnivMpzBoundLePart4.liveCInfoIn_mask_iff.mpr hciL)
          (Q := fun (isr, ()) m' => m' = m ∧ isr = 0#32) fun isr hisr =>
            ⟨rfl, Classical.byContradiction fun hne => by
              have h := hisr hne; cases cinfo with
              | recInfo rv => exact hNotRec (.recInfo rv) hfind rv rfl
              | _ => simp at h⟩)
      refine ⟨_, hLiftP (ex := Extern.mk "lk_cinfo_is_rec" [i64] [i32]) (by mext) hIsR, ?_⟩
      rintro ⟨_, ⟨⟩⟩ m2 ⟨hm2, rfl⟩; subst m2; rw [ite_eq_left rfl]
      exact hFree0 (res := (true, false, 0#64, 0#32, ()))
        ⟨H, msStep_refl _ _ _, (fun h => by cases h), fun _ => ⟨rfl, rfl, rfl⟩⟩
  · rintro ⟨ok, hv, _, ec, ⟨⟩⟩ m1 ⟨H1, hMs1, hF1, hT1⟩
    cases ok
    · simp only [↓reduceIte]; exact hQ false false ec H1 m1 hMs1 hF1 (fun h => by cases h)
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨rfl, rfl, rfl⟩ := hT1 rfl
      rw [ite_eq_right (by decide)]
      exact hQ true false 0#32 H1 m1 (msStep_refl _ _ _) (fun h => by cases h)
        fun _ => ⟨rfl, rfl, rfl⟩

private theorem kfd_etaStruct_kf_ok
    {progNat fuelNat workCap bud env oc lkenv Γext Ψ cfgMs rawBase extInv H R A F d kf t s sNm m}
    {Q : Post [.bool, .bool, i32]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    (hs : LiveExprIn H s (.const sNm [])) (hRs : RcReachMs cfgMs.R_env R H s)
    (hNotCtor : ∀ cinfo, cfgMs.lkenv.find? sNm = some cinfo → ∀ cv, cinfo ≠ .ctorInfo cv)
    (hQ : ∀ ok eq ec H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m') →
      (ok = true → eq = false ∧ H' = H ∧ m' = m) →
      Q (ok, eq, ec, ()) m') :
    lkTcFullRecEnv Γext 1 "lean__tc_try_eta_struct_core" [i64, i64, i64, i64]
      [.bool, .bool, i32] (cfgMs.rt, cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hEnvOps := UnivMpzBoundLePart4.sfMpzBoundLe_envOps_compiled_rawExt cfgMs rawBase extInv Ψ
  have hInv := akf_inv_to_ms hm
  have hLiftP0 : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext 0 ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnES : lean__tc_try_eta_struct_core ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mfn
  refine lkTcFullRecEnv_defEqExt_intro hFnES ?_
  change leanTcTryEtaStructCoreSpec (lkTcFullStepPrev Γext 0) (cfgMs.rt, cfgMs.tc, t, s, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [leanTcTryEtaStructCoreSpec]
  have hGf := hLiftExt (ex := Extern.mk "lk_expr_get_app_fn" [i64] [i64]) (by mext) (by decide)
    (by decide) (UnivMpzBoundLePart3a.msReach_getAppFn_ok
      (Q := fun (f, ()) m' => m' = m ∧ LiveExprIn H f (.const sNm []))
      hInv hs hRs fun _ _ hf => ⟨rfl, hf⟩)
  refine ⟨_, hLiftP0 (ex := Extern.mk "lk_expr_get_app_fn" [i64] [i64]) (by mext) hGf, ?_⟩
  rintro ⟨sf, ⟨⟩⟩ m0 ⟨hm0, hsfL⟩; subst m0
  have hTag := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
      (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 4#32 ∧ m' = m)
        (msReach_to_liveHeapInv hInv) hsfL ⟨rfl, rfl⟩))
  refine ⟨_, hLiftP0 (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTag, ?_⟩
  rintro ⟨_, ⟨⟩⟩ m0a ⟨rfl, hm0a⟩; subst m0a; rw [ite_eq_right (by decide)]
  obtain ⟨Rst, _, hmSt, _⟩ := khds_tcStPool hInv
  refine ⟨cfgMs.st, Rst, hmSt, ?_⟩
  rcases hsfL with ⟨nmP, _, hcS, hnm, _⟩
  have hGet0 := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext) (by decide)
    (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
      (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = nmP ∧ m' = m)
        (msReach_to_liveHeapInv hInv) hcS (i := 0) (by simp) (by decide) ⟨rfl, rfl⟩))
  refine ⟨_, hLiftP0 (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext) hGet0, ?_⟩
  rintro ⟨nmP', ⟨⟩⟩ m0b ⟨hnmEq, hm0b⟩; dsimp only at hnmEq; subst nmP'; subst m0b
  have hEnvCells : ∃ R1 R2 R3 R4, (cell64 cfgMs.tc cfgMs.st ⋆ R1) m ∧
      (cell64 (cfgMs.st + 16#64) cfgMs.envP ⋆ R2) m ∧ (cell64 cfgMs.st cfgMs.rt ⋆ R3) m ∧
      (cell64 (cfgMs.st + 8#64) cfgMs.pool ⋆ R4) m ∧ cfgMs.envP ≠ 0#64 := by
    rcases hInv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmEnv, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
    unfold msTcFixedMem lkTypeCheckerMem at hmem
    exact ⟨_, _, _, _, by fperm hmem, by fperm hmem, by fperm hmem, by fperm hmem, hmEnv.1.1.1⟩
  obtain ⟨Re1, Re2, Re3, Re4, hme1, hme2, hme3, hme4, henvNe0⟩ := hEnvCells
  refine ⟨cfgMs.st, Re1, hme1, cfgMs.envP, Re2, hme2, ?_⟩; dsimp only; rw [ite_eq_right henvNe0]
  refine ⟨cfgMs.rt, Re3, hme3, cfgMs.pool, Re4, hme4, ?_⟩
  refine ⟨_, hLiftP0 (ex := Extern.mk "lk_env_find_rt" [i64, i64, i64, i64] [i64]) (by mext)
    (hLiftExt (ex := Extern.mk "lk_env_find_rt" [i64, i64, i64, i64] [i64]) (by mext) (by decide)
      (by decide) (khd_envFind_ok hInv ⟨Re2, hme2⟩ hnm fun ci hci => ?_)), fun _ _ hp => hp⟩
  dsimp only
  by_cases hci0 : ci = 0#64
  · rw [ite_eq_left hci0]; dsimp only [TypeChecker.EngineWpCore.mTcFail]
    refine ⟨_, hLiftP0 (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] []) (by mext)
      (hLiftExt (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] []) (by mext)
        (by decide) (by decide)
        (sfMpzBoundLe_lift_asm hC.hLower.hSetErr _ _ _ _
          (msReach_setErr_spec (extInv := extInv) hInv (fun hle h => extMono hle h) (by decide)
            (liveExprIn_liveObjAtH hs) (Or.inl rfl)
            (by cases sNm with
                | anonymous => exact Or.inr (Or.inl (by rw [hnm]; decide))
                | str _ _ =>
                  rcases hnm with ⟨_, _, hc, _⟩
                  exact hc.2.2.elim (fun ⟨o, ho, _⟩ => Or.inr (Or.inr ⟨o, ho⟩))
                    (fun ⟨_, hp, _⟩ => nomatch hp)
                | num _ _ =>
                  rcases hnm with ⟨_, _, hc, _⟩
                  exact hc.2.2.elim (fun ⟨o, ho, _⟩ => Or.inr (Or.inr ⟨o, ho⟩))
                    (fun ⟨_, hp, _⟩ => nomatch hp))
            fun H1 m1 hext hI1 => khd_rdErr hI1 fun ec =>
              hQ false false (if ec ≠ 0#32 then ec else 1#32) H1 m1
                (msStep_mask (msStep_of_heapExt hext)) (fun _ => hI1) (fun h => by cases h)))),
      fun _ _ hp => hp⟩
  · rw [ite_eq_right hci0]
    obtain ⟨cinfo, hciL, _, _, hfind⟩ := hci hci0
    have hIsC := hLiftExt (ex := Extern.mk "lk_cinfo_is_ctor" [i64] [i32]) (by mext) (by decide)
      (by decide) (hEnvOps.cinfoIsCtor_ok ⟨H, hInv, rfl⟩
        (UnivMpzBoundLePart4.liveCInfoIn_mask_iff.mpr hciL)
        (Q := fun (isc, ()) m' => m' = m ∧ isc = 0#32) fun isc hisc =>
          ⟨rfl, Classical.byContradiction fun hne => by
            have h := hisc hne; cases cinfo with
            | ctorInfo cv => exact hNotCtor (.ctorInfo cv) hfind cv rfl
            | _ => simp at h⟩)
    refine ⟨_, hLiftP0 (ex := Extern.mk "lk_cinfo_is_ctor" [i64] [i32]) (by mext) hIsC, ?_⟩
    rintro ⟨_, ⟨⟩⟩ m2 ⟨hm2, rfl⟩; subst m2; rw [ite_eq_left rfl]
    exact hQ true false 0#32 H m (msStep_refl _ _ _) (fun h => by cases h) fun _ => ⟨rfl, rfl, rfl⟩


private def akfdT (swap : Bool) : String := if swap then "UInt64" else "Nat"
private def akfdS (swap : Bool) : String := if swap then "Nat" else "UInt64"

private theorem akfd_ts_ne (swap : Bool) : akfdT swap ≠ akfdS swap := by
  cases swap <;> decide

private theorem akfd_expTy_t (swap : Bool) (progNat fuelNat workCap : Nat) :
    akfExpectedTy progNat fuelNat workCap (.const (lkStrName1 (akfdT swap)) []) =
      some (.sort (.succ .zero)) := by
  cases swap <;> unfold akfdT akfExpectedTy
  · simp
  · simp [beq_false_of_ne (lkStr1_ne_1 (a := "UInt64") (b := "Nat") (by decide))]

private theorem kfd_natU64_tailFallbacks_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv} {kB : Nat}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hkB3 : minFloor + 3 * stepCost ≤ kB) (hkBmax : kB ≤ maxB)
    {progNat fuelNat workCap stubRet bud env oc lkenv cfgMs rawBase extInv H R A F kf t s m} {Q :
      Post [.bool, .bool, i32]}
    (hLkenvEq : cfgMs.lkenv = lkenv)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet))
    (hEqEnv : KfEqEnvOk bud lkenv)
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F 0 kf m)
    (swap : Bool)
    (ht : LiveExprIn H t (.const (lkStrName1 (akfdT swap)) []))
    (hs : LiveExprIn H s (.const (lkStrName1 (akfdS swap)) []))
    (hRt : RcReachMs cfgMs.R_env R H t) (hRs : RcReachMs cfgMs.R_env R H s)
    (hCl : ∀ {H' m' ok eq ec},
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F 0 kf m' →
      (ok = true → eq = false) → Q (ok, eq, ec, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    let Γc := lkTcFullStepPrev (semAt Γ1b kB) 7
    TypeChecker.EngineWpCore.cCall Γc "lean__tc_try_eta_expansion_core" [i64, i64, i64, i64]
      [.bool, .bool, i32] (cfgMs.rt, cfgMs.tc, t, s, ())
      (fun (ok2, e1, err2, ()) m3 =>
        if ok2 = false then Q (false, false, err2, ()) m3
        else if e1 = true then Q (true, true, 0#32, ()) m3
        else TypeChecker.EngineWpCore.cCall Γc "lean__tc_try_eta_expansion_core"
          [i64, i64, i64, i64] [.bool, .bool, i32] (cfgMs.rt, cfgMs.tc, s, t, ())
          (fun (ok3, e2, err3, ()) m4 =>
            if ok3 = false then Q (false, false, err3, ()) m4
            else if e2 = true then Q (true, true, 0#32, ()) m4
            else TypeChecker.EngineWpCore.cCall Γc "lean__tc_try_eta_struct_core"
              [i64, i64, i64, i64] [.bool, .bool, i32] (cfgMs.rt, cfgMs.tc, t, s, ())
              (fun (ok4, es1, err4, ()) m5 =>
                if ok4 = false then Q (false, false, err4, ()) m5
                else if es1 = true then Q (true, true, 0#32, ()) m5
                else TypeChecker.EngineWpCore.cCall Γc "lean__tc_try_eta_struct_core"
                  [i64, i64, i64, i64] [.bool, .bool, i32] (cfgMs.rt, cfgMs.tc, s, t, ())
                  (fun (ok5, es2, err5, ()) m6 =>
                    if ok5 = false then Q (false, false, err5, ()) m6
                    else if es2 = true then Q (true, true, 0#32, ()) m6
                    else TypeChecker.EngineWpCore.cCall Γc "lean__tc_try_string_lit_expansion_core"
                      [i64, i64, i64, i64] [.bool, i32, i32] (cfgMs.rt, cfgMs.tc, t, s, ())
                      (fun (ok6, sl1, err6, ()) m7 =>
                        if ok6 = false then Q (false, false, err6, ()) m7
                        else if sl1 ≠ 2#32 then Q (true, decide (sl1 = 1#32), 0#32, ()) m7
                        else TypeChecker.EngineWpCore.cCall Γc
                          "lean__tc_try_string_lit_expansion_core" [i64, i64, i64, i64]
                          [.bool, i32, i32] (cfgMs.rt, cfgMs.tc, s, t, ())
                          (fun (ok7, sl2, err7, ()) m8 =>
                            if ok7 = false then Q (false, false, err7, ()) m8
                            else if sl2 ≠ 2#32 then Q (true, decide (sl2 = 1#32), 0#32, ()) m8
                            else TypeChecker.EngineWpCore.cCall Γc "lean__tc_is_def_eq_unit_like"
                              [i64, i64, i64, i64] [.bool, .bool, i32]
                              (cfgMs.rt, cfgMs.tc, t, s, ()) Q m8) m7) m6) m5) m4) m3) m := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γext := semAt Γ1b kB
  have hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex h1 h2 {xs m0 Q0} h =>
      sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe hkB3 hkBmax ex hex h1 h2 xs m0 Q0 _ _ h
  have hFnEta : lean__tc_try_eta_expansion_core ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mfn
  have hFnES : lean__tc_try_eta_struct_core ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mfn
  have hFnSL : lean__tc_try_string_lit_expansion_core ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mfn
  have hFnUL : lean__tc_is_def_eq_unit_like ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  obtain ⟨ivNat, hFindNat⟩ := akf_nat_pin_induct hPins
  have hNotRecU64 : ∀ cinfo, cfgMs.lkenv.find? (lkStrName1 "UInt64") = some cinfo →
      ∀ rv, cinfo ≠ .recInfo rv := fun ci hci rv => by
    rw [hLkenvEq] at hci
    have hp5 : (kwPinSpecsArb progNat fuelNat workCap stubRet)[5]'(by simp [kwPinSpecsArb]) ∈
      kwPinSpecsArb
      progNat fuelNat workCap stubRet :=
      List.getElem_mem _
    obtain ⟨g, hg, hmP⟩ := hPins.2 _ hp5
    unfold kwPinSpecsArb at hg hmP
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hg hmP
    rw [hg] at hci; injection hci with hEq; subst hEq
    unfold lkSfPinMatchesInfo at hmP
    cases g with | defnInfo _ => intro h; cases h | _ => exact False.elim hmP
  have hNotRecNat : ∀ cinfo, cfgMs.lkenv.find? (lkStrName1 "Nat") = some cinfo →
      ∀ rv, cinfo ≠ .recInfo rv := fun ci hci rv => by
    rw [hLkenvEq, hFindNat] at hci; injection hci with hEq; subst hEq; intro h; cases h
  have hNotCtorU64 : ∀ cinfo, cfgMs.lkenv.find? (lkStrName1 "UInt64") = some cinfo →
      ∀ cv, cinfo ≠ .ctorInfo cv := fun ci hci cv => by
    rw [hLkenvEq] at hci
    have hp5 : (kwPinSpecsArb progNat fuelNat workCap stubRet)[5]'(by simp [kwPinSpecsArb]) ∈
      kwPinSpecsArb
      progNat fuelNat workCap stubRet :=
      List.getElem_mem _
    obtain ⟨g, hg, hmP⟩ := hPins.2 _ hp5
    unfold kwPinSpecsArb at hg hmP
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hg hmP
    rw [hg] at hci; injection hci with hEq; subst hEq
    unfold lkSfPinMatchesInfo at hmP
    cases g with | defnInfo _ => intro h; cases h | _ => exact False.elim hmP
  have hNotCtorNat : ∀ cinfo, cfgMs.lkenv.find? (lkStrName1 "Nat") = some cinfo →
      ∀ cv, cinfo ≠ .ctorInfo cv := fun ci hci cv => by
    rw [hLkenvEq, hFindNat] at hci; injection hci with hEq; subst hEq; intro h; cases h
  have hNotRecT : ∀ cinfo, cfgMs.lkenv.find? (lkStrName1 (akfdT swap)) = some cinfo →
      ∀ rv, cinfo ≠ .recInfo rv := by cases swap; exact hNotRecNat; exact hNotRecU64
  have hNotRecS : ∀ cinfo, cfgMs.lkenv.find? (lkStrName1 (akfdS swap)) = some cinfo →
      ∀ rv, cinfo ≠ .recInfo rv := by cases swap; exact hNotRecU64; exact hNotRecNat
  have hNotCtorT : ∀ cinfo, cfgMs.lkenv.find? (lkStrName1 (akfdT swap)) = some cinfo →
      ∀ cv, cinfo ≠ .ctorInfo cv := by cases swap; exact hNotCtorNat; exact hNotCtorU64
  have hNotCtorS : ∀ cinfo, cfgMs.lkenv.find? (lkStrName1 (akfdS swap)) = some cinfo →
      ∀ cv, cinfo ≠ .ctorInfo cv := by cases swap; exact hNotCtorU64; exact hNotCtorNat
  let Qf : Post [.bool, .bool, i32] := fun (ok, eq, _, ()) m' => ∃ H',
    MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') ∧
    (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F 0 kf m') ∧
    (ok = true → eq = false ∧ H' = H ∧ m' = m)
  refine ⟨Qf, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_defEqExt hFnEta),
    (lkTcFullRecBelow_iff Γext 8 _ _ _ _ _ _ _).mpr ⟨2, by omega,
      kfd_etaExp_kf_ok (extInv := extInv) extMono hLiftExt hm ht hs hNotRecS
        fun _ _ _ H' m' hMs hF hT => ⟨H', hMs, hF, hT⟩⟩⟩, ?_⟩
  rintro ⟨ok2, e1, err2, ⟨⟩⟩ m3 ⟨H3, hMs3, hF3, hT3⟩
  cases ok2
  · simp only [↓reduceIte]; exact hCl hMs3 (hF3 rfl) (fun h => by cases h)
  · simp only [Bool.true_eq_false, ↓reduceIte]; obtain ⟨rfl, rfl, rfl⟩ := hT3 rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨Qf, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_defEqExt hFnEta),
      (lkTcFullRecBelow_iff Γext 8 _ _ _ _ _ _ _).mpr ⟨2, by omega,
        kfd_etaExp_kf_ok (extInv := extInv) extMono hLiftExt hm hs ht hNotRecT
          fun _ _ _ H' m' hMs hF hT => ⟨H', hMs, hF, hT⟩⟩⟩, ?_⟩
    rintro ⟨ok3, e2, err3, ⟨⟩⟩ m4 ⟨H4, hMs4, hF4, hT4⟩
    cases ok3
    · simp only [↓reduceIte]; exact hCl hMs4 (hF4 rfl) (fun h => by cases h)
    · simp only [Bool.true_eq_false, ↓reduceIte]; obtain ⟨rfl, rfl, rfl⟩ := hT4 rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨Qf, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_defEqExt hFnES),
        (lkTcFullRecBelow_iff Γext 8 _ _ _ _ _ _ _).mpr ⟨1, by omega,
          kfd_etaStruct_kf_ok (extInv := extInv) extMono hLiftExt hm hs hRs hNotCtorS
            fun _ _ _ H' m' hMs hF hT => ⟨H', hMs, hF, hT⟩⟩⟩, ?_⟩
      rintro ⟨ok4, es1, err4, ⟨⟩⟩ m5 ⟨H5, hMs5, hF5, hT5⟩
      cases ok4
      · simp only [↓reduceIte]; exact hCl hMs5 (hF5 rfl) (fun h => by cases h)
      · simp only [Bool.true_eq_false, ↓reduceIte]; obtain ⟨rfl, rfl, rfl⟩ := hT5 rfl
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨Qf, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_defEqExt hFnES),
          (lkTcFullRecBelow_iff Γext 8 _ _ _ _ _ _ _).mpr ⟨1, by omega,
            kfd_etaStruct_kf_ok (extInv := extInv) extMono hLiftExt hm ht hRt hNotCtorT
              fun _ _ _ H' m' hMs hF hT => ⟨H', hMs, hF, hT⟩⟩⟩, ?_⟩
        rintro ⟨ok5, es2, err5, ⟨⟩⟩ m6 ⟨H6, hMs6, hF6, hT6⟩
        cases ok5
        · simp only [↓reduceIte]; exact hCl hMs6 (hF6 rfl) (fun h => by cases h)
        · simp only [Bool.true_eq_false, ↓reduceIte]; obtain ⟨rfl, rfl, rfl⟩ := hT6 rfl
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun r m' => r = (true, 2#32, 0#32, ()) ∧ m' = m6,
            Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnSL),
              (lkTcFullRecBelow_iff Γext 8 _ _ _ _ _ _ _).mpr ⟨1, by omega,
                kf_tryStrLit_nonLit_ok hLiftExt (akf_inv_to_ms hm) ht
                  (by cases swap <;> decide) ⟨rfl, rfl⟩⟩⟩, ?_⟩
          rintro ⟨_, _, _, ⟨⟩⟩ m7 ⟨hSL1, hm7⟩
          injection hSL1 with h1 hSL1; subst h1; injection hSL1 with h2 _; subst h2; subst m7
          simp only [Bool.true_eq_false, ↓reduceIte]
          refine ⟨fun r m' => r = (true, 2#32, 0#32, ()) ∧ m' = m6,
            Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnSL),
              (lkTcFullRecBelow_iff Γext 8 _ _ _ _ _ _ _).mpr ⟨1, by omega,
                kf_tryStrLit_nonLit_ok hLiftExt (akf_inv_to_ms hm) hs
                  (by cases swap <;> decide) ⟨rfl, rfl⟩⟩⟩, ?_⟩
          rintro ⟨_, _, _, ⟨⟩⟩ m8 ⟨hSL2, hm8⟩
          injection hSL2 with h1 hSL2; subst h1; injection hSL2 with h2 _; subst h2; subst m8
          simp only [Bool.true_eq_false, ↓reduceIte]
          refine ⟨Q, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnUL),
            (lkTcFullRecBelow_iff Γext 8 _ _ _ _ _ _ _).mpr ⟨5, by omega,
              akf_unitLike_nat_false_ok (extInv := extInv) api ro hΨM hΨLe hkB3 hkBmax hLkenvEq
                extMono extFramed hPins hEqEnv hm ht (akfd_expTy_t swap _ _ _) hRt
                fun _ _ _ H' m' hMs hI hF => hCl hMs hI hF⟩⟩, fun _ _ hp => hp⟩

private theorem kfd_quickDefEq_eqv_ok {progNat fuelNat workCap bud env oc lkenv Γext Ψ cfgMs rawBase
    extInv H R A F d kf
    t s eE m} {Q : Post [.bool, i32, i32]}
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    (ht : LiveExprIn H t eE) (hs : LiveExprIn H s eE) (hEqv : eE.eqv eE = true)
    (hQ : ∀ ok r ec m',
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m' →
      (ok = false → ec ≠ 0#32) → (ok = true → r = 1#32) → Q (ok, r, ec, ()) m') :
    lkTcFullRecEnv Γext 1 "lean__tc_quick_is_def_eq" [i64, i64, i64, i64] [.bool, i32, i32]
      (cfgMs.rt, cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hLiftP : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext 0 ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFn : lean__tc_quick_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  refine lkTcFullRecEnv_core_intro hFn ?_
  change TypeChecker.EngineWpCore2.leanTcQuickIsDefEqSpec (lkTcFullStepPrev Γext 0)
    (cfgMs.rt, cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False)
  dsimp only [TypeChecker.EngineWpCore2.leanTcQuickIsDefEqSpec]
  by_cases hts : t = s
  · rw [ite_eq_left hts]
    exact hQ true 1#32 0#32 m hm (fun h => by cases h) (fun _ => rfl)
  · rw [ite_eq_right hts]
    obtain ⟨Rp1, Rp2, hmp1, hmp2⟩ := khds_tcStPool (akf_inv_to_ms hm)
    refine ⟨cfgMs.st, Rp1, hmp1, cfgMs.pool, Rp2, hmp2, ?_⟩
    refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_eqv" [i64, i64, i64, i64] [i32]) (by mext)
      (hLiftExt (ex := Extern.mk "lk_expr_eqv" [i64, i64, i64, i64] [i32])
        (by mext) (by decide) (by decide)
        (akf_exprEqv_ok hm ht hs fun eqv m1 h012 h1 h0 hI1 => by
          dsimp only
          by_cases h2 : eqv = 2#32
          · rw [ite_eq_left h2]
            refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
              (by mext) (hLiftExt (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
                (by mext) (by decide) (by decide)
                (akf_setErr_ok hI1 (by decide) fun m2 hI2 =>
                  khd_rdErr (akf_inv_to_ms hI2) fun err =>
                    hQ false 0#32 (if err ≠ 0#32 then err else 15#32) m2 hI2
                      (fun _ => by split <;> first | assumption | decide) (fun h => by cases h))),
              fun _ _ hp => hp⟩
          · rw [ite_eq_right h2]
            by_cases hne0 : eqv ≠ 0#32
            · rw [ite_eq_left hne0]
              exact hQ true 1#32 0#32 m1 hI1 (fun h => by cases h) (fun _ => rfl)
            · exfalso
              have he0 : eqv = 0#32 := Decidable.of_not_not hne0
              rw [h0 he0] at hEqv; cases hEqv)),
      fun _ _ hp => hp⟩

/-! ## 1. Live-Hooks `lk_tc_is_def_eq(tc, Nat, UInt64)` (`akf_isDefEq_natU64_ok`) -/

/-- `lean__tc_lazy_delta_reduction_step(Nat, UInt64)` (depth `5`) under LIVE Kissat `extInv`. -/
private theorem kfd_natU64_lazyDeltaStep_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv} {kB : Nat}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hkB4 : minFloor + 4 * stepCost ≤ kB) (hkBmax : kB ≤ maxB)
    {progNat fuelNat workCap stubRet bud env oc lkenv cfgMs rawBase H H5 R A F kf kf1 t s m m5a}
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rest : Bag}
    {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {ivNat : LkInductiveVal}
    (hLkenvEq : cfgMs.lkenv = lkenv) (hHooksNe : cfgMs.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet))
    (hFindNat : lkenv.find? (lkStrName1 "Nat") = some (.inductInfo ivNat))
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase
      (SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg mvTrig
        mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
        F_outer 0#32) H R A F 0 kf m)
    (hMs05 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H5))
    (hRt : RcReachMs cfgMs.R_env R H t)
    (hI5a : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase
      (SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg mvTrig
        mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
        F_outer 0#32) H5 (rcAdd1 (rcAdd1 R t) s) A F 0 kf1 m5a)
    (ht5 : LiveExprIn H5 t (.const (lkStrName1 "Nat") []))
    (hs5 : LiveExprIn H5 s (.const (lkStrName1 "UInt64") [])) :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    let Γext := semAt Γ1b kB
    let extInv := SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt
      hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest
      rawOuter F_outer 0#32
    leanTcLazyDeltaReductionStepSpec (lkTcFullStepPrev Γext 4)
      (cfgMs.rt, cfgMs.tc, t, s, ()) m5a
      (fun (a', b', st, err, ()) m6 => ∃ H6,
        MsStep cfgMs.R_env R (lkHeapMaskTwoZone H5) (lkHeapMaskTwoZone H6) ∧
        (err = 0#32 → st = 2#32 →
          AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H6
            (rcAdd1 (rcAdd1 R a') b') A F 0 kf1 m6) ∧
        (err = 0#32 → st = 1#32 → a' = t ∧ b' = s ∧
          AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H6
            (rcAdd1 (rcAdd1 R t) s) A F 0 kf1 m6) ∧
        (err = 0#32 → st ≠ 1#32 → st ≠ 2#32 → st = 3#32 ∧
          SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H6
            (rcAdd1 (rcAdd1 R a') b') A F 0 kf1 m6) ∧
        (err ≠ 0#32 →
          SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H6
            (rcAdd1 (rcAdd1 R a') b') A F 0 kf1 m6))
      (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γext := semAt Γ1b kB
  let extInv := SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg
    mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
    F_outer 0#32
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hkB3 : minFloor + 3 * stepCost ≤ kB := by omega
  have hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex h1 h2 {xs m0 Q0} h =>
      sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe hkB3 hkBmax ex hex h1 h2 xs m0 Q0 _ _ h
  have hLiftP : ∀ {n : Nat} {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext n ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {_ ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hExtM : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0 := fun hle h => khd_extInv_mono hle h
  have hExtF : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0) :=
    fun h => khd_extInv_framed h
  have hFnQ : lean__tc_quick_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnWC : lk_tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnPrj : lean__tc_try_unfold_proj_app ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mfn
  let Qst : Post [i64, i64, i32, i32] :=
    fun (a', b', st, err, ()) m6 => ∃ H6,
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H5) (lkHeapMaskTwoZone H6) ∧
      (err = 0#32 → st = 2#32 →
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H6
          (rcAdd1 (rcAdd1 R a') b') A F 0 kf1 m6) ∧
      (err = 0#32 → st = 1#32 → a' = t ∧ b' = s ∧
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H6
          (rcAdd1 (rcAdd1 R t) s) A F 0 kf1 m6) ∧
      (err = 0#32 → st ≠ 1#32 → st ≠ 2#32 → st = 3#32 ∧
        SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H6
          (rcAdd1 (rcAdd1 R a') b') A F 0 kf1 m6) ∧
      (err ≠ 0#32 →
        SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H6
          (rcAdd1 (rcAdd1 R a') b') A F 0 kf1 m6)
  change leanTcLazyDeltaReductionStepSpec (lkTcFullStepPrev Γext 4)
    (cfgMs.rt, cfgMs.tc, t, s, ()) m5a Qst (fun _ _ _ _ => False)
  dsimp only [leanTcLazyDeltaReductionStepSpec]
  obtain ⟨Rp1, Rp2, hmp1, hmp2⟩ := khds_tcStPool (akf_inv_to_ms hI5a)
  refine ⟨cfgMs.st, Rp1, hmp1, cfgMs.pool, Rp2, hmp2, ?_⟩
  -- `is_delta(Nat) = 0#64`
  have hIdNat := hLiftExt
    (ex := Extern.mk "lk_tc_is_delta" [i64, i64] [i64])
    (by mext) (by decide) (by decide)
    (kf_isDelta_induct_zero_ok (akf_inv_to_ms hI5a) ht5 rfl
      (hLkenvEq ▸ hFindNat) (Q := fun x m' => x.1 = 0#64 ∧ m' = m5a)
      ⟨rfl, rfl⟩)
  refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_is_delta" [i64, i64] [i64])
    (by mext) hIdNat, ?_⟩
  rintro ⟨_, ⟨⟩⟩ m5e ⟨rfl, hm5e⟩; subst m5e
  -- `is_delta(UInt64) = ds`
  have hIdU64 := hLiftExt
    (ex := Extern.mk "lk_tc_is_delta" [i64, i64] [i64])
    (by mext) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm (sfAssemblyCore_extraCompiledSpecs Ψ).has_isDelta
      _ _ _ _
      (msReach_isDelta_spec (akf_inv_to_ms hI5a) hs5
        (Q := fun _ m' => m' = m5a) fun _ _ => rfl))
  refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_is_delta" [i64, i64] [i64])
    (by mext) hIdU64, ?_⟩
  rintro ⟨ds, ⟨⟩⟩ m5f hm5f; subst m5f
  by_cases hds0 : ds = 0#64
  · subst hds0; rw [ite_eq_left ⟨rfl, rfl⟩]
    exact kfd_dec1N (n := 4)
      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
      ⟨H5, msStep_refl _ _ _, (fun _ h => by cases h),
        fun _ _ => ⟨rfl, rfl, hI5a⟩,
        fun _ h => absurd rfl h, fun h => absurd rfl h⟩
  · rw [ite_eq_right (fun h => hds0 h.2),
      ite_eq_right (fun h => h.1 rfl), ite_eq_left ⟨rfl, hds0⟩]
    -- `try_unfold_proj_app(Nat)` → `(true, false, 0, 0)`
    refine ⟨fun r m' => r = (true, false, 0#64, 0#32, ()) ∧ m' = m5a,
      Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnPrj),
        (lkTcFullRecBelow_iff Γext 5 _ _ _ _ _ _ _).mpr ⟨1, by omega,
          akf_tryUnfoldProjApp_nonProj_ok hLiftExt (akf_inv_to_ms hI5a)
            ht5 (TwoZoneReach.root (by
              unfold rcSupp rcFull rcAdd1
              split <;> split <;> simp_all <;> omega))
            (by decide) ⟨rfl, rfl⟩⟩⟩, ?_⟩
    rintro ⟨_, _, _, _, ⟨⟩⟩ m5g ⟨hEqP, hm5g⟩
    rcases hEqP with ⟨⟩; subst m5g
    simp only [Bool.true_eq_false, ↓reduceIte]
    -- `mTcUnfoldWhnfCore(tc, UInt64)` → `Nat`!
    dsimp only [mTcUnfoldWhnfCore]
    let Qunf : Post [i64] := fun (raw, ()) m6 => ∃ H6,
      MsStep cfgMs.R_env (rcAdd1 (rcAdd1 R t) s) (lkHeapMaskTwoZone H5)
        (lkHeapMaskTwoZone H6) ∧
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H6
        (if raw = 0#64 then rcAdd1 (rcAdd1 R t) s
         else rcAdd1 (rcAdd1 (rcAdd1 R t) s) raw) A F 0 kf1 m6 ∧
      (raw ≠ 0#64 → LiveExprIn H6 raw (.const (lkStrName1 "Nat") []))
    refine ⟨Qunf, hLiftP
      (ex := Extern.mk "lk_tc_unfold_definition" [i64, i64] [i64])
      (by mext) (akf_unfoldDef_u64_ok api ro hΨM hΨLe hkB4 hkBmax
        hLkenvEq hHooksNe hCb0 hPins hI5a hs5
        fun _ H6 m6 hMs6 hI6 hL6 => ⟨H6, hMs6, hI6, hL6⟩), ?_⟩
    rintro ⟨rawU, ⟨⟩⟩ m6 ⟨H6, hMs6, hI6, hL6⟩
    by_cases hru0 : rawU = 0#64
    · subst hru0; rw [ite_eq_left rfl] at hI6
      exact akf_adoptErrNe0_zero_ms (extInv := extInv) hExtM
        (fun {_} hex h1 h2 {_ _ _} h =>
          hLiftP hex (hLiftExt hex h1 h2 h))
        (akf_inv_to_ms hI6) fun ec H7 m7 hneEc hMs7 hI7 =>
          kfd_dec1N (n := 4)
            (fun {_} hex h1 h2 {_ _ _} h =>
              hLiftP hex (hLiftExt hex h1 h2 h))
            ⟨H7, msStep_weaken_add1 (msStep_weaken_add1
              (khd_msStep_mask_trans (akf_inv_to_ms hI5a) hMs6 hMs7)),
              fun h => absurd h hneEc, fun h => absurd h hneEc,
              fun h => absurd h hneEc, fun _ => hI7⟩
    · rw [ite_eq_right hru0] at hI6
      have hMs56 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H5)
          (lkHeapMaskTwoZone H6) :=
        msStep_weaken_add1 (msStep_weaken_add1 hMs6)
      refine akf_adoptErrNe0_nz (extInv := extInv) hExtM hExtF
        (fun {_} hex h1 h2 {_ _ _} h =>
          hLiftP hex (hLiftExt hex h1 h2 h)) hru0 hI6
        (fun ec H7 m7 hneEc hMs7 hI7 => kfd_dec1N (n := 4)
          (fun {_} hex h1 h2 {_ _ _} h =>
            hLiftP hex (hLiftExt hex h1 h2 h))
          ⟨H7, kfd_msStep_mask_trans_sub (akf_inv_to_ms hI5a)
            (fun q hq => by
              unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega)
            hMs56 (msStep_weaken_add1 (msStep_weaken_add1 hMs7)),
            fun h => absurd h hneEc, fun h => absurd h hneEc,
            fun h => absurd h hneEc, fun _ => akf_inv_to_ms hI7⟩) ?_
      -- `lk_tc_whnf_core(tc, rawU, 0, 1)` → `rawU` (`Nat`)!
      let Qwu : Post [i64] := fun (rawW, ()) m7 => ∃ H7,
        MsStep cfgMs.R_env (rcAdd1 (rcAdd1 (rcAdd1 R t) s) rawU)
          (lkHeapMaskTwoZone H6) (lkHeapMaskTwoZone H7) ∧
        (rawW = 0#64 →
          AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H7
            (rcAdd1 (rcAdd1 (rcAdd1 R t) s) rawU) A F 0 kf1 m7) ∧
        (rawW ≠ 0#64 → rawW = rawU ∧
          AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H7
            (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R t) s) rawU) rawU)
            A F 0 kf1 m7)
      refine ⟨Qwu, Or.inl ⟨List.mem_map_of_mem
        (lkTcFullRecMod_mem_core hFnWC),
        (lkTcFullRecBelow_iff Γext 5 _ _ _ _ _ _ _).mpr ⟨3, by omega,
          akf_whnfCoreEasy_ok (extInv := extInv) hExtM hLiftExt hI6
            (hL6 hru0) (Or.inr (Or.inl rfl))
            fun _ H7 m7 hMs7 hF7 hT7 =>
              ⟨H7, hMs7, hF7, fun h =>
                let ⟨hr, kf', hle, hI7⟩ := hT7 h
                ⟨hr, akf_inv_fuel_le (by omega) hI7⟩⟩⟩⟩, ?_⟩
      rintro ⟨rawW, ⟨⟩⟩ m7 ⟨H7, hMs7, hF7, hT7⟩
      by_cases hrw0 : rawW = 0#64
      · subst hrw0
        exact akf_adoptErrNe0_zero_ms (extInv := extInv) hExtM
          (fun {_} hex h1 h2 {_ _ _} h =>
            hLiftP hex (hLiftExt hex h1 h2 h))
          (akf_inv_to_ms (hF7 rfl)) fun ec H8 m8 hneEc hMs8 hI8 =>
            khds_decObj_inv (extInv := extInv) hExtM hExtF
              (fun {_} hex h1 h2 {_ _ _} h =>
                hLiftP hex (hLiftExt hex h1 h2 h)) hI8
              fun H9 m9 hMs9 hI9 => kfd_dec1N (n := 4)
                (fun {_} hex h1 h2 {_ _ _} h =>
                  hLiftP hex (hLiftExt hex h1 h2 h))
                ⟨H9, kfd_msStep_mask_trans_sub (akf_inv_to_ms hI5a)
                  (fun q hq => by
                    unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega)
                  hMs56 (msStep_weaken_add1 (msStep_weaken_add1
                    (khd_msStep_mask_trans_add1 (akf_inv_to_ms hI6)
                      (msStep_weaken_add1
                        (khd_msStep_mask_trans (akf_inv_to_ms hI6)
                          hMs7 hMs8)) hMs9))),
                  fun h => absurd h hneEc, fun h => absurd h hneEc,
                  fun h => absurd h hneEc, fun _ => hI9⟩
      · obtain ⟨hEqW, hI7⟩ := hT7 hrw0; subst rawW
        have hMs57 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H5)
            (lkHeapMaskTwoZone H7) :=
          kfd_msStep_mask_trans_sub (akf_inv_to_ms hI5a)
            (fun q hq => by
              unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega)
            hMs56 (msStep_weaken_add1 (msStep_weaken_add1
              (msStep_weaken_add1 hMs7)))
        refine akf_adoptErrNe0_nz (extInv := extInv) hExtM hExtF
          (fun {_} hex h1 h2 {_ _ _} h =>
            hLiftP hex (hLiftExt hex h1 h2 h)) hrw0 hI7
          (fun ec H8 m8 hneEc hMs8 hI8 =>
            khds_decObj_inv (extInv := extInv) hExtM hExtF
              (fun {_} hex h1 h2 {_ _ _} h =>
                hLiftP hex (hLiftExt hex h1 h2 h)) (akf_inv_to_ms hI8)
              fun H9 m9 hMs9 hI9 => kfd_dec1N (n := 4)
                (fun {_} hex h1 h2 {_ _ _} h =>
                  hLiftP hex (hLiftExt hex h1 h2 h))
                ⟨H9, kfd_msStep_mask_trans_sub (akf_inv_to_ms hI5a)
                  (fun q hq => by
                    unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega)
                  hMs57 (msStep_weaken_add1 (msStep_weaken_add1
                    (kf_msStep_trans_add2 (akf_inv_to_ms hI7)
                      (msStep_weaken_add1 hMs8) hMs9))),
                  fun h => absurd h hneEc, fun h => absurd h hneEc,
                  fun h => absurd h hneEc, fun _ => hI9⟩) ?_
        -- Dec `rawU` (1st copy), then dec `s`, dec `1`, then `quick(Nat, Nat)`!
        refine akf_decObj_ok (extInv := extInv) hExtM hExtF
          (fun {_} hex h1 h2 {_ _ _} h =>
            hLiftP hex (hLiftExt hex h1 h2 h)) hI7
          fun H8 m8 hMs8 hI8 => ?_
        -- Swap `rcAdd1 (rcAdd1 (rcAdd1 R t) s) rawU` to drop `s`!
        have hSwap : rcAdd1 (rcAdd1 (rcAdd1 R t) s) rawU =
            rcAdd1 (rcAdd1 (rcAdd1 R t) rawU) s := by
          funext q; dsimp only [rcAdd1]; split <;> split <;> omega
        rw [hSwap] at hI8
        refine akf_decObj_ok (extInv := extInv) hExtM hExtF
          (fun {_} hex h1 h2 {_ _ _} h =>
            hLiftP hex (hLiftExt hex h1 h2 h)) hI8
          fun H9 m9 hMs9 hI9 => kf_dec1_ok
            (fun {_} hex h1 h2 {_ _ _} h =>
              hLiftP hex (hLiftExt hex h1 h2 h)) ?_
        have hMs59 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H5)
            (lkHeapMaskTwoZone H9) :=
          kfd_msStep_mask_trans_sub (akf_inv_to_ms hI5a)
            (fun q hq => by
              unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega)
            hMs57 (kfd_msStep_mask_trans_sub (akf_inv_to_ms hI7)
              (fun q hq => by
                unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega)
              (msStep_weaken_add1 (msStep_weaken_add1
                (msStep_weaken_add1 hMs8)))
              (msStep_weaken_add1 (msStep_weaken_add1 hMs9)))
        have ht9 : LiveExprIn H9 t (.const (lkStrName1 "Nat") []) :=
          liveExprIn_mask_iff.mp (liveExprIn_msStep hMs59
            (rcReachMs_mask_iff.mpr
              (kf_rcReachMs_step (akf_inv_to_ms hm) hMs05 hRt))
            (liveExprIn_mask_iff.mpr ht5))
        have hru9 : LiveExprIn H9 rawU (.const (lkStrName1 "Nat") []) := by
          have hru7 : LiveExprIn H7 rawU (.const (lkStrName1 "Nat") []) :=
            liveExprIn_mask_iff.mp (liveExprIn_msStep hMs7
              (TwoZoneReach.root (by
                simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
              (liveExprIn_mask_iff.mpr (hL6 hru0)))
          have hru8 : LiveExprIn H8 rawU (.const (lkStrName1 "Nat") []) :=
            liveExprIn_mask_iff.mp (liveExprIn_msStep hMs8
              (TwoZoneReach.root (by
                simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
              (liveExprIn_mask_iff.mpr hru7))
          exact liveExprIn_mask_iff.mp (liveExprIn_msStep hMs9
            (TwoZoneReach.root (by
              simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
            (liveExprIn_mask_iff.mpr hru8))
        -- `leanTcDeltaStepQuick(Nat, Nat)` → `q = 1#32` (`LK_DELTA_EQUAL = 2#32`)!
        dsimp only [leanTcDeltaStepQuick]
        let Qqn : Post [.bool, i32, i32] := fun (okN, qN, ecN, ()) m10 =>
          AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H9
            (rcAdd1 (rcAdd1 R t) rawU) A F 0 kf1 m10 ∧
          (okN = false → ecN ≠ 0#32) ∧ (okN = true → qN = 1#32)
        refine ⟨Qqn, Or.inl ⟨List.mem_map_of_mem
          (lkTcFullRecMod_mem_core hFnQ),
          (lkTcFullRecBelow_iff Γext 5 _ _ _ _ _ _ _).mpr ⟨1, by omega,
            kfd_quickDefEq_eqv_ok hLiftExt hI9 ht9 hru9
              (by unfold LkExpr.eqv LkExpr.eqWith; simp)
              fun _ _ _ m10 hI10 hne hq1 =>
                ⟨hI10, hne, hq1⟩⟩⟩, ?_⟩
        rintro ⟨okN, qN, ecN, ⟨⟩⟩ m10 ⟨hI10, hneEc, hqN⟩
        cases okN
        · simp only [↓reduceIte]
          exact kfd_dec1N (n := 4)
            (fun {_} hex h1 h2 {_ _ _} h =>
              hLiftP hex (hLiftExt hex h1 h2 h))
            ⟨H9, hMs59, fun h => absurd h (hneEc rfl),
              fun h => absurd h (hneEc rfl),
              fun h => absurd h (hneEc rfl),
              fun _ => akf_inv_to_ms hI10⟩
        · simp only [Bool.true_eq_false, ↓reduceIte]
          rw [hqN rfl, ite_eq_left rfl]
          exact kfd_dec1N (n := 4)
            (fun {_} hex h1 h2 {_ _ _} h =>
              hLiftP hex (hLiftExt hex h1 h2 h))
            ⟨H9, hMs59, fun _ _ => hI10, (fun _ h => by cases h),
              fun _ _ h => absurd rfl h, fun h => absurd rfl h⟩

private theorem kfd_u64Nat_lazyDeltaStep_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv} {kB : Nat}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hkB4 : minFloor + 4 * stepCost ≤ kB) (hkBmax : kB ≤ maxB)
    {progNat fuelNat workCap stubRet bud env oc lkenv cfgMs rawBase H H5 R A F kf kf1 t s m m5a}
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rest : Bag}
    {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {ivNat : LkInductiveVal}
    (hLkenvEq : cfgMs.lkenv = lkenv) (hHooksNe : cfgMs.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet))
    (hFindNat : lkenv.find? (lkStrName1 "Nat") = some (.inductInfo ivNat))
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase
      (SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg mvTrig
        mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
        F_outer 0#32) H R A F 0 kf m)
    (hMs05 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H5))
    (hRs : RcReachMs cfgMs.R_env R H s)
    (hI5a : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase
      (SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg mvTrig
        mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
        F_outer 0#32) H5 (rcAdd1 (rcAdd1 R t) s) A F 0 kf1 m5a)
    (ht5 : LiveExprIn H5 t (.const (lkStrName1 "UInt64") []))
    (hs5 : LiveExprIn H5 s (.const (lkStrName1 "Nat") [])) :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    let Γext := semAt Γ1b kB
    let extInv := SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt
      hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest
      rawOuter F_outer 0#32
    leanTcLazyDeltaReductionStepSpec (lkTcFullStepPrev Γext 4)
      (cfgMs.rt, cfgMs.tc, t, s, ()) m5a
      (fun (a', b', st, err, ()) m6 => ∃ H6,
        MsStep cfgMs.R_env R (lkHeapMaskTwoZone H5) (lkHeapMaskTwoZone H6) ∧
        (err = 0#32 → st = 2#32 →
          AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H6
            (rcAdd1 (rcAdd1 R a') b') A F 0 kf1 m6) ∧
        (err = 0#32 → st = 1#32 → a' = t ∧ b' = s ∧
          AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H6
            (rcAdd1 (rcAdd1 R t) s) A F 0 kf1 m6) ∧
        (err = 0#32 → st ≠ 1#32 → st ≠ 2#32 → st = 3#32 ∧
          SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H6
            (rcAdd1 (rcAdd1 R a') b') A F 0 kf1 m6) ∧
        (err ≠ 0#32 →
          SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H6
            (rcAdd1 (rcAdd1 R a') b') A F 0 kf1 m6))
      (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γext := semAt Γ1b kB
  let extInv := SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg
    mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
    F_outer 0#32
  have hkB3 : minFloor + 3 * stepCost ≤ kB := by omega
  have hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex h1 h2 {xs m0 Q0} h =>
      sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe hkB3 hkBmax ex hex h1 h2 xs m0 Q0 _ _ h
  have hLiftP : ∀ {n : Nat} {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext n ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {_ ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hExtM : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0 := fun hle h => khd_extInv_mono hle h
  have hExtF : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0) :=
    fun h => khd_extInv_framed h
  have hFnQ : lean__tc_quick_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnWC : lk_tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnPrj : lean__tc_try_unfold_proj_app ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mfn
  let Qst : Post [i64, i64, i32, i32] :=
    fun (a', b', st, err, ()) m6 => ∃ H6,
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H5) (lkHeapMaskTwoZone H6) ∧
      (err = 0#32 → st = 2#32 →
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H6
          (rcAdd1 (rcAdd1 R a') b') A F 0 kf1 m6) ∧
      (err = 0#32 → st = 1#32 → a' = t ∧ b' = s ∧
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H6
          (rcAdd1 (rcAdd1 R t) s) A F 0 kf1 m6) ∧
      (err = 0#32 → st ≠ 1#32 → st ≠ 2#32 → st = 3#32 ∧
        SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H6
          (rcAdd1 (rcAdd1 R a') b') A F 0 kf1 m6) ∧
      (err ≠ 0#32 →
        SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H6
          (rcAdd1 (rcAdd1 R a') b') A F 0 kf1 m6)
  change leanTcLazyDeltaReductionStepSpec (lkTcFullStepPrev Γext 4)
    (cfgMs.rt, cfgMs.tc, t, s, ()) m5a Qst (fun _ _ _ _ => False)
  dsimp only [leanTcLazyDeltaReductionStepSpec]
  obtain ⟨Rp1, Rp2, hmp1, hmp2⟩ := khds_tcStPool (akf_inv_to_ms hI5a)
  refine ⟨cfgMs.st, Rp1, hmp1, cfgMs.pool, Rp2, hmp2, ?_⟩
  have hIdU64 := hLiftExt (ex := Extern.mk "lk_tc_is_delta" [i64, i64] [i64])
    (by mext) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm (sfAssemblyCore_extraCompiledSpecs Ψ).has_isDelta _ _ _ _
      (msReach_isDelta_spec (akf_inv_to_ms hI5a) ht5 (Q := fun _ m' => m' = m5a) fun _ _ => rfl))
  refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_is_delta" [i64, i64] [i64]) (by mext) hIdU64, ?_⟩
  rintro ⟨dt, ⟨⟩⟩ m5e hm5e; subst m5e
  have hIdNat := hLiftExt (ex := Extern.mk "lk_tc_is_delta" [i64, i64] [i64])
    (by mext) (by decide) (by decide)
    (kf_isDelta_induct_zero_ok (akf_inv_to_ms hI5a) hs5 rfl (hLkenvEq ▸ hFindNat)
      (Q := fun x m' => x.1 = 0#64 ∧ m' = m5a) ⟨rfl, rfl⟩)
  refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_is_delta" [i64, i64] [i64]) (by mext) hIdNat, ?_⟩
  rintro ⟨_, ⟨⟩⟩ m5f ⟨rfl, hm5f⟩; subst m5f
  by_cases hdt0 : dt = 0#64
  · subst hdt0; rw [ite_eq_left ⟨rfl, rfl⟩]
    exact kfd_dec1N (n := 4)
      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
      ⟨H5, msStep_refl _ _ _, (fun _ h => by cases h),
        fun _ _ => ⟨rfl, rfl, hI5a⟩, fun _ h => absurd rfl h, fun h => absurd rfl h⟩
  · rw [ite_eq_right (fun h => hdt0 h.1), ite_eq_left ⟨hdt0, rfl⟩]
    refine ⟨fun r m' => r = (true, false, 0#64, 0#32, ()) ∧ m' = m5a,
      Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnPrj),
        (lkTcFullRecBelow_iff Γext 5 _ _ _ _ _ _ _).mpr ⟨1, by omega,
          akf_tryUnfoldProjApp_nonProj_ok hLiftExt (akf_inv_to_ms hI5a) hs5
            (TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; split <;> simp_all <;> omega))
            (by decide) ⟨rfl, rfl⟩⟩⟩, ?_⟩
    rintro ⟨_, _, _, _, ⟨⟩⟩ m5g ⟨hEqP, hm5g⟩; rcases hEqP with ⟨⟩; subst m5g
    simp only [Bool.true_eq_false, ↓reduceIte]
    dsimp only [mTcUnfoldWhnfCore]
    let Qunf : Post [i64] := fun (raw, ()) m6 => ∃ H6,
      MsStep cfgMs.R_env (rcAdd1 (rcAdd1 R t) s) (lkHeapMaskTwoZone H5) (lkHeapMaskTwoZone H6) ∧
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H6
        (if raw = 0#64 then rcAdd1 (rcAdd1 R t) s
         else rcAdd1 (rcAdd1 (rcAdd1 R t) s) raw) A F 0 kf1 m6 ∧
      (raw ≠ 0#64 → LiveExprIn H6 raw (.const (lkStrName1 "Nat") []))
    refine ⟨Qunf, hLiftP (ex := Extern.mk "lk_tc_unfold_definition" [i64, i64] [i64]) (by mext)
      (akf_unfoldDef_u64_ok api ro hΨM hΨLe hkB4 hkBmax hLkenvEq hHooksNe hCb0 hPins hI5a ht5
        fun _ H6 m6 hMs6 hI6 hL6 => ⟨H6, hMs6, hI6, hL6⟩), ?_⟩
    rintro ⟨rawU, ⟨⟩⟩ m6 ⟨H6, hMs6, hI6, hL6⟩
    by_cases hru0 : rawU = 0#64
    · subst hru0; rw [ite_eq_left rfl] at hI6
      exact akf_adoptErrNe0_zero_ms (extInv := extInv) hExtM
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
        (akf_inv_to_ms hI6) fun ec H7 m7 hneEc hMs7 hI7 =>
          kfd_dec1N (n := 4)
            (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
            ⟨H7, msStep_weaken_add1 (msStep_weaken_add1
              (khd_msStep_mask_trans (akf_inv_to_ms hI5a) hMs6 hMs7)),
              fun h => absurd h hneEc, fun h => absurd h hneEc,
              fun h => absurd h hneEc, fun _ => hI7⟩
    · rw [ite_eq_right hru0] at hI6
      have hMs56 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H5) (lkHeapMaskTwoZone H6) :=
        msStep_weaken_add1 (msStep_weaken_add1 hMs6)
      refine akf_adoptErrNe0_nz (extInv := extInv) hExtM hExtF
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hru0 hI6
        (fun ec H7 m7 hneEc hMs7 hI7 => kfd_dec1N (n := 4)
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
          ⟨H7, kfd_msStep_mask_trans_sub (akf_inv_to_ms hI5a)
            (fun q hq => by unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega)
            hMs56 (msStep_weaken_add1 (msStep_weaken_add1 hMs7)),
            fun h => absurd h hneEc, fun h => absurd h hneEc,
            fun h => absurd h hneEc, fun _ => akf_inv_to_ms hI7⟩) ?_
      let Qwu : Post [i64] := fun (rawW, ()) m7 => ∃ H7,
        MsStep cfgMs.R_env (rcAdd1 (rcAdd1 (rcAdd1 R t) s) rawU)
          (lkHeapMaskTwoZone H6) (lkHeapMaskTwoZone H7) ∧
        (rawW = 0#64 → AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H7
            (rcAdd1 (rcAdd1 (rcAdd1 R t) s) rawU) A F 0 kf1 m7) ∧
        (rawW ≠ 0#64 → rawW = rawU ∧
          AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H7
            (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R t) s) rawU) rawU) A F 0 kf1 m7)
      refine ⟨Qwu, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnWC),
        (lkTcFullRecBelow_iff Γext 5 _ _ _ _ _ _ _).mpr ⟨3, by omega,
          akf_whnfCoreEasy_ok (extInv := extInv) hExtM hLiftExt hI6 (hL6 hru0)
            (Or.inr (Or.inl rfl))
            fun _ H7 m7 hMs7 hF7 hT7 => ⟨H7, hMs7, hF7, fun h =>
              let ⟨hr, _, hle, hI7⟩ := hT7 h; ⟨hr, akf_inv_fuel_le (by omega) hI7⟩⟩⟩⟩, ?_⟩
      rintro ⟨rawW, ⟨⟩⟩ m7 ⟨H7, hMs7, hF7, hT7⟩
      by_cases hrw0 : rawW = 0#64
      · subst hrw0
        exact akf_adoptErrNe0_zero_ms (extInv := extInv) hExtM
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
          (akf_inv_to_ms (hF7 rfl)) fun ec H8 m8 hneEc hMs8 hI8 =>
            khds_decObj_inv (extInv := extInv) hExtM hExtF
              (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI8
              fun H9 m9 hMs9 hI9 => kfd_dec1N (n := 4)
                (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                ⟨H9, kfd_msStep_mask_trans_sub (akf_inv_to_ms hI5a)
                  (fun q hq => by unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega)
                  hMs56 (msStep_weaken_add1 (msStep_weaken_add1
                    (khd_msStep_mask_trans_add1 (akf_inv_to_ms hI6)
                      (msStep_weaken_add1 (khd_msStep_mask_trans (akf_inv_to_ms hI6)
                        hMs7 hMs8)) hMs9))),
                  fun h => absurd h hneEc, fun h => absurd h hneEc,
                  fun h => absurd h hneEc, fun _ => hI9⟩
      · obtain ⟨hEqW, hI7⟩ := hT7 hrw0; subst rawW
        have hMs57 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H5) (lkHeapMaskTwoZone H7) :=
          kfd_msStep_mask_trans_sub (akf_inv_to_ms hI5a)
            (fun q hq => by unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega)
            hMs56 (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hMs7)))
        refine akf_adoptErrNe0_nz (extInv := extInv) hExtM hExtF
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hrw0 hI7
          (fun ec H8 m8 hneEc hMs8 hI8 =>
            khds_decObj_inv (extInv := extInv) hExtM hExtF
              (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
              (akf_inv_to_ms hI8) fun H9 m9 hMs9 hI9 => kfd_dec1N (n := 4)
                (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                ⟨H9, kfd_msStep_mask_trans_sub (akf_inv_to_ms hI5a)
                  (fun q hq => by unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega)
                  hMs57 (msStep_weaken_add1 (msStep_weaken_add1
                    (kf_msStep_trans_add2 (akf_inv_to_ms hI7)
                      (msStep_weaken_add1 hMs8) hMs9))),
                  fun h => absurd h hneEc, fun h => absurd h hneEc,
                  fun h => absurd h hneEc, fun _ => hI9⟩) ?_
        refine akf_decObj_ok (extInv := extInv) hExtM hExtF
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI7
          fun H8 m8 hMs8 hI8 => ?_
        have hSwap : rcAdd1 (rcAdd1 (rcAdd1 R t) s) rawU =
            rcAdd1 (rcAdd1 (rcAdd1 R rawU) s) t := by
          funext q; dsimp only [rcAdd1]; split <;> split <;> split <;> omega
        rw [hSwap] at hI8
        refine akf_decObj_ok (extInv := extInv) hExtM hExtF
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI8
          fun H9 m9 hMs9 hI9 => kf_dec1_ok
            (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) ?_
        have hMs59 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H5) (lkHeapMaskTwoZone H9) :=
          kfd_msStep_mask_trans_sub (akf_inv_to_ms hI5a)
            (fun q hq => by unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega)
            hMs57 (kfd_msStep_mask_trans_sub (akf_inv_to_ms hI7)
              (fun q hq => by unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega)
              (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hMs8)))
              (msStep_weaken_add1 (msStep_weaken_add1 hMs9)))
        have hs9 : LiveExprIn H9 s (.const (lkStrName1 "Nat") []) :=
          liveExprIn_mask_iff.mp (liveExprIn_msStep hMs59
            (rcReachMs_mask_iff.mpr (kf_rcReachMs_step (akf_inv_to_ms hm) hMs05 hRs))
            (liveExprIn_mask_iff.mpr hs5))
        have hru9 : LiveExprIn H9 rawU (.const (lkStrName1 "Nat") []) := by
          have hru7 : LiveExprIn H7 rawU (.const (lkStrName1 "Nat") []) :=
            liveExprIn_mask_iff.mp (liveExprIn_msStep hMs7
              (TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
              (liveExprIn_mask_iff.mpr (hL6 hru0)))
          have hru8 : LiveExprIn H8 rawU (.const (lkStrName1 "Nat") []) :=
            liveExprIn_mask_iff.mp (liveExprIn_msStep hMs8
              (TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
              (liveExprIn_mask_iff.mpr hru7))
          exact liveExprIn_mask_iff.mp (liveExprIn_msStep hMs9
            (TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
            (liveExprIn_mask_iff.mpr hru8))
        dsimp only [leanTcDeltaStepQuick]
        let Qqn : Post [.bool, i32, i32] := fun (okN, qN, ecN, ()) m10 =>
          AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H9
            (rcAdd1 (rcAdd1 R rawU) s) A F 0 kf1 m10 ∧
          (okN = false → ecN ≠ 0#32) ∧ (okN = true → qN = 1#32)
        refine ⟨Qqn, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnQ),
          (lkTcFullRecBelow_iff Γext 5 _ _ _ _ _ _ _).mpr ⟨1, by omega,
            kfd_quickDefEq_eqv_ok hLiftExt hI9 hru9 hs9
              (by unfold LkExpr.eqv LkExpr.eqWith; simp)
              fun _ _ _ m10 hI10 hne hq1 => ⟨hI10, hne, hq1⟩⟩⟩, ?_⟩
        rintro ⟨okN, qN, ecN, ⟨⟩⟩ m10 ⟨hI10, hneEc, hqN⟩
        cases okN
        · simp only [↓reduceIte]
          exact kfd_dec1N (n := 4)
            (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
            ⟨H9, hMs59, fun h => absurd h (hneEc rfl), fun h => absurd h (hneEc rfl),
              fun h => absurd h (hneEc rfl), fun _ => akf_inv_to_ms hI10⟩
        · simp only [Bool.true_eq_false, ↓reduceIte]
          rw [hqN rfl, ite_eq_left rfl]
          exact kfd_dec1N (n := 4)
            (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
            ⟨H9, hMs59, fun _ _ => hI10, (fun _ h => by cases h),
              fun _ _ h => absurd rfl h, fun h => absurd rfl h⟩

/-- `lean__tc_lazy_delta_reduction(Nat, UInt64)` (depth `6`) under LIVE Kissat `extInv`. -/
private theorem kfd_natU64_lazyDelta_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv} {kB : Nat}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hkB4 : minFloor + 4 * stepCost ≤ kB) (hkBmax : kB ≤ maxB)
    {progNat fuelNat workCap stubRet bud env oc lkenv cfgMs rawBase H H5 R A F kf kf1 t s m m5}
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rest : Bag}
    {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {ivNat : LkInductiveVal}
    (hLkenvEq : cfgMs.lkenv = lkenv) (hHooksNe : cfgMs.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet))
    (hFindNat : lkenv.find? (lkStrName1 "Nat") = some (.inductInfo ivNat))
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase
      (SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg mvTrig
        mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
        F_outer 0#32) H R A F 0 kf m)
    (hMs05 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H5))
    (swap : Bool)
    (hRt : RcReachMs cfgMs.R_env R H t) (hRs : RcReachMs cfgMs.R_env R H s)
    (hI5 : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase
      (SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg mvTrig
        mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
        F_outer 0#32) H5 (rcAdd1 (rcAdd1 R t) s) A F 0 kf1 m5)
    (ht5 : LiveExprIn H5 t (.const (lkStrName1 (akfdT swap)) []))
    (hs5 : LiveExprIn H5 s (.const (lkStrName1 (akfdS swap)) [])) :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    let Γext := semAt Γ1b kB
    let extInv := SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt
      hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest
      rawOuter F_outer 0#32
    leanTcLazyDeltaReductionSpec (lkTcFullStepPrev Γext 5) (cfgMs.rt, cfgMs.tc, t, s, ()) m5
      (fun (tN, sN, dSt, dErr, ()) m6 => ∃ H6,
        MsStep cfgMs.R_env R (lkHeapMaskTwoZone H5) (lkHeapMaskTwoZone H6) ∧
        (dErr = 0#32 → dSt = 1#32 →
          AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H6
            (rcAdd1 (rcAdd1 R tN) sN) A F 0 kf1 m6) ∧
        (dErr = 0#32 → dSt = 2#32 → tN = t ∧ sN = s ∧
          AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H6
            (rcAdd1 (rcAdd1 R t) s) A F 0 kf1 m6) ∧
        ((dErr ≠ 0#32 ∨ (dSt ≠ 1#32 ∧ dSt ≠ 2#32)) →
          SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H6
            (rcAdd1 (rcAdd1 R tN) sN) A F 0 kf1 m6))
      (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γext := semAt Γ1b kB
  let extInv := SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg
    mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
    F_outer 0#32
  have hkB3 : minFloor + 3 * stepCost ≤ kB := by omega
  have hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex h1 h2 {xs m0 Q0} h =>
      sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe hkB3 hkBmax ex hex h1 h2 xs m0 Q0 _ _ h
  have hLiftP : ∀ {n : Nat} {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext n ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {_ ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hExtM : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0 := fun hle h => khd_extInv_mono hle h
  have hFnLDS : lean__tc_lazy_delta_reduction_step ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mfn
  have hFnRN : lk_tc_reduce_nat ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mfn
  have hFnOff : lean__tc_is_def_eq_offset ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  let Qld : Post [i64, i64, i32, i32] := fun (tN, sN, dSt, dErr, ()) m6 => ∃ H6,
    MsStep cfgMs.R_env R (lkHeapMaskTwoZone H5) (lkHeapMaskTwoZone H6) ∧
    (dErr = 0#32 → dSt = 1#32 →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H6
        (rcAdd1 (rcAdd1 R tN) sN) A F 0 kf1 m6) ∧
    (dErr = 0#32 → dSt = 2#32 → tN = t ∧ sN = s ∧
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H6
        (rcAdd1 (rcAdd1 R t) s) A F 0 kf1 m6) ∧
    ((dErr ≠ 0#32 ∨ (dSt ≠ 1#32 ∧ dSt ≠ 2#32)) →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H6
        (rcAdd1 (rcAdd1 R tN) sN) A F 0 kf1 m6)
  change leanTcLazyDeltaReductionSpec (lkTcFullStepPrev Γext 5)
    (cfgMs.rt, cfgMs.tc, t, s, ()) m5 Qld (fun _ _ _ _ => False)
  refine ⟨1, ?_⟩
  dsimp only [leanTcLazyDeltaLoop]
  -- Read `dyn.fl` from `tc + 64#64`
  obtain ⟨fl5, Rfl5, hmfl5, hflDec⟩ :
      ∃ fl Rfl, (cell64 (cfgMs.tc + 64#64) fl ⋆ Rfl) m5 ∧
        (fl = 0#64 → True) ∧
        (fl ≠ 0#64 → ∀ m5', (cell64 (cfgMs.tc + 64#64) (fl - 1#64) ⋆ Rfl) m5' →
          AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H5
            (rcAdd1 (rcAdd1 R t) s) A F 0 kf1 m5') := by
    rcases hI5 with ⟨mF, mE, mEnv, Hr, dy, cs, Rp, Re, Ae, np, ni, pn, nd,
      hC5, hmF, hAF, hFr, hmE, hmEnv, hRaw, hSub, hd1, hd2, hd3, hd4, hwf, hnd,
      hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, h1d, h2d, h3d,
      hlen, hch, hlp, hng, hngIdx, hmem⟩
    refine ⟨dy.fl, _, by unfold msTcFixedMem lkTypeCheckerMem at hmem; fperm hmem,
      fun _ => trivial, fun hne m5' hm5' => ?_⟩
    have hflLt : (dy.fl - 1#64).toNat ≤ kf1 := by
      have hpos : 0 < dy.fl.toNat :=
        Nat.pos_of_ne_zero fun hz => hne (BitVec.eq_of_toNat_eq hz)
      have hsub1 : (dy.fl - 1#64).toNat = dy.fl.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
          (by change 1 ≤ dy.fl.toNat; omega))]; rfl
      omega
    exact ⟨mF, mE, mEnv, Hr, { dy with fl := dy.fl - 1#64 }, cs, Rp, Re, Ae,
      np, ni, pn, nd, hC5, hmF, hAF, hFr, hmE, hmEnv, hRaw, hSub, hd1, hd2, hd3,
      hd4, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hflLt, herr0,
      h1d, h2d, h3d, hlen, hch, hlp, hng, hngIdx,
      by unfold msTcFixedMem lkTypeCheckerMem; fperm hm5'⟩
  refine ⟨fl5, Rfl5, hmfl5, ?_⟩
  by_cases hfl0 : fl5 = 0#64
  · rw [ite_eq_left hfl0]
    exact akf_fail_ok (extInv := extInv) hExtM
      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI5
      (by decide) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      fun ec H6 m6 hMs6 hI6 => kfd_dec1N (n := 4)
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
        ⟨H6, msStep_weaken_add1 (msStep_weaken_add1 hMs6),
          (fun _ h => by cases h), (fun _ h => by cases h), fun _ => hI6⟩
  · rw [ite_eq_right hfl0]
    intro m5a hm5a
    have hI5a := hflDec.2 hfl0 m5a hm5a
    -- `lean__tc_is_def_eq_offset(Nat, UInt64)` → `(true, 2#32, 0#32)`
    let Qoff : Post [.bool, i32, i32] := fun (okO, rO, ecO, ()) m5b =>
      m5b = m5a ∧ (okO = true → rO = 2#32)
    refine ⟨Qoff, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnOff),
      (lkTcFullRecBelow_iff Γext 6 _ _ _ _ _ _ _).mpr ⟨1, by omega,
        akf_offsetUndef_nonNat_ok hLiftExt (akf_inv_to_ms hI5a) ht5 hs5
          (Or.inl (by cases swap <;> simp [akfdT])) (Or.inl (by cases swap <;> simp [akfdS]))
          (fun _ => ⟨rfl, (fun h => by cases h)⟩) ⟨rfl, fun _ => rfl⟩⟩⟩, ?_⟩
    rintro ⟨okO, rO, _, ⟨⟩⟩ m5b ⟨hm5b, hrO⟩; subst m5b
    cases okO
    · simp only [↓reduceIte]
      exact kfd_dec1N (n := 4)
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
        ⟨H5, msStep_refl _ _ _, (fun _ h => by cases h), (fun _ h => by cases h),
          fun _ => akf_inv_to_ms hI5a⟩
    · simp only [Bool.true_eq_false, ↓reduceIte]
      rw [hrO rfl, ite_eq_right (by decide)]
      -- `lk_expr_has_fvar(Nat) = 0`, `lk_expr_has_fvar(UInt64) = 0` → `tryNat`
      have hFvT := hLiftExt (ex := Extern.mk "lk_expr_has_fvar" [i64] [i32])
        (by mext) (by decide) (by decide)
        (kf_hasFVar_zero_ok (Q := fun x m' => x.1 = 0#32 ∧ m' = m5a)
          (akf_inv_to_ms hI5a) ht5 (kf_dataHasFVar_const _ _) ⟨rfl, rfl⟩)
      refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_has_fvar" [i64] [i32])
        (by mext) hFvT, ?_⟩
      rintro ⟨_, ⟨⟩⟩ m5f1 ⟨rfl, hm5f1⟩; subst m5f1; rw [ite_eq_right (by decide)]
      have hFvS := hLiftExt (ex := Extern.mk "lk_expr_has_fvar" [i64] [i32])
        (by mext) (by decide) (by decide)
        (kf_hasFVar_zero_ok (Q := fun x m' => x.1 = 0#32 ∧ m' = m5a)
          (akf_inv_to_ms hI5a) hs5 (kf_dataHasFVar_const _ _) ⟨rfl, rfl⟩)
      refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_has_fvar" [i64] [i32])
        (by mext) hFvS, ?_⟩
      rintro ⟨_, ⟨⟩⟩ m5f2 ⟨rfl, hm5f2⟩; subst m5f2; rw [ite_eq_right (by decide)]
      -- `lk_tc_reduce_nat(Nat)` → `0`, `lk_tc_reduce_nat(UInt64)` → `0`
      refine ⟨fun x m' => x.1 = 0#64 ∧ m' = m5a,
        Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_whnfRem hFnRN),
          (lkTcFullRecBelow_iff Γext 6 _ _ _ _ _ _ _).mpr ⟨2, by omega,
            khd_reduceNatNone_ok hLiftExt (akf_inv_to_ms hI5a) ht5
              (by cases swap <;> decide) (by cases swap <;> decide) ⟨rfl, rfl⟩⟩⟩, ?_⟩
      rintro ⟨_, ⟨⟩⟩ m5c ⟨rfl, hm5c⟩; subst m5c
      dsimp only [mAdoptTcOptRes]
      refine khd_rdErr (akf_inv_to_ms hI5a) fun errT => ?_
      by_cases heT : errT ≠ 0#32
      · rw [ite_eq_left heT, ite_eq_right (by decide)]
        exact kfd_dec1N (n := 4)
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
          ⟨H5, msStep_refl _ _ _, (fun _ h => by cases h),
            (fun _ h => by cases h), fun _ => akf_inv_to_ms hI5a⟩
      · rw [ite_eq_right heT, ite_eq_left rfl]
        refine ⟨fun x m' => x.1 = 0#64 ∧ m' = m5a,
          Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_whnfRem hFnRN),
            (lkTcFullRecBelow_iff Γext 6 _ _ _ _ _ _ _).mpr ⟨2, by omega,
              khd_reduceNatNone_ok hLiftExt (akf_inv_to_ms hI5a) hs5
                (by cases swap <;> decide) (by cases swap <;> decide) ⟨rfl, rfl⟩⟩⟩, ?_⟩
        rintro ⟨_, ⟨⟩⟩ m5d ⟨rfl, hm5d⟩; subst m5d
        dsimp only [mAdoptTcOptRes]
        refine khd_rdErr (akf_inv_to_ms hI5a) fun errS => ?_
        by_cases heS : errS ≠ 0#32
        · rw [ite_eq_left heS, ite_eq_right (by decide)]
          exact kfd_dec1N (n := 4)
            (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
            ⟨H5, msStep_refl _ _ _, (fun _ h => by cases h),
              (fun _ h => by cases h), fun _ => akf_inv_to_ms hI5a⟩
        · rw [ite_eq_right heS, ite_eq_left rfl]
          -- `lean__tc_lazy_delta_reduction_step(Nat, UInt64)` (depth 5)!
          let Qst : Post [i64, i64, i32, i32] :=
            fun (a', b', st, err, ()) m6 => ∃ H6,
              MsStep cfgMs.R_env R (lkHeapMaskTwoZone H5)
                (lkHeapMaskTwoZone H6) ∧
              (err = 0#32 → st = 2#32 →
                AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H6
                  (rcAdd1 (rcAdd1 R a') b') A F 0 kf1 m6) ∧
              (err = 0#32 → st = 1#32 → a' = t ∧ b' = s ∧
                AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H6
                  (rcAdd1 (rcAdd1 R t) s) A F 0 kf1 m6) ∧
              (err = 0#32 → st ≠ 1#32 → st ≠ 2#32 → st = 3#32 ∧
                SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H6
                  (rcAdd1 (rcAdd1 R a') b') A F 0 kf1 m6) ∧
              (err ≠ 0#32 →
                SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H6
                  (rcAdd1 (rcAdd1 R a') b') A F 0 kf1 m6)
          refine ⟨Qst, Or.inl ⟨List.mem_map_of_mem
            (lkTcFullRecMod_mem_defEqExt hFnLDS),
            (lkTcFullRecBelow_iff Γext 6 _ _ _ _ _ _ _).mpr ⟨5, by omega,
              lkTcFullRecEnv_defEqExt_intro hFnLDS ?_⟩⟩, ?_⟩
          · cases swap
            · exact kfd_natU64_lazyDeltaStep_ok api ro hΨM hΨLe hkB4 hkBmax hLkenvEq hHooksNe
                hCb0 hPins hFindNat hm hMs05 hRt hI5a ht5 hs5
            · exact kfd_u64Nat_lazyDeltaStep_ok api ro hΨM hΨLe hkB4 hkBmax hLkenvEq hHooksNe
                hCb0 hPins hFindNat hm hMs05 hRs hI5a ht5 hs5
          · rintro ⟨a', b', st, err, ⟨⟩⟩ m6 ⟨H6, hMs6, hEq2, hEq1, hNe12, hErr⟩
            refine kfd_dec1N (n := 4)
              (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) ?_
            dsimp only
            by_cases herr : err ≠ 0#32
            · rw [ite_eq_left herr]
              exact kfd_dec1N (n := 4)
                (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                (kfd_dec1N (n := 2)
                  (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                  ⟨H6, hMs6, fun h => absurd h herr, fun h => absurd h herr,
                    fun _ => hErr herr⟩)
            · have herr0 : err = 0#32 := Decidable.of_not_not herr; subst herr0
              rw [ite_eq_right (by decide)]
              by_cases hst1 : st = 1#32
              · subst hst1; rw [ite_eq_left rfl]
                obtain ⟨rfl, rfl, hI6⟩ := hEq1 rfl rfl
                exact kfd_dec1N (n := 4)
                  (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                  (kfd_dec1N (n := 2)
                    (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                    ⟨H6, hMs6, (fun _ h => by cases h),
                      fun _ _ => ⟨rfl, rfl, hI6⟩,
                      fun h => by rcases h with h | ⟨_, h⟩ <;> exact absurd rfl h⟩)
              · rw [ite_eq_right hst1]
                by_cases hst2 : st = 2#32
                · subst hst2; rw [ite_eq_left rfl]
                  exact kfd_dec1N (n := 4)
                    (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                    (kfd_dec1N (n := 2)
                      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                      ⟨H6, hMs6, fun _ _ => hEq2 rfl rfl, (fun _ h => by cases h),
                        fun h => by rcases h with h | ⟨h, _⟩ <;> exact absurd rfl h⟩)
                · rw [ite_eq_right hst2]
                  obtain ⟨rfl, hI6⟩ := hNe12 rfl hst1 hst2
                  rw [ite_eq_left rfl]
                  exact kfd_dec1N (n := 4)
                    (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                    (kfd_dec1N (n := 2)
                      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                      ⟨H6, hMs6, (fun _ h => by cases h), (fun _ h => by cases h),
                        fun _ => hI6⟩)

/-- `leanTcDefEqCoreAfterDelta(Nat, UInt64)` → fallbacks (`false` or error). -/
private theorem kfd_natU64_afterDelta_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv} {kB : Nat}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hkB3 : minFloor + 3 * stepCost ≤ kB) (hkBmax : kB ≤ maxB)
    {progNat fuelNat workCap stubRet bud env oc lkenv cfgMs rawBase extInv H H6 R A F kf kf1 t s m
      m6}
    {Qln : Post [.bool, .bool, i32]}
    (hLkenvEq : cfgMs.lkenv = lkenv)
    (hExtM : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hExtF : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet))
    (hEqEnv : KfEqEnvOk bud lkenv)
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F 0 kf m)
    (hMs06 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H6))
    (hRt : RcReachMs cfgMs.R_env R H t) (hRs : RcReachMs cfgMs.R_env R H s)
    (hI6 : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H6 (rcAdd1 (rcAdd1
      R t) s) A F 0 kf1 m6)
    (swap : Bool)
    (ht6 : LiveExprIn H6 t (.const (lkStrName1 (akfdT swap)) []))
    (hs6 : LiveExprIn H6 s (.const (lkStrName1 (akfdS swap)) []))
    (hCleanMs : ∀ {H' m' ok eq ec},
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H6) (lkHeapMaskTwoZone H') →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H'
        (rcAdd1 (rcAdd1 R t) s) A F 0 kf1 m' →
      (ok = true → eq = false) →
      leanTcDefEqCoreClean (lkTcFullStepPrev (semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro)
        lkSfAccHookMod.fns) kB) 7) cfgMs.rt cfgMs.tc t s Qln (ok, eq, ec, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    let Γext := semAt Γ1b kB
    leanTcDefEqCoreAfterDelta (lkTcFullStepPrev Γext 7) cfgMs.rt cfgMs.tc t s Qln m6 := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γext := semAt Γ1b kB
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex h1 h2 {xs m0 Q0} h =>
      sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe hkB3 hkBmax ex hex h1 h2 xs m0 Q0 _ _ h
  have hLiftP : ∀ {n : Nat} {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext n ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {_ ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnWC : lk_tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnApp : lean__tc_is_def_eq_app ∈ lkTcDefEqExtFns := by dsimp only [lkTcDefEqExtFns]; mfn
  -- `leanTcDefEqCoreAfterDelta`: tags 4 & 4, `name_eq("Nat", "UInt64") = 0`!
  dsimp only [leanTcDefEqCoreAfterDelta]
  obtain ⟨Rp1, Rp2, hmp1, hmp2⟩ := khds_tcStPool (akf_inv_to_ms hI6)
  refine ⟨cfgMs.st, Rp1, hmp1, cfgMs.pool, Rp2, hmp2, ?_⟩
  have hTag4T := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32])
    (by mext) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
      (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 4#32 ∧ m' = m6)
        (msReach_to_liveHeapInv (akf_inv_to_ms hI6)) ht6 ⟨rfl, rfl⟩))
  have hTag4S := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32])
    (by mext) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
      (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 4#32 ∧ m' = m6)
        (msReach_to_liveHeapInv (akf_inv_to_ms hI6)) hs6 ⟨rfl, rfl⟩))
  refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext)
    hTag4T, ?_⟩
  rintro ⟨_, ⟨⟩⟩ m6a ⟨rfl, hm6a⟩; subst m6a; rw [ite_eq_right (by decide)]
  refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext)
    hTag4S, ?_⟩
  rintro ⟨_, ⟨⟩⟩ m6b ⟨rfl, hm6b⟩; subst m6b; rw [ite_eq_right (by decide)]
  have ht6_keep := ht6; have hs6_keep := hs6
  rcases ht6 with ⟨tnP, _, hcT, htn, _⟩
  rcases hs6 with ⟨snP, _, hcS, hsn, _⟩
  have hGetT := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64])
    (by mext) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
      (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = tnP ∧ m' = m6)
        (msReach_to_liveHeapInv (akf_inv_to_ms hI6)) hcT (i := 0) (by simp)
        (by decide) ⟨rfl, rfl⟩))
  have hGetS := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64])
    (by mext) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
      (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = snP ∧ m' = m6)
        (msReach_to_liveHeapInv (akf_inv_to_ms hI6)) hcS (i := 0) (by simp)
        (by decide) ⟨rfl, rfl⟩))
  refine ⟨_, hLiftP (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext)
    hGetT, ?_⟩
  rintro ⟨tnP', ⟨⟩⟩ m6c ⟨hEqT, hm6c⟩; dsimp only at hEqT; subst tnP'; subst m6c
  refine ⟨_, hLiftP (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext)
    hGetS, ?_⟩
  rintro ⟨snP', ⟨⟩⟩ m6d ⟨hEqS, hm6d⟩; dsimp only at hEqS; subst snP'; subst m6d
  -- `mNameEq(pool, "Nat", "UInt64")` → `false`!
  dsimp only [TypeChecker.EngineWpDefEq2.mNameEq]
  have hNePtr : tnP ≠ snP := fun heq => by
    subst heq
    have h := lkName_realizes_det
      (lkHeapWf_twoZoneWf (msReach_to_heapWf (akf_inv_to_ms hI6))) htn hsn
    exact lkStr1_ne_1 (akfd_ts_ne swap) h
  rw [ite_eq_right hNePtr]
  have hNameEqSpec : Core.ProofsCoreAlgName.lkNameEqSpec
      (cfgMs.pool, tnP, snP, ()) m6
      (fun x m' => x.1 = 0#32 ∧ m' = m6) (fun _ _ _ _ => False) := by
    rcases akf_inv_to_ms hI6 with ⟨_, _, _, H_real, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, hSub, _, _, _, _, hwfR, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, hmemR⟩
    exact UnivMpzBoundLeCoreOps.lkTwoZoneExt_name_eq_sub hwfR hSub hmemR htn
      hsn ⟨by rw [beq_false_of_ne (lkStr1_ne_1 (akfd_ts_ne swap))]; rfl, rfl⟩
  have hNeq := hLiftExt (ex := Extern.mk "lk_name_eq" [i64, i64, i64] [i32])
    (by mext) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hRtCore.nameEq_has _ _ _ _ hNameEqSpec)
  refine ⟨_, hLiftP (ex := Extern.mk "lk_name_eq" [i64, i64, i64] [i32])
    (by mext) hNeq, ?_⟩
  rintro ⟨_, ⟨⟩⟩ m6e ⟨rfl, hm6e⟩; subst m6e
  rw [ite_eq_left (by decide)]
  -- `chkFvar` (`4 ≠ 1`) → `chkProj` (`4 ≠ 11`) → `leanTcDefEqCoreFallbacks`!
  refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext)
    hTag4T, ?_⟩
  rintro ⟨_, ⟨⟩⟩ m6f ⟨rfl, hm6f⟩; subst m6f; rw [ite_eq_left (by decide)]
  refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext)
    hTag4T, ?_⟩
  rintro ⟨_, ⟨⟩⟩ m6g ⟨rfl, hm6g⟩; subst m6g; rw [ite_eq_left (by decide)]
  -- `leanTcDefEqCoreFallbacks`: whnf_core(false, false) → app → eta → struct
  -- → strLit → unitLike → `false`!
  dsimp only [leanTcDefEqCoreFallbacks]
  let QwT2 : Post [i64] := fun (raw, ()) m7 => ∃ H7,
    MsStep cfgMs.R_env (rcAdd1 (rcAdd1 R t) s) (lkHeapMaskTwoZone H6)
      (lkHeapMaskTwoZone H7) ∧
    (raw = 0#64 → AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H7
      (rcAdd1 (rcAdd1 R t) s) A F 0 kf1 m7) ∧
    (raw ≠ 0#64 → raw = t ∧ AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv
      H7
      (rcAdd1 (rcAdd1 (rcAdd1 R t) s) t) A F 0 kf1 m7)
  refine ⟨QwT2, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnWC),
    (lkTcFullRecBelow_iff Γext 8 _ _ _ _ _ _ _).mpr ⟨3, by omega,
      akf_whnfCoreEasy_ok (extInv := extInv) hExtM hLiftExt hI6 ht6_keep
        (Or.inr (Or.inl rfl))
        fun _ H7 m7 hMs7 hF7 hT7 => ⟨H7, hMs7, hF7, fun h =>
          let ⟨hr, kf', hle, hI7⟩ := hT7 h
          ⟨hr, akf_inv_fuel_le (by omega) hI7⟩⟩⟩⟩, ?_⟩
  rintro ⟨tNN, ⟨⟩⟩ m7 ⟨H7, hMs7, hF7, hT7⟩
  by_cases htNN : tNN = 0#64
  · subst htNN
    exact akf_adoptErrNe0_zero_ms (extInv := extInv) hExtM
      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
      (akf_inv_to_ms (hF7 rfl)) fun _ H8 m8 _ hMs8 hI8 =>
        hCleanMs (msStep_weaken_add1 (msStep_weaken_add1
          (khd_msStep_mask_trans (akf_inv_to_ms hI6) hMs7 hMs8))) hI8
          (fun h => by cases h)
  · obtain ⟨hEqTNN, hI7⟩ := hT7 htNN; subst tNN
    refine akf_adoptErrNe0_nz (extInv := extInv) hExtM hExtF
      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
      htNN hI7
      (fun _ H8 m8 _ hMs8 hI8 => hCleanMs (msStep_weaken_add1
        (msStep_weaken_add1 (khd_msStep_mask_trans (akf_inv_to_ms hI6) hMs7
          hMs8))) (akf_inv_to_ms hI8) (fun h => by cases h)) ?_
    have hs7 : LiveExprIn H7 s (.const (lkStrName1 (akfdS swap)) []) :=
      liveExprIn_mask_iff.mp (liveExprIn_msStep hMs7
        (TwoZoneReach.root (by
          simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
        (liveExprIn_mask_iff.mpr hs6_keep))
    let QwS2 : Post [i64] := fun (raw, ()) m8 => ∃ H8,
      MsStep cfgMs.R_env (rcAdd1 (rcAdd1 (rcAdd1 R t) s) t)
        (lkHeapMaskTwoZone H7) (lkHeapMaskTwoZone H8) ∧
      (raw = 0#64 → AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H8
        (rcAdd1 (rcAdd1 (rcAdd1 R t) s) t) A F 0 kf1 m8) ∧
      (raw ≠ 0#64 → raw = s ∧ AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv
        H8
        (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R t) s) t) s) A F 0 kf1 m8)
    refine ⟨QwS2, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnWC),
      (lkTcFullRecBelow_iff Γext 8 _ _ _ _ _ _ _).mpr ⟨3, by omega,
        akf_whnfCoreEasy_ok (extInv := extInv) hExtM hLiftExt hI7 hs7
          (Or.inr (Or.inl rfl))
          fun _ H8 m8 hMs8 hF8 hT8 => ⟨H8, hMs8, hF8, fun h =>
            let ⟨hr, kf', hle, hI8⟩ := hT8 h
            ⟨hr, akf_inv_fuel_le (by omega) hI8⟩⟩⟩⟩, ?_⟩
    rintro ⟨sNN, ⟨⟩⟩ m8 ⟨H8, hMs8, hF8, hT8⟩
    by_cases hsNN : sNN = 0#64
    · subst hsNN
      exact akf_adoptErrNe0_zero_ms (extInv := extInv) hExtM
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
        (akf_inv_to_ms (hF8 rfl)) fun _ H9 m9 _ hMs9 hI9 =>
          khds_decObj_inv (extInv := extInv) hExtM hExtF
            (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
            hI9 fun H10 m10 hMs10 hI10 => hCleanMs
              (msStep_weaken_add1 (msStep_weaken_add1
                (khd_msStep_mask_trans (akf_inv_to_ms hI6) hMs7
                  (khd_msStep_mask_trans_add1 (akf_inv_to_ms hI7)
                    (msStep_weaken_add1 (khd_msStep_mask_trans
                      (akf_inv_to_ms hI7) hMs8 hMs9)) hMs10))))
              hI10 (fun h => by cases h)
    · obtain ⟨hEqSNN, hI8⟩ := hT8 hsNN; subst sNN
      refine akf_adoptErrNe0_nz (extInv := extInv) hExtM hExtF
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
        hsNN hI8
        (fun _ H9 m9 _ hMs9 hI9 => khds_decObj_inv (extInv := extInv) hExtM
          hExtF (fun {_} hex h1 h2 {_ _ _} h =>
            hLiftP hex (hLiftExt hex h1 h2 h)) (akf_inv_to_ms hI9)
          fun H10 m10 hMs10 hI10 => hCleanMs
            (msStep_weaken_add1 (msStep_weaken_add1
              (khd_msStep_mask_trans (akf_inv_to_ms hI6) hMs7
                (khd_msStep_mask_trans_add1 (akf_inv_to_ms hI7)
                  (msStep_weaken_add1 hMs8)
                  (kf_msStep_trans_add2 (akf_inv_to_ms hI8)
                    (msStep_weaken_add1 hMs9) hMs10)))))
            hI10 (fun h => by cases h)) ?_
      rw [ite_eq_right (fun h => h.elim (fun h1 => h1 rfl) (fun h2 => h2 rfl))]
      refine akf_decObj_ok (extInv := extInv) hExtM hExtF
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
        hI8 fun H9 m9 hMs9 hI9 => akf_decObj_ok (extInv := extInv) hExtM hExtF
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
          hI9 fun H10 m10 hMs10 hI10 => ?_
      have hMs610 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H6)
          (lkHeapMaskTwoZone H10) :=
        kfd_msStep_mask_trans_sub (akf_inv_to_ms hI6)
          (fun q hq => by unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega)
          (msStep_weaken_add1 (msStep_weaken_add1 hMs7))
          (kfd_msStep_mask_trans_sub (akf_inv_to_ms hI7)
            (fun q hq => by
              unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega)
            (msStep_weaken_add1 (msStep_weaken_add1
              (msStep_weaken_add1 hMs8)))
            (msStep_weaken_add1 (msStep_weaken_add1
              (kf_msStep_trans_add2 (akf_inv_to_ms hI8)
                (msStep_weaken_add1 hMs9) hMs10))))
      have ht10 : LiveExprIn H10 t (.const (lkStrName1 (akfdT swap)) []) :=
        liveExprIn_mask_iff.mp (liveExprIn_msStep hMs610
          (rcReachMs_mask_iff.mpr
            (kf_rcReachMs_step (akf_inv_to_ms hm) hMs06 hRt))
          (liveExprIn_mask_iff.mpr ht6_keep))
      have hs10 : LiveExprIn H10 s (.const (lkStrName1 (akfdS swap)) []) :=
        liveExprIn_mask_iff.mp (liveExprIn_msStep hMs610
          (rcReachMs_mask_iff.mpr
            (kf_rcReachMs_step (akf_inv_to_ms hm) hMs06 hRs))
          (liveExprIn_mask_iff.mpr hs6_keep))
      -- 1. `is_def_eq_app(Nat, UInt64)` → `false`
      refine ⟨fun r m' => r = (true, false, 0#32, ()) ∧ m' = m10,
        Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_defEqExt hFnApp),
          (lkTcFullRecBelow_iff Γext 8 _ _ _ _ _ _ _).mpr ⟨1, by omega,
            kf_isDefEqApp_nonApp_ok hLiftExt (akf_inv_to_ms hI10) ht10
              (by cases swap <;> decide) ⟨rfl, rfl⟩⟩⟩, ?_⟩
      rintro ⟨_, _, _, ⟨⟩⟩ m10a ⟨hEqA, hm10a⟩
      rcases hEqA with ⟨⟩; subst m10a
      simp only [Bool.true_eq_false, ↓reduceIte]
      -- 2-6: `eta_exp` (x2), `eta_struct` (x2), `str_lit` (x2), `unit_like`!
      exact kfd_natU64_tailFallbacks_ok (extInv := extInv) api ro hΨM hΨLe
        hkB3 hkBmax hLkenvEq hExtM hExtF hPins hEqEnv hI10 swap ht10 hs10
        (TwoZoneReach.root (by
          unfold rcSupp rcFull rcAdd1
          split <;> split <;> simp_all <;> omega))
        (TwoZoneReach.root (by
          simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
        fun hMs11 hI11 hF11 =>
          hCleanMs (kfd_msStep_mask_trans_sub (akf_inv_to_ms hI6)
            (fun q hq => by
              unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega)
            hMs610 (msStep_weaken_add1 (msStep_weaken_add1 hMs11)))
            hI11 hF11

/-- **Real Compiled `lk_tc_is_def_eq(tc, Nat, UInt64)`** (`depth = 10`) under LIVE Kissat
`SfV2KissatSoundExtInv` (`hooks ≠ 0#64`):
- On `res = 1#32` (`LK_TC_TRUE`): **`AkfTcInv` is preserved** (with `(Nat, UInt64)` inserted into
  `mDefEq` backed by `akf_nat_u64_defEq`)!
- On `res ≠ 1#32` (`0#32` or `2#32`): `SfTcMemSafeInvAtMemReachEx` is preserved! -/
private theorem kfd_isDefEq_natU64_both_ok (swap : Bool)
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv} {kB : Nat}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hkB4 : minFloor + 4 * stepCost ≤ kB) (hkBmax : kB ≤ maxB)
    {progNat fuelNat workCap stubRet bud env oc lkenv cfgMs rawBase H R A F kf t s m} {Q : Post
      [i32]}
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rest : Bag}
    {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    (hLkenvEq : cfgMs.lkenv = lkenv) (hHooksNe : cfgMs.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet))
    (hRecs : V2ArbKissatPinnedEnvRecsOk progNat fuelNat workCap stubRet bud env) (hEqEnv : KfEqEnvOk
      bud lkenv)
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase
      (SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg mvTrig
        mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
        F_outer 0#32) H R A F 0 kf m)
    (ht : LiveExprIn H t (.const (lkStrName1 (akfdT swap)) []))
    (hs : LiveExprIn H s (.const (lkStrName1 (akfdS swap)) []))
    (hRt : RcReachMs cfgMs.R_env R H t) (hRs : RcReachMs cfgMs.R_env R H s)
    (hQ : ∀ res H' m', MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (res = 1#32 → AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase
        (SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg mvTrig
          mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
          F_outer 0#32) H' R A F 0 kf m') → (res ≠ 1#32 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase
        (SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg mvTrig
          mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
          F_outer 0#32) H' R A F 0 kf m') → Q (res, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    lkTcFullRecEnv (semAt Γ1b kB) 10 "lk_tc_is_def_eq" [i64, i64, i64] [i32]
      (cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γext := semAt Γ1b kB
  let extInv := SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg
    mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
    F_outer 0#32
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hkB3 : minFloor + 3 * stepCost ≤ kB := by omega
  have hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) := fun {ex} hex h1 h2 _ =>
    sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe hkB3 hkBmax ex hex h1 h2 _ _ _ _ _
  have hLiftP : ∀ {n : Nat} {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext n ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {_ ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hExtM : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0 := fun hle h => khd_extInv_mono hle h
  have hExtF : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0) :=
    fun h => khd_extInv_framed h
  have hFnLk : lk_tc_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnLn : lean__tc_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnCore : lean__tc_is_def_eq_core ∈ lkTcDefEqExtFns := by dsimp only [lkTcDefEqExtFns]; mfn
  have hFnQ : lean__tc_quick_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnPI : lean__tc_is_def_eq_proof_irrel ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mfn
  have hFnWC : lk_tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnLD : lean__tc_lazy_delta_reduction ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mfn
  obtain ⟨ivNat, hFindNat⟩ := akf_nat_pin_induct hPins
  have hNatU64Def := akf_nat_u64_defEq (oc := oc) hRecs
  have hShapeNU : (LkExpr.const (lkStrName1 (akfdT swap)) []).eqv
        (.const (lkStrName1 (akfdS swap)) []) = true ∨
      (lkExprTag (.const (lkStrName1 (akfdT swap)) []) ≠
          lkExprTag (.const (lkStrName1 (akfdS swap)) []) ∨
        (lkExprTag (.const (lkStrName1 (akfdT swap)) []) ≠ 6 ∧
         lkExprTag (.const (lkStrName1 (akfdT swap)) []) ≠ 7 ∧
         lkExprTag (.const (lkStrName1 (akfdT swap)) []) ≠ 3 ∧
         lkExprTag (.const (lkStrName1 (akfdT swap)) []) ≠ 10 ∧
         lkExprTag (.const (lkStrName1 (akfdT swap)) []) ≠ 9)) :=
    Or.inr (Or.inr (by cases swap <;> decide))
  refine lkTcFullRecEnv_core_intro hFnLk ?_
  change lkTcIsDefEqSpec (lkTcFullStepPrev Γext 9) (cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False)
  dsimp only [lkTcIsDefEqSpec, cWrapExpB, mTcRt]
  obtain ⟨R1, R2, hm1, hm2⟩ := khds_tcStRt (akf_inv_to_ms hm)
  refine ⟨cfgMs.st, R1, hm1, cfgMs.rt, R2, hm2, ?_⟩
  let Qln : Post [.bool, .bool, i32] := fun (ok, eq, _, ()) m1 => ∃ H1,
    MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) ∧
    (ok = true → eq = true → AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv
      H1 R A F 0 kf m1) ∧ ((ok = false ∨ eq = false) →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R A F 0 kf m1)
  refine ⟨Qln, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnLn),
    (lkTcFullRecBelow_iff Γext 10 _ _ _ _ _ _ _).mpr ⟨9, by omega,
      lkTcFullRecEnv_core_intro hFnLn ?_⟩⟩, ?_⟩
  · change leanTcIsDefEqSpec (lkTcFullStepPrev Γext 8) (cfgMs.rt, cfgMs.tc, t, s, ()) m Qln
      (fun _ _ _ _ => False)
    dsimp only [leanTcIsDefEqSpec]
    refine ⟨Qln, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_defEqExt hFnCore),
      (lkTcFullRecBelow_iff Γext 9 _ _ _ _ _ _ _).mpr ⟨8, by omega,
        lkTcFullRecEnv_defEqExt_intro hFnCore ?_⟩⟩, ?_⟩
    · change leanTcIsDefEqCoreSpec (lkTcFullStepPrev Γext 7) (cfgMs.rt, cfgMs.tc, t, s, ()) m Qln
        (fun _ _ _ _ => False)
      dsimp only [leanTcIsDefEqCoreSpec]
      refine akf_scopedEnter_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
        hm
        (fun m1 hI1 => akf_tcErrCode_ok
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI1 (by decide)
          fun _ m2 hI2 => ⟨H, msStep_refl _ _ _, (fun h _ => by cases h),
            fun _ => akf_inv_to_ms hI2⟩)
        fun kf1 m1 hkf1 hI1 => ?_
      have hSync := hLiftExt (ex := Extern.mk "lk_tc_sync_env" [i64] []) (by mext) (by decide)
        (by decide) (sfMpzBoundLe_lift_asm hC.hLower.hSyncEnv _ _ _ _
          (msReach_syncEnv_spec (Q := fun () m' => m' = m1) (akf_inv_to_ms hI1) rfl))
      refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_sync_env" [i64] []) (by mext) hSync, ?_⟩
      rintro ⟨⟩ m1a hm1a; subst hm1a
      let Qq0 : Post [.bool, i32, i32] := fun (okQ, rQ, _, ()) m2 =>
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F 0 kf1 m2 ∧
        (okQ = true → rQ = 1#32 ∨ rQ = 2#32)
      refine ⟨Qq0, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnQ),
        (lkTcFullRecBelow_iff Γext 8 _ _ _ _ _ _ _).mpr ⟨1, by omega,
          akf_quickDefEq_ok hLiftExt hI1 ht hs hShapeNU fun _ _ _ m2 hI2 hr _ _ => ⟨hI2, hr⟩⟩⟩, ?_⟩
      rintro ⟨okQ, rQ, _, ⟨⟩⟩ m2 ⟨hI2, hrQ⟩
      cases okQ
      · simp only [↓reduceIte]
        exact akf_recExit_ok hI2 fun m3 hI3 =>
          ⟨H, msStep_refl _ _ _, (fun h _ => by cases h),
            fun _ => msReach_fuel_le (by omega) (akf_inv_to_ms hI3)⟩
      · simp only [Bool.true_eq_false, ↓reduceIte]
        by_cases hr2 : rQ ≠ 2#32
        · rw [ite_eq_left hr2]
          have hr1 : rQ = 1#32 := (hrQ rfl).resolve_right hr2; subst hr1
          exact akf_recExit_ok hI2 fun m3 hI3 =>
            ⟨H, msStep_refl _ _ _, fun _ _ => akf_inv_fuel_le (by omega) hI3,
              fun h => by cases h with | inl h => cases h | inr h => cases h⟩
        · have hrEq2 : rQ = 2#32 := Decidable.of_not_not hr2; subst hrEq2
          rw [ite_eq_right (by decide)]
          have hAfterBool : leanTcDefEqCoreAfterBool (lkTcFullStepPrev Γext 7) cfgMs.rt cfgMs.tc
              t s Qln m2 := by
            dsimp only [leanTcDefEqCoreAfterBool]
            let Qpi : Post [.bool, i32, i32] := fun (okP, piR, _, ()) m3 => ∃ H3,
              MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H3) ∧
              (okP = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H3 R A F 0 kf1 m3) ∧
              (okP = true → piR = 2#32 ∧
                AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H3 R A F 0
                  kf1 m3)
            refine ⟨Qpi, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnPI),
              (lkTcFullRecBelow_iff Γext 8 _ _ _ _ _ _ _).mpr ⟨7, by omega,
                akf_proofIrrel_leaf_ok (extInv := extInv) api ro hΨM hΨLe hkB3 hkBmax hLkenvEq
                  hExtM hExtF hPins hEqEnv hI2 ht hRt (Or.inr (Or.inr ⟨_, _, rfl⟩))
                  (akfd_expTy_t swap _ _ _) (Or.inr (Or.inl ⟨.succ .zero, rfl⟩))
                  rfl rfl
                  fun _ _ _ H3 m3 hMs3 hF3 hT3 => ⟨H3, hMs3, hF3, hT3⟩⟩⟩, ?_⟩
            rintro ⟨okP, piR, _, ⟨⟩⟩ m3 ⟨H3, hMs3, hF3, hT3⟩
            cases okP
            · simp only [↓reduceIte]
              exact khds_recExit_inv (hF3 rfl) fun m4 hI4 =>
                ⟨H3, hMs3, (fun h _ => by cases h), fun _ => msReach_fuel_le (by omega) hI4⟩
            · simp only [Bool.true_eq_false, ↓reduceIte]
              obtain ⟨rfl, hI3⟩ := hT3 rfl
              rw [ite_eq_right (by decide)]
              have ht3 : LiveExprIn H3 t (.const (lkStrName1 (akfdT swap)) []) :=
                liveExprIn_mask_iff.mp (liveExprIn_msStep hMs3 (rcReachMs_mask_iff.mpr hRt)
                  (liveExprIn_mask_iff.mpr ht))
              have hs3 : LiveExprIn H3 s (.const (lkStrName1 (akfdS swap)) []) :=
                liveExprIn_mask_iff.mp (liveExprIn_msStep hMs3 (rcReachMs_mask_iff.mpr hRs)
                  (liveExprIn_mask_iff.mpr hs))
              let Qwt : Post [i64] := fun (raw, ()) m4 => ∃ H4,
                MsStep cfgMs.R_env R (lkHeapMaskTwoZone H3) (lkHeapMaskTwoZone H4) ∧
                (raw = 0#64 → AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv
                  H4 R A F 0 kf1 m4) ∧ (raw ≠ 0#64 → raw = t ∧
                  AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H4 (rcAdd1
                    R t) A F 0 kf1 m4)
              refine ⟨Qwt, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnWC),
                (lkTcFullRecBelow_iff Γext 8 _ _ _ _ _ _ _).mpr ⟨3, by omega,
                  akf_whnfCoreEasy_ok (extInv := extInv) hExtM hLiftExt hI3 ht3 (Or.inr (Or.inl
                    rfl))
                    fun _ H4 m4 hMs4 hF4 hT4 => ⟨H4, hMs4, hF4, fun h =>
                      let ⟨hr, _, hkf', hI4⟩ := hT4 h
                      ⟨hr, akf_inv_fuel_le (by omega) hI4⟩⟩⟩⟩, ?_⟩
              rintro ⟨tN0, ⟨⟩⟩ m4 ⟨H4, hMs4, hF4, hT4⟩
              by_cases htN0 : tN0 = 0#64
              · subst htN0
                exact akf_adoptErrNe0_zero_ms (extInv := extInv) hExtM
                  (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                  (akf_inv_to_ms (hF4 rfl)) fun _ H5 m5 _ hMs5 hI5 =>
                    khds_recExit_inv hI5 fun m6 hI6 =>
                      ⟨H5, khd_msStep_mask_trans (akf_inv_to_ms hm) hMs3
                        (khd_msStep_mask_trans (akf_inv_to_ms hI3) hMs4 hMs5),
                        (fun h _ => by cases h), fun _ => msReach_fuel_le (by omega) hI6⟩
              · obtain ⟨htEq, hI4⟩ := hT4 htN0; subst tN0
                have hMs04 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H4) :=
                  khd_msStep_mask_trans (akf_inv_to_ms hm) hMs3 hMs4
                refine akf_adoptErrNe0_nz (extInv := extInv) hExtM hExtF
                  (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) htN0 hI4
                  (fun _ H5 m5 _ hMs5 hI5 => khds_recExit_inv (akf_inv_to_ms hI5) fun m6 hI6 =>
                    ⟨H5, khd_msStep_mask_trans (akf_inv_to_ms hm) hMs04 hMs5,
                      (fun h _ => by cases h), fun _ => msReach_fuel_le (by omega) hI6⟩) ?_
                have hs4 : LiveExprIn H4 s (.const (lkStrName1 (akfdS swap)) []) :=
                  liveExprIn_mask_iff.mp (liveExprIn_msStep hMs04 (rcReachMs_mask_iff.mpr hRs)
                    (liveExprIn_mask_iff.mpr hs))
                let Qws : Post [i64] := fun (raw, ()) m5 => ∃ H5,
                  MsStep cfgMs.R_env (rcAdd1 R t) (lkHeapMaskTwoZone H4) (lkHeapMaskTwoZone H5) ∧
                  (raw = 0#64 →
                    AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H5
                      (rcAdd1 R t) A F 0 kf1 m5) ∧ (raw ≠ 0#64 → raw = s ∧
                    AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H5
                      (rcAdd1 (rcAdd1 R t) s) A F 0 kf1 m5)
                refine ⟨Qws, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnWC),
                  (lkTcFullRecBelow_iff Γext 8 _ _ _ _ _ _ _).mpr ⟨3, by omega,
                    akf_whnfCoreEasy_ok (extInv := extInv) hExtM hLiftExt hI4 hs4
                      (Or.inr (Or.inl rfl))
                      fun _ H5 m5 hMs5 hF5 hT5 => ⟨H5, hMs5, hF5, fun h =>
                        let ⟨hr, _, hkf', hI5⟩ := hT5 h
                        ⟨hr, akf_inv_fuel_le (by omega) hI5⟩⟩⟩⟩, ?_⟩
                rintro ⟨sN0, ⟨⟩⟩ m5 ⟨H5, hMs5, hF5, hT5⟩
                by_cases hsN0 : sN0 = 0#64
                · subst hsN0
                  exact akf_adoptErrNe0_zero_ms (extInv := extInv) hExtM
                    (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                    (akf_inv_to_ms (hF5 rfl)) fun _ H6 m6 _ hMs6 hI6 =>
                      khds_decObj_inv (extInv := extInv) hExtM hExtF
                        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI6
                        fun H7 m7 hMs7 hI7 => khds_recExit_inv hI7 fun m8 hI8 =>
                          ⟨H7, khd_msStep_mask_trans (akf_inv_to_ms hm) hMs04
                            (khd_msStep_mask_trans_add1 (akf_inv_to_ms hI4)
                              (msStep_weaken_add1 (khd_msStep_mask_trans (akf_inv_to_ms hI4) hMs5
                                hMs6)) hMs7),
                            (fun h _ => by cases h), fun _ => msReach_fuel_le (by omega) hI8⟩
                · obtain ⟨hsEq, hI5⟩ := hT5 hsN0; subst sN0
                  have hMs05 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H5) :=
                    khd_msStep_mask_trans (akf_inv_to_ms hm) hMs04 (msStep_weaken_add1 hMs5)
                  refine akf_adoptErrNe0_nz (extInv := extInv) hExtM hExtF
                    (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hsN0 hI5
                    (fun _ H6 m6 _ hMs6 hI6 => khds_decObj_inv (extInv := extInv) hExtM hExtF
                      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                      (akf_inv_to_ms hI6) fun H7 m7 hMs7 hI7 => khds_recExit_inv hI7 fun m8 hI8 =>
                        ⟨H7, khd_msStep_mask_trans (akf_inv_to_ms hm) hMs05
                          (kf_msStep_trans_add2 (akf_inv_to_ms hI5) (msStep_weaken_add1 hMs6) hMs7),
                          (fun h _ => by cases h), fun _ => msReach_fuel_le (by omega) hI8⟩) ?_
                  rw [ite_eq_right (fun h => h.elim (fun h1 => h1 rfl) (fun h2 => h2 rfl))]
                  have ht5 : LiveExprIn H5 t (.const (lkStrName1 (akfdT swap)) []) :=
                    liveExprIn_mask_iff.mp (liveExprIn_msStep hMs05 (rcReachMs_mask_iff.mpr hRt)
                      (liveExprIn_mask_iff.mpr ht))
                  have hs5 : LiveExprIn H5 s (.const (lkStrName1 (akfdS swap)) []) :=
                    liveExprIn_mask_iff.mp (liveExprIn_msStep hMs05 (rcReachMs_mask_iff.mpr hRs)
                      (liveExprIn_mask_iff.mpr hs))
                  let Qld : Post [i64, i64, i32, i32] := fun (tN, sN, dSt, dErr, ()) m6 => ∃ H6,
                    MsStep cfgMs.R_env R (lkHeapMaskTwoZone H5) (lkHeapMaskTwoZone H6) ∧
                    (dErr = 0#32 → dSt = 1#32 →
                      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H6
                        (rcAdd1 (rcAdd1 R tN) sN) A F 0 kf1 m6) ∧
                    (dErr = 0#32 → dSt = 2#32 → tN = t ∧ sN = s ∧
                      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H6
                        (rcAdd1 (rcAdd1 R t) s) A F 0 kf1 m6) ∧
                    ((dErr ≠ 0#32 ∨ (dSt ≠ 1#32 ∧ dSt ≠ 2#32)) →
                      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H6
                        (rcAdd1 (rcAdd1 R tN) sN) A F 0 kf1 m6)
                  refine ⟨Qld, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_defEqExt hFnLD),
                    (lkTcFullRecBelow_iff Γext 8 _ _ _ _ _ _ _).mpr ⟨6, by omega,
                      lkTcFullRecEnv_defEqExt_intro hFnLD ?_⟩⟩, ?_⟩
                  · exact kfd_natU64_lazyDelta_ok api ro hΨM hΨLe hkB4 hkBmax hLkenvEq
                      hHooksNe hCb0 hPins hFindNat hm hMs05 swap hRt hRs hI5 ht5 hs5
                  · -- Post-`lazy_delta_reduction` in `leanTcDefEqCoreAfterBool`:
                    rintro ⟨tN, sN, dSt, dErr, ⟨⟩⟩ m6 ⟨H6, hMs6, hD1, hD2, hDOth⟩
                    have hMs06 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H)
                        (lkHeapMaskTwoZone H6) :=
                      khd_msStep_mask_trans (akf_inv_to_ms hm) hMs05 hMs6
                    refine kfd_dec1N (n := 4)
                      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) ?_
                    dsimp only
                    by_cases hde : dErr ≠ 0#32
                    · rw [ite_eq_left hde]
                      have hI6 := hDOth (Or.inl hde)
                      have hI6s : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H6
                          (rcAdd1 (rcAdd1 R sN) tN) A F 0 kf1 m6 := by
                        rw [show rcAdd1 (rcAdd1 R sN) tN = rcAdd1 (rcAdd1 R tN) sN by
                          funext q; simp only [rcAdd1]; omega]; exact hI6
                      exact kfd_dec1N (n := 2)
                        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                        (khds_decObj_inv (extInv := extInv) hExtM hExtF
                          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI6s
                          fun H7 m7 hMs7 hI7 => khds_decObj_inv (extInv := extInv) hExtM hExtF
                            (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI7
                            fun H8 m8 hMs8 hI8 => kfd_dec1N (n := 2)
                              (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                              (khds_recExit_inv hI8 fun m9 hI9 =>
                                ⟨H8, khd_msStep_mask_trans (akf_inv_to_ms hm) hMs06
                                  (kf_msStep_trans_add2 hI6s (msStep_weaken_add1 hMs7) hMs8),
                                  (fun h _ => by cases h),
                                  fun _ => msReach_fuel_le (by omega) hI9⟩))
                    · have hde0 : dErr = 0#32 := Decidable.of_not_not hde; subst hde0
                      rw [ite_eq_right (by decide)]
                      by_cases hds2 : dSt ≠ 2#32
                      · rw [ite_eq_left hds2]
                        by_cases hds1 : dSt = 1#32
                        · subst hds1
                          have hI6 := hD1 rfl rfl
                          have hI6s : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs
                            rawBase extInv H6 (rcAdd1 (rcAdd1 R sN) tN) A F 0 kf1 m6 := by
                            rw [show rcAdd1 (rcAdd1 R sN) tN = rcAdd1 (rcAdd1 R tN) sN by
                              funext q; simp only [rcAdd1]; omega]; exact hI6
                          exact akf_clean_ok (extInv := extInv) hExtM hExtF
                            (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI6s
                            fun H8 m8 hMs8 hI8 =>
                              ⟨H8, khd_msStep_mask_trans (akf_inv_to_ms hm) hMs06 hMs8,
                                fun _ _ => akf_inv_fuel_le (by omega) hI8,
                                fun h => by rcases h with h | h <;> cases h⟩
                        · -- `dSt = 0#32` (`false`): `SfTcMemSafeInvAtMemReachEx` preserved!
                          have hI6 := hDOth (Or.inr ⟨hds1, hds2⟩)
                          have hI6s : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H6
                              (rcAdd1 (rcAdd1 R sN) tN) A F 0 kf1 m6 := by
                            rw [show rcAdd1 (rcAdd1 R sN) tN = rcAdd1 (rcAdd1 R tN) sN by
                              funext q; simp only [rcAdd1]; omega]; exact hI6
                          have hDecFalse : decide (dSt = 1#32) = false := by simp [hds1]
                          exact kfd_dec1N (n := 2)
                            (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                            (khds_decObj_inv (extInv := extInv) hExtM hExtF
                              (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                              hI6s fun H7 m7 hMs7 hI7 => khds_decObj_inv (extInv := extInv) hExtM
                                hExtF (fun {_} hex h1 h2 {_ _ _} h =>
                                  hLiftP hex (hLiftExt hex h1 h2 h)) hI7
                                fun H8 m8 hMs8 hI8 => kfd_dec1N (n := 2)
                                  (fun {_} hex h1 h2 {_ _ _} h =>
                                    hLiftP hex (hLiftExt hex h1 h2 h))
                                  (khds_recExit_inv hI8 fun m9 hI9 =>
                                    ⟨H8, khd_msStep_mask_trans (akf_inv_to_ms hm) hMs06
                                      (kf_msStep_trans_add2 hI6s (msStep_weaken_add1 hMs7) hMs8),
                                      (fun _ h => by rw [hDecFalse] at h; cases h),
                                      fun _ => msReach_fuel_le (by omega) hI9⟩))
                      · -- `dSt = 2#32` (`tN = t`, `sN = s`): `AfterDelta` → `Fallbacks`!
                        have hdsEq2 : dSt = 2#32 := Decidable.of_not_not hds2; subst hdsEq2
                        rw [ite_eq_right (by decide)]
                        obtain ⟨htEq, hsEq, hI6⟩ := hD2 rfl rfl; subst tN; subst sN
                        have ht6 : LiveExprIn H6 t (.const (lkStrName1 (akfdT swap)) []) :=
                          liveExprIn_mask_iff.mp (liveExprIn_msStep hMs06
                            (rcReachMs_mask_iff.mpr hRt) (liveExprIn_mask_iff.mpr ht))
                        have hs6 : LiveExprIn H6 s (.const (lkStrName1 (akfdS swap)) []) :=
                          liveExprIn_mask_iff.mp (liveExprIn_msStep hMs06
                            (rcReachMs_mask_iff.mpr hRs) (liveExprIn_mask_iff.mpr hs))
                        have hCleanMs : ∀ {H' m' ok eq ec},
                            MsStep cfgMs.R_env R (lkHeapMaskTwoZone H6) (lkHeapMaskTwoZone H') →
                            SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H'
                              (rcAdd1 (rcAdd1 R t) s) A F 0 kf1 m' → (ok = true → eq = false) →
                            leanTcDefEqCoreClean (lkTcFullStepPrev Γext 7) cfgMs.rt cfgMs.tc t s
                              Qln (ok, eq, ec, ()) m' := by
                          intro H' m' ok eq ec hMs' hI' hF
                          have hI's : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H'
                              (rcAdd1 (rcAdd1 R s) t) A F 0 kf1 m' := by
                            rw [show rcAdd1 (rcAdd1 R s) t = rcAdd1 (rcAdd1 R t) s by
                              funext q; simp only [rcAdd1]; omega]; exact hI'
                          exact kfd_dec1N (n := 2)
                            (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                            (khds_decObj_inv (extInv := extInv) hExtM hExtF
                              (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                              hI's fun H7 m7 hMs7 hI7 => khds_decObj_inv (extInv := extInv) hExtM
                                hExtF (fun {_} hex h1 h2 {_ _ _} h =>
                                  hLiftP hex (hLiftExt hex h1 h2 h)) hI7
                                fun H8 m8 hMs8 hI8 => kfd_dec1N (n := 2)
                                  (fun {_} hex h1 h2 {_ _ _} h =>
                                    hLiftP hex (hLiftExt hex h1 h2 h))
                                  (khds_recExit_inv hI8 fun m9 hI9 =>
                                    ⟨H8, khd_msStep_mask_trans (akf_inv_to_ms hm) hMs06
                                      (kfd_msStep_mask_trans_sub (akf_inv_to_ms hI6) (fun q hq => by
                                          unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega) hMs'
                                        (kf_msStep_trans_add2 hI's (msStep_weaken_add1 hMs7) hMs8)),
                                      (fun h1 h2 => by rw [hF h1] at h2; cases h2),
                                      fun _ => msReach_fuel_le (by omega) hI9⟩))
                        exact kfd_natU64_afterDelta_ok (extInv := extInv) api ro hΨM hΨLe hkB3
                          hkBmax hLkenvEq hExtM hExtF hPins hEqEnv hm hMs06 hRt hRs hI6 swap ht6 hs6
                          hCleanMs
          have hChkBool : ∀ elseB : Mem 64 → Prop,
              TypeChecker.EngineWpCore.cCall1 (lkTcFullStepPrev Γext 7) "lk_tc_is_bool_true"
                [i64] i32 (s, ()) (fun bs m3 =>
                  if bs = 0#32 then
                    leanTcDefEqCoreAfterBool (lkTcFullStepPrev Γext 7) cfgMs.rt cfgMs.tc t s Qln m3
                  else elseB m3) m2 := fun _ => by
            have hBt := hLiftExt (ex := Extern.mk "lk_tc_is_bool_true" [i64] [i32]) (by mext)
              (by decide) (by decide)
              (kf_isBoolTrue_str1_zero_ok (Q := fun x m' => x.1 = 0#32 ∧ m' = m2)
                (akf_inv_to_ms hI2) hs ⟨rfl, rfl⟩)
            refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_is_bool_true" [i64] [i32]) (by mext) hBt, ?_⟩
            rintro ⟨_, ⟨⟩⟩ m3 ⟨rfl, hm3⟩; subst m3; rw [ite_eq_left rfl]; exact hAfterBool
          have hHfv := hLiftExt (ex := Extern.mk "lk_expr_has_fvar" [i64] [i32]) (by mext)
            (by decide) (by decide)
            (sfMpzBoundLe_lift_asm hC.hRtCore.hasFvar_has (t, ()) m2 (fun _ m' => m' = m2) _
              (let ⟨hdr, R0, hda⟩ :=
                lkLiveHeapInv_extract_expr_data (msReach_to_liveHeapInv (akf_inv_to_ms hI2)) ht
               ⟨hdr, (LkExpr.const (lkStrName1 (akfdT swap)) []).data, R0, hda, rfl⟩))
          refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_has_fvar" [i64] [i32]) (by mext) hHfv, ?_⟩
          rintro ⟨hfv, ⟨⟩⟩ m3 hm3; subst hm3
          by_cases hfv0 : hfv ≠ 0#32
          · rw [ite_eq_left hfv0]
            rcases akf_inv_to_ms hI2 with ⟨_, _, _, _, dy2, _, _, _, _, _, _, _, _, _, _, _, _, _,
              _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm2'⟩
            refine ⟨dy2.er, _, by unfold msTcFixedMem lkTypeCheckerMem at hm2'; fperm hm2', ?_⟩
            dsimp only
            by_cases her : dy2.er ≠ 0#32
            · rw [ite_eq_left her]; exact hChkBool _
            · rw [ite_eq_right her]; exact hAfterBool
          · rw [ite_eq_right hfv0]; exact hChkBool _
    · rintro ⟨ok, eq, ec, ⟨⟩⟩ m1 ⟨H1, hMs1, hT1, hF1⟩
      cases ok
      · exact ⟨H1, hMs1, (fun h _ => by cases h), fun _ => hF1 (Or.inl rfl)⟩
      · cases eq
        · exact ⟨H1, hMs1, (fun _ h => by cases h), fun _ => hF1 (Or.inr rfl)⟩
        · simp only [Bool.true_eq_false, ↓reduceIte]
          have hI1 := hT1 rfl rfl
          obtain ⟨Rp1, Rp2, hmp1, hmp2⟩ := khds_tcStPool (akf_inv_to_ms hI1)
          refine ⟨cfgMs.st, Rp1, hmp1, cfgMs.pool, Rp2, hmp2, ?_⟩
          have ht1 : LiveExprIn H1 t (.const (lkStrName1 (akfdT swap)) []) :=
            liveExprIn_mask_iff.mp (liveExprIn_msStep hMs1 (rcReachMs_mask_iff.mpr hRt)
              (liveExprIn_mask_iff.mpr ht))
          have hs1 : LiveExprIn H1 s (.const (lkStrName1 (akfdS swap)) []) :=
            liveExprIn_mask_iff.mp (liveExprIn_msStep hMs1 (rcReachMs_mask_iff.mpr hRs)
              (liveExprIn_mask_iff.mpr hs))
          refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_pset_insert" [i64, i64, i64, i64, i64] [i32])
            (by mext) (hLiftExt
              (ex := Extern.mk "lk_expr_pset_insert" [i64, i64, i64, i64, i64] [i32])
              (by mext) (by decide) (by decide)
              (UnivMpzBoundLeEnv.sfMpzBoundLe_lift_extra (by
                unfold UnivMpzBoundLeEnv.sfMpzBoundLeExtraSpecs
                (iterate 36 apply List.mem_cons_of_mem); exact List.mem_cons_self) _ _ _ _
                (akf_psetInsert_defEq_ok (extInv := extInv) hI1 hExtM ht1 hs1
                  (.const rfl) (.const rfl)
                  (by cases swap; exact hNatU64Def; exact .symm hNatU64Def)
                  fun ins H2 m2 hMs2 hI2 => by
                  dsimp only
                  by_cases hi2 : ins = 2#32
                  · rw [ite_eq_left hi2]
                    exact akf_failOom_ok
                      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI2
                      fun _ m3 hI3 => ⟨H2, khd_msStep_mask_trans (akf_inv_to_ms hm) hMs1 hMs2,
                        (fun h _ => by cases h), fun _ => akf_inv_to_ms hI3⟩
                  · rw [ite_eq_right hi2]
                    exact ⟨H2, khd_msStep_mask_trans (akf_inv_to_ms hm) hMs1 hMs2,
                      fun _ _ => hI2, fun h => (by rcases h with h | h <;> cases h)⟩))),
            fun _ _ hp => hp⟩
  · rintro ⟨ok, eq, ec, ⟨⟩⟩ m1 ⟨H1, hMs1, hT1, hF1⟩
    cases ok
    · simp only [↓reduceIte]
      exact UnivV2LiveKissatHitDefEqInfer.khds_ensureErr_inv
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) (hF1 (Or.inl rfl))
        fun m2 hI2 => hQ 2#32 H1 m2 hMs1 (fun h => by cases h) fun _ => hI2
    · simp only [Bool.true_eq_false, ↓reduceIte]
      cases eq
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hQ 0#32 H1 m1 hMs1 (fun h => by cases h) fun _ => hF1 (Or.inr rfl)
      · exact hQ 1#32 H1 m1 hMs1 (fun _ => hT1 rfl rfl) fun h => absurd rfl h

public section

/-- Real compiled `lk_tc_is_def_eq(tc, Nat, UInt64)` (`depth = 10`) under LIVE Kissat `extInv`. -/
theorem akf_isDefEq_natU64_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv} {kB : Nat}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hkB4 : minFloor + 4 * stepCost ≤ kB) (hkBmax : kB ≤ maxB)
    {progNat fuelNat workCap stubRet bud env oc lkenv cfgMs rawBase H R A F kf t s m}
    {Q : Post [i32]}
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rest : Bag}
    {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    (hLkenvEq : cfgMs.lkenv = lkenv) (hHooksNe : cfgMs.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet))
    (hRecs : V2ArbKissatPinnedEnvRecsOk progNat fuelNat workCap stubRet bud env)
    (hEqEnv : KfEqEnvOk bud lkenv)
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase
      (SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg mvTrig
        mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
        F_outer 0#32) H R A F 0 kf m)
    (ht : LiveExprIn H t (.const (lkStrName1 "Nat") []))
    (hs : LiveExprIn H s (.const (lkStrName1 "UInt64") []))
    (hRt : RcReachMs cfgMs.R_env R H t) (hRs : RcReachMs cfgMs.R_env R H s)
    (hQ : ∀ res H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (res = 1#32 → AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase
        (SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg mvTrig
          mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
          F_outer 0#32) H' R A F 0 kf m') →
      (res ≠ 1#32 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase
        (SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg mvTrig
          mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
          F_outer 0#32) H' R A F 0 kf m') →
      Q (res, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    lkTcFullRecEnv (semAt Γ1b kB) 10 "lk_tc_is_def_eq" [i64, i64, i64] [i32]
      (cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False) :=
  kfd_isDefEq_natU64_both_ok false api ro hΨM hΨLe hkB4 hkBmax hLkenvEq hHooksNe hCb0 hPins
    hRecs hEqEnv hm ht hs hRt hRs hQ

/-- Real compiled `lk_tc_is_def_eq(tc, UInt64, Nat)` (`depth = 10`) under LIVE Kissat `extInv`. -/
theorem akf_isDefEq_u64Nat_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv} {kB : Nat}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hkB4 : minFloor + 4 * stepCost ≤ kB) (hkBmax : kB ≤ maxB)
    {progNat fuelNat workCap stubRet bud env oc lkenv cfgMs rawBase H R A F kf t s m}
    {Q : Post [i32]}
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rest : Bag}
    {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    (hLkenvEq : cfgMs.lkenv = lkenv) (hHooksNe : cfgMs.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet))
    (hRecs : V2ArbKissatPinnedEnvRecsOk progNat fuelNat workCap stubRet bud env)
    (hEqEnv : KfEqEnvOk bud lkenv)
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase
      (SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg mvTrig
        mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
        F_outer 0#32) H R A F 0 kf m)
    (ht : LiveExprIn H t (.const (lkStrName1 "UInt64") []))
    (hs : LiveExprIn H s (.const (lkStrName1 "Nat") []))
    (hRt : RcReachMs cfgMs.R_env R H t) (hRs : RcReachMs cfgMs.R_env R H s)
    (hQ : ∀ res H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (res = 1#32 → AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase
        (SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg mvTrig
          mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
          F_outer 0#32) H' R A F 0 kf m') →
      (res ≠ 1#32 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase
        (SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg mvTrig
          mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
          F_outer 0#32) H' R A F 0 kf m') →
      Q (res, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    lkTcFullRecEnv (semAt Γ1b kB) 10 "lk_tc_is_def_eq" [i64, i64, i64] [i32]
      (cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False) :=
  kfd_isDefEq_natU64_both_ok true api ro hΨM hΨLe hkB4 hkBmax hLkenvEq hHooksNe hCb0 hPins
    hRecs hEqEnv hm ht hs hRt hRs hQ

end

#assert_std3 akf_lkEnsurePiCore_pi_ok
#assert_std3 akf_isDefEq_natU64_ok
#assert_std3 akf_isDefEq_u64Nat_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksTcDefEq
