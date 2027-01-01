/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatDeclHooksSafeAd4
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCacheExitBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CacheDriverPlug
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionAlignBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundScc
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Live Kissat `lk_sf_v2_check_decl_hooks` — Shard 2b: Exact-Pin `v2AdAlignRunMem` 4-Adapters
  (`SingleFile/UnivV2LiveKissatDeclHooksAlign`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `XPost := False`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Exports **`kfSafe_ad4_align_pin`**: lifts `kfSafe_ad4_ctxPre` (over `SfV2KissatSoundExtInv`) onto
`v2AdAlignRunMem` with `HookInv := kfMvBlkHookInv` for arbitrary stale outer `td.envVer`,
preserving exact `ed' = { ed with qi := qi', upGen := upGen' }`, unmasked
`LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H'`, and `SfNativeBinTableExactMem`!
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
    throwError "SingleFile.UnivV2LiveKissatDeclHooksAlign leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatDeclHooksAlign

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec (LkEnv)
open Env.ProofsEnv (lkEnvFullMem)
open Env.AddDeclProofs (lkAddDeclTcOpsMem)
open Env.QuotProofs (SpecMono)
open TypeChecker.Spec (lkAccelHooksMem)
open TypeChecker.LocalCtxProofs (lkNameGenMem)
open TypeChecker.EngineWpState (lkTcEnvVerTag)
open Accel.Hook.Spec
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon FullWpL2Api FullWpL3Plain
open NativeBinCb NativeBinMulti NativeBinWpCore NativeBinWp
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp UnivDecodeHelpersWp7
open UnivArenaTotalSafetyWpBase
open UnivArenaTotalSafetyWpLoop (sfModeVRootsBag modeVBlobDen_preserve_of_den)
open UnivDeclStepTotalSafeBase (sfSafeTcInv_preserve lkDecodePreservesOn_of_heapLeOn)
open UnivDeclStepTotalSafeDec (heapReach_mono_roots)
open UnivTcCicUnifiedWpBase (rcUnit lkEnvLiveMemVerCov_to_ver sfTcCachesMapRc)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull)
open UnivTcDefEqDeltaWpBase (LkLiveObjAtH)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcTotalTermBase (sfMemSafeCachesWf_extFramed)
open UnivTcTotalTermEnv (AllocFramedIn)
open UnivMpzBoundLeBase (lkHeapReachPart allocMapUnion_none_iff)
open UnivMpzBoundLeReach (lkHeapMaskTwoZone liveExprIn_mask_iff liveLpsIn_mask_iff
  rcReachMs_mask_iff)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckDisj5)
open UnivSafeSnapTcTotalBase (lkDecodeTcToSfCaches sfSafeTcInv_to_sfTcCaches)
open UnivTcCacheExitBase (sfCachesToLkDecodeTc sfMemSafeCachesWf_to_lkDecodeTc ce_ext_some_bounds)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken v2HeapInv_add_scalar v2HeapInv_strictSub)
open UnivV2SimpleIndSafeSpecs (v2TcCacheBufs v2TcClearCachesSpec)
open UnivV2SimpleIndSafeBase (lk_sf_v2_sync_ctx_env_wp)
open UnivV2CacheDriverPlug (sfL2_has_tc_state_clear_caches_v2)
open UnivV2AccelTcSafeBase (lkSfV2AccelCtxMem)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv lkSfV2AdTc_fns)
open UnivV2AccelTcPlugRo (LkMpzAllocClosedOn lkMpzAllocClosedOn_mono)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignEnvInv_mono v2AlignTcInv)
open UnivV2LoopAlignDriverRoPin (v2EnvCacheMut)
open UnivV2LoopAlignDriverAd4Ctx (v2DrvAdCtxPreInv)
open UnivV2LoopAlignPostLeavesNonInd (v2AdAlignRunMem)
open UnivV2LoopAlignDriverLoopStepBase (dl_envPin dl_ed_split_pin dl_tc_cacheBufs_mem
  dl_tc_mem_base dl_cell64_base dl_ctx_to_region40 dl_ops_to_region56)
open UnivV2KissatSoundCbRecog (SfNativeBinTableExactMem)
open UnivV2KissatSoundCb (SfV2KissatSoundExtInv)
open UnivV2LiveKissatDeclHooksSafe
open UnivV2LiveKissatDeclHooksSafeAd4
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2AdTcEnv

/-! ## 1. Private Sync, Pack, & Unpack Helpers for `kfMvBlkHookInv` -/

private theorem sep_mem_of_left {P Q : Mem 64 → Prop} {m : Mem 64} {q : BitVec 64}
    (h : (P ⋆ Q) m) (hp : ∀ m1, P m1 → q ∈ m1) : q ∈ m := by
  obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp h
  rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl (hp m1 h1)

private theorem kal_load64_ro {ro : RoState} {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a v ⋆ R) m) : loadVal (roLoadMem ro.mem m) i64 a = some v :=
  loadVal_roLoadMem_of_mem (loadVal_cell (t := i64) (by decide) h)

private theorem kal_sfCanonΓL1_le_Γ1b (ro : RoState) (Ψ1b : CodeSpecEnv) :
    Env.le (sfCanonΓL1 lkSfRtLiveMod ro)
      (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) := by
  have hD := sfBudSccCovers_b.2; simp only [sfCheckDisj5, Bool.and_eq_true] at hD
  have hdom1 : EnvDomSub (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfRtLiveMod.fns.map Fn.name) := by
    unfold sfCanonΓL1
    simpa only [List.append_nil] using
      envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfRtLiveMod.fns) envDomSub_bot
  have hx1 : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
    unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
  have hNotLive : ∀ nm ∈ lkSfAccHookMod.fns.map Fn.name, nm ∉ lkSfRtLiveMod.fns.map Fn.name := by
    intro nm hnm hlive
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hlive
    have h1 := List.all_eq_true.mp hD.1.1.1.2 f.name hnm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    have h2 := List.all_eq_true.mp hD.1.1.1.1.1.1.1 f.name
      (List.contains_iff_mem.mp (List.mem_filter.mp hf).2)
    rw [h1.1] at h2; cases h2
  exact foldFnEnv_le hx1 hdom1 (listNodup_nodup hD.1.1.1.1.1.2) hNotLive

private theorem kal_syncCtxEnv_synced_inv {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {st env envVer : BitVec 64} {R : Mem 64 → Prop} {m1 : Mem 64} {P : Post []} {X : XPost}
    (henv : env ≠ 0#64)
    (hm : (cell64 (env + 40#64) envVer ⋆ cell64 (st + 16#64) env ⋆
      cell64 (st + 208#64) (lkTcEnvVerTag env envVer) ⋆ R) m1)
    (hwp : Func.wpRoInd ro Γ Ψ lk_sf_v2_sync_ctx_env.body (st, env, ()) m1 P X) : P () m1 := by
  have hlEnv := kal_load64_ro (ro := ro) (by fperm hm : (cell64 (env + 40#64) envVer ⋆ _) m1)
  have hlStE := kal_load64_ro (ro := ro) (by fperm hm : (cell64 (st + 16#64) env ⋆ _) m1)
  have hlStV := kal_load64_ro (ro := ro)
    (by fperm hm : (cell64 (st + 208#64) (lkTcEnvVerTag env envVer) ⋆ _) m1)
  dsimp [lk_sf_v2_sync_ctx_env, Func.wpRoInd, lk_sf_v2_sync_ctx_env_body] at hwp
  have htop := hwp (fun x m' => x.1 = lkTcEnvVerTag env envVer ∧ m' = m1 → P () m1, ())
    ⟨fun ⟨cv, ⟨⟩⟩ m' hb hcond => by
      rcases hcond with ⟨rfl, rfl⟩
      dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits] at hb
      rcases hb with ⟨ce, hce, hb⟩
      have hceEq : ce = env := Option.some.inj (hlStE.symm.trans hce).symm
      have hb1 := hb.2 (by rw [hceEq]; simp)
      have hb2 := hb1 (fun _ m'' => P () m'', ()) ⟨fun _ _ h => h, trivial⟩
      dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits] at hb2
      rcases hb2 with ⟨cv0, hcv0, hb3⟩
      have hcvEq : cv0 = lkTcEnvVerTag env envVer := Option.some.inj (hlStV.symm.trans hcv0).symm
      exact hb3.2 (by rw [hcvEq]; simp), trivial⟩
  dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits] at htop
  have hnz := htop.1 (by simp [henv])
  rcases hnz with ⟨ev, hev, hnz⟩
  have hevEq : ev = envVer := Option.some.inj (hlEnv.symm.trans hev).symm
  rw [hevEq] at hnz
  exact hnz ⟨by unfold lkTcEnvVerTag; rw [ite_eq_right henv], rfl⟩

private theorem kal_allocTc_unsync_lift {ro : RoState} {Γs : Env} {Ψ : CodeSpecEnv}
    {ctx env st : BitVec 64} {safety : BitVec 32} {m0 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hctx : ctx ≠ 0#64) (hst : st ≠ 0#64) (henv : env ≠ 0#64)
    (hm0Ctx : ∃ R, (cell64 ctx st ⋆ R) m0)
    (hSync0 : (extendFnEnv ro Ψ Γs lk_sf_v2_sync_ctx_env)
      "lk_sf_v2_sync_ctx_env" [i64, i64] [] (st, env, ()) m0
      (fun () m1 =>
        (∃ R, (cell64 ctx st ⋆ R) m1) ∧
        (∃ envVer R, (cell64 (env + 40#64) envVer ⋆ cell64 (st + 16#64) env ⋆
          cell64 (st + 208#64) (lkTcEnvVerTag env envVer) ⋆ R) m1) ∧
        (extendFnEnv ro Ψ (extendFnEnv ro Ψ Γs lk_sf_v2_sync_ctx_env) lk_sf_v2_alloc_tc)
          "lk_sf_v2_alloc_tc" [i64, i64, i64, i32] [i64]
          (ctx, env, 0#64, safety, ()) m1 Q (fun _ _ _ _ => False))
      (fun _ _ _ _ => False)) :
    (extendFnEnv ro Ψ (extendFnEnv ro Ψ Γs lk_sf_v2_sync_ctx_env) lk_sf_v2_alloc_tc)
      "lk_sf_v2_alloc_tc" [i64, i64, i64, i32] [i64] (ctx, env, 0#64, safety, ()) m0 Q X := by
  dsimp only [extendFnEnv, lk_sf_v2_alloc_tc]; rw [ite_eq_left rfl]; refine ⟨rfl, rfl, ?_⟩
  dsimp only [Func.wpRoInd, lk_sf_v2_alloc_tc_body, wpRoInd, Op.wp, OpCode.wp, vals, Arg.val,
    lift2, liftCmp, CmpOp.evalBits]
  obtain ⟨R0, hm0C⟩ := hm0Ctx
  have hl0 : loadVal (roLoadMem ro.mem m0) i64 ctx = some st := kal_load64_ro hm0C
  refine ⟨fun hc => absurd (by simpa using hc) hctx, fun _ => ⟨st, hl0,
    fun hc => absurd (by simpa using hc) hst, fun _ => ⟨st, hl0, _, fun _ _ _ _ => False, hSync0,
    ?_, fun _ _ _ _ h => h.elim⟩⟩⟩
  rintro ⟨⟩ m1 ⟨⟨R1, hm1C⟩, ⟨envVer, R1s, hm1S⟩, hAl1⟩
  dsimp only [extendFnEnv, lk_sf_v2_alloc_tc] at hAl1; rw [ite_eq_left rfl] at hAl1
  rcases hAl1 with ⟨_, _, hAl1⟩
  dsimp only [Func.wpRoInd, lk_sf_v2_alloc_tc_body, wpRoInd, Op.wp, OpCode.wp, vals, Arg.val,
    lift2, liftCmp, CmpOp.evalBits] at hAl1
  have hl1 : loadVal (roLoadMem ro.mem m1) i64 ctx = some st := kal_load64_ro hm1C
  obtain ⟨st1, hst1, h1b⟩ := hAl1.2 (by simp [hctx])
  have hst1Eq : st1 = st := Option.some.inj (hl1.symm.trans hst1).symm
  obtain ⟨st2, hst2, P_s, E_s, hSync1, hk1, _⟩ := h1b.2 (by rw [hst1Eq]; simp [hst])
  have hst2Eq : st2 = st := Option.some.inj (hl1.symm.trans hst2).symm
  rw [hst2Eq] at hSync1 hk1
  dsimp only [extendFnEnv, lk_sf_v2_sync_ctx_env] at hSync1; rw [ite_eq_left rfl] at hSync1
  rcases hSync1 with ⟨_, _, hSync1⟩
  exact hk1 () m1 (kal_syncCtxEnv_synced_inv henv hm1S hSync1)

private theorem kal_ad_unsync_prefix_lift
    {ro : RoState} {Ψ : CodeSpecEnv} {semL2 : Env → Env} {Γ1b : Env}
    {f : Fn} {pre post : List Fn}
    (hsplit : lkSfV2AdTc_fns =
      ([lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env, lk_sf_v2_alloc_tc] ++ pre) ++ f :: post)
    (hnotPost : f.name ∉ post.map Fn.name) (hnotPre : "lk_sf_v2_alloc_tc" ∉ pre.map Fn.name)
    {xs : Tup Val f.as} {ctx env st : BitVec 64} {safety : BitVec 32}
    {k_ad : Tup Val [i64] → Expr Val Cont f.rs}
    (hhead : f.body Val Cont xs =
      .call (as := [i64, i64, i64, i32]) (bs := [i64]) "lk_sf_v2_alloc_tc"
        (.var ctx, .var env, .imm 0#64, .var safety, ()) k_ad)
    {m0 : Mem 64} {Q : Post f.rs} {X : XPost}
    (hctx : ctx ≠ 0#64) (hst : st ≠ 0#64) (henv : env ≠ 0#64)
    (hm0Ctx : ∃ R, (cell64 ctx st ⋆ R) m0)
    (hSync0 : (extendFnEnv ro Ψ
        (foldFnEnv ro Ψ (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b)
          [lk_sf_v2_tc_err_to_ad_err])
        lk_sf_v2_sync_ctx_env)
      "lk_sf_v2_sync_ctx_env" [i64, i64] [] (st, env, ()) m0
      (fun () m1 =>
        (∃ R, (cell64 ctx st ⋆ R) m1) ∧
        (∃ envVer R, (cell64 (env + 40#64) envVer ⋆ cell64 (st + 16#64) env ⋆
          cell64 (st + 208#64) (lkTcEnvVerTag env envVer) ⋆ R) m1) ∧
        sfV2AdTcEnv ro Ψ semL2 Γ1b f.name f.as f.rs xs m1 Q (fun _ _ _ _ => False))
      (fun _ _ _ _ => False)) :
    sfV2AdTcEnv ro Ψ semL2 Γ1b f.name f.as f.rs xs m0 Q X := by
  let Γ2 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b
  have hx2 : EnvXFree Γ2 := extendSemEnv_xFree _ _ _
  let Γ1 := foldFnEnv ro Ψ Γ2 [lk_sf_v2_tc_err_to_ad_err]
  let Γs := extendFnEnv ro Ψ Γ1 lk_sf_v2_sync_ctx_env
  let Γa := extendFnEnv ro Ψ Γs lk_sf_v2_alloc_tc
  let Γpre := foldFnEnv ro Ψ Γa pre
  have hUnf : ∀ mP Qp Xp, sfV2AdTcEnv ro Ψ semL2 Γ1b f.name f.as f.rs xs mP Qp Xp ↔
      Func.wpRoInd ro Γpre Ψ f.body xs mP Qp (fun _ _ _ _ => False) := by
    intro mP Qp Xp
    unfold sfV2AdTcEnv; rw [hsplit, foldFnEnv_append ro Ψ hx2]
    rw [foldFnEnv_cons, foldFnEnv_eq_of_not_mem hnotPost]
    dsimp only [extendFnEnv]; rw [ite_eq_left rfl]
    have hPreEq : foldFnEnv ro Ψ Γ2
        ([lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env, lk_sf_v2_alloc_tc] ++ pre) = Γpre := by
      rw [foldFnEnv_append ro Ψ hx2]; rfl
    rw [hPreEq]; exact ⟨fun h => h.2.2, fun h => ⟨rfl, rfl, h⟩⟩
  rw [hUnf]; unfold Func.wpRoInd; rw [hhead]; dsimp only [wpRoInd, vals, Arg.val]
  refine ⟨fun r m' => wpRoInd ro Γpre Ψ Q (fun _ _ _ _ => False) (k_ad r) m',
    fun _ _ _ _ => False, ?_, fun _ _ h => h, fun _ _ _ _ h => h.elim⟩
  dsimp only [Γpre]; rw [foldFnEnv_eq_of_not_mem hnotPre]
  refine kal_allocTc_unsync_lift (Γs := Γ1) hctx hst henv hm0Ctx ?_
  dsimp only [extendFnEnv, lk_sf_v2_sync_ctx_env] at hSync0 ⊢
  rw [ite_eq_left rfl] at hSync0 ⊢; rcases hSync0 with ⟨_, _, hSync0⟩
  refine ⟨rfl, rfl, wpRoInd_conseq (RoState.CodeExtends.refl ro) (Env.le_refl _)
    (fun _ _ _ _ _ _ _ hp => hp) ?_ (fun _ _ _ _ hx => hx.elim) _ m0 hSync0⟩
  rintro ⟨⟩ m1 ⟨hC1, hS1, hAd1⟩
  refine ⟨hC1, hS1, ?_⟩
  rw [hUnf] at hAd1; unfold Func.wpRoInd at hAd1; rw [hhead] at hAd1
  dsimp only [wpRoInd, vals, Arg.val] at hAd1
  rcases hAd1 with ⟨P1, E1, hAl1, hk1, _⟩
  dsimp only [Γpre] at hAl1; rw [foldFnEnv_eq_of_not_mem hnotPre] at hAl1
  dsimp only [Γa, extendFnEnv, lk_sf_v2_alloc_tc] at hAl1 ⊢; simp only [↓reduceIte] at hAl1 ⊢
  rcases hAl1 with ⟨_, _, hAl1⟩
  exact ⟨trivial, trivial, wpRoInd_conseq (RoState.CodeExtends.refl ro) (Env.le_refl _)
    (fun _ _ _ _ _ _ _ h => h) hk1 (fun _ _ _ _ h => h.elim) _ m1 hAl1⟩

private theorem kal_tcBufs_sub_ext {H : LkHeapMap} {ext : AllocMap}
    {stRaw rt pool envRaw : BitVec 64} {td : LkDecodeTcStateData} {mT : Mem 64}
    (hmT : td.mem (H, ext) stRaw rt pool envRaw mT) :
    ∀ p cp, v2TcCacheBufs td p = some cp → ext p = some cp := by
  unfold LkDecodeTcStateData.mem at hmT
  obtain ⟨mc0, mR0, _, _, hmc0, hmR0⟩ :=
    sep_iff.mp (by fperm hmT : (td.c0.mem (H, ext) (stRaw + 40#64) ⋆ _) mT)
  obtain ⟨mc1, mR1, _, _, hmc1, hmR1⟩ :=
    sep_iff.mp (by fperm hmR0 : (td.c1.mem (H, ext) (stRaw + 64#64) ⋆ _) mR0)
  obtain ⟨mc2, mR2, _, _, hmc2, hmR2⟩ :=
    sep_iff.mp (by fperm hmR1 : (td.c2.mem (H, ext) (stRaw + 88#64) ⋆ _) mR1)
  obtain ⟨mc3, mR3, _, _, hmc3, hmR3⟩ :=
    sep_iff.mp (by fperm hmR2 : (td.c3.mem (H, ext) (stRaw + 112#64) ⋆ _) mR2)
  obtain ⟨mc4, mR4, _, _, hmc4, hmR4⟩ :=
    sep_iff.mp (by fperm hmR3 : (td.c4.mem (H, ext) (stRaw + 136#64) ⋆ _) mR3)
  obtain ⟨ms0, mR5, _, _, hms0, hmR5⟩ :=
    sep_iff.mp (by fperm hmR4 : (td.s0.mem (H, ext) (stRaw + 160#64) ⋆ _) mR4)
  obtain ⟨ms1, _, _, _, hms1, _⟩ :=
    sep_iff.mp (by fperm hmR5 : (td.s1.mem (H, ext) (stRaw + 184#64) ⋆ _) mR5)
  have hMapExt : ∀ {dm : LkDecodeExprMapData} {p : BitVec 64} {mx : Mem 64},
      dm.mem (H, ext) p mx → dm.es ≠ 0#64 → ∀ c, dm.tokEs = some c → ext dm.es = some c := by
    intro dm p mx hD hne c ht; unfold LkDecodeExprMapData.mem at hD
    rw [ite_eq_right hne, ht] at hD; exact hD.2.2.1.1
  have hPsetExt : ∀ {dp : LkDecodeExprPsetData} {p : BitVec 64} {mx : Mem 64},
      dp.mem (H, ext) p mx → dp.es ≠ 0#64 → ∀ c, dp.tokEs = some c → ext dp.es = some c := by
    intro dp p mx hD hne c ht; unfold LkDecodeExprPsetData.mem at hD
    rw [ite_eq_right hne, ht] at hD; exact hD.2.2.1.1
  intro p cp hp; unfold v2TcCacheBufs at hp
  have hStep : ∀ (am : AllocMap) (x : BitVec 64) (tok : Option Nat),
      (∀ y cy, am y = some cy → ext y = some cy) →
      (x ≠ 0#64 → ∀ cx, tok = some cx → ext x = some cx) →
      ∀ y cy, (if x = 0#64 then am else
        match tok with | some v => AllocMap.insert am x v | none => am) y = some cy →
      ext y = some cy := fun am x tok hA hX y cy hy => by
    by_cases hx : x = 0#64
    · rw [ite_eq_left hx] at hy; exact hA y cy hy
    · rw [ite_eq_right hx] at hy; cases ht : tok with
      | none => rw [ht] at hy; exact hA y cy hy
      | some vx =>
        rw [ht] at hy; dsimp only at hy
        by_cases hyx : y = x
        · subst hyx; rw [AllocMap.insert_self] at hy; cases hy; exact hX hx cy ht
        · rw [AllocMap.insert_ne _ hyx] at hy; exact hA y cy hy
  exact hStep _ _ _ (hStep _ _ _ (hStep _ _ _ (hStep _ _ _ (hStep _ _ _ (hStep _ _ _
    (hStep _ _ _ (fun _ _ h => by simp [AllocMap.empty] at h)
      (hMapExt hmc0)) (hMapExt hmc1)) (hMapExt hmc2)) (hMapExt hmc3))
    (hMapExt hmc4)) (hPsetExt hms0)) (hPsetExt hms1) p cp hp

private theorem kal_envPin_repack_exact {H H' : LkHeapMap} {ext ext' : AllocMap}
    {envRaw : BitVec 64} {ed : LkDecodeEnvData} {mEd mEnv' mEd' : Mem 64}
    (hwfH' : LkHeapWf H') (hleE : LkHeapLeOn (HeapReach H (rcSupp ed.bag)) H H')
    (hKeepEs : ed.es ≠ 0#64 → ∀ c, ext ed.es = some c → ext' ed.es = some c)
    (hEnv : v2AlignEnvInv (H, ext) envRaw ed) (hmEd : ed.mem (H, ext) envRaw mEd)
    (hPin : dl_envPin ed envRaw mEnv')
    (hmEd' : (Eq mEnv' ⋆ (if ed.es = 0#64 then emp
      else match ed.tokEs with
           | some allocSz => lkDecodeModel.rawSlack ed.es (ed.cap.toNat * 32) allocSz
           | none => fun _ => False)) mEd') :
    ∃ ed' : LkDecodeEnvData,
      ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
      ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) ∧
      v2AlignEnvInv (H', ext') envRaw ed' ∧ ed'.mem (H', ext') envRaw mEd' := by
  obtain ⟨qi', upGen', hqiEq, hmE'⟩ := hPin
  let ed' : LkDecodeEnvData := { ed with qi := qi', upGen := upGen' }
  refine ⟨ed', rfl, rfl, rfl, rfl, rfl, hqiEq, v2AlignEnvInv_mono hEnv hwfH' hleE, ?_⟩
  unfold LkDecodeEnvData.mem at hmEd ⊢; dsimp only [ed']
  by_cases hes : ed.es = 0#64
  · rw [ite_eq_left hes] at hmE' hmEd' ⊢; rw [sep_emp] at hmEd'; subst hmEd'
    exact ⟨(hEnv.1.2.1 hes).2.2.2.1, (hEnv.1.2.1 hes).2.2.2.2, hmE'⟩
  · rw [ite_eq_right hes] at hmEd hmE' hmEd' ⊢
    obtain ⟨_, _, _, _, _, htokEq, hsl, _⟩ := hEnv.1.2.2 hes
    rw [htokEq] at hmEd hmEd' ⊢; obtain ⟨_, ⟨hExtC, hne, hle, hb1, hb2⟩, _⟩ := hmEd
    exact ⟨hsl, ⟨hKeepEs hes _ hExtC, hne, hle, hb1, hb2⟩,
      by have h1 := sep_mono (fun _ he => he ▸ hmE') hmEd'; fperm h1⟩

private theorem kal_allocFramed_ctxOps {ctxRaw stRaw hooks opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {le errSlot : BitVec 32} {cCap oCap : Nat} {A_co : AllocMap} {mCtxOps : Mem 64}
    (hc40 : 40 ≤ cCap) (hcFit : ctxRaw.toNat + cCap < 2 ^ 64)
    (ho56 : 56 ≤ oCap) (hoFit : opsRaw.toNat + oCap < 2 ^ 64)
    (hAco : ∀ q c, A_co q = some c → (q = ctxRaw ∧ c = cCap) ∨ (q = opsRaw ∧ c = oCap))
    (hm : (lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
      region (ctxRaw + 40#64) (cCap - 40) ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
      region (opsRaw + 56#64) (oCap - 56)) mCtxOps) :
    AllocFramedIn A_co mCtxOps ∧ LkExtFramed A_co (Eq mCtxOps) := by
  have h1 := sep_mono (P := lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32)
    (fun _ h => dl_ctx_to_region40 h) (by fperm hm)
  have h2 := sep_mono (P := lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32)
    (fun _ h => dl_ops_to_region56 h) (by fperm h1)
  have hMrg : (region ctxRaw cCap ⋆ region opsRaw oCap) mCtxOps := by
    have hA : ((region ctxRaw 40 ⋆ region (ctxRaw + 40#64) (cCap - 40)) ⋆
        (region opsRaw 56 ⋆ region (opsRaw + 56#64) (oCap - 56))) mCtxOps := by fperm h2
    rw [region_merge_eq (by omega : 40 + (cCap - 40) = cCap) (by omega),
        region_merge_eq (by omega : 56 + (oCap - 56) = oCap) (by omega)] at hA
    exact hA
  obtain ⟨mC, mO, huCO, hdCO, hmC, hmO⟩ := sep_iff.mp hMrg
  have hInC : ∀ i, i < cCap → ctxRaw + BitVec.ofNat 64 i ∈ mC := fun i hi =>
    (UnivAddDeclIndWpBase.region_mem_iff hmC _).mpr ⟨i, hi, rfl⟩
  have hInO : ∀ j, j < oCap → opsRaw + BitVec.ofNat 64 j ∈ mO := fun j hj =>
    (UnivAddDeclIndWpBase.region_mem_iff hmO _).mpr ⟨j, hj, rfl⟩
  have hDisj : ∀ i j, i < cCap → j < oCap →
      ctxRaw + BitVec.ofNat 64 i ≠ opsRaw + BitVec.ofNat 64 j := fun i j hi hj heq => by
    have h1m := hInC i hi; have h2m := hInO j hj; rw [← heq] at h2m
    have hi0 := congrArg (·[ctxRaw + BitVec.ofNat 64 i]?) hdCO
    simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty,
      h2m, ↓reduceIte] at hi0
    have := ExtHashMap.mem_iff_isSome_getElem?.mp h1m; simp [hi0] at this
  have hAF : AllocFramedIn A_co mCtxOps := by
    intro q c hqc
    rcases hAco q c hqc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by omega, by omega,
        fun i hi => by
          rw [← huCO, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl (hInC i hi),
        fun q' c' hne hq' i j hi hj => ?_⟩
      rcases hAco q' c' hq' with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
      · exact absurd rfl hne
      · exact hDisj i j hi hj
    · refine ⟨by omega, by omega,
        fun i hi => by
          rw [← huCO, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr (hInO i hi),
        fun q' c' hne hq' i j hi hj => ?_⟩
      rcases hAco q' c' hq' with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
      · exact fun h => hDisj j i hj hi h.symm
      · exact absurd rfl hne
  refine ⟨hAF, fun q c hqc mx hmx => ?_⟩
  subst hmx; obtain ⟨hpos, _, hmem, _⟩ := hAF q c hqc; simpa using hmem 0 hpos

private theorem kal_unpack_ctxPre {ro : RoState}
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64} {cCap oCap : Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rawOuter rawBase A_co : AllocMap} {F_outer : Mem 64 → Prop}
    {H H1 : LkHeapMap} {ext : AllocMap} {rest : Bag} {ed : LkDecodeEnvData}
    {le : BitVec 32} {lkenv : LkEnv} {mEd mSl : Mem 64}
    (hBlkNe : blk ≠ 0#64) (h216 : blk + 216#64 ≠ 0#64) (h248 : blk + 248#64 ≠ 0#64)
    (h296 : blk + 296#64 ≠ 0#64) (h400 : blk + 400#64 ≠ 0#64) (h448 : blk + 448#64 ≠ 0#64)
    (h504 : blk + 504#64 ≠ 0#64) (h608 : blk + 608#64 ≠ 0#64) (h624 : blk + 624#64 ≠ 0#64)
    (hPinsNe : pins ≠ 0#64) (hNp1 : 1 ≤ np.toNat) (hNpLe : np.toNat ≤ 256)
    (hPesL : pes.length = np.toNat) (hTblNe : nbTbl ≠ 0#64)
    (hctxNe : ctxRaw ≠ 0#64) (hopsNe : opsRaw ≠ 0#64) (hops48 : opsRaw + 48#64 ≠ 0#64)
    (hCtxE : ext ctxRaw = some cCap) (hOpsE : ext opsRaw = some oCap)
    (hFrO : LkExtFramed rawOuter F_outer)
    (hNoMd : ∀ p ∈ mvM.pins, UnivV2PinRoDecode.LkConstInfoNoMData p.expected)
    (hEnv1 : v2AlignEnvInv (H1, ext) envRaw ed) (hmEd : ed.mem (H1, ext) envRaw mEd)
    (hmSl : (if ed.es = 0#64 then emp else match ed.tokEs with
      | some allocSz => lkDecodeModel.rawSlack ed.es (ed.cap.toNat * 32) allocSz
      | none => fun _ => False) mSl)
    (hleER : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H1)
    (hRawDef : rawBase = fun q =>
      if q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) then ext q else none)
    (hAcoDef : A_co = fun q => if q = ctxRaw ∨ q = opsRaw then ext q else none)
    (hAcoSpec : ∀ q c, A_co q = some c → (q = ctxRaw ∧ c = cCap) ∨ (q = opsRaw ∧ c = oCap))
    (R_ad' : Bag) (errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64)
    (hPre' :
      let F_ops : Mem 64 → Prop :=
        cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
        cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
        cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆
        region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
      let extInv := SfV2KissatSoundExtInv ro rt 0#64 (blk + 400#64) pCb (blk + 608#64) blk
        (blk + 216#64) (blk + 248#64) (blk + 296#64) (blk + 448#64) (blk + 504#64) pins np nbTbl
        (blk + 624#64) rsl ev csH pExec bagEmpty pes mvM
        (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes) rawOuter (F_outer ⋆ Eq mSl) 0#32
      v2DrvAdCtxPreInv rt envRaw ed.ver stRaw ctxRaw (blk + 400#64) 64#64 128#64
        (opsRaw + 48#64) le 0#32 errOut lkenv (bagAdd ed.bag rest) H1 (dl_envPin ed envRaw)
        rawBase extInv H' R_ad' A_co F_ops m') :
    let HookInv := kfMvBlkHookInv ro rt blk pCb pExec nbTbl pins np rsl ev csH ctxRaw opsRaw
      cCap oCap pes mvM rawOuter F_outer
    let F_out : Mem 64 → Prop :=
      region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
    ∃ (H_real' : LkHeapMap) (ext' : AllocMap) (ex' hB' : Bag)
        (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData),
      ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
      ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) ∧
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H_real' ∧
      (∀ p e, LiveExprIn H' p e → LiveExprIn H_real' p e) ∧
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv (bagAdd R_ad' rest) F_out H_real' ext' ex' hB' ed' td' le errOut m' := by
  let mvRoots := sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes
  have hFrO' : LkExtFramed rawOuter (F_outer ⋆ Eq mSl) := fun q c hq mx hmx =>
    sep_mem_of_left hmx fun _ hF => hFrO q c hq _ hF
  rcases hPre' with ⟨_, hstNe', hrtNe', henvNe', _,
    mCtxOps', mOps', mExt', mEnv', H_sub', H_real', cs', R_pin', R_ext', A_ext',
    ngPfx', ngIdx', pfxNm', hH'eq, hPin', hmCtxOps', hmOps', _, _, hmExt', hmEnv', hPinE',
    _, hSub', hdisjRE', hdisjRC', hdisjEC', hdisjBA',
    hwf', hnd', hmd', hmpz', hmpzLe', hcsSz', hrc', hLive', hcsWf', hng', hngIdx', hm'⟩
  rcases hmExt' with ⟨_, _, hClOut, _, ex', hits', misses', rej', mvEnv', mvVer', tcCs', R_pinMv',
    mvNgPfx', mvNgIdx', mvPfxNm', t0', t1', t2', t3', t4', t5', t6', u8', u9', u10', u11', u12',
    nb0', nb1', nb2', nb3', nb4', nb5', nb6', nbMrd', nbFl', nbRsv', hRext'Eq, hAext'Eq,
    _, _, _, _, _, _, _, _, _, _, _, _, _, hMvCsWf', hMvNg', hMvNgI', hDen', hCsD', _, hmExt'B⟩
  let ext' := allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext' cs'.bufLive)) A_co
  have hKeepBase : ∀ q c, rawBase q = some c → ext' q = some c := fun q c hq => by
    dsimp only [ext', allocMapUnion]; rw [hq]
  have hKeepOuter : ∀ q c, rawOuter q = some c → ext' q = some c := fun q c hq => by
    have hrN : rawBase q = none := (hdisjRE' q).resolve_right (by
      rw [hAext'Eq]; dsimp only [allocMapUnion]; cases tcCs'.bufLive q <;> simp [hq])
    have hmvN : tcCs'.bufLive q = none := by
      cases hmb : tcCs'.bufLive q with
      | none => rfl
      | some cb =>
        exfalso
        obtain ⟨mC, mRest, _, hdC, hC, hRest⟩ := sep_iff.mp (by fperm hmExt'B :
          (tcCs'.mem blk ⋆ ((F_outer ⋆ Eq mSl) ⋆ _)) mExt')
        obtain ⟨mF, _, huF, _, hF, _⟩ := sep_iff.mp hRest
        have h1 := sfMemSafeCachesWf_extFramed (st := blk) hMvCsWf' q cb hmb mC hC
        have h2 := hFrO' q c hq mF hF
        have hi : q ∈ mC.inter mRest := by
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
          exact ⟨h1, by rw [← huF, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl h2⟩
        rw [hdC] at hi; exact ExtHashMap.not_mem_empty hi
    dsimp only [ext', allocMapUnion]; rw [hrN, hAext'Eq]; dsimp only [allocMapUnion]; rw [hmvN, hq]
  have hKeepCO : ∀ q c, A_co q = some c → ext' q = some c := fun q c hq => by
    have hB := (hdisjBA' q).resolve_right (by rw [hq]; simp)
    dsimp only [ext', allocMapUnion]
    change (match allocMapUnion rawBase (allocMapUnion A_ext' cs'.bufLive) q with
      | some c => some c | none => A_co q) = some c
    rw [hB, hq]
  have hle0Real : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H_real' :=
    UnivV2AccelTcPlugOps.plug_heapLeOn_trans hleER hPin'
  have hle1Ed : LkHeapLeOn (HeapReach H1 (rcSupp ed.bag)) H1 H_real' :=
    hPin'.anti (fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
  have hExtMvSub : ∀ p c, tcCs'.bufLive p = some c → ext' p = some c := fun p c hp => by
    have hrN : rawBase p = none := (hdisjRE' p).resolve_right (by
      rw [hAext'Eq]; dsimp only [allocMapUnion]; rw [hp]; simp)
    dsimp only [ext', allocMapUnion]; rw [hrN, hAext'Eq]; dsimp only [allocMapUnion]; rw [hp]
  have hExtTdSub : ∀ p c, cs'.bufLive p = some c → ext' p = some c := fun p c hp => by
    have hrN := (hdisjRC' p).resolve_right (by rw [hp]; simp)
    have heN := (hdisjEC' p).resolve_right (by rw [hp]; simp)
    dsimp only [ext', allocMapUnion]; rw [hrN, heN, hp]
  have hTd'M : ∃ mTd' mRem', mTd'.union mRem' = m' ∧ mTd'.inter mRem' = ∅ ∧
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envRaw ⋆
       lkNameGenMem (stRaw + 24#64) ngPfx' ngIdx' ⋆ cs'.mem stRaw ⋆
       cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed.ver)) mTd' ∧
      (LkTwoZoneExtInv rt H_real' LkPersistMap.empty ext' ⋆
       Eq mEnv' ⋆ Eq mExt' ⋆ Eq mCtxOps') mRem' :=
    sep_iff.mp (by fperm hm')
  obtain ⟨mTd', mRemTd', huT', hdT', hmTd'Raw, hmRemTd'⟩ := hTd'M
  obtain ⟨mZ', _, _, _, hmZ', _⟩ := sep_iff.mp (by fperm hm' :
    (LkTwoZoneExtInv rt H_real' LkPersistMap.empty ext' ⋆ _) m')
  have hTd'Ok := sfMemSafeCachesWf_to_lkDecodeTc (H := H_real') (ext := ext')
    (stRaw := stRaw) (rt := rt) (pool := 0#64) (envRaw := envRaw)
    (envVer := lkTcEnvVerTag envRaw ed.ver) hstNe' hng' hcsWf' hExtTdSub
    (fun _ _ hq => ce_ext_some_bounds hmZ' hq) hmTd'Raw
  let tdOut := sfCachesToLkDecodeTc cs' ngPfx' ngIdx' (lkTcEnvVerTag envRaw ed.ver)
  obtain ⟨mMv', mExtRest', huMv', hdMv', hmMv'Raw, hmExtRest'⟩ := sep_iff.mp (by fperm hmExt'B :
    ((cell64 blk rt ⋆ cell64 (blk + 8#64) 0#64 ⋆ cell64 (blk + 16#64) mvEnv' ⋆
      lkNameGenMem (blk + 24#64) mvNgPfx' mvNgIdx' ⋆ tcCs'.mem blk ⋆
      cell64 (blk + 208#64) mvVer') ⋆ _) mExt')
  have hMv'Ok := sfMemSafeCachesWf_to_lkDecodeTc (H := H_real') (ext := ext')
    (stRaw := blk) (rt := rt) (pool := 0#64) (envRaw := mvEnv') (envVer := mvVer')
    hBlkNe hMvNg' hMvCsWf' hExtMvSub
    (fun _ _ hq => ce_ext_some_bounds hmZ' hq) hmMv'Raw
  let mvTcOut := sfCachesToLkDecodeTc tcCs' mvNgPfx' mvNgIdx' mvVer'
  have hm'Full : (LkTwoZoneExtInv rt H_real' LkPersistMap.empty ext' ⋆
      tdOut.mem (H_real', ext') stRaw rt 0#64 envRaw ⋆
      (Eq mEnv' ⋆ Eq mSl) ⋆
      (mvTcOut.mem (H_real', ext') blk rt 0#64 mvEnv' ⋆
       lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits' misses' rej' ⋆
       lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
       lkSfWpTriggerMem (blk + 248#64) t0' t1' t2' t3' t4' t5' t6' ⋆
       lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
         0#64 0#64 0#64 csH pExec u8' u9' u10' u11' u12' ⋆
       lkSfNativeBinTrigMem (blk + 448#64) nb0' nb1' nb2' nb3' nb4' nb5' nb6' ⋆
       lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
         0#64 0#64 0#64 nbMrd' nbFl' nbRsv' ⋆
       lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
       SfNativeBinTableExactMem ro [bvSolveVerifiedBin] nbTbl ⋆
       array64 (blk + 624#64) [csH] ⋆ univPinArrayMem pins pes ⋆ F_outer) ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errOut 0#32 ⋆
      (region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56))) m' := by
    have hCO : (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errOut 0#32 ⋆
        (region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56))) mCtxOps' := by
      rw [ite_eq_right hops48] at hmCtxOps'
      have h1 := sep_mono (P := Eq mOps') (fun _ he => he ▸ hmOps') (by fperm hmCtxOps')
      unfold sfCtxMem at h1; unfold lkSfCtxMem lkAddDeclTcOpsMem; fperm h1
    have hExtSep : (mvTcOut.mem (H_real', ext') blk rt 0#64 mvEnv' ⋆ Eq mSl ⋆
        (lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits' misses' rej' ⋆
         lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
         lkSfWpTriggerMem (blk + 248#64) t0' t1' t2' t3' t4' t5' t6' ⋆
         lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
           0#64 0#64 0#64 csH pExec u8' u9' u10' u11' u12' ⋆
         lkSfNativeBinTrigMem (blk + 448#64) nb0' nb1' nb2' nb3' nb4' nb5' nb6' ⋆
         lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
           0#64 0#64 0#64 nbMrd' nbFl' nbRsv' ⋆
         lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
         SfNativeBinTableExactMem ro [bvSolveVerifiedBin] nbTbl ⋆
         array64 (blk + 624#64) [csH] ⋆ univPinArrayMem pins pes ⋆ F_outer)) mExt' := by
      have h1 := sep_iff.mpr ⟨mMv', mExtRest', huMv', hdMv', hMv'Ok.2.2.2, hmExtRest'⟩; fperm h1
    have h1 := sep_iff.mpr ⟨mTd', mRemTd', huT', hdT', hTd'Ok.2.2.2, hmRemTd'⟩
    have h2 := sep_mono (P := Eq mCtxOps') (fun _ he => he ▸ hCO) (by fperm h1)
    have h3 := sep_mono (P := Eq mExt') (fun _ he => he ▸ hExtSep) (by fperm h2)
    fperm h3
  obtain ⟨mEd', mRestEd', huEd', hdEd', hmEd0', hmRestEd'⟩ := sep_iff.mp (by fperm hm'Full :
    ((Eq mEnv' ⋆ Eq mSl) ⋆ _) m')
  obtain ⟨ed', hBagEd', hEsEd', hSlEd', hTlEd', hVerEd', hqiEq, hEnv', hMemEd'⟩ :=
    kal_envPin_repack_exact hwf' hle1Ed
      (fun hne c hc => hKeepBase ed.es c (by rw [hRawDef]; simp [hne, hc])) hEnv1 hmEd hPinE'
      (sep_mono_r (fun _ he => he ▸ hmSl) hmEd0')
  obtain ⟨mH', mRestH', huH', hdH', hmH', hmRestH'⟩ := sep_iff.mp (by fperm hmRestEd' :
    ((mvTcOut.mem (H_real', ext') blk rt 0#64 mvEnv' ⋆
      lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits' misses' rej' ⋆
      lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) t0' t1' t2' t3' t4' t5' t6' ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        0#64 0#64 0#64 csH pExec u8' u9' u10' u11' u12' ⋆
      lkSfNativeBinTrigMem (blk + 448#64) nb0' nb1' nb2' nb3' nb4' nb5' nb6' ⋆
      lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
        0#64 0#64 0#64 nbMrd' nbFl' nbRsv' ⋆
      lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
      SfNativeBinTableExactMem ro [bvSolveVerifiedBin] nbTbl ⋆
      array64 (blk + 624#64) [csH] ⋆ univPinArrayMem pins pes ⋆ F_outer) ⋆ _) mRestEd')
  have hInvOut : v2HeapInv H_real' (bagAdd ex' (bagAdd ed'.bag (bagAdd tdOut.bag
      (bagAdd (bagAdd mvTcOut.bag mvRoots) (bagAdd R_ad' rest))))) := by
    have hTot' : v2HeapInv H_real' (fun p =>
        ((rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p + rcUnit ngPfx' p) + R_ext' p) +
          rcFull (bagAdd ed.bag rest) R_ad' p) :=
      ⟨⟨hwf', hnd', hmd', hmpz', hmpzLe', hcsSz', hrc', hLive'⟩,
       UnivMpzBoundLeBase.lkHeapStrictSub_to_mpzOnReach hSub' hmpzLe'⟩
    refine v2HeapInv_weaken (fun q => ?_) hTot'
    have hB1 := hTd'Ok.2.2.1 q; have hB2 := hMv'Ok.2.2.1 q
    rw [hBagEd', hRext'Eq]
    dsimp only [tdOut, mvTcOut, mvRoots, bagAdd, rcFull] at hB1 hB2 ⊢; omega
  have hExtH' : ∀ q c, ext' q = some c → q ∈ mH' →
      v2TcCacheBufs mvTcOut q = some c ∨ rawOuter q = some c := by
    intro q c hq hqH; dsimp only [ext', allocMapUnion] at hq
    have hNotDisj : ∀ {P R : Mem 64 → Prop}, (P ⋆ Eq mH' ⋆ R) m' →
        (∀ mP, P mP → q ∈ mP) → False := fun hSep hP => by
      obtain ⟨m12, _, _, _, h12, _⟩ := sep_iff.mp hSep
      obtain ⟨mP, mH0, _, hd0, hPm, hHm⟩ := sep_iff.mp h12; subst hHm
      have hi : q ∈ mP.inter mH' := by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hP mP hPm, hqH⟩
      rw [hd0] at hi; exact ExtHashMap.not_mem_empty hi
    cases hr : rawBase q with
    | some cr =>
      exfalso; rw [hRawDef] at hr; dsimp only at hr; split at hr
      · rename_i hc; rcases hc with rfl | rfl | ⟨hne, rfl⟩
        · exact hNotDisj (P := tdOut.mem (H_real', ext') q rt 0#64 envRaw)
            (by have h1 := sep_iff.mpr ⟨mEd', mRestEd', huEd', hdEd', hMemEd',
                  sep_iff.mpr ⟨mH', mRestH', huH', hdH', rfl, hmRestH'⟩⟩; fperm h1)
            fun _ hT => dl_tc_mem_base hT
        · exact hNotDisj (P := ed'.mem (H_real', ext') q)
            (by have h1 := sep_iff.mpr ⟨mEd', mRestEd', huEd', hdEd', hMemEd',
                  sep_iff.mpr ⟨mH', mRestH', huH', hdH', rfl, hmRestH'⟩⟩; fperm h1)
            fun _ hE => UnivV2LoopAlignDriverLoopStepBase.dl_env_mem_base hE
        · exact hNotDisj (P := ed'.mem (H_real', ext') envRaw)
            (by have h1 := sep_iff.mpr ⟨mEd', mRestEd', huEd', hdEd', hMemEd',
                  sep_iff.mpr ⟨mH', mRestH', huH', hdH', rfl, hmRestH'⟩⟩; fperm h1)
            fun _ hE => hEsEd' ▸ UnivV2GrandFusionAlignBase.gfa_env_es_mem (hEsEd'.symm ▸ hne) hE
      · cases hr
    | none =>
      rw [hr] at hq; rw [hAext'Eq] at hq; dsimp only [allocMapUnion] at hq
      cases hmv : tcCs'.bufLive q with
      | some cm =>
        rw [hmv] at hq; cases Option.some.inj hq; exact Or.inl (by rw [hMv'Ok.2.1]; exact hmv)
      | none =>
        rw [hmv] at hq
        cases ho : rawOuter q with
        | some co => rw [ho] at hq; cases Option.some.inj hq; exact Or.inr rfl
        | none =>
          rw [ho] at hq
          cases htd : cs'.bufLive q with
          | some ct =>
            exfalso
            exact hNotDisj (P := tdOut.mem (H_real', ext') stRaw rt 0#64 envRaw)
              (by have h1 := sep_iff.mpr ⟨mEd', mRestEd', huEd', hdEd', hMemEd',
                    sep_iff.mpr ⟨mH', mRestH', huH', hdH', rfl, hmRestH'⟩⟩; fperm h1)
              fun _ hT => dl_tc_cacheBufs_mem hTd'Ok.1 (by rw [hTd'Ok.2.1]; exact htd) hT
          | none =>
            rw [htd] at hq
            exfalso; rcases hAcoSpec q c hq with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hNotDisj (P := lkSfCtxMem q stRaw (blk + 400#64) 64#64 128#64 le 0#32)
                (by have h1 := sep_iff.mpr ⟨mEd', mRestEd', huEd', hdEd', hMemEd',
                      sep_iff.mpr ⟨mH', mRestH', huH', hdH', rfl, hmRestH'⟩⟩; fperm h1)
                fun _ hC => (UnivAddDeclIndWpBase.region_mem_iff (dl_ctx_to_region40 hC) q).mpr
                  ⟨0, by decide, by simp⟩
            · exact hNotDisj (P := lkAddDeclTcOpsMem q pChk pES pIP pDE pAI ctxRaw errOut 0#32)
                (by have h1 := sep_iff.mpr ⟨mEd', mRestEd', huEd', hdEd', hMemEd',
                      sep_iff.mpr ⟨mH', mRestH', huH', hdH', rfl, hmRestH'⟩⟩; fperm h1)
                fun _ hO => (UnivAddDeclIndWpBase.region_mem_iff (dl_ops_to_region56 hO) q).mpr
                  ⟨0, by decide, by simp⟩
  have hSp' : ∀ q c, ext' q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed'.es ≠ 0#64 ∧ q = ed'.es) ∨
      v2TcCacheBufs tdOut q = some c ∨ q ∈ mH' ∨ q = ctxRaw ∨ q = opsRaw ∨
      (∀ mF, (region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) mF →
        q ∈ mF) := by
    intro q c hq; dsimp only [ext', allocMapUnion] at hq
    cases hr : rawBase q with
    | some cr =>
      rw [hRawDef] at hr; dsimp only at hr; split at hr
      · rename_i hc; rcases hc with rfl | rfl | ⟨hne, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl ⟨hEsEd'.symm ▸ hne, hEsEd'.symm⟩))
      · cases hr
    | none =>
      rw [hr, hAext'Eq] at hq; dsimp only [allocMapUnion] at hq
      cases hmv : tcCs'.bufLive q with
      | some cm =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (sep_mem_of_left
            (by fperm hmH' : (mvTcOut.mem (H_real', ext') blk rt 0#64 mvEnv' ⋆ _) mH')
            fun _ hM => dl_tc_cacheBufs_mem hMv'Ok.1 (by rw [hMv'Ok.2.1]; exact hmv) hM)))))
      | none =>
        rw [hmv] at hq
        cases ho : rawOuter q with
        | some co =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (sep_mem_of_left (by fperm hmH' : (F_outer ⋆ _) mH') fun _ hF => hFrO q co ho _ hF)))))
        | none =>
          rw [ho] at hq
          cases htd : cs'.bufLive q with
          | some ct =>
            rw [htd] at hq; cases Option.some.inj hq
            exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hTd'Ok.2.1]; exact htd))))
          | none =>
            rw [htd] at hq
            rcases hAcoSpec q c hq with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  refine ⟨H_real', ext', ex', bagAdd mvTcOut.bag mvRoots, ed', tdOut,
    hBagEd', hEsEd', hSlEd', hTlEd', hVerEd', hqiEq, hle0Real,
    fun p e he => liveExprIn_mono (UnivMpzBoundLeBase.lkHeapStrictSub_le hSub')
      (liveExprIn_mask_iff.mp (hH'eq ▸ he)),
    hrtNe', hctxNe, hopsNe, hops48, hEnv', ⟨hTd'Ok.1, hngIdx'⟩, hInvOut, mH',
    ⟨⟨hBlkNe, h216, h248, h296, h400, h448, h504, h608, h624, hPinsNe, hNp1, hNpLe, hPesL,
      hTblNe, hFrO, hKeepOuter, hNoMd, hClOut, hDen', hCsD',
      mvEnv', mvTcOut, hits', misses', rej', t0', t1', t2', t3', t4', t5', t6',
      u8', u9', u10', u11', u12', nb0', nb1', nb2', nb3', nb4', nb5', nb6', nbMrd', nbFl',
      nbRsv', rfl, hExtH', ⟨hMv'Ok.1, hMvNgI'⟩, hmH'⟩,
     hKeepCO ctxRaw cCap (by rw [hAcoDef]; simp only [true_or, ↓reduceIte]; exact hCtxE),
     hKeepCO opsRaw oCap (by rw [hAcoDef]; simp only [or_true, ↓reduceIte]; exact hOpsE)⟩,
    hSp', by
      have h1 := sep_iff.mpr ⟨mEd', mRestEd', huEd', hdEd', hMemEd',
        sep_iff.mpr ⟨mH', mRestH', huH', hdH', rfl, hmRestH'⟩⟩
      fperm h1⟩

private theorem kal_pack_disj_extEq
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI mvEnv : BitVec 64} {cCap oCap : Nat}
    {le errSlot : BitVec 32} {rawOuter : AllocMap} {F_outer F_mid : Mem 64 → Prop}
    {H1 : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {td td1 mvTc : LkDecodeTcStateData} {mH mEnv mTd mMv mCtxOps m1 : Mem 64}
    (hc40 : 40 ≤ cCap) (hcFit : ctxRaw.toNat + cCap < 2 ^ 64)
    (ho56 : 56 ≤ oCap) (hoFit : opsRaw.toNat + oCap < 2 ^ 64)
    (hCtxE : ext ctxRaw = some cCap) (hOpsE : ext opsRaw = some oCap)
    (hBufEq1 : v2TcCacheBufs td1 = v2TcCacheBufs td)
    (hTc1 : v2AlignTcInv (H1, ext) stRaw envRaw td1)
    (hMvTc1 : v2AlignTcInv (H1, ext) blk mvEnv mvTc)
    (hFrO : LkExtFramed rawOuter F_outer) (hROext : ∀ q c, rawOuter q = some c → ext q = some c)
    (hExtH : ∀ q c, ext q = some c → q ∈ mH → v2TcCacheBufs mvTc q = some c ∨ rawOuter q = some c)
    (hSp : ∀ q c, ext q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
      v2TcCacheBufs td q = some c ∨ q ∈ mH ∨ q = ctxRaw ∨ q = opsRaw ∨
      (∀ mF, (region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) mF →
        q ∈ mF))
    (hEnvIn : envRaw ∈ mEnv) (hEsIn : ed.es ≠ 0#64 → ed.es ∈ mEnv)
    (hFrAco : LkExtFramed (fun q => if q = ctxRaw ∨ q = opsRaw then ext q else none) (Eq mCtxOps))
    (hmTd : td1.mem (H1, ext) stRaw rt 0#64 envRaw mTd)
    (hmMv : mvTc.mem (H1, ext) blk rt 0#64 mvEnv mMv)
    (hm1 : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ ed.mem (H1, ext) envRaw ⋆
      td1.mem (H1, ext) stRaw rt 0#64 envRaw ⋆ Eq mH ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
      (region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56))) m1)
    (hmUnp : (td1.mem (H1, ext) stRaw rt 0#64 envRaw ⋆ mvTc.mem (H1, ext) blk rt 0#64 mvEnv ⋆
      Eq mEnv ⋆ F_outer ⋆ Eq mCtxOps ⋆ F_mid) m1) :
    let rawBase : AllocMap := fun q =>
      if q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) then ext q else none
    let A_co : AllocMap := fun q => if q = ctxRaw ∨ q = opsRaw then ext q else none
    let cs := lkDecodeTcToSfCaches td1
    let tcCs := lkDecodeTcToSfCaches mvTc
    let A_ext := allocMapUnion tcCs.bufLive rawOuter
    (∀ p, rawBase p = none ∨ A_ext p = none) ∧
    (∀ p, rawBase p = none ∨ cs.bufLive p = none) ∧
    (∀ p, A_ext p = none ∨ cs.bufLive p = none) ∧
    (∀ p, allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive) p = none ∨ A_co p = none) ∧
    allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A_co = ext := by
  intro rawBase A_co cs tcCs A_ext
  obtain ⟨hCsWf, hBufEq, _, hmTdCs⟩ := sfSafeTcInv_to_sfTcCaches hTc1.1 hmTd
  obtain ⟨_, hMvBufEq, _, _⟩ := sfSafeTcInv_to_sfTcCaches hMvTc1.1 hmMv
  have hSepNotBoth : ∀ {P1 P2 R : Mem 64 → Prop} {p : BitVec 64},
      (P1 ⋆ P2 ⋆ R) m1 → (∀ mA, P1 mA → p ∈ mA) → (∀ mB, P2 mB → p ∈ mB) → False := by
    intro P1 P2 R p h hp1 hp2
    obtain ⟨m12, _, _, _, h12, _⟩ := sep_iff.mp h
    obtain ⟨mA, mB, _, hd1, hA, hB⟩ := sep_iff.mp h12
    have hmem : p ∈ mA.inter mB := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hp1 mA hA, hp2 mB hB⟩
    rw [hd1] at hmem; exact ExtHashMap.not_mem_empty hmem
  have hInBase : ∀ {p c}, rawBase p = some c →
      ∀ mA, (td1.mem (H1, ext) stRaw rt 0#64 envRaw ⋆ Eq mEnv) mA → p ∈ mA := by
    intro p c hp mA hmA; dsimp only [rawBase] at hp; split at hp
    · rename_i hc; rcases hc with rfl | rfl | ⟨hne, rfl⟩
      · exact sep_mem_of_left hmA fun _ hT => dl_tc_mem_base hT
      · exact sep_mem_of_left (by fperm hmA : (Eq mEnv ⋆ _) mA) fun _ he => he ▸ hEnvIn
      · exact sep_mem_of_left (by fperm hmA : (Eq mEnv ⋆ _) mA) fun _ he => he ▸ hEsIn hne
    · cases hp
  have hInTdBuf : ∀ {p c}, cs.bufLive p = some c →
      ∀ mA, td1.mem (H1, ext) stRaw rt 0#64 envRaw mA → p ∈ mA := fun hp _ hT =>
    dl_tc_cacheBufs_mem hTc1.1 (hBufEq ▸ hp) hT
  have hInExt : ∀ {p c}, A_ext p = some c →
      ∀ mA, (mvTc.mem (H1, ext) blk rt 0#64 mvEnv ⋆ F_outer) mA → p ∈ mA := by
    intro p c hp mA hmA; dsimp only [A_ext, allocMapUnion] at hp
    cases hmb : tcCs.bufLive p with
    | some cb =>
      exact sep_mem_of_left hmA fun _ hM => dl_tc_cacheBufs_mem hMvTc1.1 (hMvBufEq ▸ hmb) hM
    | none =>
      rw [hmb] at hp
      exact sep_mem_of_left (by fperm hmA : (F_outer ⋆ _) mA) fun _ hF => hFrO p c hp _ hF
  have hInCO : ∀ {p c}, A_co p = some c → ∀ mA, Eq mCtxOps mA → p ∈ mA := fun {p c} hp _ he =>
    hFrAco p c hp _ he
  have hDisjRE : ∀ p, rawBase p = none ∨ A_ext p = none := fun p => by
    cases hr : rawBase p with
    | none => exact Or.inl rfl
    | some _ =>
      cases he : A_ext p with
      | none => exact Or.inr rfl
      | some _ =>
        exact False.elim (hSepNotBoth
          (P1 := td1.mem (H1, ext) stRaw rt 0#64 envRaw ⋆ Eq mEnv)
          (P2 := mvTc.mem (H1, ext) blk rt 0#64 mvEnv ⋆ F_outer)
          (by fperm hmUnp) (hInBase hr) (hInExt he))
  have hDisjRC : ∀ p, rawBase p = none ∨ cs.bufLive p = none := fun p => by
    cases hr : rawBase p with
    | none => exact Or.inl rfl
    | some _ =>
      cases hc : cs.bufLive p with
      | none => exact Or.inr rfl
      | some c2 =>
        dsimp only [rawBase] at hr; split at hr
        · rename_i hc0; rcases hc0 with rfl | rfl | ⟨hne, rfl⟩
          · exfalso
            obtain ⟨mCell, mCs, _, hd0, hCell, hCs⟩ := sep_iff.mp (by fperm hmTdCs :
              (cell64 p rt ⋆ (cs.mem p ⋆ _)) mTd)
            have hm0 : p ∈ mCell.inter mCs := by
              rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
              exact ⟨dl_cell64_base hCell, sep_mem_of_left hCs
                (sfMemSafeCachesWf_extFramed (st := p) hCsWf p c2 hc)⟩
            rw [hd0] at hm0; exact ExtHashMap.not_mem_empty hm0
          · exact False.elim (hSepNotBoth (P1 := Eq mEnv)
              (P2 := td1.mem (H1, ext) stRaw rt 0#64 p) (by fperm hmUnp)
              (fun _ he => he ▸ hEnvIn) (hInTdBuf hc))
          · exact False.elim (hSepNotBoth (P1 := Eq mEnv)
              (P2 := td1.mem (H1, ext) stRaw rt 0#64 envRaw) (by fperm hmUnp)
              (fun _ he => he ▸ hEsIn hne) (hInTdBuf hc))
        · cases hr
  have hDisjEC : ∀ p, A_ext p = none ∨ cs.bufLive p = none := fun p => by
    cases he : A_ext p with
    | none => exact Or.inl rfl
    | some _ =>
      cases hc : cs.bufLive p with
      | none => exact Or.inr rfl
      | some _ =>
        exact False.elim (hSepNotBoth
          (P1 := mvTc.mem (H1, ext) blk rt 0#64 mvEnv ⋆ F_outer)
          (P2 := td1.mem (H1, ext) stRaw rt 0#64 envRaw)
          (by fperm hmUnp) (hInExt he) (hInTdBuf hc))
  have hDisjBA : ∀ p, allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive) p = none ∨
      A_co p = none := fun p => by
    cases ha : A_co p with
    | none => exact Or.inr rfl
    | some _ =>
      left; rw [allocMapUnion_none_iff, allocMapUnion_none_iff]
      refine ⟨?_, ?_, ?_⟩
      · cases hr : rawBase p with
        | none => rfl
        | some _ =>
          exact False.elim (hSepNotBoth
            (P1 := td1.mem (H1, ext) stRaw rt 0#64 envRaw ⋆ Eq mEnv) (P2 := Eq mCtxOps)
            (by fperm hmUnp) (hInBase hr) (hInCO ha))
      · cases he : A_ext p with
        | none => rfl
        | some _ =>
          exact False.elim (hSepNotBoth
            (P1 := mvTc.mem (H1, ext) blk rt 0#64 mvEnv ⋆ F_outer) (P2 := Eq mCtxOps)
            (by fperm hmUnp) (hInExt he) (hInCO ha))
      · cases hc : cs.bufLive p with
        | none => rfl
        | some _ =>
          exact False.elim (hSepNotBoth
            (P1 := td1.mem (H1, ext) stRaw rt 0#64 envRaw) (P2 := Eq mCtxOps)
            (by fperm hmUnp) (hInTdBuf hc) (hInCO ha))
  have hExtEq : allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A_co =
      ext := by
    have hSubL : ∀ q c,
        allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A_co q = some c →
        ext q = some c := by
      intro q c hq; unfold allocMapUnion at hq
      cases hr : rawBase q with
      | some cr =>
        rw [hr] at hq; cases hq; dsimp only [rawBase] at hr; split at hr
        · exact hr
        · cases hr
      | none =>
        rw [hr] at hq; dsimp only [A_ext, allocMapUnion] at hq
        cases hmv : tcCs.bufLive q with
        | some cm =>
          rw [hmv] at hq; cases Option.some.inj hq
          exact kal_tcBufs_sub_ext hmMv q c (by
            change UnivSafeSnapTcTotalBase.lkDecodeTcCacheBufs mvTc q = some c
            rw [← hMvBufEq]; exact hmv)
        | none =>
          rw [hmv] at hq
          cases ho : rawOuter q with
          | some co => rw [ho] at hq; cases Option.some.inj hq; exact hROext q c ho
          | none =>
            rw [ho] at hq
            cases htd : cs.bufLive q with
            | some ct =>
              rw [htd] at hq; cases Option.some.inj hq
              exact kal_tcBufs_sub_ext hmTd q c (by
                change UnivSafeSnapTcTotalBase.lkDecodeTcCacheBufs td1 q = some c
                rw [← hBufEq]; exact htd)
            | none =>
              rw [htd] at hq; dsimp only [A_co] at hq; split at hq
              · exact hq
              · cases hq
    funext q
    cases hq : ext q with
    | none =>
      cases hL : allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive))
          A_co q with
      | none => rfl
      | some c => have := hSubL q c hL; rw [hq] at this; cases this
    | some c =>
      rcases hSp q c hq with rfl | rfl | ⟨hne, rfl⟩ | hTdB | hInH | rfl | rfl | hOut
      · simp [allocMapUnion, rawBase, hq]
      · simp [allocMapUnion, rawBase, hq]
      · simp [allocMapUnion, rawBase, hne, hq]
      · have hTdB' : cs.bufLive q = some c := by
          change (lkDecodeTcToSfCaches td1).bufLive q = some c
          rw [hBufEq]; change v2TcCacheBufs td1 q = some c; rw [hBufEq1]; exact hTdB
        have hrN := (hDisjRC q).resolve_right (by rw [hTdB']; simp)
        have heN := (hDisjEC q).resolve_right (by rw [hTdB']; simp)
        simp [allocMapUnion, hrN, heN, hTdB']
      · have hAe : A_ext q = some c := by
          rcases hExtH q c hq hInH with hmv | ho
          · change (match (lkDecodeTcToSfCaches mvTc).bufLive q with
              | some x => some x | none => rawOuter q) = some c
            rw [hMvBufEq]; change (match v2TcCacheBufs mvTc q with
              | some x => some x | none => rawOuter q) = some c
            rw [hmv]
          · dsimp only [A_ext, allocMapUnion]
            cases hmb : tcCs.bufLive q with
            | none => exact ho
            | some cb =>
              exfalso
              exact hSepNotBoth (P1 := mvTc.mem (H1, ext) blk rt 0#64 mvEnv) (P2 := F_outer)
                (by fperm hmUnp) (fun _ hM => dl_tc_cacheBufs_mem hMvTc1.1 (hMvBufEq ▸ hmb) hM)
                (fun _ hF => hFrO q c ho _ hF)
        have hrN := (hDisjRE q).resolve_right (by rw [hAe]; simp)
        simp [allocMapUnion, hrN, hAe]
      · have hA : A_co q = some c := by simp [A_co, hq]
        have hB0 := (hDisjBA q).resolve_right (by rw [hA]; simp)
        change (match allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive) q with
          | some x => some x | none => A_co q) = some c; rw [hB0, hA]
      · have hA : A_co q = some c := by simp [A_co, hq]
        have hB0 := (hDisjBA q).resolve_right (by rw [hA]; simp)
        change (match allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive) q with
          | some x => some x | none => A_co q) = some c; rw [hB0, hA]
      · exfalso
        obtain ⟨mFout, _, _, _, hmFout, _⟩ := sep_iff.mp (by fperm hm1 :
          ((region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) ⋆ _) m1)
        have hqF := hOut mFout hmFout
        obtain ⟨mCs, mOs, huF, _, hCs, hOs⟩ := sep_iff.mp hmFout
        rw [← huF, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hqF
        have hRegM : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
            region ctxRaw cCap ⋆ region opsRaw oCap ⋆
            td1.mem (H1, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H1, ext) envRaw ⋆ Eq mH) m1 := by
          have h1 := sep_mono (P := lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32)
            (fun _ h => dl_ctx_to_region40 h) (by fperm hm1)
          have h2 := sep_mono
            (P := lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32)
            (fun _ h => dl_ops_to_region56 h) (by fperm h1)
          have h3 : ((region ctxRaw 40 ⋆ region (ctxRaw + 40#64) (cCap - 40)) ⋆
              (region opsRaw 56 ⋆ region (opsRaw + 56#64) (oCap - 56)) ⋆
              (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
               td1.mem (H1, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H1, ext) envRaw ⋆ Eq mH)) m1 := by
            fperm h2
          rw [region_merge_eq (by omega : 40 + (cCap - 40) = cCap) (by omega),
              region_merge_eq (by omega : 56 + (oCap - 56) = oCap) (by omega)] at h3
          fperm h3
        rcases hqF with hqC | hqO
        · obtain ⟨mC, _, _, _, hC, _⟩ := sep_iff.mp (by fperm hRegM : (region ctxRaw cCap ⋆ _) m1)
          have hqInC : q ∈ mC := by
            have h0 : (region ctxRaw 40 ⋆ region (ctxRaw + 40#64) (cCap - 40)) mC := by
              rwa [region_merge_eq (by omega : 40 + (cCap - 40) = cCap) (by omega)]
            obtain ⟨_, mCs', hu', _, _, hCs'⟩ := sep_iff.mp h0
            rw [← hu', ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; right
            exact (UnivAddDeclIndWpBase.region_mem_iff hCs' q).mpr
              ((UnivAddDeclIndWpBase.region_mem_iff hCs q).mp hqC)
          have hEq := (UnivV2LoopAlignDriverLoopStepBase.dl_live_in_region_eq
            (by fperm hRegM) hCtxE hq ⟨mC, hC, hqInC⟩).1
          subst hEq
          obtain ⟨i, hi, heq⟩ := (UnivAddDeclIndWpBase.region_mem_iff hCs q).mp hqC
          have h1 := congrArg BitVec.toNat heq
          rw [BitVec.toNat_add, BitVec.toNat_add, show (40#64 : BitVec 64).toNat = 40 from rfl,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at h1; omega
        · obtain ⟨mO, _, _, _, hO, _⟩ := sep_iff.mp (by fperm hRegM : (region opsRaw oCap ⋆ _) m1)
          have hqInO : q ∈ mO := by
            have h0 : (region opsRaw 56 ⋆ region (opsRaw + 56#64) (oCap - 56)) mO := by
              rwa [region_merge_eq (by omega : 56 + (oCap - 56) = oCap) (by omega)]
            obtain ⟨_, mOs', hu', _, _, hOs'⟩ := sep_iff.mp h0
            rw [← hu', ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; right
            exact (UnivAddDeclIndWpBase.region_mem_iff hOs' q).mpr
              ((UnivAddDeclIndWpBase.region_mem_iff hOs q).mp hqO)
          have hEq := (UnivV2LoopAlignDriverLoopStepBase.dl_live_in_region_eq
            (by fperm hRegM) hOpsE hq ⟨mO, hO, hqInO⟩).1
          subst hEq
          obtain ⟨i, hi, heq⟩ := (UnivAddDeclIndWpBase.region_mem_iff hOs q).mp hqO
          have h1 := congrArg BitVec.toNat heq
          rw [BitVec.toNat_add, BitVec.toNat_add, show (56#64 : BitVec 64).toNat = 56 from rfl,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at h1; omega
  exact ⟨hDisjRE, hDisjRC, hDisjEC, hDisjBA, hExtEq⟩

private theorem kal_run_sync_and_pack {ro : RoState}
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {Ψ Ψ1b : CodeSpecEnv}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64} {cCap oCap : Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {rest ex hBag : Bag} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {le errSlot : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {m0 : Mem 64}
    (hc40 : 40 ≤ cCap) (hcFit : ctxRaw.toNat + cCap < 2 ^ 64)
    (ho56 : 56 ≤ oCap) (hoFit : opsRaw.toNat + oCap < 2 ^ 64)
    (hRun :
      let HookInv := kfMvBlkHookInv ro rt blk pCb pExec nbTbl pins np rsl ev csH ctxRaw opsRaw
        cCap oCap pes mvM rawOuter F_outer
      let F_out : Mem 64 → Prop :=
        region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H ext ex hBag ed td le errSlot m0)
    {P : Post []}
    (hK : ∀ (H1 : LkHeapMap) (lkenv : LkEnv) (rawBase A_co : AllocMap) (mSl m1 : Mem 64),
      let F_outer' : Mem 64 → Prop := F_outer ⋆ Eq mSl
      let F_ops : Mem 64 → Prop :=
        cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
        cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
        cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆
        region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
      let extInv := SfV2KissatSoundExtInv ro rt 0#64 (blk + 400#64) pCb (blk + 608#64) blk
        (blk + 216#64) (blk + 248#64) (blk + 296#64) (blk + 448#64) (blk + 504#64) pins np nbTbl
        (blk + 624#64) rsl ev csH pExec bagEmpty pes mvM
        (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes)
        rawOuter F_outer' 0#32
      let HookInv := kfMvBlkHookInv ro rt blk pCb pExec nbTbl pins np rsl ev csH ctxRaw opsRaw
        cCap oCap pes mvM rawOuter F_outer
      let F_out : Mem 64 → Prop :=
        region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H1 →
      (∃ R, (cell64 ctxRaw stRaw ⋆ R) m1) →
      (∃ R, (cell64 (envRaw + 40#64) ed.ver ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed.ver) ⋆ R) m1) →
      (∃ H_sub, v2DrvAdCtxPreInv rt envRaw ed.ver stRaw ctxRaw (blk + 400#64) 64#64 128#64
        (opsRaw + 48#64) le 0#32 errSlot lkenv (bagAdd ed.bag rest) H1 (dl_envPin ed envRaw)
        rawBase extInv (lkHeapMaskTwoZone H_sub) bagEmpty A_co F_ops m1 ∧
        (∀ p e, LiveExprIn H1 p e → HeapReach H1 (fun q => 0 < rest q) p →
          LiveExprIn (lkHeapMaskTwoZone H_sub) p e ∧
          UnivTcTotalTermBase.RcReachMs (bagAdd ed.bag rest) bagEmpty (lkHeapMaskTwoZone H_sub) p) ∧
        (∀ p lp, LiveLpsIn H1 p lp → HeapReach H1 (fun q => 0 < rest q) p →
          LiveLpsIn (lkHeapMaskTwoZone H_sub) p lp ∧
          HeapReach (lkHeapMaskTwoZone H_sub) (rcSupp (bagAdd ed.bag rest)) p) ∧
        (∀ (R_ad' : Bag) (errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
          v2DrvAdCtxPreInv rt envRaw ed.ver stRaw ctxRaw (blk + 400#64) 64#64 128#64
            (opsRaw + 48#64) le 0#32 errOut lkenv (bagAdd ed.bag rest) H1 (dl_envPin ed envRaw)
            rawBase extInv H' R_ad' A_co F_ops m' →
          ∃ (H_real' : LkHeapMap) (ext' : AllocMap) (ex' hB' : Bag)
              (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData),
            ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
            ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) ∧
            LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H_real' ∧
            (∀ p e, LiveExprIn H' p e → LiveExprIn H_real' p e) ∧
            v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
              HookInv (bagAdd R_ad' rest) F_out H_real' ext' ex' hB' ed' td' le errOut m')) →
      P () m1) :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    (extendFnEnv ro Ψ
        (foldFnEnv ro Ψ (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b)
          [lk_sf_v2_tc_err_to_ad_err])
        lk_sf_v2_sync_ctx_env)
      "lk_sf_v2_sync_ctx_env" [i64, i64] [] (stRaw, envRaw, ()) m0 P (fun _ _ _ _ => False) := by
  intro Γ1b
  let Γ2 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b
  have h1step : minFloor + stepCost ≤ maxB := by
    have h1 : 1 ≤ tcMemSafeDagConst 0 * 129 := by unfold tcMemSafeDagConst; omega
    have := Nat.mul_le_mul_right stepCost h1; omega
  have hClr1 : (foldFnEnv ro Ψ Γ2 [lk_sf_v2_tc_err_to_ad_err]).Has
      "lk_tc_state_clear_caches" v2TcClearCachesSpec := by
    intro xs m Q X hs; rw [foldFnEnv_eq_of_not_mem (by decide)]
    dsimp only [Γ2, extendSemEnv]; rw [ite_eq_left (by decide)]
    exact sfL2_has_tc_state_clear_caches_v2 api (kal_sfCanonΓL1_le_Γ1b ro Ψ1b) hnd h1step
      xs m Q _ hs
  have hClrM : SpecMono v2TcClearCachesSpec := by
    rintro ⟨st, ⟨⟩⟩ m Q1 Q2 _ _ ⟨rt0, pl0, ev0, H0, ext0, R0, td0, F0, h1, h2, h3, h4, h5⟩ hi
    exact ⟨rt0, pl0, ev0, H0, ext0, R0, td0, F0, h1, h2, h3, h4,
      fun H' td' m' a b c d e f g => hi _ _ (h5 H' td' m' a b c d e f g)⟩
  dsimp only [extendFnEnv, lk_sf_v2_sync_ctx_env]; rw [ite_eq_left rfl]
  refine ⟨rfl, rfl, func_wp_to_wpRoInd (lk_sf_v2_sync_ctx_env_wp _ hClrM hClr1 _ m0 P _ ?_)⟩
  rcases hRun with ⟨hrtNe, hctxNe, hopsNe, hops48, hEnv, hTc, hInv, mH,
    ⟨⟨hBlkNe, h216, h248, h296, h400, h448, h504, h608, h624, hPinsNe, hNp1, hNpLe, hPesL,
      hTblNe, hFrO, hROext, hNoMd, hCl, hDen, hCsD,
      mvEnv, mvTc, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
      nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, rfl, hExtH, hMvTc, hmH⟩, hCtxE, hOpsE⟩,
    hSp, hm⟩
  -- Helper: given synced `(H1, td1, m1)` with `td1.envVer = lkTcEnvVerTag envRaw ed.ver`, pack!
  have hDoPack : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData) (m1 : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H1 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd mvTc.bag
        (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes))))
        H H1 →
      v2TcCacheBufs td1 = v2TcCacheBufs td → td1.envVer = lkTcEnvVerTag envRaw ed.ver →
      v2AlignTcInv (H1, ext) stRaw envRaw td1 →
      v2HeapInv H1 (bagAdd ex (bagAdd ed.bag (bagAdd td1.bag
        (bagAdd (bagAdd mvTc.bag (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes)) rest)))) →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        td1.mem (H1, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H1, ext) envRaw ⋆ Eq mH ⋆
        lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
        (region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56))) m1 →
      P () m1 := by
    intro H1 td1 m1 hleER hleMvAll hBufEq1 hVer1 hTc1 hInv1 hm1
    have hleEd : LkHeapLeOn (HeapReach H (rcSupp ed.bag)) H H1 :=
      hleER.anti (fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
    have hEnv1 : v2AlignEnvInv (H1, ext) envRaw ed := v2AlignEnvInv_mono hEnv hInv1.1.1 hleEd
    have hleMv : LkHeapLeOn (HeapReach H (rcSupp mvTc.bag)) H H1 :=
      hleMvAll.anti (fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
    have hleRts : LkHeapLeOn (HeapReach H (rcSupp (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes)))
        H H1 :=
      hleMvAll.anti (fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
    have hMvTc1 : v2AlignTcInv (H1, ext) blk mvEnv mvTc :=
      ⟨sfSafeTcInv_preserve (KeepRaw := fun _ => True) hMvTc.1
        (lkDecodePreservesOn_of_heapLeOn hleMv fun _ _ _ h => h), hMvTc.2⟩
    have hCl1 : LkMpzAllocClosedOn H1 (rcSupp (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes)) :=
      lkMpzAllocClosedOn_mono hleRts hCl
    have hDenMono : ∀ q v, 0 < sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes q →
        lkDecodeModel.den (H, AllocMap.empty) q v → lkDecodeModel.den (H1, AllocMap.empty) q v :=
      fun q v hq hd => lkDecodeDenNz_mono_on hleRts (heapClosed_reach H _) (TwoZoneReach.root hq) hd
    have hDen1 := modeVBlobDen_preserve_of_den hDen hDenMono (fun _ hx => hx)
    have hCsD1 : csH ≠ 0#64 → ∃ shE : LkExpr,
        lkDecodeModel.den (H1, AllocMap.empty) csH (.expr shE) := fun hne =>
      let ⟨shE, hsh⟩ := hCsD hne
      ⟨shE, hDenMono csH (.expr shE) (by
        unfold sfModeVRootsBag bagOfOpt bagAdd bagSingle; rw [ite_eq_right hne]; simp; omega) hsh⟩
    obtain ⟨mEd, mRemEd, huEd, hdEd, hmEd, hmRemEd⟩ := sep_iff.mp (by fperm hm1 :
      (ed.mem (H1, ext) envRaw ⋆ _) m1)
    obtain ⟨lkenv, mEnv, mSl, huES, hdES, hmEnv, hPin0, hmSl, hRecAr, hEnvIn, hEsIn⟩ :=
      dl_ed_split_pin (rest := rest) hInv1.1.1 hEnv1 hmEd
    let rawBase : AllocMap := fun q =>
      if q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) then ext q else none
    let A_co : AllocMap := fun q => if q = ctxRaw ∨ q = opsRaw then ext q else none
    have hAcoSpec : ∀ q c, A_co q = some c → (q = ctxRaw ∧ c = cCap) ∨ (q = opsRaw ∧ c = oCap) := by
      intro q c hq; dsimp only [A_co] at hq; split at hq
      · rename_i hc; rcases hc with rfl | rfl
        · dsimp only at hCtxE; rw [hCtxE] at hq; exact Or.inl ⟨rfl, (Option.some.inj hq).symm⟩
        · dsimp only at hOpsE; rw [hOpsE] at hq; exact Or.inr ⟨rfl, (Option.some.inj hq).symm⟩
      · cases hq
    have hmUnp : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        td1.mem (H1, ext) stRaw rt 0#64 envRaw ⋆
        mvTc.mem (H1, ext) blk rt 0#64 mvEnv ⋆ Eq mEnv ⋆
        lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
        lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
        lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
          0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
        lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
          0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
        SfNativeBinTableExactMem ro [bvSolveVerifiedBin] nbTbl ⋆
        array64 (blk + 624#64) [csH] ⋆ univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mSl ⋆
        lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
        region (ctxRaw + 40#64) (cCap - 40) ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
        region (opsRaw + 56#64) (oCap - 56)) m1 := by
      have h1 := sep_iff.mpr ⟨mEd, mRemEd, huEd, hdEd,
        sep_iff.mpr ⟨mEnv, mSl, huES, hdES, rfl, rfl⟩, hmRemEd⟩
      have h2 := sep_mono (P := Eq mH) (fun _ he => he ▸ hmH) (by fperm h1)
      have h3 := sep_mono (P := mvTc.mem (H, ext) blk rt 0#64 mvEnv)
        (P' := mvTc.mem (H1, ext) blk rt 0#64 mvEnv)
        (fun _ hM => UnivV2SimpleIndSafePos.v2_pos_tc_mem_mono hM) (by fperm h2)
      fperm h3
    obtain ⟨mTd, mR0, hu0, hd0, hmTd, hmR0⟩ := sep_iff.mp (by fperm hmUnp :
      (td1.mem (H1, ext) stRaw rt 0#64 envRaw ⋆ _) m1)
    obtain ⟨mMv, mR1, hu1, hd1, hmMv, hmR1⟩ := sep_iff.mp (by fperm hmR0 :
      (mvTc.mem (H1, ext) blk rt 0#64 mvEnv ⋆ _) mR0)
    obtain ⟨mCtxOps, mR2, hu2, hd2, hmCtxOpsRaw, hmR2⟩ := sep_iff.mp (by fperm hmR1 :
      ((lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
        region (ctxRaw + 40#64) (cCap - 40) ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
        region (opsRaw + 56#64) (oCap - 56)) ⋆ _) mR1)
    obtain ⟨hAFco, hFrAco⟩ := kal_allocFramed_ctxOps hc40 hcFit ho56 hoFit hAcoSpec hmCtxOpsRaw
    let F_ops : Mem 64 → Prop :=
      cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
      cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
      cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆
      region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
    obtain ⟨mOps, mCO1, huOps, hdOps, hmOps, hmCO1⟩ := sep_iff.mp (by
      unfold lkAddDeclTcOpsMem at hmCtxOpsRaw; fperm hmCtxOpsRaw : (F_ops ⋆ _) mCtxOps)
    have hmCtxOps : (sfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆ Eq mOps ⋆
        (if opsRaw + 48#64 = 0#64 then emp
         else cell (t := i32) (opsRaw + 48#64) errSlot)) mCtxOps := by
      rw [ite_eq_right hops48]
      have h0 := sep_iff.mpr ⟨mOps, mCO1, huOps, hdOps, rfl, hmCO1⟩
      unfold lkSfCtxMem at h0; unfold sfCtxMem; fperm h0
    obtain ⟨hCsWf, hBufEq, hRcCs, hmTdCs⟩ := sfSafeTcInv_to_sfTcCaches hTc1.1 hmTd
    obtain ⟨hMvCsWf, hMvBufEq, hMvRcCs, hmMvCs⟩ := sfSafeTcInv_to_sfTcCaches hMvTc1.1 hmMv
    let cs := lkDecodeTcToSfCaches td1
    let R_pin := bagAdd td1.s0.bag td1.s1.bag
    let tcCs := lkDecodeTcToSfCaches mvTc
    let R_pinMv := bagAdd mvTc.s0.bag mvTc.s1.bag
    let mvRoots := sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes
    let R_ext : BitVec 64 → Nat := bagAdd ex
      (bagAdd (fun p => rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pinMv p + rcUnit mvTc.ngPfx p)
        mvRoots)
    let R_loc : BitVec 64 → Nat := fun p =>
      (rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit td1.ngPfx p) + R_ext p
    let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull (bagAdd ed.bag rest) bagEmpty p
    have hInvTot : v2HeapInv H1 R_tot := by
      have h2 := v2HeapInv_add_scalar (s := 1#64)
        (v2HeapInv_add_scalar (s := 1#64) hInv1 (Or.inr (by decide))) (Or.inr (by decide))
      refine v2HeapInv_weaken (fun p => ?_) h2
      have h1 := hRcCs p; have h2p := hMvRcCs p
      dsimp only [R_tot, R_loc, R_ext, cs, R_pin, tcCs, R_pinMv, mvRoots,
        bagAdd, rcAdd1, rcUnit, rcFull, bagEmpty] at h1 h2p ⊢
      by_cases hp1 : p = 1#64
      · subst hp1; simp only [↓reduceIte] at h1 h2p ⊢; omega
      · simp only [hp1, ↓reduceIte] at h1 h2p ⊢; omega
    have hClAll : LkMpzAllocClosedOn H1 (rcSupp mvRoots) := hCl1
    let H_sub := lkHeapReachPart H1 (rcSupp R_tot)
    have hSub := v2HeapInv_strictSub hInvTot
    let A_ext := allocMapUnion tcCs.bufLive rawOuter
    obtain ⟨hDisjRE, hDisjRC, hDisjEC, hDisjBA, hExtEq⟩ :=
      kal_pack_disj_extEq hc40 hcFit ho56 hoFit hCtxE hOpsE hBufEq1 hTc1 hMvTc1 hFrO hROext hExtH
        hSp hEnvIn hEsIn hFrAco hmTd hmMv (by fperm hm1) (by
          have hmC0 : (Eq mCtxOps ⋆ _) mR1 := sep_iff.mpr ⟨mCtxOps, mR2, hu2, hd2, rfl, hmR2⟩
          have h0 := sep_iff.mpr ⟨mTd, mR0, hu0, hd0, hmTd,
            sep_iff.mpr ⟨mMv, mR1, hu1, hd1, hmMv, hmC0⟩⟩
          fperm h0)
    obtain ⟨pfxNm, hPfxDen⟩ := hTc1.1.2.2.1
    obtain ⟨mvPfxNm, hMvPfxDen⟩ := hMvTc1.1.2.2.1
    let MvBody := lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
      cell64 blk rt ⋆ cell64 (blk + 8#64) 0#64 ⋆ cell64 (blk + 16#64) mvEnv ⋆
      lkNameGenMem (blk + 24#64) mvTc.ngPfx mvTc.ngIdx ⋆ tcCs.mem blk ⋆
      cell64 (blk + 208#64) mvTc.envVer ⋆
      lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
      SfNativeBinTableExactMem ro [bvSolveVerifiedBin] nbTbl ⋆
      array64 (blk + 624#64) [csH] ⋆ univPinArrayMem pins pes ⋆ (F_outer ⋆ Eq mSl)
    have hm1Mid : (MvBody ⋆
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
         cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envRaw ⋆
         lkNameGenMem (stRaw + 24#64) td1.ngPfx td1.ngIdx ⋆ cs.mem stRaw ⋆
         cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed.ver) ⋆
         Eq mEnv ⋆ Eq mCtxOps)) m1 := by
      have h0 := sep_iff.mpr ⟨mTd, mR0, hu0, hd0, hVer1 ▸ hmTdCs,
        sep_iff.mpr ⟨mMv, mR1, hu1, hd1, hmMvCs,
          sep_iff.mpr ⟨mCtxOps, mR2, hu2, hd2, rfl, hmR2⟩⟩⟩
      dsimp only [MvBody]; fperm h0
    obtain ⟨mExt, mTail1, huE1, hdE1, hmExtBody, hmTail1⟩ := sep_iff.mp hm1Mid
    have hFrO' : LkExtFramed rawOuter (F_outer ⋆ Eq mSl) := fun q c hq mx hmx =>
      sep_mem_of_left hmx fun _ hF => hFrO q c hq _ hF
    have hExtInv : SfV2KissatSoundExtInv ro rt 0#64 (blk + 400#64) pCb (blk + 608#64) blk
        (blk + 216#64) (blk + 248#64) (blk + 296#64) (blk + 448#64) (blk + 504#64) pins np nbTbl
        (blk + 624#64) rsl ev csH pExec bagEmpty pes mvM mvRoots rawOuter
        (F_outer ⋆ Eq mSl) 0#32 H1 R_ext A_ext mExt :=
      ⟨hFrO', (fun _ hq => absurd hq (by simp [bagEmpty])), hClAll, hNoMd,
       ex, hits, misses, rej, mvEnv, mvTc.envVer, tcCs, R_pinMv, mvTc.ngPfx, mvTc.ngIdx, mvPfxNm,
       t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
       nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, rfl, rfl,
       h608, hBlkNe, h216, h248, h296, h448, h504, hPinsNe, hNp1, hNpLe, hPesL, hTblNe, h624,
       hMvCsWf, hMvPfxDen.2, hMvTc1.2, hDen1, hCsD1,
       (fun _ hq => hq), by dsimp only [MvBody] at hmExtBody; fperm hmExtBody⟩
    have hRawIn : ∀ q c, rawBase q = some c → q = stRaw ∨ q ∈ mEnv := fun q c hq => by
      dsimp only [rawBase] at hq; split at hq
      · rename_i hc; rcases hc with rfl | rfl | ⟨hne, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr hEnvIn
        · exact Or.inr (hEsIn hne)
      · cases hq
    have hPre1 : v2DrvAdCtxPreInv rt envRaw ed.ver stRaw ctxRaw (blk + 400#64) 64#64 128#64
        (opsRaw + 48#64) le 0#32 errSlot lkenv (bagAdd ed.bag rest) H1 (dl_envPin ed envRaw)
        rawBase _ (lkHeapMaskTwoZone H_sub) bagEmpty A_co F_ops m1 :=
      ⟨hctxNe, hTc1.1.1, hrtNe, hEnv1.1.1, hRecAr,
       mCtxOps, mOps, mExt, mEnv, H_sub, H1, cs, R_pin, R_ext, A_ext,
       td1.ngPfx, td1.ngIdx, pfxNm, rfl, LkHeapLeOn.refl _ H1, hmCtxOps, hmOps, hAFco, hFrAco,
       hExtInv, hmEnv, hPin0, hRawIn, hSub, hDisjRE, hDisjRC, hDisjEC, hDisjBA,
       hInvTot.1.1, hInvTot.1.2.1, hInvTot.1.2.2.1, hInvTot.1.2.2.2.1, hInvTot.1.2.2.2.2.1,
       hInvTot.1.2.2.2.2.2.1, hInvTot.1.2.2.2.2.2.2.1, hInvTot.1.2.2.2.2.2.2.2,
       hCsWf, hPfxDen.2, hTc1.2,
       by rw [hExtEq]; have h0 := sep_iff.mpr ⟨mExt, mTail1, huE1, hdE1, rfl, hmTail1⟩; fperm h0⟩
    have hSubRest : ∀ q, 0 < rest q → 0 < R_tot q := fun q hq => by
      dsimp only [R_tot, rcFull, bagAdd]; omega
    have hSubLe : LkHeapLeOn (HeapReach H1 (rcSupp R_tot)) H1 H_sub :=
      fun q o hq ho => ⟨o, hSub.2.2.2 q o hq ho, rfl, rfl, rfl, rfl⟩
    have hCellsCtx : ∃ R, (cell64 ctxRaw stRaw ⋆ R) m1 := by
      unfold lkSfCtxMem at hm1; exact ⟨_, by fperm hm1⟩
    have hCellsSync : ∃ R, (cell64 (envRaw + 40#64) ed.ver ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed.ver) ⋆ R) m1 := by
      obtain ⟨_, ⟨Rv0, hRv0⟩, _⟩ := lkEnvLiveMemVerCov_to_ver hmEnv
      have h0 := sep_mono (P := Eq mEnv) (fun _ hx => hx ▸ hRv0)
        (by fperm hmTail1 : (Eq mEnv ⋆ _) mTail1)
      have h1 := sep_iff.mpr ⟨mExt, mTail1, huE1, hdE1, rfl, h0⟩
      exact ⟨_, by fperm h1⟩
    refine hK H1 lkenv rawBase A_co mSl m1 hleER hCellsCtx hCellsSync ⟨H_sub, hPre1, ?_, ?_, ?_⟩
    · intro p e he hRp
      have hRpT : HeapReach H1 (rcSupp R_tot) p :=
        UnivTcWhnfDeepWpBase.heapReach_mono_root hSubRest p hRp
      have hRpSub : HeapReach H_sub (fun q => 0 < rest q) p :=
        UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hSubLe
          (fun q hq => TwoZoneReach.root (hSubRest q hq)) p hRp
      refine ⟨liveExprIn_mask_iff.mpr (liveExprIn_mono_on hSubLe (heapClosed_reach _ _) hRpT he),
        rcReachMs_mask_iff.mpr (heapReach_mono_roots
          (fun q hq => by
            show 0 < rcFull (bagAdd ed.bag rest) bagEmpty q
            dsimp only [rcFull, bagAdd, bagEmpty]; omega)
          hRpSub)⟩
    · intro p lp hlp hRp
      have hRpT : HeapReach H1 (rcSupp R_tot) p :=
        UnivTcWhnfDeepWpBase.heapReach_mono_root hSubRest p hRp
      have hRpSub : HeapReach H_sub (fun q => 0 < rest q) p :=
        UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hSubLe
          (fun q hq => TwoZoneReach.root (hSubRest q hq)) p hRp
      refine ⟨liveLpsIn_mask_iff.mpr (liveLpsIn_mono_on hSubLe (heapClosed_reach _ _) hRpT hlp),
        UnivMpzBoundLeReach.heapReach_mask_iff.mpr (heapReach_mono_roots
          (fun q hq => by show 0 < bagAdd ed.bag rest q; dsimp only [bagAdd]; omega) hRpSub)⟩
    · intro R_ad' errOut H' m' hPre'
      exact kal_unpack_ctxPre hBlkNe h216 h248 h296 h400 h448 h504 h608 h624 hPinsNe hNp1 hNpLe
        hPesL hTblNe hctxNe hopsNe hops48 hCtxE hOpsE hFrO hNoMd hEnv1 hmEd hmSl hleER rfl rfl
        hAcoSpec R_ad' errOut H' m' hPre'
  -- Now run `lkSfSyncCtxEnvSpec` on `m0` and call `hDoPack`!
  have hmCells : ∃ Rc, (cell64 (stRaw + 16#64) envRaw ⋆ cell64 (stRaw + 208#64) td.envVer ⋆
      cell64 (envRaw + 40#64) ed.ver ⋆ Rc) m0 := by
    obtain ⟨mEd, mRem, hu, hd, hmEd, hmRem⟩ :=
      sep_iff.mp (by fperm hm : (ed.mem (H, ext) envRaw ⋆ _) m0)
    have hV : ∃ Rv, (cell64 (envRaw + 40#64) ed.ver ⋆ Rv) mEd := by
      unfold LkDecodeEnvData.mem at hmEd; by_cases hes : ed.es = 0#64
      · rw [ite_eq_left hes] at hmEd; unfold lkEnvFullMem at hmEd; exact ⟨_, by fperm hmEd.2.2⟩
      · rw [ite_eq_right hes, (hEnv.1.2.2 hes).2.2.2.2.2.1] at hmEd
        unfold lkEnvFullMem at hmEd; exact ⟨_, by fperm hmEd.2.2⟩
    obtain ⟨Rv, hRv⟩ := hV
    have h1 := sep_iff.mpr ⟨mEd, mRem, hu, hd, hRv, hmRem⟩
    unfold LkDecodeTcStateData.mem at h1; exact ⟨_, by fperm h1⟩
  obtain ⟨Rc0, hmCells0⟩ := hmCells
  dsimp only [lkSfSyncCtxEnvSpec]
  refine ⟨envRaw, td.envVer, ed.ver, Rc0, by rw [ite_eq_right hEnv.1.1]; exact hmCells0, ?_⟩
  simp only [hEnv.1.1, ↓reduceIte, ne_eq, not_true_eq_false, lkSfMixEnvVer]
  have hTagEq : lkTcEnvVerTag envRaw ed.ver = ed.ver ^^^ envRaw * 0x9E3779B97F4A7C15#64 := by
    unfold lkTcEnvVerTag; rw [ite_eq_right hEnv.1.1]
  by_cases hSync : td.envVer = lkTcEnvVerTag envRaw ed.ver
  · rw [ite_eq_right (Classical.not_not.mpr (hSync.trans hTagEq))]
    exact hDoPack H td m0 (LkHeapLeOn.refl _ H) (LkHeapLeOn.refl _ H) rfl hSync hTc hInv
      (by fperm hm)
  · rw [ite_eq_left (fun h => hSync (h.trans hTagEq.symm))]
    let Rkeep := bagAdd ex (bagAdd ed.bag (bagAdd (bagAdd mvTc.bag
      (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes)) rest))
    let Ftail := ed.mem (H, ext) envRaw ⋆ Eq mH ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
      (region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56))
    have hFrExt : LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ Ftail) := by
      intro q c hq mx hmx
      rcases hSp q c hq with rfl | rfl | ⟨hne, rfl⟩ | hT | hH | rfl | rfl | hOut
      · exact sep_mem_of_left hmx fun _ h => dl_tc_mem_base h
      · exact sep_mem_of_left (by dsimp only [Ftail] at hmx; fperm hmx : (ed.mem (H, ext) q ⋆ _) mx)
          fun _ h => UnivV2LoopAlignDriverLoopStepBase.dl_env_mem_base h
      · exact sep_mem_of_left
          (by dsimp only [Ftail] at hmx; fperm hmx : (ed.mem (H, ext) envRaw ⋆ _) mx)
          fun _ h => UnivV2GrandFusionAlignBase.gfa_env_es_mem hne h
      · exact sep_mem_of_left hmx fun _ h => dl_tc_cacheBufs_mem hTc.1 hT h
      · exact sep_mem_of_left (by dsimp only [Ftail] at hmx; fperm hmx : (Eq mH ⋆ _) mx)
          fun _ he => he ▸ hH
      · exact sep_mem_of_left (by dsimp only [Ftail] at hmx; unfold lkSfCtxMem at hmx; fperm hmx :
          (cell64 q stRaw ⋆ _) mx) fun _ hc => dl_cell64_base hc
      · exact sep_mem_of_left
          (by dsimp only [Ftail] at hmx; unfold lkAddDeclTcOpsMem at hmx; fperm hmx :
          (cell64 q pChk ⋆ _) mx) fun _ hc => dl_cell64_base hc
      · exact sep_mem_of_left (by dsimp only [Ftail] at hmx; fperm hmx :
          ((region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) ⋆ _) mx) hOut
    refine ⟨rt, 0#64, envRaw, H, ext, Rkeep, td, Ftail, hTc.1,
      v2HeapInv_weaken (fun q => by dsimp only [Rkeep, bagAdd]; omega) hInv, hFrExt,
      by dsimp only [Ftail]; fperm hm, ?_⟩
    intro H1 td1 m1 hle1 _ hBufEq1 hNgEq1 _ ⟨hTc1, hInv1, _⟩ hm1
    unfold LkDecodeTcStateData.mem at hm1
    refine ⟨td1.envVer, _, by fperm hm1, fun m2 hm2 => ?_⟩
    let td2 : LkDecodeTcStateData := { td1 with envVer := lkTcEnvVerTag envRaw ed.ver }
    have hleER : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H1 :=
      hle1.anti (fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
    have hleMv : LkHeapLeOn (HeapReach H (rcSupp (bagAdd mvTc.bag
        (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes)))) H H1 :=
      hle1.anti (fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
    refine hDoPack H1 td2 m2 hleER hleMv hBufEq1 rfl
      ⟨hTc1, by dsimp only [td2]; rw [hNgEq1]; exact hTc.2⟩
      (v2HeapInv_weaken (fun q => by
        dsimp only [td2, LkDecodeTcStateData.bag, Rkeep, bagAdd]; omega) hInv1) ?_
    have h0 : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        td2.mem (H1, ext) stRaw rt 0#64 envRaw ⋆ Ftail) m2 := by
      rw [← hTagEq] at hm2; unfold LkDecodeTcStateData.mem; dsimp only [td2]; fperm hm2
    dsimp only [Ftail] at h0
    have h1 := sep_mono (P := ed.mem (H, ext) envRaw) (P' := ed.mem (H1, ext) envRaw)
      (fun _ h => UnivV2SimpleIndSafePos.v2_pos_env_mem_mono h) (by fperm h0)
    fperm h1

/-! ## 2. All-4 Exact-Pin Mode-V Kissat Adapters on `v2AdAlignRunMem` (`kfSafe_ad4_align_pin`) -/

public section

/-- **All-4 Exact-Pin Mode-V Kissat Adapters on `v2AdAlignRunMem` (`kfSafe_ad4_align_pin`):**
discharges ALL `4` real compiled LIVE Mode-V Kissat V2 TC adapters over `v2AdAlignRunMem` with
`kfMvBlkHookInv` (matching `SfV2KissatSoundExtInv`), preserving exact `ed' = { ed with qi := qi',
upGen := upGen' }` and unmasked `LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H'`! -/
theorem kfSafe_ad4_align_pin
    {semL2 semL2P : Env → Env} {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat}
    {semAt semAtP : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_in Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b)) (hΨM : ∀ p a b, SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64} {cCap oCap : Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hCb0 : pCb ≠ 0#64) (hc40 : 40 ≤ cCap) (hcFit : ctxRaw.toNat + cCap < 2 ^ 64)
    (ho56 : 56 ≤ oCap) (hoFit : opsRaw.toNat + oCap < 2 ^ 64)
    (hCbBind : ∀ xs m Q X,
      sfV2AccelCbEnv ro Ψ_in (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0) :
    let HookInv := kfMvBlkHookInv ro rt blk pCb pExec nbTbl pins np rsl ev csH ctxRaw opsRaw
      cCap oCap pes mvM rawOuter F_outer
    let F_out : Mem 64 → Prop :=
      region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
    (∀ {restA : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA e eV → HeapReach HA (fun q => 0 < restA q) e →
      LiveLpsIn HA lp lpsV → HeapReach HA (fun q => 0 < restA q) lp →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' → QA (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False)) ∧
    (∀ {restA : Bag} {se oe : BitVec 64} {seV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA se seV → HeapReach HA (fun q => 0 < restA q) se →
      (oe = 0#64 ∨ (∃ oeV, LiveExprIn HA oe oeV) ∧ HeapReach HA (fun q => 0 < restA q) oe) →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' → QA (r, ()) m') →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, se, oe, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False)) ∧
    (∀ {restA : Bag} {ty : BitVec 64} {tyV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i32]},
      LiveExprIn HA ty tyV → HeapReach HA (fun q => 0 < restA q) ty →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ res H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv restA F_out H' ext' ex' hB' ed' td' le errOut m' → QA (res, ()) m') →
      Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envRaw, safety, ty, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False)) ∧
    (∀ {restA : Bag} {t s : BitVec 64} {tV sV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i32]},
      LiveExprIn HA t tV → HeapReach HA (fun q => 0 < restA q) t →
      LiveExprIn HA s sV → HeapReach HA (fun q => 0 < restA q) s →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ res H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv restA F_out H' ext' ex' hB' ed' td' le errOut m' → QA (res, ()) m') →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False)) := by
  have hPinCl : ∀ (edA : LkDecodeEnvData) mA mB,
      dl_envPin edA envRaw mA → v2EnvCacheMut envRaw mA mB → dl_envPin edA envRaw mB :=
    fun edA _ _ hP hM => UnivV2LoopAlignDriverLoopStepBase.dl_envPin_closed edA envRaw _ _ hP hM
  have hRunCtx0 : ∀ {restA exA hBA edA tdA le errSlot HA extA mA},
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        (kfMvBlkHookInv ro rt blk pCb pExec nbTbl pins np rsl ev csH ctxRaw opsRaw cCap oCap
          pes mvM rawOuter F_outer) restA
        (region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56))
        HA extA exA hBA edA tdA le errSlot mA →
      ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 ∧ envRaw ≠ 0#64 ∧ ∃ R, (cell64 ctxRaw stRaw ⋆ R) mA := by
    intro restA exA hBA edA tdA le errSlot HA extA mA hR
    rcases hR with ⟨_, h2, _, _, hE, hT, _, _, _, _, hm⟩
    unfold lkSfCtxMem at hm
    exact ⟨h2, hT.1.1, hE.1.1, _, by fperm hm⟩
  have hBagEq : ∀ (r : BitVec 64) (restA : Bag),
      bagAdd (if r = 0#64 then bagEmpty else rcAdd1 bagEmpty r) restA =
        (if r = 0#64 then restA else bagAdd (bagSingle r) restA) := fun r restA => by
    funext q; by_cases hr : r = 0#64
    · rw [ite_eq_left hr, ite_eq_left hr]; simp [bagAdd, bagEmpty]
    · rw [ite_eq_right hr, ite_eq_right hr]; dsimp only [bagAdd, rcAdd1, bagEmpty, bagSingle]
      by_cases hq : q = r <;> simp [hq]
  have hBag0 : ∀ (restA : Bag), bagAdd bagEmpty restA = restA := fun restA => by
    funext q; simp [bagAdd, bagEmpty]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro restA e lp eV lpsV safety le errSlot HA extA exA hBA edA tdA mA QA he hRe hlp hRlp hRun hC
    obtain ⟨hcx, hst, hen, hC0⟩ := hRunCtx0 hRun
    refine hΨAd (Or.inl ⟨rfl, rfl⟩) (kal_ad_unsync_prefix_lift
      (f := lk_sf_v2_ad_check) (pre := [lk_sf_v2_free_tc])
      (post := [lk_sf_v2_ad_ensure_sort, lk_sf_v2_ad_is_prop, lk_sf_v2_ad_is_def_eq])
      (by rfl) (by decide) (by decide) (by rfl) hcx hst hen hC0 ?_)
    refine kal_run_sync_and_pack api hnd hB hc40 hcFit ho56 hoFit hRun
      fun H1 lkenv rawBase A_co mSl m1 hle1 hC1 hS1 ⟨H_sub, hPre1, hEx1, hLp1, hUnp⟩ =>
      ⟨hC1, ⟨edA.ver, hS1⟩, ?_⟩
    have hle1R : LkHeapLeOn (HeapReach HA (fun q => 0 < restA q)) HA H1 :=
      hle1.anti (fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega)
    obtain ⟨heS, hReS⟩ := hEx1 e eV (liveExprIn_mono_on hle1R (heapClosed_reach _ _) hRe he)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1R
        (fun _ hq => TwoZoneReach.root hq) e hRe)
    obtain ⟨hlpS, hRlpS⟩ := hLp1 lp lpsV (liveLpsIn_mono_on hle1R (heapClosed_reach _ _) hRlp hlp)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1R
        (fun _ hq => TwoZoneReach.root hq) lp hRlp)
    exact (kfSafe_ad4_ctxPre api apiP ro Ψ_in Ψ_tc Ψ1b hΨinM hΨM hΨLe hΨNb hCkM hDqM hB hBP hCb0
      hCbBind (hPinCl edA)).1 hPre1 heS hReS hlpS hRlpS fun r errOut H' m' _ hrE hPre' =>
      let ⟨H_r', ext', ex', hB', ed', td', e1, e2, e3, e4, e5, e6, hle', hL', hRun'⟩ :=
        hUnp _ errOut H' m' hPre'
      hC r H_r' ext' ex' hB' ed' td' errOut m' ⟨e1, e2, e3, e4, e5, e6⟩ hle'
        (fun hr0 => let ⟨rE, hre⟩ := hrE hr0; ⟨rE, hL' r rE hre⟩) (hBagEq r restA ▸ hRun')
  · intro restA se oe seV safety le errSlot HA extA exA hBA edA tdA mA QA hse hRse hoe hRun hC
    obtain ⟨hcx, hst, hen, hC0⟩ := hRunCtx0 hRun
    refine hΨAd (Or.inr (Or.inl ⟨rfl, rfl⟩)) (kal_ad_unsync_prefix_lift
      (f := lk_sf_v2_ad_ensure_sort) (pre := [lk_sf_v2_free_tc, lk_sf_v2_ad_check])
      (post := [lk_sf_v2_ad_is_prop, lk_sf_v2_ad_is_def_eq])
      (by rfl) (by decide) (by decide) (by rfl) hcx hst hen hC0 ?_)
    refine kal_run_sync_and_pack api hnd hB hc40 hcFit ho56 hoFit hRun
      fun H1 lkenv rawBase A_co mSl m1 hle1 hC1 hS1 ⟨H_sub, hPre1, hEx1, _, hUnp⟩ =>
      ⟨hC1, ⟨edA.ver, hS1⟩, ?_⟩
    have hle1R : LkHeapLeOn (HeapReach HA (fun q => 0 < restA q)) HA H1 :=
      hle1.anti (fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega)
    obtain ⟨hseS, hRseS⟩ := hEx1 se seV (liveExprIn_mono_on hle1R (heapClosed_reach _ _) hRse hse)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1R
        (fun _ hq => TwoZoneReach.root hq) se hRse)
    have ⟨hoeL, hRoeS⟩ : LkLiveObjAtH (lkHeapMaskTwoZone H_sub) oe ∧
        (oe = 0#64 ∨ UnivTcTotalTermBase.RcReachMs (bagAdd edA.bag restA) bagEmpty
          (lkHeapMaskTwoZone H_sub) oe) := by
      rcases hoe with rfl | ⟨⟨oeV, hoeV⟩, hRoe⟩
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · obtain ⟨hoeS, hRo⟩ :=
          hEx1 oe oeV (liveExprIn_mono_on hle1R (heapClosed_reach _ _) hRoe hoeV)
          (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1R
            (fun _ hq => TwoZoneReach.root hq) oe hRoe)
        exact ⟨UnivTcDefEqDeltaWpBase.liveExprIn_liveObjAtH hoeS, Or.inr hRo⟩
    exact (kfSafe_ad4_ctxPre api apiP ro Ψ_in Ψ_tc Ψ1b hΨinM hΨM hΨLe hΨNb hCkM hDqM hB hBP hCb0
      hCbBind (hPinCl edA)).2.1 hPre1 hseS hRseS hoeL hRoeS fun r errOut H' m' _ hrE hPre' =>
      let ⟨H_r', ext', ex', hB', ed', td', e1, e2, e3, e4, e5, e6, hle', hL', hRun'⟩ :=
        hUnp _ errOut H' m' hPre'
      hC r H_r' ext' ex' hB' ed' td' errOut m' ⟨e1, e2, e3, e4, e5, e6⟩ hle'
        (fun hr0 => let ⟨uE, hre⟩ := hrE hr0; ⟨uE, hL' r (.sort uE) hre⟩) (hBagEq r restA ▸ hRun')
  · intro restA ty tyV safety le errSlot HA extA exA hBA edA tdA mA QA hty hRty hRun hC
    obtain ⟨hcx, hst, hen, hC0⟩ := hRunCtx0 hRun
    refine hΨAd (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (kal_ad_unsync_prefix_lift
      (f := lk_sf_v2_ad_is_prop)
      (pre := [lk_sf_v2_free_tc, lk_sf_v2_ad_check, lk_sf_v2_ad_ensure_sort])
      (post := [lk_sf_v2_ad_is_def_eq])
      (by rfl) (by decide) (by decide) (by rfl) hcx hst hen hC0 ?_)
    refine kal_run_sync_and_pack api hnd hB hc40 hcFit ho56 hoFit hRun
      fun H1 lkenv rawBase A_co mSl m1 hle1 hC1 hS1 ⟨H_sub, hPre1, hEx1, _, hUnp⟩ =>
      ⟨hC1, ⟨edA.ver, hS1⟩, ?_⟩
    have hle1R : LkHeapLeOn (HeapReach HA (fun q => 0 < restA q)) HA H1 :=
      hle1.anti (fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega)
    obtain ⟨htyS, hRtyS⟩ := hEx1 ty tyV (liveExprIn_mono_on hle1R (heapClosed_reach _ _) hRty hty)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1R
        (fun _ hq => TwoZoneReach.root hq) ty hRty)
    exact (kfSafe_ad4_ctxPre api apiP ro Ψ_in Ψ_tc Ψ1b hΨinM hΨM hΨLe hΨNb hCkM hDqM hB hBP hCb0
      hCbBind (hPinCl edA)).2.2.1 hPre1 htyS hRtyS fun res errOut H' m' _ _ hPre' =>
      let ⟨H_r', ext', ex', hB', ed', td', e1, e2, e3, e4, e5, e6, hle', _, hRun'⟩ :=
        hUnp bagEmpty errOut H' m' hPre'
      hC res H_r' ext' ex' hB' ed' td' errOut m' ⟨e1, e2, e3, e4, e5, e6⟩ hle' (hBag0 restA ▸ hRun')
  · intro restA t s tV sV safety le errSlot HA extA exA hBA edA tdA mA QA ht hRt hs hRs hRun hC
    obtain ⟨hcx, hst, hen, hC0⟩ := hRunCtx0 hRun
    refine hΨAd (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) (kal_ad_unsync_prefix_lift
      (f := lk_sf_v2_ad_is_def_eq)
      (pre := [lk_sf_v2_free_tc, lk_sf_v2_ad_check, lk_sf_v2_ad_ensure_sort, lk_sf_v2_ad_is_prop])
      (post := []) (by rfl) (by decide) (by decide) (by rfl) hcx hst hen hC0 ?_)
    refine kal_run_sync_and_pack api hnd hB hc40 hcFit ho56 hoFit hRun
      fun H1 lkenv rawBase A_co mSl m1 hle1 hC1 hS1 ⟨H_sub, hPre1, hEx1, _, hUnp⟩ =>
      ⟨hC1, ⟨edA.ver, hS1⟩, ?_⟩
    have hle1R : LkHeapLeOn (HeapReach HA (fun q => 0 < restA q)) HA H1 :=
      hle1.anti (fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega)
    obtain ⟨htS, hRtS⟩ := hEx1 t tV (liveExprIn_mono_on hle1R (heapClosed_reach _ _) hRt ht)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1R
        (fun _ hq => TwoZoneReach.root hq) t hRt)
    obtain ⟨hsS, hRsS⟩ := hEx1 s sV (liveExprIn_mono_on hle1R (heapClosed_reach _ _) hRs hs)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1R
        (fun _ hq => TwoZoneReach.root hq) s hRs)
    exact (kfSafe_ad4_ctxPre api apiP ro Ψ_in Ψ_tc Ψ1b hΨinM hΨM hΨLe hΨNb hCkM hDqM hB hBP hCb0
      hCbBind (hPinCl edA)).2.2.2 hPre1 htS hRtS hsS hRsS fun res errOut H' m' _ _ hPre' =>
      let ⟨H_r', ext', ex', hB', ed', td', e1, e2, e3, e4, e5, e6, hle', _, hRun'⟩ :=
        hUnp bagEmpty errOut H' m' hPre'
      hC res H_r' ext' ex' hB' ed' td' errOut m' ⟨e1, e2, e3, e4, e5, e6⟩ hle' (hBag0 restA ▸ hRun')

end

#assert_std3 kfSafe_ad4_align_pin

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatDeclHooksAlign
