/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopInvAlignKissatAd4
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneMemSafe
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Loop Invariant Alignment — Piece 2a: Stale-`td.envVer` Unsync Adapters (Plain & Mode-V Kissat)
(`SingleFile/UnivV2LoopAlignPostLeavesUnsync`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Between declarations in the outer driver loop, adding a declaration increments `envVer` on
`envRaw`, so at the start of the NEXT declaration `tc_st.envVer` may differ from
`lkTcEnvVerTag envRaw envVer` (handled inside `lk_sf_v2_alloc_tc` via `lk_sf_v2_sync_ctx_env` +
`lk_tc_state_clear_caches`).

1. **Generic Unsync Prefix Lifters (private `sfV2SyncCtxEnv_synced_inv`,
   `sfV2AllocTc_unsync_lift`, and `sfV2Ad_unsync_prefix_lift`):**
   lifts ANY synced `sfV2AdTcEnv ro Ψ semL2 Γ1b` adapter call back to an arbitrary unsynced
   `td.envVer` state by running `lk_sf_v2_sync_ctx_env` on `m0` and inverting the deterministic
   read-only synced prefix at `m1`!
2. **Mode-V Kissat Unsync Capstone (`v2AdMvKissatRunMemUnsync`,
   `v2AdMvKissat_4adapters_Γ1b_unsync`):**
   wraps `UnivV2LoopInvAlignKissatAd4.v2AdMvKissat_4adapters_Γ1b_uncond` to accept arbitrary outer
   `td.envVer` (`v2AlignTcInv`) directly with **ZERO `hΓ1b`, ZERO `hCacheWfBridge`, ZERO `hJitExec`,
   ZERO `hCbMiss`, ZERO `hNb5Safe`, ZERO `td.envVer = ...`**!
3. **Plain Unsync Capstone (`v2AdPlainAlignRunMem`, `v2AdPlain_4adapters_Γ1b_unsync`):**
   clean `v2AlignEnvInv` + `v2AlignTcInv` + `LkMpzAllocClosedOn`-preserving wrapper around
   `UnivV2CapstoneMemSafe.v2AdPlain_4adapters_Γ1b_uncond` (which already accepts arbitrary outer
   `td.envVer`!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesUnsync

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec (LkEnv lkCinfoCValFieldSpec)
open Env.AddDeclProofs (lkAddDeclTcOpsMem)
open Env.Std3CleanCacheWp (lkEnvConstProofFastpathSpec)
open TypeChecker.State TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.EngineProofs (lkTcInitSpec)
open TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Accel.Hook.Spec
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon FullWpL2Api FullWpL3Plain
open NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase (lkDecodeModel)
open UnivArenaDriverWpModeV (lkSfVerifyEnvPinnedRealSpec)
open UnivArenaTotalSafetyWpBase
open UnivArenaTotalSafetyWpLoop (SfModeVRootsIn)
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec)
open UnivTcCicEnvWpCtors
  (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec)
open UnivTcCicUnifiedWpBase (lkEnvLiveMemVerCov lkEnvLiveMemVerCov_to_ver
  lkEnvLiveMemVerCov_mono_on)
open UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull heapReach_mono_root heapReach_of_heapLeOn)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivMpzBoundLeReach (lkHeapMaskTwoZone heapReach_mask_iff)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivV2AccelTcSafeBase (lkSfV2AccelCtxMem)
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv lkSfV2AdTc_fns)
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo3 UnivV2AccelTcPlugStd3
open UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckDisj5)
open UnivSafeSnapTcTotalBase (lkDecodeTcToSfCaches sfSafeTcInv_to_sfTcCaches)
open UnivArenaTotalSafetyWpLoop (modeVBlobDen_preserve_of_den)
open UnivDecodeBridgeWpBase (lkDecodeDenNz_mono_on)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken)
open UnivV2SimpleIndSafeSpecs (v2TcCacheBufs v2TcClearCachesSpec)
open UnivV2SimpleIndSafeBase (lk_sf_v2_sync_ctx_env_wp)
open UnivV2CacheDriverPlug (v2AdPlainRunMem sfL2_has_tc_state_clear_caches_v2)
open UnivV2CapstoneMemSafe (v2AdPlain_4adapters_Γ1b_uncond)
open UnivV2LoopInvAlignState
open UnivV2LoopInvAlignKissatAd4
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LoopAlignPostLeavesUnsync leaked arch imports: {arch.toList}"

/-! ## 1. Deterministic Synced-Prefix Inversion & Generic Unsync Adapter Lifters -/

private theorem un_load64_ro {ro : RoState} {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a v ⋆ R) m) : loadVal (roLoadMem ro.mem m) i64 a = some v :=
  loadVal_roLoadMem_of_mem (loadVal_cell (t := i64) (by decide) h)

private theorem un_cell64_eq_of_ro {ro : RoState} {a v v' : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (cell64 a v ⋆ R) m) (hl : loadVal (roLoadMem ro.mem m) i64 a = some v') :
    v' = v := by
  have h0 := un_load64_ro (ro := ro) h
  rw [h0] at hl; exact Option.some.inj hl.symm

private theorem un_sfCanonΓL1_le_Γ1b (ro : RoState) (Ψ1b : CodeSpecEnv) :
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

/-- Deterministic read-only inversion of `lk_sf_v2_sync_ctx_env` at a synced memory state `m1`:
when `env ≠ 0`, `*(env + 40) = envVer`, `*(st + 16) = env`, and `*(st + 208) = lkTcEnvVerTag env
envVer`, `lk_sf_v2_sync_ctx_env` returns immediately at `m1` without modifying memory or calling
`lk_tc_state_clear_caches`, so its `Func.wpRoInd` implies `P () m1` directly! -/
private theorem sfV2SyncCtxEnv_synced_inv {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {st env envVer : BitVec 64} {R : Mem 64 → Prop} {m1 : Mem 64} {P : Post []} {X : XPost}
    (henv : env ≠ 0#64)
    (hm : (cell64 (env + 40#64) envVer ⋆ cell64 (st + 16#64) env ⋆
      cell64 (st + 208#64) (lkTcEnvVerTag env envVer) ⋆ R) m1)
    (hwp : Func.wpRoInd ro Γ Ψ lk_sf_v2_sync_ctx_env.body (st, env, ()) m1 P X) : P () m1 := by
  have hlEnv : loadVal (roLoadMem ro.mem m1) i64 (env + 40#64) = some envVer :=
    un_load64_ro (by fperm hm)
  have hlStE : loadVal (roLoadMem ro.mem m1) i64 (st + 16#64) = some env :=
    un_load64_ro (by fperm hm)
  have hlStV : loadVal (roLoadMem ro.mem m1) i64 (st + 208#64) =
      some (lkTcEnvVerTag env envVer) := un_load64_ro (by fperm hm)
  dsimp [lk_sf_v2_sync_ctx_env, Func.wpRoInd, lk_sf_v2_sync_ctx_env_body] at hwp
  -- Unfold deterministic straight-line path on synced `m1` using identity join predicates.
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

/-- Generic unsync lifter for `lk_sf_v2_alloc_tc`: runs `lk_sf_v2_sync_ctx_env` from unsynced
`m0` (landing in a synced state `m1`), then inverts the synced prefix of `lk_sf_v2_alloc_tc` at
`m1` to transfer `Γ_pre3 "lk_sf_v2_alloc_tc" ... m1 Q False` back to `m0`! -/
private theorem sfV2AllocTc_unsync_lift {ro : RoState} {Ψ : CodeSpecEnv} {Γ_pre1 : Env}
    {ctx env st : BitVec 64} {safety : BitVec 32} {m0 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hctx : ctx ≠ 0#64) (hst : st ≠ 0#64) (henv : env ≠ 0#64)
    (hm0Ctx : ∃ R, (cell64 ctx st ⋆ R) m0)
    (hSync0 : (extendFnEnv ro Ψ Γ_pre1 lk_sf_v2_sync_ctx_env)
      "lk_sf_v2_sync_ctx_env" [i64, i64] [] (st, env, ()) m0
      (fun () m1 =>
        (∃ R, (cell64 ctx st ⋆ R) m1) ∧
        (∃ envVer R, (cell64 (env + 40#64) envVer ⋆ cell64 (st + 16#64) env ⋆
          cell64 (st + 208#64) (lkTcEnvVerTag env envVer) ⋆ R) m1) ∧
        (extendFnEnv ro Ψ (extendFnEnv ro Ψ Γ_pre1 lk_sf_v2_sync_ctx_env) lk_sf_v2_alloc_tc)
          "lk_sf_v2_alloc_tc" [i64, i64, i64, i32] [i64]
          (ctx, env, 0#64, safety, ()) m1 Q (fun _ _ _ _ => False))
      (fun _ _ _ _ => False)) :
    (extendFnEnv ro Ψ (extendFnEnv ro Ψ Γ_pre1 lk_sf_v2_sync_ctx_env) lk_sf_v2_alloc_tc)
      "lk_sf_v2_alloc_tc" [i64, i64, i64, i32] [i64]
      (ctx, env, 0#64, safety, ()) m0 Q X := by
  let Γs := extendFnEnv ro Ψ Γ_pre1 lk_sf_v2_sync_ctx_env
  change (extendFnEnv ro Ψ Γs lk_sf_v2_alloc_tc) "lk_sf_v2_alloc_tc" [i64, i64, i64, i32] [i64]
    (ctx, env, 0#64, safety, ()) m0 Q X
  dsimp only [extendFnEnv, lk_sf_v2_alloc_tc]; rw [ite_eq_left rfl]; refine ⟨rfl, rfl, ?_⟩
  dsimp only [Func.wpRoInd, lk_sf_v2_alloc_tc_body, wpRoInd, Op.wp, OpCode.wp, vals, Arg.val,
    lift2, liftCmp, CmpOp.evalBits]
  obtain ⟨R0, hm0C⟩ := hm0Ctx
  have hl0 : loadVal (roLoadMem ro.mem m0) i64 ctx = some st := un_load64_ro hm0C
  constructor
  · intro hc; exact absurd (by simpa using hc) hctx
  · intro _
    refine ⟨st, hl0, ?_⟩
    constructor
    · intro hc; exact absurd (by simpa using hc) hst
    · intro _
      refine ⟨st, hl0, ?_⟩
      refine ⟨_, fun _ _ _ _ => False, hSync0, ?_, fun _ _ _ _ h => h.elim⟩
      rintro ⟨⟩ m1 ⟨⟨R1, hm1C⟩, ⟨envVer, R1s, hm1S⟩, hAl1⟩
      dsimp only [extendFnEnv, lk_sf_v2_alloc_tc] at hAl1; rw [ite_eq_left rfl] at hAl1
      rcases hAl1 with ⟨_, _, hAl1⟩
      dsimp only [Func.wpRoInd, lk_sf_v2_alloc_tc_body, wpRoInd, Op.wp, OpCode.wp, vals, Arg.val,
        lift2, liftCmp, CmpOp.evalBits] at hAl1
      have hl1 : loadVal (roLoadMem ro.mem m1) i64 ctx = some st := un_load64_ro hm1C
      have h1a := hAl1.2 (by simp [hctx])
      rcases h1a with ⟨st1, hst1, h1b⟩
      have hst1Eq : st1 = st := Option.some.inj (hl1.symm.trans hst1).symm
      have h1c := h1b.2 (by rw [hst1Eq]; simp [hst])
      rcases h1c with ⟨st2, hst2, P_s, E_s, hSync1, hk1, hE1⟩
      have hst2Eq : st2 = st := Option.some.inj (hl1.symm.trans hst2).symm
      rw [hst2Eq] at hSync1 hk1
      dsimp only [extendFnEnv, lk_sf_v2_sync_ctx_env] at hSync1; rw [ite_eq_left rfl] at hSync1
      rcases hSync1 with ⟨_, _, hSync1⟩
      exact hk1 () m1 (sfV2SyncCtxEnv_synced_inv henv hm1S hSync1)

/-- Generic unsync lifter for ANY of the `4` V2 adapters in `sfV2AdTcEnv ro Ψ semL2 Γ1b`:
every adapter begins directly with `call "lk_sf_v2_alloc_tc" (ctx, env, 0, safety)`. -/
private theorem sfV2Ad_unsync_prefix_lift
    {ro : RoState} {Ψ : CodeSpecEnv} {semL2 : Env → Env} {Γ1b : Env}
    {f : Fn} {pre post : List Fn}
    (hsplit : lkSfV2AdTc_fns =
      ([lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env, lk_sf_v2_alloc_tc] ++ pre) ++ f :: post)
    (hnotPost : f.name ∉ post.map Fn.name)
    (hnotPre : "lk_sf_v2_alloc_tc" ∉ pre.map Fn.name)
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
    have hEqPre : foldFnEnv ro Ψ Γ2 ([lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env,
        lk_sf_v2_alloc_tc] ++ pre) = Γpre := by
      rw [foldFnEnv_append ro Ψ hx2]; rfl
    rw [hEqPre]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨rfl, rfl, h⟩⟩
  rw [hUnf]
  unfold Func.wpRoInd; rw [hhead]; dsimp only [wpRoInd, vals, Arg.val]
  let P_ad : Post [i64] := fun r m' => wpRoInd ro Γpre Ψ Q (fun _ _ _ _ => False) (k_ad r) m'
  refine ⟨P_ad, fun _ _ _ _ => False, ?_, fun _ _ h => h, fun _ _ _ _ h => h.elim⟩
  dsimp only [Γpre]; rw [foldFnEnv_eq_of_not_mem hnotPre]
  refine sfV2AllocTc_unsync_lift hctx hst henv hm0Ctx ?_
  refine wpRoInd_call_mono_sync (ro := ro) (Ψ := Ψ) (Γ_pre1 := Γ1) hSync0 ?_
  rintro ⟨⟩ m1 ⟨hC1, hS1, hAd1⟩
  refine ⟨hC1, hS1, ?_⟩
  rw [hUnf] at hAd1
  unfold Func.wpRoInd at hAd1; rw [hhead] at hAd1; dsimp only [wpRoInd, vals, Arg.val] at hAd1
  rcases hAd1 with ⟨P1, E1, hAl1, hk1, _⟩
  dsimp only [Γpre] at hAl1; rw [foldFnEnv_eq_of_not_mem hnotPre] at hAl1
  dsimp only [Γa, extendFnEnv, lk_sf_v2_alloc_tc] at hAl1 ⊢; rw [ite_eq_left rfl] at hAl1 ⊢
  rcases hAl1 with ⟨_, _, hAl1⟩
  exact ⟨rfl, rfl, wpRoInd_conseq (RoState.CodeExtends.refl ro) (Env.le_refl _)
    (fun _ _ _ _ _ _ _ h => h) hk1 (fun _ _ _ _ h => h.elim) _ m1 hAl1⟩
where
  wpRoInd_call_mono_sync {ro : RoState} {Ψ : CodeSpecEnv} {Γ_pre1 : Env}
      {st env : BitVec 64} {m0 : Mem 64} {P1 P2 : Post []}
      (h : (extendFnEnv ro Ψ Γ_pre1 lk_sf_v2_sync_ctx_env)
        "lk_sf_v2_sync_ctx_env" [i64, i64] [] (st, env, ()) m0 P1 (fun _ _ _ _ => False))
      (himp : ∀ r m', P1 r m' → P2 r m') :
      (extendFnEnv ro Ψ Γ_pre1 lk_sf_v2_sync_ctx_env)
        "lk_sf_v2_sync_ctx_env" [i64, i64] [] (st, env, ()) m0 P2 (fun _ _ _ _ => False) := by
    dsimp only [extendFnEnv, lk_sf_v2_sync_ctx_env] at h ⊢; rw [ite_eq_left rfl] at h ⊢
    rcases h with ⟨_, _, h⟩
    exact ⟨rfl, rfl, wpRoInd_conseq (RoState.CodeExtends.refl ro) (Env.le_refl _)
      (fun _ _ _ _ _ _ _ hp => hp) himp (fun _ _ _ _ hx => hx.elim) _ m0 h⟩

/-! ## 2. Mode-V Kissat Unsync Run Invariant & ALL-4 Adapters (`0` `td.envVer` Constraint!) -/

public section

/-- **Unsynced Mode-V Kissat Adapter Run Invariant (`v2AdMvKissatRunMemUnsync`):**
identical to `v2AdMvKissatRunMem` EXCEPT **WITHOUT `td.envVer = lkTcEnvVerTag envRaw envVer`**
(carrying `v2AlignTcInv (H, ext) stRaw envRaw td` and `v2AlignTcInv (H, ext) blk mvEnv mvTc`
directly across outer driver declarations even after `envVer` increments!). -/
@[expose] def v2AdMvKissatRunMemUnsync (ro : RoState)
    (rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64)
    (lkenv : LkEnv) (pes : List PinEntryTuple) (mvM : UnivModeVBlob)
    (R_env R_ad rest : Bag) (rawBase rawOuter : AllocMap) (F_outer : Mem 64 → Prop)
    (H : LkHeapMap) (ext : AllocMap) (ex : Bag) (mvEnv : BitVec 64)
    (td mvTc : LkDecodeTcStateData) (le errSlot : BitVec 32) (m : Mem 64) : Prop :=
  ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 ∧ rt ≠ 0#64 ∧ envRaw ≠ 0#64 ∧ opsRaw + 48#64 ≠ 0#64 ∧
  blk ≠ 0#64 ∧ blk + 216#64 ≠ 0#64 ∧ blk + 248#64 ≠ 0#64 ∧ blk + 296#64 ≠ 0#64 ∧
  blk + 448#64 ≠ 0#64 ∧ blk + 504#64 ≠ 0#64 ∧ blk + 608#64 ≠ 0#64 ∧ blk + 624#64 ≠ 0#64 ∧
  pins ≠ 0#64 ∧ 1 ≤ np.toNat ∧ np.toNat ≤ 256 ∧ pes.length = np.toNat ∧ nbTbl ≠ 0#64 ∧
  (∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
    rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64) ∧
  v2AlignTcInv (H, ext) stRaw envRaw td ∧
  v2AlignTcInv (H, ext) blk mvEnv mvTc ∧
  LkExtFramed rawOuter F_outer ∧
  (∀ q, 0 < R_env q → 0 < rest q) ∧
  LkMpzAllocClosedOn H (rcSupp rest) ∧
  ModeVBlobDen lkDecodeModel (H, AllocMap.empty) rsl ev 0#64 0#64 0#64 csH pes mvM ∧
  (csH ≠ 0#64 → ∃ shE : LkExpr, lkDecodeModel.den (H, AllocMap.empty) csH (.expr shE)) ∧
  SfModeVRootsIn rsl ev 0#64 0#64 0#64 csH pes rest ∧
  v2HeapInv H (bagAdd ex (bagAdd (bagAdd td.bag mvTc.bag) (bagAdd rest (rcFull R_env R_ad)))) ∧
  ext = allocMapUnion rawBase (allocMapUnion (allocMapUnion (v2TcCacheBufs mvTc) rawOuter)
    (v2TcCacheBufs td)) ∧
  (∀ p, rawBase p = none ∨ allocMapUnion (v2TcCacheBufs mvTc) rawOuter p = none) ∧
  (∀ p, rawBase p = none ∨ v2TcCacheBufs td p = none) ∧
  (∀ p, allocMapUnion (v2TcCacheBufs mvTc) rawOuter p = none ∨ v2TcCacheBufs td p = none) ∧
  (∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
    lkEnvLiveMemVerCov Hx R_env envRaw envVer lkenv mE → q ∈ mE) ∧
  ∃ (hits misses rej : BitVec 64) (t0 t1 : BitVec 32)
    (t2 t3 t4 t5 t6 u8 u9 u10 u11 u12 : BitVec 64)
    (nb0 nb1 nb2 nb3 nb4 nb5 nb6 nbMrd nbFl nbRsv : BitVec 64),
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
     td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
     mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆
     lkEnvLiveMemVerCov H R_env envRaw envVer lkenv ⋆
     lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
     lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
     lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
     lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
       0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
     lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
     lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
       0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
     lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
     SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl ⋆
     array64 (blk + 624#64) [csH] ⋆
     univPinArrayMem pins pes ⋆
     lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
     lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
     F_outer) m

end

private theorem un_mvKissat_to_unsync {ro : RoState}
    {rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (h : v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
      pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
      H ext ex mvEnv td mvTc le errSlot m) :
    v2AdMvKissatRunMemUnsync ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
      pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
      H ext ex mvEnv td mvTc le errSlot m := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, hTc, hMvTc, _, hTdNg, hMvNg, hFr, hSub, hCl, hDen, hCs, hRts, hInv, hExt, hD1, hD2, hD3,
    hRaw, hMem⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    ⟨hTc, hTdNg⟩, ⟨hMvTc, hMvNg⟩, hFr, hSub, hCl, hDen, hCs, hRts, hInv, hExt, hD1, hD2, hD3,
    hRaw, hMem⟩

private theorem un_tcCacheBufs_mem {H : LkHeapMap} {ext : AllocMap}
    {stRaw rt pool envRaw : BitVec 64} {td : LkDecodeTcStateData}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td) :
    LkExtFramed (v2TcCacheBufs td) (td.mem (H, ext) stRaw rt pool envRaw) := by
  intro q c hq mT hmT
  obtain ⟨hCsWf, hBufEq, _, hmCs⟩ := sfSafeTcInv_to_sfTcCaches hTc hmT
  have hq' : (lkDecodeTcToSfCaches td).bufLive q = some c := by rw [hBufEq]; exact hq
  exact sep_mem_of_left (by fperm hmCs : ((lkDecodeTcToSfCaches td).mem stRaw ⋆ _) mT)
    fun _ hC => UnivTcTotalTermBase.sfMemSafeCachesWf_extFramed (st := stRaw) hCsWf q c hq' _ hC

private theorem un_tcStateMem_heap_irrel {HA HB : LkHeapMap} {ext : AllocMap}
    {stRaw rt pool envRaw : BitVec 64} {td : LkDecodeTcStateData} {m : Mem 64}
    (hm : td.mem (HA, ext) stRaw rt pool envRaw m) :
    td.mem (HB, ext) stRaw rt pool envRaw m := by
  have hM : ∀ (c : LkDecodeExprMapData) (mp : BitVec 64) {m1},
      c.mem (HA, ext) mp m1 → c.mem (HB, ext) mp m1 := fun c mp m1 h => by
    unfold LkDecodeExprMapData.mem at h ⊢; by_cases hes : c.es = 0#64
    · rw [ite_eq_left hes] at h ⊢; exact h
    · rw [ite_eq_right hes] at h ⊢
      revert h; cases c.tokEs <;> exact fun h => h
  have hS : ∀ (s : LkDecodeExprPsetData) (sp : BitVec 64) {m1},
      s.mem (HA, ext) sp m1 → s.mem (HB, ext) sp m1 := fun s sp m1 h => by
    unfold LkDecodeExprPsetData.mem at h ⊢; by_cases hes : s.es = 0#64
    · rw [ite_eq_left hes] at h ⊢; exact h
    · rw [ite_eq_right hes] at h ⊢
      revert h; cases s.tokEs <;> exact fun h => h
  unfold LkDecodeTcStateData.mem at hm ⊢
  have h1 := sep_mono (P := td.c0.mem (HA, ext) (stRaw + 40#64)) (fun _ h => hM _ _ h) (by fperm hm)
  have h2 := sep_mono (P := td.c1.mem (HA, ext) (stRaw + 64#64)) (fun _ h => hM _ _ h) (by fperm h1)
  have h3 := sep_mono (P := td.c2.mem (HA, ext) (stRaw + 88#64)) (fun _ h => hM _ _ h) (by fperm h2)
  have h4 := sep_mono (P := td.c3.mem (HA, ext) (stRaw + 112#64)) (fun _ h => hM _ _ h)
    (by fperm h3)
  have h5 := sep_mono (P := td.c4.mem (HA, ext) (stRaw + 136#64)) (fun _ h => hM _ _ h)
    (by fperm h4)
  have h6 := sep_mono (P := td.s0.mem (HA, ext) (stRaw + 160#64)) (fun _ h => hS _ _ h)
    (by fperm h5)
  have h7 := sep_mono (P := td.s1.mem (HA, ext) (stRaw + 184#64)) (fun _ h => hS _ _ h)
    (by fperm h6)
  fperm h7

private theorem un_sfSafeTcInv_mono {H H' : LkHeapMap} {ext : AllocMap}
    {stRaw envRaw : BitVec 64} {td : LkDecodeTcStateData} {R_keep : BitVec 64 → Prop}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hSub : ∀ q, 0 < td.bag q → R_keep q)
    (hle : LkHeapLeOn (HeapReach H R_keep) H H') :
    sfSafeTcInv (H', ext) stRaw envRaw td :=
  sfSafeTcInv_preserve (stA := (H, ext)) (stB := (H', ext)) (KeepRaw := fun _ => True) hTc
    ⟨fun q _v hq hd => lkDecodeDenNz_mono_on hle (heapClosed_reach _ _)
      (TwoZoneReach.root (hSub q hq)) hd, fun _ _ _ _ h => h⟩

private theorem un_den_mono_on {H H' : LkHeapMap} {rest : Bag} {p : BitVec 64} {v : LkDecVal}
    (hle : LkHeapLeOn (HeapReach H (rcSupp rest)) H H') (hpos : 0 < rest p)
    (hd : lkDecodeModel.den (H, AllocMap.empty) p v) :
    lkDecodeModel.den (H', AllocMap.empty) p v :=
  lkDecodeDenNz_mono_on hle (heapClosed_reach _ _) (TwoZoneReach.root hpos) hd

private theorem un_modeVBlobDen_mono {H H' : LkHeapMap}
    {rsl ev roH pm cw csH : BitVec 64} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag}
    (hDen : ModeVBlobDen lkDecodeModel (H, AllocMap.empty) rsl ev roH pm cw csH pes mvM)
    (hRoots : SfModeVRootsIn rsl ev roH pm cw csH pes rest)
    (hle : LkHeapLeOn (HeapReach H (rcSupp rest)) H H') :
    ModeVBlobDen lkDecodeModel (H', AllocMap.empty) rsl ev roH pm cw csH pes mvM :=
  modeVBlobDen_preserve_of_den hDen (fun _ _ hp hd => un_den_mono_on hle hp hd) hRoots

/-- Runs `lk_sf_v2_sync_ctx_env` on any `v2AdMvKissatRunMemUnsync` state `m0`, landing in a synced
`v2AdMvKissatRunMem` state `m1` while preserving `LkHeapLeOn`, `LkMpzAllocClosedOn`, `ext`,
`mvTc`, `lkenv`, and all `R_env` / `R_ad` roots! -/
private theorem un_mvKissat_sync_step {ro : RoState} {Ψ : CodeSpecEnv}
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    {Γ1b : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ1b)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (h1step : minFloor + stepCost ≤ maxB)
    {rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m0 : Mem 64}
    (hRun : v2AdMvKissatRunMemUnsync ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE
      pAI pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
      H ext ex mvEnv td mvTc le errSlot m0)
    {P : Post []}
    (hK : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData) (m1 : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ex (bagAdd mvTc.bag (bagAdd rest
        (rcFull R_env R_ad)))))) H H1 →
      (∀ p o', H1 p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay) →
      v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
        nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
        H1 ext ex mvEnv td1 mvTc le errSlot m1 → P () m1) :
    (extendFnEnv ro Ψ
        (foldFnEnv ro Ψ (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b)
          [lk_sf_v2_tc_err_to_ad_err])
        lk_sf_v2_sync_ctx_env)
      "lk_sf_v2_sync_ctx_env" [i64, i64] [] (stRaw, envRaw, ()) m0 P (fun _ _ _ _ => False) := by
  let Γ2 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b
  have hClr2 : Γ2.Has "lk_tc_state_clear_caches" v2TcClearCachesSpec := by
    intro xs m Q X hs
    dsimp only [Γ2, extendSemEnv]
    have hIn : "lk_tc_state_clear_caches" ∈ lkSfTcEngineSccMod.fns.map Fn.name := by decide
    rw [ite_eq_left hIn]
    exact sfL2_has_tc_state_clear_caches_v2 api hL1 hnd h1step xs m Q _ hs
  have hClr1 : (foldFnEnv ro Ψ Γ2 [lk_sf_v2_tc_err_to_ad_err]).Has
      "lk_tc_state_clear_caches" v2TcClearCachesSpec := by
    intro xs m Q X hs; rw [foldFnEnv_eq_of_not_mem (by decide)]; exact hClr2 xs m Q X hs
  have hClrM : Env.QuotProofs.SpecMono v2TcClearCachesSpec := by
    rintro ⟨st, ⟨⟩⟩ m Q1 Q2 _ _ ⟨rt0, pl0, ev0, H0, ext0, R0, td0, F0, h1, h2, h3, h4, h5⟩ hi
    exact ⟨rt0, pl0, ev0, H0, ext0, R0, td0, F0, h1, h2, h3, h4,
      fun H' td' m' a b c d e f g => hi _ _ (h5 H' td' m' a b c d e f g)⟩
  dsimp only [extendFnEnv, lk_sf_v2_sync_ctx_env]; rw [ite_eq_left rfl]
  refine ⟨rfl, rfl, FullWpCanon.func_wp_to_wpRoInd ?_⟩
  refine lk_sf_v2_sync_ctx_env_wp _ hClrM hClr1 (stRaw, envRaw, ()) m0 P _ ?_
  rcases hRun with ⟨hCtxNe, hStNe, hrtNe, henvNe, hOps48, hBlkNe, h216, h248, h296, h448, h504,
    h608, h624, hPinsNe, hNp1, hNpLe, hPesL, hTblNe, hRecAr, ⟨hTc, hTdNg⟩, ⟨hMvTc, hMvNg⟩,
    hFrO, hEnvSub, hAllocCl, hDenMv, hCsD, hRoots, hInv, hExtEq, hDisjRE, hDisjRC, hDisjEC,
    hRawOrig, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hm⟩
  let Rkeep := bagAdd ex (bagAdd mvTc.bag (bagAdd rest (rcFull R_env R_ad)))
  let Ftail := mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆
    lkEnvLiveMemVerCov H R_env envRaw envVer lkenv ⋆
    lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
    lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
    lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
    lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
      0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
    lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
    lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
      0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
    lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
    SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl ⋆
    array64 (blk + 624#64) [csH] ⋆ univPinArrayMem pins pes ⋆
    lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
    lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_outer
  -- Split `stRaw+16`, `stRaw+208`, and `envRaw+40` out of `m0` for `lkSfSyncCtxEnvSpec`.
  have hmCells : ∃ Rc, (cell64 (stRaw + 16#64) envRaw ⋆ cell64 (stRaw + 208#64) td.envVer ⋆
      cell64 (envRaw + 40#64) envVer ⋆ Rc) m0 := by
    obtain ⟨mE, mRest, hu, hd, hmE, hmRest⟩ := sep_iff.mp (by fperm hm :
      (lkEnvLiveMemVerCov H R_env envRaw envVer lkenv ⋆
       (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ _)) m0)
    obtain ⟨_, ⟨Rv0, hRv0⟩, _⟩ := lkEnvLiveMemVerCov_to_ver hmE
    have h1 := sep_iff.mpr ⟨mE, mRest, hu, hd, hRv0, hmRest⟩
    unfold LkDecodeTcStateData.mem at h1
    exact ⟨_, by fperm h1⟩
  obtain ⟨Rc0, hmCells0⟩ := hmCells
  dsimp only [lkSfSyncCtxEnvSpec]
  refine ⟨envRaw, td.envVer, envVer, Rc0, by rw [ite_eq_right henvNe]; exact hmCells0, ?_⟩
  simp only [henvNe, ↓reduceIte, ne_eq, not_true_eq_false, lkSfMixEnvVer]
  have hTagEq : lkTcEnvVerTag envRaw envVer = envVer ^^^ envRaw * 0x9E3779B97F4A7C15#64 := by
    unfold lkTcEnvVerTag; rw [ite_eq_right henvNe]
  by_cases hSync : td.envVer = lkTcEnvVerTag envRaw envVer
  · rw [ite_eq_right (Classical.not_not.mpr (hSync.trans hTagEq))]
    exact hK H td m0 (LkHeapLeOn.refl _ H) (fun _ o h => ⟨o, h, rfl⟩)
      ⟨hCtxNe, hStNe, hrtNe, henvNe, hOps48, hBlkNe, h216, h248, h296, h448, h504, h608, h624,
       hPinsNe, hNp1, hNpLe, hPesL, hTblNe, hRecAr, hTc, hMvTc, hSync, hTdNg, hMvNg, hFrO, hEnvSub,
       hAllocCl, hDenMv, hCsD, hRoots, hInv, hExtEq, hDisjRE, hDisjRC, hDisjEC, hRawOrig,
       hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
       nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hm⟩
  · rw [ite_eq_left (fun h => hSync (h.trans hTagEq.symm))]
    have hFrExt : LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ Ftail) := by
      intro q c hqc mx hmx
      rw [hExtEq] at hqc
      -- Each key of `ext` belongs to `rawBase`, `v2TcCacheBufs mvTc`, `rawOuter`, or
      -- `v2TcCacheBufs td`.
      cases hr : rawBase q with
      | some c0 =>
        have hEq : c0 = c := by simp [allocMapUnion, hr] at hqc; exact hqc
        subst hEq
        rcases hRawOrig q c0 hr with rfl | hInE
        · exact sep_mem_of_left hmx fun _ hT => by
            unfold LkDecodeTcStateData.mem at hT
            exact sep_mem_of_left (by fperm hT : (cell64 q rt ⋆ _) _) fun _ hc =>
              region_mem_base (by decide) (cell_to_region (b := 8) hc)
        · exact sep_mem_of_left (by dsimp only [Ftail] at hmx; fperm hmx :
            (lkEnvLiveMemVerCov H R_env envRaw envVer lkenv ⋆ _) mx) fun _ hmE => hInE H _ hmE
      | none =>
        simp only [allocMapUnion, hr] at hqc
        cases hmv : v2TcCacheBufs mvTc q with
        | some c0 =>
          have hEq : c0 = c := by simp [hmv] at hqc; exact hqc
          subst hEq
          exact sep_mem_of_left (by dsimp only [Ftail] at hmx; fperm hmx :
            (mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆ _) mx)
            fun _ hmM => un_tcCacheBufs_mem hMvTc q c0 hmv _ hmM
        | none =>
          simp only [hmv] at hqc
          cases ho : rawOuter q with
          | some c0 =>
            have hEq : c0 = c := by simp [ho] at hqc; exact hqc
            subst hEq
            exact sep_mem_of_left (by dsimp only [Ftail] at hmx; fperm hmx :
              (F_outer ⋆ _) mx) fun _ hmF => hFrO q c0 ho _ hmF
          | none =>
            simp only [ho] at hqc
            exact sep_mem_of_left hmx fun _ hmT => un_tcCacheBufs_mem hTc q c hqc _ hmT
    have hInv0 : v2HeapInv H (bagAdd td.bag Rkeep) :=
      v2HeapInv_weaken (fun q => by
        dsimp only [Rkeep, bagAdd]; omega) hInv
    refine ⟨rt, 0#64, envRaw, H, ext, Rkeep, td, Ftail, hTc, hInv0, hFrExt,
      by dsimp only [Ftail]; fperm hm, ?_⟩
    intro H1 td1 m1 hle1 hsub1 hBufEq1 hNgEq1 hVerEq1 ⟨hTc1, hInv1, _⟩ hm1
    -- Overwrite `stRaw + 208` with `lkTcEnvVerTag envRaw envVer` in `m1`.
    unfold LkDecodeTcStateData.mem at hm1
    refine ⟨td1.envVer, _, by fperm hm1, fun m2 hm2 => ?_⟩
    let td2 : LkDecodeTcStateData := { td1 with envVer := lkTcEnvVerTag envRaw envVer }
    have hTc2 : sfSafeTcInv (H1, ext) stRaw envRaw td2 := hTc1
    have hleEnv : LkHeapLeOn (HeapReach H (rcSupp R_env)) H H1 :=
      hle1.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [Rkeep, rcSupp, bagAdd, rcFull] at hq ⊢; omega
    have hleRest : LkHeapLeOn (HeapReach H (rcSupp rest)) H H1 :=
      hle1.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega
    have hleMv : LkHeapLeOn (HeapReach H (rcSupp mvTc.bag)) H H1 :=
      hle1.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega
    have hMvTc1 : sfSafeTcInv (H1, ext) blk mvEnv mvTc :=
      un_sfSafeTcInv_mono hMvTc (fun _ h => h) hleMv
    have hCl1 : LkMpzAllocClosedOn H1 (rcSupp rest) :=
      lkMpzAllocClosedOn_mono hleRest hAllocCl
    have hDen1 : ModeVBlobDen lkDecodeModel (H1,
      AllocMap.empty) rsl ev 0#64 0#64 0#64 csH pes mvM :=
      un_modeVBlobDen_mono hDenMv hRoots hleRest
    have hCs1 : csH ≠ 0#64 → ∃ shE : LkExpr, lkDecodeModel.den (H1, AllocMap.empty) csH
      (.expr shE) :=
      fun hne =>
        let ⟨shE, hsh⟩ := hCsD hne
        ⟨shE, un_den_mono_on hleRest
          (hRoots csH (by
            have h0 : 0 < bagOfOpt csH csH := by rw [bagOfOpt_ne_zero hne]; exact bagSingle_pos _
            exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
              (bagAdd_pos_right (bagAdd_pos_left h0))))))) hsh⟩
    have hInv2 : v2HeapInv H1 (bagAdd ex (bagAdd (bagAdd td2.bag mvTc.bag)
        (bagAdd rest (rcFull R_env R_ad)))) :=
      v2HeapInv_weaken (fun q => by
        dsimp only [td2, LkDecodeTcStateData.bag, Rkeep, bagAdd]; omega) hInv1
    have hBufEq2 : v2TcCacheBufs td2 = v2TcCacheBufs td := hBufEq1
    have hm2Pack : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        td2.mem (H1, ext) stRaw rt 0#64 envRaw ⋆
        mvTc.mem (H1, ext) blk rt 0#64 mvEnv ⋆
        lkEnvLiveMemVerCov H1 R_env envRaw envVer lkenv ⋆
        lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
        lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
        lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
          0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
        lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
          0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl ⋆
        array64 (blk + 624#64) [csH] ⋆ univPinArrayMem pins pes ⋆
        lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_outer) m2 := by
      have h0 : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
          td2.mem (H1, ext) stRaw rt 0#64 envRaw ⋆ Ftail) m2 := by
        rw [← hTagEq] at hm2
        unfold LkDecodeTcStateData.mem; dsimp only [td2]; fperm hm2
      dsimp only [Ftail] at h0
      have h1 := sep_mono (P := mvTc.mem (H, ext) blk rt 0#64 mvEnv)
        (fun _ hx => un_tcStateMem_heap_irrel (HB := H1) hx) (by fperm h0)
      have h2 := sep_mono (P := lkEnvLiveMemVerCov H R_env envRaw envVer lkenv)
        (fun _ hx => lkEnvLiveMemVerCov_mono_on hInv.1.2.1
          (fun p hp => hInv.1.2.2.2.2.2.2.2 p (by
            dsimp only [rcSupp, bagAdd, rcFull] at hp ⊢
            omega))
          hleEnv hx) (by fperm h1)
      fperm h2
    exact hK H1 td2 m2 hle1 hsub1
      ⟨hCtxNe, hStNe, hrtNe, henvNe, hOps48, hBlkNe, h216, h248, h296, h448, h504, h608, h624,
       hPinsNe, hNp1, hNpLe, hPesL, hTblNe, hRecAr, hTc2, hMvTc1, rfl,
       by dsimp only [td2]; rw [hNgEq1]; exact hTdNg, hMvNg, hFrO,
       hEnvSub, hCl1, hDen1, hCs1, hRoots, hInv2, by rw [hBufEq2]; exact hExtEq, hDisjRE,
       by rw [hBufEq2]; exact hDisjRC, by rw [hBufEq2]; exact hDisjEC, hRawOrig,
       hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
       nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hm2Pack⟩

private theorem un_mask_leOn_trans {H0 H1 H2 : LkHeapMap} {R_env : Bag}
    (hle01 : LkHeapLeOn (HeapReach H0 (rcSupp R_env)) H0 H1)
    (hle12 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H1) (rcSupp R_env))
      (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H2)) :
    LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H0) (rcSupp R_env))
      (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H2) := by
  intro p oM hp hH0
  have hp0 : HeapReach H0 (rcSupp R_env) p := heapReach_mask_iff.mp hp
  unfold lkHeapMaskTwoZone at hH0
  cases h0 : H0 p with
  | none => rw [h0] at hH0; cases hH0
  | some o0 =>
    rw [h0] at hH0; simp only [Option.map_some, Option.some.injEq] at hH0; subst hH0
    obtain ⟨o1, h1, hpy1, htg1, hoth1, hcs1⟩ := hle01 p o0 hp0 h0
    have hp1 : HeapReach (lkHeapMaskTwoZone H1) (rcSupp R_env) p :=
      heapReach_mask_iff.mpr (UnivMpzBoundLeBase.heapReach_mono_leOn_sub
        (heapClosed_reach _ _) hle01 (fun _ hq => TwoZoneReach.root hq) p hp0)
    have hH1 : lkHeapMaskTwoZone H1 p = some (UnivMpzBoundLeReach.lkMaskNonTwoZoneObj o1) := by
      unfold lkHeapMaskTwoZone; rw [h1]; rfl
    obtain ⟨o2, h2, hpy2, htg2, hoth2, hcs2⟩ := hle12 p _ hp1 hH1
    rcases o0 with ⟨h0', c0', p0'⟩; rcases o1 with ⟨h1', c1', p1'⟩
    dsimp only at hpy1 htg1 hoth1 hcs1
    have hpyM : (UnivMpzBoundLeReach.lkMaskNonTwoZoneObj ⟨h1', c1', p1'⟩).pay =
        (UnivMpzBoundLeReach.lkMaskNonTwoZoneObj ⟨h0', c0', p0'⟩).pay := by
      rw [hpy1]; cases p0' <;> rfl
    have htgM : (UnivMpzBoundLeReach.lkMaskNonTwoZoneObj ⟨h1', c1', p1'⟩).hdr.tag =
        (UnivMpzBoundLeReach.lkMaskNonTwoZoneObj ⟨h0', c0', p0'⟩).hdr.tag := by
      rw [hpy1]; cases p0' <;> exact htg1
    have hothM : (UnivMpzBoundLeReach.lkMaskNonTwoZoneObj ⟨h1', c1', p1'⟩).hdr.other =
        (UnivMpzBoundLeReach.lkMaskNonTwoZoneObj ⟨h0', c0', p0'⟩).hdr.other := by
      rw [hpy1]; cases p0' <;> exact hoth1
    have hcsM : (UnivMpzBoundLeReach.lkMaskNonTwoZoneObj ⟨h1', c1', p1'⟩).hdr.csSz =
        (UnivMpzBoundLeReach.lkMaskNonTwoZoneObj ⟨h0', c0', p0'⟩).hdr.csSz := by
      rw [hpy1]; cases p0' <;> exact hcs1
    exact ⟨o2, h2, hpy2.trans hpyM, htg2.trans htgM, hoth2.trans hothM, hcs2.trans hcsM⟩

public section

/-- **Piece 2a Mode-V Kissat Unsync Capstone (`v2AdMvKissat_4adapters_Γ1b_unsync`):**
discharges ALL `4` real compiled V2 TC adapters (`lk_sf_v2_ad_{check,ensure_sort,is_prop,
is_def_eq}`) directly over `v2AdMvKissatRunMemUnsync` — accepting ARBITRARY outer `td.envVer`
(`v2AlignTcInv`) with **ZERO `hΓ1b`, ZERO `hCacheWfBridge`, ZERO `hJitExec`, ZERO `hCbMiss`,
ZERO `hNb5Safe`, ZERO `td.envVer = ...`**! -/
theorem v2AdMvKissat_4adapters_Γ1b_unsync
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv) (Γbase : Env) {Γ₀_in : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, Env.QuotProofs.SpecMono (Ψ_inner p a b))
    (hΨM1 : ∀ p a b, Env.QuotProofs.SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΓ₀_in : Env.le (sfMpzBoundLeCompiledEnv Ψ_inner) Γ₀_in)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hClr : Γbase.Has "lk_tc_state_clear_caches" v2TcClearCachesSpec)
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec)
    (hChk : Γbase.Has "lk_tc_check"
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ =>
        False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq"
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ =>
        False)))
    (hCkM : Env.QuotProofs.SpecMono
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ =>
        False)))
    (hDqM : Env.QuotProofs.SpecMono
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ =>
        False)))
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    {rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env rest : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hCb0 : pCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      sfV2AccelCbEnv ro Ψ_inner Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hΨAd : ∀ {g as bs p xs m Q X},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m Q (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m Q X) :
    let runU := v2AdMvKissatRunMemUnsync ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP
      pDE pAI pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env
    (∀ {R_ad : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlot : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {ex : Bag}
        {mvEnv : BitVec 64} {td mvTc : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i64]},
      LiveExprIn H e eV → HeapReach H (rcSupp (rcFull R_env R_ad)) e →
      LiveLpsIn H lp lpsV → HeapReach H (rcSupp R_env) lp →
      runU R_ad rest rawBase rawOuter F_outer H ext ex mvEnv td mvTc le errSlot m →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (mvEnv' : BitVec 64)
          (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
        (r ≠ 0#64 → ∃ rV : LkExpr, LiveExprIn H' r rV) →
        runU (if r = 0#64 then R_ad else rcAdd1 R_ad r) rest rawBase rawOuter F_outer H' ext' ex'
          mvEnv' td' mvTc' le errOut m' → Q (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {R_ad : Bag} {se oe : BitVec 64} {seV : LkExpr} {safety le errSlot : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
        {td mvTc : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i64]},
      LiveExprIn H se seV → HeapReach H (rcSupp (rcFull R_env R_ad)) se →
      (oe = 0#64 ∨ (∃ oeV : LkExpr, LiveExprIn H oe oeV) ∧
        HeapReach H (rcSupp (rcFull R_env R_ad)) oe) →
      runU R_ad rest rawBase rawOuter F_outer H ext ex mvEnv td mvTc le errSlot m →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (mvEnv' : BitVec 64)
          (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
        (r ≠ 0#64 → ∃ uV : LkLevel, LiveExprIn H' r (.sort uV)) →
        runU (if r = 0#64 then R_ad else rcAdd1 R_ad r) rest rawBase rawOuter F_outer H' ext' ex'
          mvEnv' td' mvTc' le errOut m' → Q (r, ()) m') →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, se, oe, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {R_ad : Bag} {ty : BitVec 64} {tyV : LkExpr} {safety le errSlot : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
        {td mvTc : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i32]},
      LiveExprIn H ty tyV → HeapReach H (rcSupp (rcFull R_env R_ad)) ty →
      runU R_ad rest rawBase rawOuter F_outer H ext ex mvEnv td mvTc le errSlot m →
      (∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (mvEnv' : BitVec 64)
          (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
        (res = 0#32 ∨ res = 1#32) →
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
        runU R_ad rest rawBase rawOuter F_outer H' ext' ex' mvEnv' td' mvTc' le errOut m' →
        Q (res, ()) m') →
      Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envRaw, safety, ty, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {R_ad : Bag} {t s : BitVec 64} {tV sV : LkExpr} {safety le errSlot : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
        {td mvTc : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i32]},
      LiveExprIn H t tV → HeapReach H (rcSupp (rcFull R_env R_ad)) t →
      LiveExprIn H s sV → HeapReach H (rcSupp (rcFull R_env R_ad)) s →
      runU R_ad rest rawBase rawOuter F_outer H ext ex mvEnv td mvTc le errSlot m →
      (∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (mvEnv' : BitVec 64)
          (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
        (res = 0#32 ∨ res = 1#32) →
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
        runU R_ad rest rawBase rawOuter F_outer H' ext' ex' mvEnv' td' mvTc' le errOut m' →
        Q (res, ()) m') →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  have hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ1b := un_sfCanonΓL1_le_Γ1b ro Ψ1b
  have h1step : minFloor + stepCost ≤ maxB := by
    have hdag : 1 ≤ tcMemSafeDagConst 0 * 129 := by unfold tcMemSafeDagConst; decide
    have := Nat.mul_le_mul_right stepCost hdag; omega
  have hAd4Sync :
      (∀ {R_ad : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
          {safety le errSlot : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {ex : Bag}
          {mvEnv : BitVec 64} {td mvTc : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i64]},
        LiveExprIn H e eV → HeapReach H (rcSupp (rcFull R_env R_ad)) e →
        LiveLpsIn H lp lpsV → HeapReach H (rcSupp R_env) lp →
        v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
          pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
          H ext ex mvEnv td mvTc le errSlot m →
        (∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (mvEnv' : BitVec 64)
            (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
          LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
            (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
          (r ≠ 0#64 → ∃ rV : LkExpr, LiveExprIn H' r rV) →
          v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
            pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env
            (if r = 0#64 then R_ad else rcAdd1 R_ad r) rest rawBase rawOuter F_outer H' ext' ex'
            mvEnv' td' mvTc' le errOut m' → Q (r, ()) m') →
        sfV2AdTcEnv ro Ψ_tc semL2 Γ1b "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64]
          (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
      (∀ {R_ad : Bag} {se oe : BitVec 64} {seV : LkExpr} {safety le errSlot : BitVec 32}
          {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
          {td mvTc : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i64]},
        LiveExprIn H se seV → HeapReach H (rcSupp (rcFull R_env R_ad)) se →
        (oe = 0#64 ∨ (∃ oeV : LkExpr, LiveExprIn H oe oeV) ∧
          HeapReach H (rcSupp (rcFull R_env R_ad)) oe) →
        v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
          pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
          H ext ex mvEnv td mvTc le errSlot m →
        (∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (mvEnv' : BitVec 64)
            (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
          LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
            (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
          (r ≠ 0#64 → ∃ uV : LkLevel, LiveExprIn H' r (.sort uV)) →
          v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
            pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env
            (if r = 0#64 then R_ad else rcAdd1 R_ad r) rest rawBase rawOuter F_outer H' ext' ex'
            mvEnv' td' mvTc' le errOut m' → Q (r, ()) m') →
        sfV2AdTcEnv ro Ψ_tc semL2 Γ1b "lk_sf_v2_ad_ensure_sort"
          [i64, i64, i32, i64, i64, i64] [i64]
          (ctxRaw, envRaw, safety, se, oe, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
      (∀ {R_ad : Bag} {ty : BitVec 64} {tyV : LkExpr} {safety le errSlot : BitVec 32}
          {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
          {td mvTc : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i32]},
        LiveExprIn H ty tyV → HeapReach H (rcSupp (rcFull R_env R_ad)) ty →
        v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
          pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
          H ext ex mvEnv td mvTc le errSlot m →
        (∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (mvEnv' : BitVec 64)
            (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
          (res = 0#32 ∨ res = 1#32) →
          LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
            (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
          v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
            pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
            H' ext' ex' mvEnv' td' mvTc' le errOut m' → Q (res, ()) m') →
        sfV2AdTcEnv ro Ψ_tc semL2 Γ1b "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32]
          (ctxRaw, envRaw, safety, ty, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
      (∀ {R_ad : Bag} {t s : BitVec 64} {tV sV : LkExpr} {safety le errSlot : BitVec 32}
          {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
          {td mvTc : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i32]},
        LiveExprIn H t tV → HeapReach H (rcSupp (rcFull R_env R_ad)) t →
        LiveExprIn H s sV → HeapReach H (rcSupp (rcFull R_env R_ad)) s →
        v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
          pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
          H ext ex mvEnv td mvTc le errSlot m →
        (∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (mvEnv' : BitVec 64)
            (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
          (res = 0#32 ∨ res = 1#32) →
          LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
            (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
          v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
            pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
            H' ext' ex' mvEnv' td' mvTc' le errOut m' → Q (res, ()) m') →
        sfV2AdTcEnv ro Ψ_tc semL2 Γ1b "lk_sf_v2_ad_is_def_eq"
          [i64, i64, i32, i64, i64, i64] [i32]
          (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) := by
    let hPlugOf := fun (le : BitVec 32)
        (hRawOrig : ∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
          lkEnvLiveMemVerCov Hx R_env envRaw envVer lkenv mE → q ∈ mE) =>
      lkSfV2Ad4_budgetApi_Γ1b_v2Kissat_live (rt := rt) (pool := 0#64) (envP := envRaw)
        (envVer := envVer) (stRaw := stRaw) (ctxRaw := ctxRaw) (hooks := blk + 400#64)
        (mrd := 64#64) (fuel := 128#64) (pAccelCb := pCb) (actx := blk + 608#64) (tcSt := blk)
        (hkCfg := blk + 216#64) (mvTrig := blk + 248#64) (mctx := blk + 296#64)
        (nbTrig := blk + 448#64) (nbCtx := blk + 504#64) (pins := pins) (np := np) (tbl := nbTbl)
        (singH := blk + 624#64) (rsl := rsl) (ev := ev) (csH := csH) (pExec := pExec) (le := le)
        (pad := 0#32) (lkenv := lkenv) (R_env := R_env) (pes := pes) (mvM := mvM)
        (rest := rest) (rawBase := rawBase) (rawOuter := rawOuter) (F_outer := F_outer)
        api ro Ψ_inner Ψ_tc Ψ1b Γbase hxb hΨM hΨM1 hΨLe hΓ₀_in hΨNb hIp hTg hGt hGd hNu hSl hSc
        hNe hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq hCkM hDqM hInc hDec hNat hNil hApp hMc
        hMkLit hB hCb0 hCb hRawOrig
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro R_ad e lp eV lpsV safety le errSlot H ext ex mvEnv td mvTc m Q he hRe hlp hRlp hRun
        hCont
      have hOps48 : opsRaw + 48#64 ≠ 0#64 := hRun.2.2.2.2.1
      obtain ⟨H_ad, hRawOrig, hPre, hExL, hLpL, hExit⟩ := v2AdMvKissat_cacheWfBridge_holds hRun
      obtain ⟨he', hRe'⟩ := hExL e eV he hRe; obtain ⟨hlp', hRlp'⟩ := hLpL lp lpsV hlp hRlp
      exact (hPlugOf le hRawOrig).1 (by rwa [ite_eq_right hOps48]) he' hRe' hlp' hRlp'
        fun r errOut H' m' hStep hRes hm' => by
          rw [ite_eq_right hOps48] at hm'
          obtain ⟨H_real', ext', ex', mvEnv', td', mvTc', hLe, hExOut, hRun'⟩ :=
            hExit (some r) errOut H' m' hStep hm'
          exact hCont r H_real' ext' ex' mvEnv' td' mvTc' errOut m' hLe
            (fun hr => let ⟨rE, hrE⟩ := hRes hr; ⟨rE, hExOut r rE hrE⟩) hRun'
    · intro R_ad se oe seV safety le errSlot H ext ex mvEnv td mvTc m Q hse hRse hoe hRun hCont
      have hOps48 : opsRaw + 48#64 ≠ 0#64 := hRun.2.2.2.2.1
      obtain ⟨H_ad, hRawOrig, hPre, hExL, _, hExit⟩ := v2AdMvKissat_cacheWfBridge_holds hRun
      obtain ⟨hse', hRse'⟩ := hExL se seV hse hRse
      have ⟨hoeL', hoeR'⟩ : UnivTcDefEqDeltaWpBase.LkLiveObjAtH H_ad oe ∧
          (oe = 0#64 ∨ UnivTcTotalTermBase.RcReachMs R_env R_ad H_ad oe) := by
        rcases hoe with rfl | ⟨⟨oeV, hoeV⟩, hRoe⟩
        · exact ⟨Or.inl rfl, Or.inl rfl⟩
        · obtain ⟨hoe', hRoe'⟩ := hExL oe oeV hoeV hRoe
          exact ⟨UnivTcDefEqDeltaWpBase.liveExprIn_liveObjAtH hoe', Or.inr hRoe'⟩
      exact (hPlugOf le hRawOrig).2.1 (by rwa [ite_eq_right hOps48]) hse' hRse' hoeL' hoeR'
        fun r errOut H' m' hStep hRes hm' => by
          rw [ite_eq_right hOps48] at hm'
          obtain ⟨H_real', ext', ex', mvEnv', td', mvTc', hLe, hExOut, hRun'⟩ :=
            hExit (some r) errOut H' m' hStep hm'
          exact hCont r H_real' ext' ex' mvEnv' td' mvTc' errOut m' hLe
            (fun hr => let ⟨uE, huE⟩ := hRes hr; ⟨uE, hExOut r (.sort uE) huE⟩) hRun'
    · intro R_ad ty tyV safety le errSlot H ext ex mvEnv td mvTc m Q hty hRty hRun hCont
      have hOps48 : opsRaw + 48#64 ≠ 0#64 := hRun.2.2.2.2.1
      obtain ⟨H_ad, hRawOrig, hPre, hExL, _, hExit⟩ := v2AdMvKissat_cacheWfBridge_holds hRun
      obtain ⟨hty', hRty'⟩ := hExL ty tyV hty hRty
      exact (hPlugOf le hRawOrig).2.2.1 (by rwa [ite_eq_right hOps48]) hty' hRty'
        fun res errOut H' m' hRes hStep hm' => by
          rw [ite_eq_right hOps48] at hm'
          obtain ⟨H_real', ext', ex', mvEnv', td', mvTc', hLe, _, hRun'⟩ :=
            hExit none errOut H' m' hStep hm'
          exact hCont res H_real' ext' ex' mvEnv' td' mvTc' errOut m' hRes hLe hRun'
    · intro R_ad t s tV sV safety le errSlot H ext ex mvEnv td mvTc m Q ht hRt hs hRs hRun hCont
      have hOps48 : opsRaw + 48#64 ≠ 0#64 := hRun.2.2.2.2.1
      obtain ⟨H_ad, hRawOrig, hPre, hExL, _, hExit⟩ := v2AdMvKissat_cacheWfBridge_holds hRun
      obtain ⟨ht', hRt'⟩ := hExL t tV ht hRt; obtain ⟨hs', hRs'⟩ := hExL s sV hs hRs
      exact (hPlugOf le hRawOrig).2.2.2 (by rwa [ite_eq_right hOps48]) ht' hRt' hs' hRs'
        fun res errOut H' m' hRes hStep hm' => by
          rw [ite_eq_right hOps48] at hm'
          obtain ⟨H_real', ext', ex', mvEnv', td', mvTc', hLe, _, hRun'⟩ :=
            hExit none errOut H' m' hStep hm'
          exact hCont res H_real' ext' ex' mvEnv' td' mvTc' errOut m' hRes hLe hRun'
  -- Helper extracting `(cell64 ctxRaw stRaw ⋆ _)` and synced cells from `v2AdMvKissatRunMem`.
  have hCtxOf : ∀ {R_ad H ext ex mvEnv td mvTc le errSlot m},
      v2AdMvKissatRunMemUnsync ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
        pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
        H ext ex mvEnv td mvTc le errSlot m → ∃ R, (cell64 ctxRaw stRaw ⋆ R) m := by
    intro _ _ _ _ _ _ _ _ _ _ h
    rcases h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm⟩
    exact ⟨_, by unfold lkSfCtxMem at hm; fperm hm⟩
  have hSyncCellsOf : ∀ {R_ad H ext ex mvEnv td mvTc le errSlot m},
      v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
        pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
        H ext ex mvEnv td mvTc le errSlot m →
      (∃ R, (cell64 ctxRaw stRaw ⋆ R) m) ∧
      (∃ envV R, (cell64 (envRaw + 40#64) envV ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw envV) ⋆ R) m) := by
    intro _ H ext ex mvEnv td mvTc le errSlot m h
    have hVer := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    refine ⟨hCtxOf (un_mvKissat_to_unsync h), ?_⟩
    rcases h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm⟩
    obtain ⟨mE, mRest, hu, hd, hmE, hmRest⟩ := sep_iff.mp (by fperm hm :
      (lkEnvLiveMemVerCov H R_env envRaw envVer lkenv ⋆
       (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ _)) m)
    obtain ⟨_, ⟨Rv0, hRv0⟩, _⟩ := lkEnvLiveMemVerCov_to_ver hmE
    have h1 := sep_iff.mpr ⟨mE, mRest, hu, hd, hRv0, hmRest⟩
    unfold LkDecodeTcStateData.mem at h1; rw [hVer] at h1
    exact ⟨envVer, _, by fperm h1⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R_ad e lp eV lpsV safety le errSlot H ext ex mvEnv td mvTc m Q he hRe hlp hRlp hRun hCont
    refine hΨAd (Or.inl ⟨rfl, rfl⟩) ?_
    refine sfV2Ad_unsync_prefix_lift
      (f := lk_sf_v2_ad_check) (pre := [lk_sf_v2_free_tc])
      (post := [lk_sf_v2_ad_ensure_sort, lk_sf_v2_ad_is_prop, lk_sf_v2_ad_is_def_eq])
      (by rfl) (by decide) (by decide) rfl hRun.1 hRun.2.1 hRun.2.2.2.1 (hCtxOf hRun) ?_
    refine un_mvKissat_sync_step api hL1 hnd h1step hRun fun H1 td1 m1 hle1 _ hRun1 => ?_
    have ⟨hC1, hS1⟩ := hSyncCellsOf hRun1
    have hleFA : LkHeapLeOn (HeapReach H (rcSupp (rcFull R_env R_ad))) H H1 :=
      hle1.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega
    have hleE : LkHeapLeOn (HeapReach H (rcSupp R_env)) H H1 :=
      hle1.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd, rcFull] at hq ⊢; omega
    refine ⟨hC1, hS1, hAd4Sync.1
      (liveExprIn_mono_on hleFA (heapClosed_reach _ _) hRe he)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleFA
        (fun _ hq => TwoZoneReach.root hq) e hRe)
      (liveLpsIn_mono_on hleE (heapClosed_reach _ _) hRlp hlp)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleE
        (fun _ hq => TwoZoneReach.root hq) lp hRlp)
      hRun1 fun r H' ext' ex' mvEnv' td' mvTc' errOut m' hLe12 hRes hRun' =>
        hCont r H' ext' ex' mvEnv' td' mvTc' errOut m' (un_mask_leOn_trans hleE hLe12) hRes
          (un_mvKissat_to_unsync hRun')⟩
  · intro R_ad se oe seV safety le errSlot H ext ex mvEnv td mvTc m Q hse hRse hoe hRun hCont
    refine hΨAd (Or.inr (Or.inl ⟨rfl, rfl⟩)) ?_
    refine sfV2Ad_unsync_prefix_lift
      (f := lk_sf_v2_ad_ensure_sort) (pre := [lk_sf_v2_free_tc, lk_sf_v2_ad_check])
      (post := [lk_sf_v2_ad_is_prop, lk_sf_v2_ad_is_def_eq])
      (by rfl) (by decide) (by decide) rfl hRun.1 hRun.2.1 hRun.2.2.2.1 (hCtxOf hRun) ?_
    refine un_mvKissat_sync_step api hL1 hnd h1step hRun fun H1 td1 m1 hle1 _ hRun1 => ?_
    have ⟨hC1, hS1⟩ := hSyncCellsOf hRun1
    have hleFA : LkHeapLeOn (HeapReach H (rcSupp (rcFull R_env R_ad))) H H1 :=
      hle1.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega
    have hleE : LkHeapLeOn (HeapReach H (rcSupp R_env)) H H1 :=
      hle1.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd, rcFull] at hq ⊢; omega
    have hoe1 : oe = 0#64 ∨ (∃ oeV : LkExpr, LiveExprIn H1 oe oeV) ∧
        HeapReach H1 (rcSupp (rcFull R_env R_ad)) oe := by
      rcases hoe with rfl | ⟨⟨oeV, hoeV⟩, hRoe⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨oeV, liveExprIn_mono_on hleFA (heapClosed_reach _ _) hRoe hoeV⟩,
          UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleFA
            (fun _ hq => TwoZoneReach.root hq) oe hRoe⟩
    refine ⟨hC1, hS1, hAd4Sync.2.1
      (liveExprIn_mono_on hleFA (heapClosed_reach _ _) hRse hse)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleFA
        (fun _ hq => TwoZoneReach.root hq) se hRse)
      hoe1 hRun1 fun r H' ext' ex' mvEnv' td' mvTc' errOut m' hLe12 hRes hRun' =>
        hCont r H' ext' ex' mvEnv' td' mvTc' errOut m' (un_mask_leOn_trans hleE hLe12) hRes
          (un_mvKissat_to_unsync hRun')⟩
  · intro R_ad ty tyV safety le errSlot H ext ex mvEnv td mvTc m Q hty hRty hRun hCont
    refine hΨAd (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) ?_
    refine sfV2Ad_unsync_prefix_lift
      (f := lk_sf_v2_ad_is_prop)
      (pre := [lk_sf_v2_free_tc, lk_sf_v2_ad_check, lk_sf_v2_ad_ensure_sort])
      (post := [lk_sf_v2_ad_is_def_eq])
      (by rfl) (by decide) (by decide) rfl hRun.1 hRun.2.1 hRun.2.2.2.1 (hCtxOf hRun) ?_
    refine un_mvKissat_sync_step api hL1 hnd h1step hRun fun H1 td1 m1 hle1 _ hRun1 => ?_
    have ⟨hC1, hS1⟩ := hSyncCellsOf hRun1
    have hleFA : LkHeapLeOn (HeapReach H (rcSupp (rcFull R_env R_ad))) H H1 :=
      hle1.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega
    have hleE : LkHeapLeOn (HeapReach H (rcSupp R_env)) H H1 :=
      hle1.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd, rcFull] at hq ⊢; omega
    refine ⟨hC1, hS1, hAd4Sync.2.2.1
      (liveExprIn_mono_on hleFA (heapClosed_reach _ _) hRty hty)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleFA
        (fun _ hq => TwoZoneReach.root hq) ty hRty)
      hRun1 fun res H' ext' ex' mvEnv' td' mvTc' errOut m' hRes hLe12 hRun' =>
        hCont res H' ext' ex' mvEnv' td' mvTc' errOut m' hRes (un_mask_leOn_trans hleE hLe12)
          (un_mvKissat_to_unsync hRun')⟩
  · intro R_ad t s tV sV safety le errSlot H ext ex mvEnv td mvTc m Q ht hRt hs hRs hRun hCont
    refine hΨAd (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) ?_
    refine sfV2Ad_unsync_prefix_lift
      (f := lk_sf_v2_ad_is_def_eq)
      (pre := [lk_sf_v2_free_tc, lk_sf_v2_ad_check, lk_sf_v2_ad_ensure_sort,
        lk_sf_v2_ad_is_prop])
      (post := [])
      (by rfl) (by decide) (by decide) rfl hRun.1 hRun.2.1 hRun.2.2.2.1 (hCtxOf hRun) ?_
    refine un_mvKissat_sync_step api hL1 hnd h1step hRun fun H1 td1 m1 hle1 _ hRun1 => ?_
    have ⟨hC1, hS1⟩ := hSyncCellsOf hRun1
    have hleFA : LkHeapLeOn (HeapReach H (rcSupp (rcFull R_env R_ad))) H H1 :=
      hle1.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega
    have hleE : LkHeapLeOn (HeapReach H (rcSupp R_env)) H H1 :=
      hle1.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd, rcFull] at hq ⊢; omega
    refine ⟨hC1, hS1, hAd4Sync.2.2.2
      (liveExprIn_mono_on hleFA (heapClosed_reach _ _) hRt ht)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleFA
        (fun _ hq => TwoZoneReach.root hq) t hRt)
      (liveExprIn_mono_on hleFA (heapClosed_reach _ _) hRs hs)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleFA
        (fun _ hq => TwoZoneReach.root hq) s hRs)
      hRun1 fun res H' ext' ex' mvEnv' td' mvTc' errOut m' hRes hLe12 hRun' =>
        hCont res H' ext' ex' mvEnv' td' mvTc' errOut m' hRes (un_mask_leOn_trans hleE hLe12)
          (un_mvKissat_to_unsync hRun')⟩

/-! ## 3. Plain-Mode Unsync Adapter Wrapper (`v2AlignEnvInv` + `v2AlignTcInv`) -/

/-- Aligned Plain-mode (`hooks = 0#64`) execution invariant explicitly stated in terms of
`v2AlignEnvInv` and `v2AlignTcInv` with arbitrary outer `td.envVer` (equivalent to
`v2AdPlainRunMem`). -/
@[expose] def v2AdPlainAlignRunMem (rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64)
    (rest : Bag) (F_out : Mem 64 → Prop) (H : LkHeapMap) (ext : AllocMap) (ex : Bag)
    (ed : LkDecodeEnvData) (td : LkDecodeTcStateData) (le errSlot : BitVec 32)
    (m : Mem 64) : Prop :=
  rt ≠ 0#64 ∧ ctxRaw ≠ 0#64 ∧ opsRaw + 48#64 ≠ 0#64 ∧
  v2AlignEnvInv (H, ext) envRaw ed ∧ v2AlignTcInv (H, ext) stRaw envRaw td ∧
  v2HeapInv H (bagAdd ex (bagAdd ed.bag (bagAdd td.bag rest))) ∧
  UnivV2SimpleIndSafeSpecs.v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
    (lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
     lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out) ∧
  (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
   td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H, ext) envRaw ⋆
   lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
   lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out) m

/-- Equivalence between `v2AdPlainAlignRunMem` and `v2AdPlainRunMem`. -/
theorem v2AdPlainAlignRunMem_iff {rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {rest : Bag} {F_out : Mem 64 → Prop} {H : LkHeapMap} {ext : AllocMap} {ex : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} :
    v2AdPlainAlignRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out H ext ex ed
      td le errSlot m ↔
    v2AdPlainRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out H ext ex ed
      td le errSlot m :=
  ⟨fun ⟨h1, h2, h3, ⟨he1, he2⟩, ⟨ht1, ht2⟩, h6, h7, h8⟩ =>
    ⟨h1, h2, h3, he1, ht1, he2, ht2, h6, h7, h8⟩,
   fun ⟨h1, h2, h3, he1, ht1, he2, ht2, h6, h7, h8⟩ =>
    ⟨h1, h2, h3, ⟨he1, he2⟩, ⟨ht1, ht2⟩, h6, h7, h8⟩⟩

/-- **Piece 2a Plain-Mode Unsync Capstone (`v2AdPlain_4adapters_Γ1b_unsync`):**
discharges ALL `4` real compiled V2 TC adapters over `v2AdPlainAlignRunMem` (arbitrary outer
`td.envVer`, explicitly preserving `v2AlignEnvInv` and `v2AlignTcInv` with **ZERO `hΓ1b`**,
**ZERO `hCacheWfBridge`**, **ZERO `hTcClrC`**, **ZERO `td.envVer = ...`**!). -/
theorem v2AdPlain_4adapters_Γ1b_unsync
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ Ψ1b : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB)
    {rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {F_out : Mem 64 → Prop} :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    let ΓAd := sfV2AdTcEnv ro Ψ semL2 Γ1b
    (∀ {rest : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlot : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {ex : Bag}
        {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i64]},
      LiveExprIn H e eV → HeapReach H (fun q => 0 < rest q) e →
      LiveLpsIn H lp lpsV → HeapReach H (fun q => 0 < rest q) lp →
      v2AdPlainAlignRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out H ext ex
        ed td le errSlot m →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData)
          (errOut : BitVec 32) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        (r ≠ 0#64 → ∃ rV : LkExpr, LiveExprIn H' r rV) →
        v2AdPlainAlignRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex ed td' le
          errOut m' → Q (r, ()) m') →
      ΓAd "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {rest : Bag} {se oe : BitVec 64} {seV : LkExpr} {safety le errSlot : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {ed : LkDecodeEnvData}
        {td : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i64]},
      LiveExprIn H se seV → HeapReach H (fun q => 0 < rest q) se →
      (oe = 0#64 ∨ (∃ oeV : LkExpr, LiveExprIn H oe oeV) ∧ HeapReach H (fun q => 0 < rest q) oe) →
      v2AdPlainAlignRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out H ext ex
        ed td le errSlot m →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData)
          (errOut : BitVec 32) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        (r ≠ 0#64 → ∃ uV : LkLevel, LiveExprIn H' r (.sort uV)) →
        v2AdPlainAlignRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex ed td' le
          errOut m' → Q (r, ()) m') →
      ΓAd "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, se, oe, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {rest : Bag} {ty : BitVec 64} {tyV : LkExpr} {safety le errSlot : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {ed : LkDecodeEnvData}
        {td : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i32]},
      LiveExprIn H ty tyV → HeapReach H (fun q => 0 < rest q) ty →
      v2AdPlainAlignRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out H ext ex
        ed td le errSlot m →
      (∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData)
          (errOut : BitVec 32) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        v2AdPlainAlignRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out H' ext'
          ex ed td' le errOut m' → Q (res, ()) m') →
      ΓAd "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envRaw, safety, ty, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {rest : Bag} {t s : BitVec 64} {tV sV : LkExpr} {safety le errSlot : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {ed : LkDecodeEnvData}
        {td : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i32]},
      LiveExprIn H t tV → HeapReach H (fun q => 0 < rest q) t →
      LiveExprIn H s sV → HeapReach H (fun q => 0 < rest q) s →
      v2AdPlainAlignRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out H ext ex
        ed td le errSlot m →
      (∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData)
          (errOut : BitVec 32) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        v2AdPlainAlignRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out H' ext'
          ex ed td' le errOut m' → Q (res, ()) m') →
      ΓAd "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) := by
  have hP := v2AdPlain_4adapters_Γ1b_uncond (rt := rt) (envRaw := envRaw) (stRaw := stRaw)
    (ctxRaw := ctxRaw) (opsRaw := opsRaw) (pChk := pChk) (pES := pES) (pIP := pIP) (pDE := pDE)
    (pAI := pAI) (F_out := F_out) api ro Ψ Ψ1b hnd hB
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he hRe hlp hRlp hRun hCont
    exact hP.1 he hRe hlp hRlp (v2AdPlainAlignRunMem_iff.mp hRun)
      fun r H' ext' td' errOut m' hle hRes hRun' =>
        hCont r H' ext' td' errOut m' hle hRes (v2AdPlainAlignRunMem_iff.mpr hRun')
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hse hRse hoe hRun hCont
    exact hP.2.1 hse hRse hoe (v2AdPlainAlignRunMem_iff.mp hRun)
      fun r H' ext' td' errOut m' hle hRes hRun' =>
        hCont r H' ext' td' errOut m' hle hRes (v2AdPlainAlignRunMem_iff.mpr hRun')
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ hty hRty hRun hCont
    exact hP.2.2.1 hty hRty (v2AdPlainAlignRunMem_iff.mp hRun)
      fun res H' ext' td' errOut m' hle hRun' =>
        hCont res H' ext' td' errOut m' hle (v2AdPlainAlignRunMem_iff.mpr hRun')
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht hRt hs hRs hRun hCont
    exact hP.2.2.2 ht hRt hs hRs (v2AdPlainAlignRunMem_iff.mp hRun)
      fun res H' ext' td' errOut m' hle hRun' =>
        hCont res H' ext' td' errOut m' hle (v2AdPlainAlignRunMem_iff.mpr hRun')

end

#assert_std3 v2AdMvKissatRunMemUnsync
#assert_std3 v2AdMvKissat_4adapters_Γ1b_unsync
#assert_std3 v2AdPlainAlignRunMem
#assert_std3 v2AdPlainAlignRunMem_iff
#assert_std3 v2AdPlain_4adapters_Γ1b_unsync

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesUnsync
