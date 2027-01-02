/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksHitDefEq
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeEnvBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3a
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3b
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3c
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqInfer
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqSteps
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arbitrary-Circuit Live Kissat `lk_sf_v2_check_decl_hooks` — Shard 10b:
  Call 5 (`semL2 Γ1b "lk_tc_is_def_eq"` on `(akfValTy claimRet, akfThmType ... claimRet)`)
  (`SingleFile/UnivV2ArbCircuitDeclHooksCall5`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `XPost := False`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Proves **Call 5** of `lk_env_add_decl` (`.thmDecl`) in real compiled `semL2 Γ1b "lk_tc_is_def_eq"`
at **UNRESTRICTED `kf`** (including `kf = 128`) with **ZERO `hToCic`, ZERO `hHitToDyn`, ZERO
`hPrfTy`**:
- Dispatches REAL LIVE Kissat Mode-V `bv_solve_bytes_buf` HIT (via
  `akf_isDefEq_lit_call_liveHit_ok` inside `lean__tc_is_def_eq_app` arg 1),
- Returns `res = 1#32 → IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
  (akfValTyV claimRet) ((akfThmTypeV (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap
    claimRet)) (.sort .zero) ∧ AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap
    ...`!
- Returns `res ≠ 1#32 → SfTcMemSafeInvAtMemReachEx ...`!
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
    throwError "SingleFile.UnivV2ArbCircuitDeclHooksCall5 leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksCall5

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.Native.NatBytes
open LeanQbe.T.Std.Alloc.Spec
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Core.ProofsCoreAlgReplace (lkExprAppNumArgs)
open Env.Spec Env.ProofsWhnf
open Spec Spec.Model Spec.TcEnvMetaCastCore
open TypeChecker.Spec TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq TypeChecker.State
  TypeChecker.Engine
open TypeChecker.EngineWpCore
  (lkTcIsDefEqSpec leanTcIsDefEqSpec cWrapExpB mTcRt)
open TypeChecker.EngineWpCore2 (lkTcCoreRecFns)
open TypeChecker.EngineWpDefEq
  (leanTcIsDefEqAppSpec leanTcDefEqAppLoop)
open TypeChecker.EngineWpDefEq2
  (leanTcLazyDeltaReductionStepSpec leanTcLazyDeltaLoop leanTcLazyDeltaReductionSpec)
open TypeChecker.EngineWpDefEq3
  (lkTcDefEqExtFns leanTcIsDefEqCoreSpec leanTcDefEqCoreAfterBool leanTcDefEqCoreAfterDelta
   leanTcDefEqCoreFallbacks)
open TypeChecker.EngineWpFullRec
  (lkTcFullRecMod lkTcFullRecExterns lkTcFullRecEnv lkTcFullRecBelow_iff lkTcFullStepPrev
   lkTcFullRecEnv_core_intro lkTcFullRecEnv_defEqExt_intro
   lkTcFullRecMod_mem_core lkTcFullRecMod_mem_defEqExt lkTcFullRecMod_mem_whnfRem)
open TypeChecker.EngineWpWhnf (lkTcWhnfRemFns)
open TypeChecker.EngineWpState (SpecMono lkTcU64VecFreeSpec)
open Kernel Wp Wp2 FullWpCanon FullWpL2Api NativeBinWp NativeBinMulti KissatWitness
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp (UnivModeVBlob Bag)
open UnivDecodeHelpersWp7 (PinEntryTuple)
open UnivAddDeclOwned (LkEnvProbeWf)
open UnivTcCicUnifiedWpBase (SfUnifiedTcCfg)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull BufTok bufA bufF u64VecMem)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcTotalTermEnv (AllocFramedIn)
open UnivTcDefEqDeltaWpBase (lkExprTag)
open UnivTcDefEqDeltaWpBase (liveExprIn_lkObjTagSpec)
open UnivTcTotalTermBase (SfTcMemSafeCfg MsStep msStep_refl msStep_weaken_add1
  RcReachMs lkExprGetAppFn liveExprIn_msStep liveExprIn_ne_zero)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv sfAssemblyCore_whnfRecCompiledSpecs)
open UnivTcFullCicBase (TcCastMeta)
open UnivTcFullCicCastEnv (TrEnvCastB)
open UnivMetaIndPreserveWitnessHelpers (lkEqIndValW)
open UnivMpzBoundLeBase
open UnivMpzBoundLeReach
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm)
open UnivMpzBoundLePart3a (msReach_getAppNumArgs_ok)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcBudgetStepSoundBase (lkTcFullRecEnv_self_le_semL2)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2Layer1bGlue (sfMpzBoundLe_lift_clean_externs_Γ1b)
open UnivV2PinDynSem UnivV2PinDynKissat UnivV2KissatSoundCb
open UnivV2KissatSoundCbExec (lkEnvCovPinsCacheSound)
open UnivV2LiveKissatHitDefEqBase
  (khd_extInv_mono khd_extInv_framed khd_msStep_mask_trans khd_msStep_mask_trans_add1)
open UnivV2LiveKissatHitDefEqInfer
  (khds_tcStPool khds_tcStRt khds_recExit_inv khds_decObj_inv khds_ensureErr_inv)
open UnivV2LiveKissatHitDefEqSteps (khd_reduceNatNone_ok)
open UnivV2LiveKissatFileBase (KfEqEnvOk kfEvApp1)
open UnivV2LiveKissatFileOps (kf_dec1_ok kf_dec1N_ok)
open UnivV2LiveKissatFileTcDefEq (kf_rcReachMs_step kf_dataHasFVar_const kf_dataHasFVar_lit
  kf_dataHasFVar_app kf_hasFVar_zero_ok kf_isBoolTrue_nonConst_zero_ok kf_isDelta_induct_zero_ok
  kf_tryStrLit_nonLit_ok)
open UnivV2LiveKissatFileAccelKf (kf_msReach_envPin_mono)
open UnivV2LiveKissatFileDefEqHit (kfh_tr_det)
open UnivV2ArbCircuitKissatPin
open UnivV2ArbCircuitKissatBase
open UnivV2ArbCircuitDeclHooksBase
open UnivV2ArbCircuitDeclHooksCache
open UnivV2ArbCircuitDeclHooksOps
open UnivV2ArbCircuitDeclHooksTcCore
open UnivV2ArbCircuitDeclHooksTcCheck
open UnivV2ArbCircuitDeclHooksTcDefEq
open UnivV2ArbCircuitDeclHooksTcApps
open UnivV2ArbCircuitDeclHooksHitCore
open UnivV2ArbCircuitDeclHooksAccel
open UnivV2ArbCircuitDeclHooksHitDefEq
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

local macro "mfn" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

local macro "mext" : tactic =>
  `(tactic| (dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mfn))

/-! ## 1. `lean__tc_is_def_eq_app(valTy, thmType)` with Live Kissat Arg-1 HIT (depth `12`) -/

private theorem kfc5_array64_dom_eq :
    ∀ {p : BitVec 64} {xs ys : List (BitVec 64)} {m1 m2 : Mem 64},
      xs.length = ys.length → array64 p xs m1 → array64 p ys m2 → ∀ q, q ∈ m1 ↔ q ∈ m2
  | _, [], [], m1, m2, _, h1, h2 => by
    simp only [array64_nil] at h1 h2; rw [emp_iff.mp h1, emp_iff.mp h2]; exact fun _ => Iff.rfl
  | _, _ :: _, [], _, _, hl, _, _ => by simp at hl
  | _, [], _ :: _, _, _, hl, _, _ => by simp at hl
  | p, _ :: xs, _ :: ys, _, _, hl, h1, h2 => by
    simp only [array64_cons] at h1 h2
    obtain ⟨a1, b1, rfl, _, ha1, hb1⟩ := sep_iff.mp h1
    obtain ⟨a2, b2, rfl, _, ha2, hb2⟩ := sep_iff.mp h2
    have hdomA : ∀ z, z ∈ a1 ↔ z ∈ a2 := fun z => by
      have e1 : a1 = (scalarToBytes i64 _).At p := ha1.symm
      have e2 : a2 = (scalarToBytes i64 _).At p := ha2.symm
      rw [e1, e2, mem_At_iff, mem_At_iff, scalarToBytes_length, scalarToBytes_length]
    have hdomB := kfc5_array64_dom_eq (by simpa using hl) hb1 hb2
    intro q
    exact Std.ExtHashMap.mem_union_iff.trans ((or_congr (hdomA q) (hdomB q)).trans
      Std.ExtHashMap.mem_union_iff.symm)

/-- Exact 3-argument `lk_tc_u64_vec_fill_fwd` on `.app (.app (.app fE a0) a1) a2`, returning
`ptrs = [p0, p1, p2]` with exact `LiveExprIn` & `RcReachMs` for each argument! -/
private theorem kfh_u64VecFillFwd_3_ok
    {progBytes fuelBytes : List UInt8} {pinWorkCap : Nat} {bud env oc lkenv cfg rawBase extInv Ψ H R
      R_src A F d k e fE a0 a1 a2 data capB old m}
    {Q : Post [i64]}
    (hm : AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv cfg
      rawBase extInv H R
      (bufA A data capB) (bufF data capB old F) d k m)
    (he : LiveExprIn H e (.app (.app (.app fE a0) a1) a2))
    (hRe : RcReachMs cfg.R_env R_src H e)
    (_hfNotApp : ∀ f' a', fE ≠ .app f' a')
    (hd0 : data ≠ 0#64) (hold : old.length = 3)
    (hQ : ∀ hd p0 p1 p2 m',
      LiveExprIn H hd fE → RcReachMs cfg.R_env R_src H hd →
      LiveExprIn H p0 a0 → RcReachMs cfg.R_env R_src H p0 →
      LiveExprIn H p1 a1 → RcReachMs cfg.R_env R_src H p1 →
      LiveExprIn H p2 a2 → RcReachMs cfg.R_env R_src H p2 →
      AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv cfg
        rawBase extInv H R
        (bufA A data capB) (bufF data capB [p0, p1, p2] F) d k m' → Q (hd, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_u64_vec_fill_fwd" [i64, i64, i64] [i64]
      (e, data, 3#64, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFillFwd
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
    hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let A_b := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  rw [bufF, ite_eq_right hd0] at hmF
  obtain ⟨mV, mB0, huF, hdF, hmV, hmB0⟩ := sep_iff.mp hmF
  unfold u64VecMem at hmV
  obtain ⟨mArr, mTail, huV, hdV, hmArr, hmTail⟩ := sep_iff.mp hmV
  let Core : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_b (bufA A data capB)) ⋆
    msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt
  have hmCoreF : (Eq mF ⋆ Core) m := by dsimp only [Core, A_b]; fperm hmem
  have hmF3 : ((Eq mArr ⋆ Eq mTail) ⋆ Eq mB0) mF :=
    sep_iff.mpr ⟨mV, mB0, huF, hdF, sep_iff.mpr ⟨mArr, mTail, huV, hdV, rfl, rfl⟩, rfl⟩
  have hmAll3 : (Eq mArr ⋆ (Eq mTail ⋆ Eq mB0 ⋆ Core)) m := by
    have h0 := sep_mono (P := Eq mF) (fun _ h => h ▸ hmF3) hmCoreF; fperm h0
  obtain ⟨mArr0, mSp, huSp, hdSp, hmArr0, hmSp⟩ := sep_iff.mp hmAll3
  have hmArr0Eq : mArr0 = mArr := hmArr0.symm; subst mArr0
  have hinvSp : LkLiveHeapInv cfg.rt H mSp :=
    UnivMpzBoundLeCache.lkLiveHeapInv_of_sub
      (UnivTcCicEnvWpZoneEx.lkTwoZoneExt_to_liveHeapInv (by dsimp only [Core] at hmSp; fperm hmSp)
        hcsSz) hSub.1
  rcases he with ⟨e2, p2, hc3, he2, hp2⟩
  rcases he2 with ⟨e1, p1, hc2, he1, hp1⟩
  rcases he1 with ⟨hd, p0, hc1, hhd, hp0⟩
  have hRe2 : RcReachMs cfg.R_env R_src H e2 :=
    UnivTcTotalTermBase.rcReachMs_child_ctor hRe hc3 (by simp)
  have hRp2 : RcReachMs cfg.R_env R_src H p2 :=
    UnivTcTotalTermBase.rcReachMs_child_ctor hRe hc3 (by simp)
  have hRe1 : RcReachMs cfg.R_env R_src H e1 :=
    UnivTcTotalTermBase.rcReachMs_child_ctor hRe2 hc2 (by simp)
  have hRp1 : RcReachMs cfg.R_env R_src H p1 :=
    UnivTcTotalTermBase.rcReachMs_child_ctor hRe2 hc2 (by simp)
  have hRhd : RcReachMs cfg.R_env R_src H hd :=
    UnivTcTotalTermBase.rcReachMs_child_ctor hRe1 hc1 (by simp)
  have hRp0 : RcReachMs cfg.R_env R_src H p0 :=
    UnivTcTotalTermBase.rcReachMs_child_ctor hRe1 hc1 (by simp)
  have hAppStep : ∀ {q qf qa} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty q 5 [qf, qa] sc →
      (∃ R0, (cell64 (q + 8#64) qf ⋆ R0) mSp) ∧
      (∃ R1, (cell64 (q + 16#64) qa ⋆ R1) mSp) := by
    intro q qf qa sc hc
    obtain ⟨_, _, _, _, _, hm0⟩ := UnivTcCicEnvWpBase.liveCtor_sep hinvSp hc
    rw [array64_cons, array64_cons, array64_nil] at hm0
    exact ⟨⟨_, by fperm hm0⟩,
      ⟨_, by simp only [BitVec.add_assoc] at hm0; fperm hm0⟩⟩
  obtain ⟨⟨R3a, hm3a⟩, ⟨R3b, hm3b⟩⟩ := hAppStep hc3
  obtain ⟨⟨R2a, hm2a⟩, ⟨R2b, hm2b⟩⟩ := hAppStep hc2
  obtain ⟨⟨R1a, hm1a⟩, ⟨R1b, hm1b⟩⟩ := hAppStep hc1
  have hsp : TypeChecker.EngineWpState.lkAppRevArgsMem mSp e hd [p2, p1, p0] :=
    ⟨e2, R3a, R3b, hm3a, hm3b, ⟨e1, R2a, R2b, hm2a, hm2b, ⟨hd, R1a, R1b, hm1a, hm1b, rfl⟩⟩⟩
  have hmSplit : (array64 data old ⋆ Eq mSp) m := sep_iff.mpr ⟨mArr, mSp, huSp, hdSp, hmArr, rfl⟩
  unfold TypeChecker.EngineWpState.lkTcU64VecFillFwdSpec
  refine ⟨hd, [p2, p1, p0], old, mSp, Eq mSp, rfl, hold, by decide, hsp, rfl, hmSplit,
    fun m' hm' => ?_⟩
  obtain ⟨mArr', mSp', hu', hd', hmArr', hmSp'⟩ := sep_iff.mp hm'
  have hmSpEq : mSp' = mSp := hmSp'.symm; subst hmSpEq
  have hdomArr : ∀ q, q ∈ mArr ↔ q ∈ mArr' := by
    have hlen : old.length = ([p0, p1, p2] : List (BitVec 64)).length := by simpa using hold
    exact kfc5_array64_dom_eq hlen hmArr hmArr'
  have hm'3 : (((Eq mArr' ⋆ Eq mTail) ⋆ Eq mB0) ⋆ Core) m' := by
    have h0 : (Eq mArr' ⋆ (Eq mTail ⋆ Eq mB0 ⋆ Core)) m' :=
      sep_iff.mpr ⟨mArr', mSp', hu', hd', rfl, hmSp⟩
    fperm h0
  obtain ⟨mFNew, mCore', huNew, hdNew, hmFNew, hmCore'⟩ := sep_iff.mp hm'3
  obtain ⟨mVNew, mB0', huF', hdF', hmVNew, hmB0'⟩ := sep_iff.mp hmFNew
  have hmB0Eq : mB0' = mB0 := hmB0'.symm; subst hmB0Eq
  obtain ⟨mArr'', mTail', huV', hdV', hmArr'', hmTail'⟩ := sep_iff.mp hmVNew
  have hmArr''Eq : mArr'' = mArr' := hmArr''.symm; subst hmArr''Eq
  have hmTail'Eq : mTail' = mTail := hmTail'.symm; subst hmTail'Eq
  have hdomF : ∀ q, q ∈ mF ↔ q ∈ mFNew := fun q => by
    have h1 : mV ∪ mB0' = mF := huF; have h2 : mArr ∪ mTail' = mV := huV
    have h3 : mVNew ∪ mB0' = mFNew := huF'; have h4 : mArr'' ∪ mTail' = mVNew := huV'
    rw [← h1, ← h2, ← h3, ← h4]; simp only [Std.ExtHashMap.mem_union_iff, hdomArr q]
  have hAF' : AllocFramedIn (bufA A data capB) mFNew :=
    UnivTcTotalTermEnv.allocFramedIn_dom_eq hdomF hAF
  have hmVNew' : u64VecMem data capB [p0, p1, p2] mVNew := by
    unfold u64VecMem; rw [show ([p0, p1, p2] : List (BitVec 64)).length = old.length by
      simpa using hold.symm]
    exact sep_iff.mpr ⟨mArr'', mTail', huV', hdV', hmArr', hmTail⟩
  have hmFNew' : bufF data capB [p0, p1, p2] F mFNew := by
    rw [bufF, ite_eq_right hd0]; exact sep_iff.mpr ⟨mVNew, mB0', huF', hdF', hmVNew', hmB0⟩
  have hmFin : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
      (allocMapUnion A_b (bufA A data capB)) ⋆
      (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mFNew)) m' := by
    have h0 : (Eq mFNew ⋆ Core) m' := sep_iff.mpr ⟨mFNew, mCore', huNew, hdNew, rfl, hmCore'⟩
    dsimp only [Core] at h0; fperm h0
  exact hQ hd p0 p1 p2 m' hhd hRhd hp0 hRp0 hp1 hRp1 hp2 hRp2
    ⟨mFNew, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
     hC, hmFNew', hAF', UnivTcTotalTermEnv.allocFramedIn_to_extFramed hAF', hmExt, hmEnv,
     hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc,
     hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx, hmFin⟩

private theorem kfc5_buf_rd3 {progBytes fuelBytes : List UInt8} {pinWorkCap : Nat} {bud env oc lkenv
    cfg rawBase extInv H R A F d k
    data capB p0 p1 p2 m}
    (hm : AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv cfg
      rawBase extInv H R
      (bufA A data capB) (bufF data capB [p0, p1, p2] F) d k m)
    (hd0 : data ≠ 0#64) :
    (∃ R0, (cell64 (data + 0#64 * 8#64) p0 ⋆ R0) m) ∧
    (∃ R1, (cell64 (data + 1#64 * 8#64) p1 ⋆ R1) m) ∧
    (∃ R2, (cell64 (data + 2#64 * 8#64) p2 ⋆ R2) m) := by
  rcases hm with ⟨mF, _, _, _, _, _, _, _, _, _, _, _, _, _, hmF, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
  rw [bufF, ite_eq_right hd0] at hmF
  unfold u64VecMem at hmF
  rw [array64_cons, array64_cons, array64_cons, array64_nil] at hmF
  have hAll := sep_mono (P := Eq mF) (fun _ h => h ▸ hmF) (by fperm hmem : (Eq mF ⋆ _) m)
  refine ⟨⟨_, by rw [show data + 0#64 * 8#64 = data by simp]; fperm hAll⟩,
          ⟨_, by rw [show (1#64 : BitVec 64) * 8#64 = 8#64 by decide]; fperm hAll⟩,
          ⟨_, by rw [show (2#64 : BitVec 64) * 8#64 = 8#64 + 8#64 by decide, ← BitVec.add_assoc]
                 fperm hAll⟩⟩

private theorem kfc5_isDefEqApp_valTy_thmType_liveHit_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_in Ψ Ψ1b : CodeSpecEnv)
    (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    {kB : Nat} (hkB5 : minFloor + 5 * stepCost ≤ kB) (hkBmax : kB ≤ maxB)
    {progBytes fuelBytes : List UInt8} {pinWorkCap stubRet : Nat}
    (hFit : progBytes.length + fuelBytes.length + pinWorkCap ≤ qbe3MaxBytes)
    (hStub : ∀ rc : UInt64,
      NativeBinAlignedSlabIndep bvSolveVerifiedBin
        (ByteArray.mk progBytes.toArray) (ByteArray.mk fuelBytes.toArray) pinWorkCap rc →
      rc.toNat = stubRet)
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {okV : List LkName → Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv (fun _ => 0) okV)
    (cfgMs : SfTcMemSafeCfg)
    (hCfgEq : cfgMs.tc = cfg.base.tc ∧ cfgMs.st = cfg.base.st ∧ cfgMs.rt = cfg.base.rt ∧
      cfgMs.pool = cfg.base.pool ∧ cfgMs.envP = cfg.base.envP ∧ cfgMs.envVer = cfg.base.envVer ∧
      cfgMs.hooks = cfg.base.hooks ∧ cfgMs.defSafety = cfg.base.defSafety ∧
      cfgMs.natMax = cfg.base.natMax ∧ cfgMs.M = 0 ∧
      cfgMs.R_env = cfg.R_env ∧ cfgMs.lkenv = lkenv)
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec t s : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rest : Bag}
    {rawBase rawOuter A : AllocMap} {F_outer F : Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {kf claimRet : Nat} {m : Mem 64}
    {Q : Post [.bool, .bool, i32]}
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hHooksNe : cfg.base.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hEnvPin : ∀ mEnv, cfgMs.envMemPin mEnv →
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv)
    (hEnvProbe : ∀ mEnv, cfgMs.envMemPin mEnv →
      ∀ es cap slots R0, (cell64 cfgMs.envP es ⋆ cell64 (cfgMs.envP + 8#64) cap ⋆
        Env.Spec.lkEnvEntriesMem es slots ⋆ R0) mEnv →
        slots.length = cap.toNat →
        LkEnvProbeWf (slots.map UnivTcCicEnvWpBase.lkEnvEntryToSlot))
    (hHeapPinOut : ∀ H_r, cfgMs.heapEnvPin H_r)
    (hPinsEq : mvM.pins =
      ((kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet).map fun p
        => ⟨p.name, p.expected, p.pinKind⟩))
    (hEvEq : mvM.evalWpName = some (lkStrName1 "evalNativeBinRc"))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes)
      pinWorkCap stubRet))
    (hRecs : V2ArbKissatPinnedEnvRecsOk (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap
      stubRet bud env) (hEqEnv : KfEqEnvOk bud lkenv)
    (hm : AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv cfgMs
      rawBase
      (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
        mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
        rawOuter F_outer 0#32) H R A F 0 kf m)
    (ht : LiveExprIn H t (akfValTy claimRet)) (hs : LiveExprIn H s ((akfThmType (encodeBytes
      progBytes) (encodeBytes fuelBytes) pinWorkCap claimRet)))
    (hRt : RcReachMs cfgMs.R_env R H t) (hRs : RcReachMs cfgMs.R_env R H s)
    (hQ : ∀ ok eq ec H' m',
      let cfgMsOut : SfTcMemSafeCfg :=
        { cfgMs with envMemPin := lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins }
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (ok = false → SfTcMemSafeInvAtMemReachEx cfgMsOut rawBase
        (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
          mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
          rawOuter F_outer 0#32) H' R A F 0 kf m') →
      (ok = true →
        AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv
          cfgMsOut rawBase
          (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt
            hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM
            rest rawOuter F_outer 0#32) H' R A F 0 kf m' ∧
        (eq = true → IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
          (akfValTyV claimRet) ((akfThmTypeV (encodeBytes progBytes) (encodeBytes fuelBytes)
            pinWorkCap claimRet)) (.sort .zero))) →
      Q (ok, eq, ec, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    lkTcFullRecEnv (semAt Γ1b kB) 12 "lean__tc_is_def_eq_app" [i64, i64, i64, i64]
      [.bool, .bool, i32] (cfgMs.rt, cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γext := semAt Γ1b kB
  let extInv := SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx
    tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
    rawOuter F_outer 0#32
  let cfgMsOut : SfTcMemSafeCfg :=
    { cfgMs with envMemPin := lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins }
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
  have hExtF : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0) :=
    fun h => khd_extInv_framed h
  have hFnApp : lean__tc_is_def_eq_app ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mfn
  have hFnDeq : lean__tc_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  refine lkTcFullRecEnv_defEqExt_intro hFnApp ?_
  change leanTcIsDefEqAppSpec (lkTcFullStepPrev Γext 11) (cfgMs.rt, cfgMs.tc, t, s, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [leanTcIsDefEqAppSpec]
  have hinv := msReach_to_liveHeapInv (akf_inv_to_ms hm)
  have hTag5 := fun {p eE} (hp : LiveExprIn H p eE) (ht5 : BitVec.ofNat 32 (lkExprTag eE) = 5#32) =>
    hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide) (by decide)
      (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
        (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 5#32 ∧ m' = m) hinv hp ⟨ht5, rfl⟩))
  refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (hTag5 ht rfl), ?_⟩
  rintro ⟨_, ⟨⟩⟩ m0a ⟨rfl, hm0a⟩; subst m0a; rw [ite_eq_right (by decide)]
  refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (hTag5 hs rfl), ?_⟩
  rintro ⟨_, ⟨⟩⟩ m0b ⟨rfl, hm0b⟩; subst m0b; rw [ite_eq_right (by decide)]
  -- Collect `t`'s 3 app args `[tU64, tLit1, tLit2]`
  dsimp only [TypeChecker.EngineWpCore.collectAppArgsSpec]
  have hNumT := hLiftExt (ex := Extern.mk "lk_expr_get_app_num_args" [i64] [i64]) (by mext)
    (by decide) (by decide)
    (msReach_getAppNumArgs_ok (Q := fun (n, ()) m' => m' = m ∧ n = 3#64) (akf_inv_to_ms hm) ht
      fun n hn _ _ _ => ⟨rfl, BitVec.eq_of_toNat_eq (by
        simpa [akfValTy, lkExprAppNumArgs] using hn)⟩)
  refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_get_app_num_args" [i64] [i64]) (by mext) hNumT, ?_⟩
  rintro ⟨_, ⟨⟩⟩ m1 ⟨hm1, rfl⟩; subst m1; rw [ite_eq_right (by decide)]
  refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_u64_vec_alloc" [i64, i64, i64] [i64]) (by mext)
    (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_alloc" [i64, i64, i64] [i64]) (by mext) (by decide)
      (by decide) (akf_u64VecAlloc_ok hm (by decide) fun tData m2 hAlT => ?_)), fun _ _ hp => hp⟩
  rcases hAlT with ⟨rfl, hI2⟩ | ⟨capT, oldT, htD0, holdT, _, htokT, hI2⟩
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    exact akf_failOom_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI2
      fun ec m3 hI3 => ⟨fun () m' => m' = m3,
        hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
          (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext) (by decide)
            (by decide) (sfMpzBoundLe_lift_asm
              (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFree _ _ _ _
              (by dsimp only [lkTcU64VecFreeSpec]; rw [ite_eq_left rfl]))),
        fun () m3a hm3a => hm3a ▸ ⟨fun () m' => m' = m3,
          hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
            (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext) (by decide)
              (by decide) (sfMpzBoundLe_lift_asm
                (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFree _ _ _ _
                (by dsimp only [lkTcU64VecFreeSpec]; rw [ite_eq_left rfl]))),
          fun () m3b hm3b => hm3b ▸ hQ false false ec H m3 (msStep_refl _ _ _)
            (fun _ => kf_msReach_envPin_mono hEnvPin (akf_inv_to_ms hI3)) (fun h => by cases h)⟩⟩
  · rw [ite_eq_right htD0]
    refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_u64_vec_fill_fwd" [i64, i64, i64] [i64]) (by mext)
      (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_fill_fwd" [i64, i64, i64] [i64]) (by mext)
        (by decide) (by decide)
        (kfh_u64VecFillFwd_3_ok hI2 ht hRt (fun _ _ h => by cases h) htD0 holdT
          fun tFn t0 t1 t2 m3 htFn hRtFn ht0 hRt0 ht1 hRt1 ht2 hRt2 hI3 => ?_)),
      fun _ _ hp => hp⟩
    dsimp only; rw [ite_eq_right (liveExprIn_ne_zero htFn)]
    have htokT' : BufTok A tData capT [t0, t1, t2] := fun h => by
      obtain ⟨h1, h2, h3, h4⟩ := htokT h
      exact ⟨h1, h2, by simpa [holdT] using h3, h4⟩
    -- Collect `s`'s 3 app args `[sU64, sCall, sLit]`
    have hNumS := hLiftExt (ex := Extern.mk "lk_expr_get_app_num_args" [i64] [i64]) (by mext)
      (by decide) (by decide)
      (msReach_getAppNumArgs_ok (Q := fun (n, ()) m' => m' = m3 ∧ n = 3#64) (akf_inv_to_ms hI3) hs
        fun n hn _ _ _ => ⟨rfl, BitVec.eq_of_toNat_eq (by
          simpa [akfThmType, lkExprAppNumArgs] using hn)⟩)
    refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_get_app_num_args" [i64] [i64]) (by mext) hNumS, ?_⟩
    rintro ⟨_, ⟨⟩⟩ m3a ⟨hm3a, rfl⟩; subst m3a; rw [ite_eq_right (by decide)]
    refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_u64_vec_alloc" [i64, i64, i64] [i64]) (by mext)
      (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_alloc" [i64, i64, i64] [i64]) (by mext) (by decide)
        (by decide) (akf_u64VecAlloc_ok hI3 (by decide) fun sData m4 hAlS => ?_)),
      fun _ _ hp => hp⟩
    rcases hAlS with ⟨rfl, hI4⟩ | ⟨capS, oldS, hsD0, holdS, _, htokS, hI4⟩
    · rw [ite_eq_left rfl, ite_eq_left rfl]
      exact akf_failOom_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI4
        fun ec m5 hI5 => ⟨fun () m' => m' = m5,
          hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
            (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext) (by decide)
              (by decide) (sfMpzBoundLe_lift_asm
                (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFree _ _ _ _
                (by dsimp only [lkTcU64VecFreeSpec]; rw [ite_eq_left rfl]))),
          fun () m5a hm5a => hm5a ▸ ⟨_, hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] [])
            (by mext) (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
              (by decide) (by decide) (akf_u64VecFree_ok hExtF htokT' hI5 fun m6 hI6 =>
                hQ false false ec H m6 (msStep_refl _ _ _)
                  (fun _ => kf_msReach_envPin_mono hEnvPin (akf_inv_to_ms hI6))
                  (fun h => by cases h))), fun _ _ hp => hp⟩⟩
    · rw [ite_eq_right hsD0]
      refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_u64_vec_fill_fwd" [i64, i64, i64] [i64]) (by mext)
        (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_fill_fwd" [i64, i64, i64] [i64]) (by mext)
          (by decide) (by decide)
          (kfh_u64VecFillFwd_3_ok hI4 hs hRs (fun _ _ h => by cases h) hsD0 holdS
            fun sFn s0 s1 s2 m5 hsFn hRsFn hs0 hRs0 hs1 hRs1 hs2 hRs2 hI5 => ?_)),
        fun _ _ hp => hp⟩
      dsimp only; rw [ite_eq_right (liveExprIn_ne_zero hsFn)]
      have htokS' : BufTok (bufA A tData capT) sData capS [s0, s1, s2] := fun h => by
        obtain ⟨h1, h2, h3, h4⟩ := htokS h
        exact ⟨h1, h2, by simpa [holdS] using h3, h4⟩
      let A2 := bufA (bufA A tData capT) sData capS
      let F2 := bufF sData capS [s0, s1, s2] (bufF tData capT [t0, t1, t2] F)
      have hFreeBothMs : ∀ {H' m' ec},
          MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
          SfTcMemSafeInvAtMemReachEx cfgMsOut rawBase extInv H' R A2 F2 0 kf m' →
          TypeChecker.EngineWpCore.cCall0 (lkTcFullStepPrev Γext 11) "lk_tc_u64_vec_free"
            [i64, i64] (cfgMs.rt, sData, ())
            (TypeChecker.EngineWpCore.cCall0 (lkTcFullStepPrev Γext 11) "lk_tc_u64_vec_free"
              [i64, i64] (cfgMs.rt, tData, ()) (fun m'' => Q (false, false, ec, ()) m'')) m' :=
        fun {_ _ ec} hMs' hI' =>
          ⟨_, hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
            (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext) (by decide)
              (by decide) (sfMpzBoundLe_lift_asm
                (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFree _ _ _ _
                (UnivMpzBoundLePart2.msReach_u64VecFree_spec_pub (cfg := cfgMsOut) htokS' hI'
                  hExtF fun m6 hI6 =>
                  ⟨_, hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
                    (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
                      (by decide) (by decide) (sfMpzBoundLe_lift_asm
                        (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFree _ _ _ _
                        (UnivMpzBoundLePart2.msReach_u64VecFree_spec_pub (cfg := cfgMsOut) htokT'
                          hI6 hExtF fun m7 hI7 => hQ false false ec _ m7 hMs' (fun _ => hI7)
                            (fun h => by cases h)))), fun _ _ hp => hp⟩))), fun _ _ hp => hp⟩
      have hFreeBothKf : ∀ {H' m' eq},
          MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
          AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv
            cfgMsOut rawBase extInv H' R A2 F2 0 kf m' →
          (eq = true → IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
            (akfValTyV claimRet) ((akfThmTypeV (encodeBytes progBytes) (encodeBytes fuelBytes)
              pinWorkCap claimRet)) (.sort .zero)) →
          TypeChecker.EngineWpCore.cCall0 (lkTcFullStepPrev Γext 11) "lk_tc_u64_vec_free"
            [i64, i64] (cfgMs.rt, sData, ())
            (TypeChecker.EngineWpCore.cCall0 (lkTcFullStepPrev Γext 11) "lk_tc_u64_vec_free"
              [i64, i64] (cfgMs.rt, tData, ()) (fun m'' => Q (true, eq, 0#32, ()) m'')) m' :=
        fun {_ _ eq} hMs' hI' hDef =>
          ⟨_, hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
            (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext) (by decide)
              (by decide) (akf_u64VecFree_ok (cfg := cfgMsOut) hExtF htokS' hI' fun m6 hI6 =>
                ⟨_, hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
                  (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
                    (by decide) (by decide) (akf_u64VecFree_ok (cfg := cfgMsOut) hExtF htokT' hI6
                      fun m7 hI7 => hQ true eq 0#32 _ m7 hMs' (fun h => by cases h)
                        fun _ => ⟨hI7, hDef⟩)), fun _ _ hp => hp⟩)), fun _ _ hp => hp⟩
      have hRdBoth : ∀ {cfgX : SfTcMemSafeCfg} {H' m'},
          AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv cfgX
            rawBase extInv H' R A2 F2 0 kf m' →
          ((∃ R0, (cell64 (tData + 0#64 * 8#64) t0 ⋆ R0) m') ∧
           (∃ R1, (cell64 (tData + 1#64 * 8#64) t1 ⋆ R1) m') ∧
           (∃ R2, (cell64 (tData + 2#64 * 8#64) t2 ⋆ R2) m')) ∧
          ((∃ R0, (cell64 (sData + 0#64 * 8#64) s0 ⋆ R0) m') ∧
           (∃ R1, (cell64 (sData + 1#64 * 8#64) s1 ⋆ R1) m') ∧
           (∃ R2, (cell64 (sData + 2#64 * 8#64) s2 ⋆ R2) m')) := by
        intro cfgX H' m' hI'
        refine ⟨?_, kfc5_buf_rd3 hI' hsD0⟩
        rcases hI' with ⟨mF, _, _, _, _, _, _, _, _, _, _, _, _, _, hmF, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
        dsimp only [F2] at hmF
        rw [bufF, ite_eq_right hsD0, bufF, ite_eq_right htD0] at hmF
        unfold u64VecMem at hmF
        simp only [array64_cons, array64_nil] at hmF
        have hAll := sep_mono (P := Eq mF) (fun _ h => h ▸ hmF) (by fperm hmem : (Eq mF ⋆ _) m')
        exact ⟨⟨_, by rw [show tData + 0#64 * 8#64 = tData by simp]; fperm hAll⟩,
               ⟨_, by rw [show (1#64 : BitVec 64) * 8#64 = 8#64 by decide]; fperm hAll⟩,
               ⟨_, by rw [show (2#64 : BitVec 64) * 8#64 = 8#64 + 8#64 by decide,
                        ← BitVec.add_assoc]; fperm hAll⟩⟩
      -- Head comparison: `lean__tc_is_def_eq(Eq.{1}, Eq.{1})` (depth `3`, quick-eqv!)
      let Qhd : Post [.bool, .bool, i32] := fun (okF, feq, _, ()) m6 => ∃ H6,
        MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H6) ∧
        (okF = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H6 R A2 F2 0 kf m6) ∧
        (okF = true → feq = true ∧ AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes)
          pinWorkCap bud env oc lkenv cfgMs rawBase extInv H6 R A2 F2 0 kf m6)
      refine ⟨Qhd, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnDeq),
        (lkTcFullRecBelow_iff Γext 12 _ _ _ _ _ _ _).mpr ⟨3, by omega, by
          obtain ⟨⟨_, vcEq_ty⟩, hEqC, _, huvEq, _⟩ := hTr.consts_tr _ _ hEqEnv.1
          simp only [lkEqIndValW, LkConstInfo.toConstantVal, List.length_cons,
            List.length_nil] at huvEq; subst huvEq
          exact akf_leanIsDefEq_quickEqv_ok (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
            hLiftExt hI5 htFn hsFn (by simp [LkExpr.eqv, LkExpr.eqWith]) (.const rfl)
            (.constDF hEqC rfl rfl (fun l hl => by simp at hl; subst hl; trivial)
              (fun l hl => by simp at hl; subst hl; trivial)
              (VLevel.listEquiv_refl [.succ .zero]) hEqEnv.2.2.1)
            fun okF feq _ H6 m6 hMs6 hI6 hT => ⟨H6, hMs6, fun _ => akf_inv_to_ms hI6,
              fun hok => ⟨hT hok, hI6⟩⟩⟩⟩, ?_⟩
      rintro ⟨okF, feq, errF, ⟨⟩⟩ m6 ⟨H6, hMs6, hF6, hT6⟩
      cases okF
      · simp only [↓reduceIte]; exact hFreeBothMs hMs6 (kf_msReach_envPin_mono hEnvPin (hF6 rfl))
      · simp only [Bool.true_eq_false, ↓reduceIte]
        obtain ⟨rfl, hI6⟩ := hT6 rfl; simp only [Bool.true_eq_false, ↓reduceIte]
        rw [ite_eq_right (by decide)]
        -- Arg loop (`4` iterations: `i = 0, 1, 2, 3`)!
        refine ⟨4, ?_⟩; dsimp only [leanTcDefEqAppLoop]
        -- Iteration 0 (`UInt64 == UInt64`):
        rw [ite_eq_left (by decide)]
        obtain ⟨⟨⟨Rt0, hmt0⟩, _, _⟩, ⟨⟨Rs0, hms0⟩, _, _⟩⟩ := hRdBoth hI6
        refine ⟨t0, Rt0, hmt0, s0, Rs0, hms0, ?_⟩
        have ht0_6 : LiveExprIn H6 t0 (.const (lkStrName1 "Nat") []) :=
          liveExprIn_mask_iff.mp (liveExprIn_msStep hMs6 (rcReachMs_mask_iff.mpr hRt0)
            (liveExprIn_mask_iff.mpr ht0))
        have hs0_6 : LiveExprIn H6 s0 (.const (lkStrName1 "Nat") []) :=
          liveExprIn_mask_iff.mp (liveExprIn_msStep hMs6 (rcReachMs_mask_iff.mpr hRs0)
            (liveExprIn_mask_iff.mpr hs0))
        let Qa0 : Post [.bool, .bool, i32] := fun (ok0, eq0, _, ()) m7 => ∃ H7,
          MsStep cfgMs.R_env R (lkHeapMaskTwoZone H6) (lkHeapMaskTwoZone H7) ∧
          (ok0 = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H7 R A2 F2 0 kf m7) ∧
          (ok0 = true → eq0 = true ∧
            AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv
              cfgMs rawBase extInv H7 R A2 F2 0 kf m7)
        refine ⟨Qa0, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnDeq),
          (lkTcFullRecBelow_iff Γext 12 _ _ _ _ _ _ _).mpr ⟨3, by omega,
            akf_leanIsDefEq_quickEqv_ok (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
              hLiftExt hI6 ht0_6 hs0_6 (by simp [LkExpr.eqv, LkExpr.eqWith]) (.const rfl)
              (.constDF hRecs.2.1.1 rfl rfl (fun _ h => nomatch h)
                (fun _ h => nomatch h) (VLevel.listEquiv_refl [])
                hRecs.2.1.2.2.2.2.2.2.1)
              fun ok0 eq0 _ H7 m7 hMs7 hI7 hT => ⟨H7, hMs7, fun _ => akf_inv_to_ms hI7,
                fun hok => ⟨hT hok, hI7⟩⟩⟩⟩, ?_⟩
        rintro ⟨ok0, eq0, err0, ⟨⟩⟩ m7 ⟨H7, hMs7, hF7, hT7⟩
        have hMs07 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H7) :=
          khd_msStep_mask_trans (akf_inv_to_ms hm) hMs6 hMs7
        cases ok0
        · simp only [↓reduceIte]
          exact hFreeBothMs hMs07 (kf_msReach_envPin_mono hEnvPin (hF7 rfl))
        · simp only [Bool.true_eq_false, ↓reduceIte]
          obtain ⟨rfl, hI7⟩ := hT7 rfl; simp only [Bool.true_eq_false, ↓reduceIte]
          -- Iteration 1 (`lit(claimRet) == (akfCallExpr (encodeBytes progBytes) (encodeBytes
          -- fuelBytes) pinWorkCap)`): **LIVE KISSAT HIT** (depth `11`)!
          rw [show (0#64 : BitVec 64) + 1#64 = 1#64 by decide, ite_eq_left (by decide)]
          obtain ⟨⟨_, ⟨Rt1, hmt1⟩, _⟩, ⟨_, ⟨Rs1, hms1⟩, _⟩⟩ := hRdBoth hI7
          refine ⟨t1, Rt1, hmt1, s1, Rs1, hms1, ?_⟩
          have ht1_7 : LiveExprIn H7 t1 (.lit (.natVal claimRet)) :=
            liveExprIn_mask_iff.mp (liveExprIn_msStep hMs07 (rcReachMs_mask_iff.mpr hRt1)
              (liveExprIn_mask_iff.mpr ht1))
          have hs1_7 : LiveExprIn H7 s1 (akfCallExpr (encodeBytes progBytes) (encodeBytes fuelBytes)
            pinWorkCap) :=
            liveExprIn_mask_iff.mp (liveExprIn_msStep hMs07 (rcReachMs_mask_iff.mpr hRs1)
              (liveExprIn_mask_iff.mpr hs1))
          have hRt1_7 : RcReachMs cfgMs.R_env R H7 t1 :=
            kf_rcReachMs_step (akf_inv_to_ms hm) hMs07 hRt1
          have hRs1_7 : RcReachMs cfgMs.R_env R H7 s1 :=
            kf_rcReachMs_step (akf_inv_to_ms hm) hMs07 hRs1
          let Qa1 : Post [.bool, .bool, i32] := fun (ok1, eq1, _, ()) m8 => ∃ H8,
            MsStep cfgMs.R_env R (lkHeapMaskTwoZone H7) (lkHeapMaskTwoZone H8) ∧
            (ok1 = false → SfTcMemSafeInvAtMemReachEx cfgMsOut rawBase extInv H8 R A2 F2 0 kf m8) ∧
            (ok1 = true → AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud
              env oc lkenv cfgMsOut rawBase extInv H8 R A2 F2 0 kf m8 ∧
              (eq1 = true → IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
                (trNatLit claimRet) (akfCallVExpr (encodeBytes progBytes) (encodeBytes fuelBytes)
                  pinWorkCap) (.const vNameNat [])))
          refine ⟨Qa1, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnDeq),
            (lkTcFullRecBelow_iff Γext 12 _ _ _ _ _ _ _).mpr ⟨11, by omega,
              akf_isDefEq_lit_call_liveHit_ok api apiP ro Ψ_in Ψ Ψ1b hΨinM hΨM hΨLe hΨNb hCkM
                hDqM hkB5 hkBmax hFit hStub cfg cfgMs hCfgEq hTr hmE hBP hHooksNe hCb0 hCbBind
                  hEnvPin
                hEnvProbe hHeapPinOut hPinsEq hEvEq hPins hRecs hEqEnv hI7 ht1_7 hs1_7
                hRt1_7 hRs1_7 fun _ _ _ H8 m8 hMs8 hF8 hT8 => ⟨H8, hMs8, hF8, hT8⟩⟩⟩, ?_⟩
          rintro ⟨ok1, eq1, err1, ⟨⟩⟩ m8 ⟨H8, hMs8, hF8, hT8⟩
          have hMs08 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H8) :=
            khd_msStep_mask_trans (akf_inv_to_ms hm) hMs07 hMs8
          cases ok1
          · simp only [↓reduceIte]; exact hFreeBothMs hMs08 (hF8 rfl)
          · simp only [Bool.true_eq_false, ↓reduceIte]
            obtain ⟨hI8, hDef1⟩ := hT8 rfl
            cases eq1
            · simp only [↓reduceIte]
              exact hFreeBothKf hMs08 hI8 (fun h => by cases h)
            · simp only [Bool.true_eq_false, ↓reduceIte]
              -- Iteration 2 (`lit(claimRet) == lit(claimRet)`):
              rw [show (1#64 : BitVec 64) + 1#64 = 2#64 by decide, ite_eq_left (by decide)]
              obtain ⟨⟨_, _, ⟨Rt2, hmt2⟩⟩, ⟨_, _, ⟨Rs2, hms2⟩⟩⟩ := hRdBoth hI8
              refine ⟨t2, Rt2, hmt2, s2, Rs2, hms2, ?_⟩
              have ht2_8 : LiveExprIn H8 t2 (.lit (.natVal claimRet)) :=
                liveExprIn_mask_iff.mp (liveExprIn_msStep hMs08 (rcReachMs_mask_iff.mpr hRt2)
                  (liveExprIn_mask_iff.mpr ht2))
              have hs2_8 : LiveExprIn H8 s2 (.lit (.natVal claimRet)) :=
                liveExprIn_mask_iff.mp (liveExprIn_msStep hMs08 (rcReachMs_mask_iff.mpr hRs2)
                  (liveExprIn_mask_iff.mpr hs2))
              let Qa2 : Post [.bool, .bool, i32] := fun (ok2, eq2, _, ()) m9 => ∃ H9,
                MsStep cfgMs.R_env R (lkHeapMaskTwoZone H8) (lkHeapMaskTwoZone H9) ∧
                (ok2 = false →
                  SfTcMemSafeInvAtMemReachEx cfgMsOut rawBase extInv H9 R A2 F2 0 kf m9) ∧
                (ok2 = true → eq2 = true ∧
                  AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc
                    lkenv cfgMsOut rawBase extInv H9 R A2 F2 0 kf m9)
              refine ⟨Qa2, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnDeq),
                (lkTcFullRecBelow_iff Γext 12 _ _ _ _ _ _ _).mpr ⟨3, by omega,
                  akf_leanIsDefEq_quickEqv_ok (cfgMs := cfgMsOut) (extInv := extInv)
                    (fun hle h => khd_extInv_mono hle h)
                    hLiftExt hI8 ht2_8 hs2_8 (by simp [LkExpr.eqv, LkExpr.eqWith]) .lit
                    ((hDef1 rfl).trans (.symm (hDef1 rfl)))
                    fun ok2 eq2 _ H9 m9 hMs9 hI9 hT => ⟨H9, hMs9, fun _ => akf_inv_to_ms hI9,
                      fun hok => ⟨hT hok, hI9⟩⟩⟩⟩, ?_⟩
              rintro ⟨ok2, eq2, err2, ⟨⟩⟩ m9 ⟨H9, hMs9, hF9, hT9⟩
              have hMs09 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H9) :=
                khd_msStep_mask_trans (akf_inv_to_ms hm) hMs08 hMs9
              cases ok2
              · simp only [↓reduceIte]; exact hFreeBothMs hMs09 (hF9 rfl)
              · simp only [Bool.true_eq_false, ↓reduceIte]
                obtain ⟨rfl, hI9⟩ := hT9 rfl; simp only [Bool.true_eq_false, ↓reduceIte]
                -- Iteration 3 (`i = 3`, `3.ult 3 = false`): done!
                rw [show (2#64 : BitVec 64) + 1#64 = 3#64 by decide, ite_eq_right (by decide)]
                exact hFreeBothKf hMs09 hI9 fun _ =>
                  akf_defEq_valTy_thmType_of_litCall hTr hPins hRecs hEqEnv (hDef1 rfl)

/-! ## 2. Top-Level Call 5: `semL2 Γ1b "lk_tc_is_def_eq"` on `(valTy, thmType)` -/

/-- Step 2 of Call 5: `lean__tc_is_def_eq_proof_irrel(valTy, thmType)` (depth `8`) → `2#32`. -/
private theorem kfc5_valTy_proofIrrel_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv} {kB : Nat}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hkB3 : minFloor + 3 * stepCost ≤ kB) (hkBmax : kB ≤ maxB)
    {progBytes fuelBytes : List UInt8} {pinWorkCap stubRet : Nat}
    {bud env oc lkenv cfgMs rawBase extInv H R A F kf1 claimRet t s m2}
    (hM0 : cfgMs.M = 0) (hLkenv : cfgMs.lkenv = lkenv)
    (hExtM : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hExtF : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes)
      pinWorkCap stubRet))
    (hEqEnv : KfEqEnvOk bud lkenv)
    (hI2 : AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv
      cfgMs rawBase extInv H R A F 0 kf1 m2)
    (ht : LiveExprIn H t (akfValTy claimRet)) (hRt : RcReachMs cfgMs.R_env R H t) :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    let Γext := semAt Γ1b kB
    TypeChecker.EngineWpCore2.leanTcIsDefEqProofIrrelSpec (lkTcFullStepPrev Γext 7)
      (cfgMs.rt, cfgMs.tc, t, s, ()) m2
      (fun (okP, piR, _, ()) m3 => ∃ H3,
        MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H3) ∧
        (okP = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H3 R A F 0 kf1 m3) ∧
        (okP = true → piR = 2#32 ∧
          AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv cfgMs
            rawBase extInv H3 R A F 0 kf1 m3))
      (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γext := semAt Γ1b kB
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
  have hFnInf : lk_tc_infer ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnInfLn : lean__tc_infer ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnInfC : lean__tc_infer_type_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnIP : lk_tc_is_prop ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  let Qpi : Post [.bool, i32, i32] := fun (okP, piR, _, ()) m3 => ∃ H3,
    MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H3) ∧
    (okP = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H3 R A F 0 kf1 m3) ∧
    (okP = true → piR = 2#32 ∧ AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap
      bud env oc lkenv cfgMs rawBase extInv H3 R A F 0 kf1 m3)
  change TypeChecker.EngineWpCore2.leanTcIsDefEqProofIrrelSpec
    (lkTcFullStepPrev Γext 7) (cfgMs.rt, cfgMs.tc, t, s, ()) m2 Qpi
    (fun _ _ _ _ => False)
  dsimp only [TypeChecker.EngineWpCore2.leanTcIsDefEqProofIrrelSpec]
  let Qinf : Post [i64] := fun (raw, ()) m3 => ∃ H3,
    MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H3) ∧
    (raw = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H3 R A F 0 kf1 m3) ∧
    (raw ≠ 0#64 → LiveExprIn H3 raw (.sort .zero) ∧
      AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv cfgMs
        rawBase extInv H3 (rcAdd1 R raw) A F 0 kf1 m3)
  refine ⟨Qinf, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnInf),
    (lkTcFullRecBelow_iff Γext 8 _ _ _ _ _ _ _).mpr ⟨7, by omega,
      lkTcFullRecEnv_core_intro hFnInf ?_⟩⟩, ?_⟩
  · change TypeChecker.EngineWpCore.lkTcInferSpec (lkTcFullStepPrev Γext 6)
      (cfgMs.tc, t, ()) m2 Qinf (fun _ _ _ _ => False)
    dsimp only [TypeChecker.EngineWpCore.lkTcInferSpec, TypeChecker.EngineWpCore.cWrapExpE,
      mTcRt]
    obtain ⟨R1, R2, hm1, hm2⟩ := khds_tcStRt (akf_inv_to_ms hI2)
    refine ⟨cfgMs.st, R1, hm1, cfgMs.rt, R2, hm2, ?_⟩
    let QlnI : Post [.bool, i64, i32] := fun (ok, r, _, ()) m3 => ∃ H3,
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H3) ∧
      (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H3 R A F 0 kf1 m3) ∧
      (ok = true → r ≠ 0#64 ∧ LiveExprIn H3 r (.sort .zero) ∧
        AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv cfgMs
          rawBase extInv H3 (rcAdd1 R r) A F 0 kf1 m3)
    refine ⟨QlnI, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnInfLn),
      (lkTcFullRecBelow_iff Γext 7 _ _ _ _ _ _ _).mpr ⟨6, by omega,
        lkTcFullRecEnv_core_intro hFnInfLn ?_⟩⟩, ?_⟩
    · change TypeChecker.EngineWpCore.leanTcInferSpec (lkTcFullStepPrev Γext 5)
        (cfgMs.rt, cfgMs.tc, t, ()) m2 QlnI (fun _ _ _ _ => False)
      dsimp only [TypeChecker.EngineWpCore.leanTcInferSpec]
      exact ⟨QlnI, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnInfC),
        (lkTcFullRecBelow_iff Γext 6 _ _ _ _ _ _ _).mpr ⟨5, by omega,
          akf_inferEqApp_ioTrue_ok (extInv := extInv) api ro hΨM hΨLe hkB3 hkBmax
            hM0 hLkenv hExtM hExtF hPins hEqEnv hI2 ht hRt
            (by unfold akfExpectedTy; simp [kfEvApp1, akfEvApp2, akfEvApp3, akfEvApp4])
            fun _ _ _ H3 m3 hMs3 hF3 hT3 => ⟨H3, hMs3, hF3, hT3⟩⟩⟩, fun _ _ hp => hp⟩
    · rintro ⟨ok, r, _, ⟨⟩⟩ m3 ⟨H3, hMs3, hF3, hT3⟩
      cases ok
      · simp only [↓reduceIte]
        exact khds_ensureErr_inv
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) (hF3 rfl)
          fun m4 hI4 => ⟨H3, hMs3, fun _ => hI4, fun h => absurd rfl h⟩
      · simp only [Bool.true_eq_false, ↓reduceIte]
        obtain ⟨hr0, hrL, hI3⟩ := hT3 rfl
        exact kf_dec1_ok
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
          ⟨H3, hMs3, fun h => absurd h hr0, fun _ => ⟨hrL, hI3⟩⟩
  · rintro ⟨tt0, ⟨⟩⟩ m3 ⟨H3, hMs3, hF3, hT3⟩
    by_cases htt0 : tt0 = 0#64
    · subst htt0
      exact akf_adoptErrNe0_zero_ms (extInv := extInv) hExtM
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) (hF3 rfl)
        fun _ H4 m4 _ hMs4 hI4 => ⟨H4, khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs3 hMs4,
          fun _ => hI4, fun h => by cases h⟩
    · obtain ⟨httL, hI3⟩ := hT3 htt0
      refine akf_adoptErrNe0_nz (extInv := extInv) hExtM hExtF
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) htt0 hI3
        (fun _ H4 m4 _ hMs4 hI4 => ⟨H4, khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs3
          hMs4, fun _ => akf_inv_to_ms hI4, fun h => by cases h⟩) ?_
      have hRtt : RcReachMs cfgMs.R_env (rcAdd1 R tt0) H3 tt0 :=
        TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
      let Qip : Post [i32] := fun (p, ()) m4 => ∃ H4,
        MsStep cfgMs.R_env (rcAdd1 R tt0) (lkHeapMaskTwoZone H3) (lkHeapMaskTwoZone H4) ∧
        (p = 2#32 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H4
          (rcAdd1 R tt0) A F 0 kf1 m4) ∧
        (p ≠ 2#32 → p = 0#32 ∧ AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap
          bud env oc lkenv cfgMs rawBase extInv H4
          (rcAdd1 R tt0) A F 0 kf1 m4)
      refine ⟨Qip, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnIP),
        (lkTcFullRecBelow_iff Γext 8 _ _ _ _ _ _ _).mpr ⟨6, by omega,
          akf_isProp_leaf_ok (extInv := extInv) (u := .succ .zero) api ro hΨM hΨLe hkB3 hkBmax
            hLkenv hExtM hExtF hPins hEqEnv hI3 httL hRtt
            (Or.inr (Or.inl ⟨.zero, rfl⟩)) (by unfold akfExpectedTy; simp) (by decide)
            fun _ H4 m4 hMs4 hF4 hT4 => ⟨H4, hMs4, hF4, hT4⟩⟩⟩, ?_⟩
      rintro ⟨p, ⟨⟩⟩ m4 ⟨H4, hMs4, hF4, hT4⟩
      have hMs04 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H4) :=
        khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs3 (msStep_weaken_add1 hMs4)
      by_cases hp2 : p = 2#32
      · subst hp2; rw [ite_eq_left rfl]
        exact UnivV2LiveKissatHitDefEqInfer.khds_tcErrCode_inv
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) (hF4 rfl) (by decide)
          fun _ m5 hI5 => khds_decObj_inv (extInv := extInv) hExtM hExtF
            (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI5
            fun H6 m6 hMs6 hI6 => ⟨H6, khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs04 hMs6,
              fun _ => hI6, fun h => by cases h⟩
      · obtain ⟨rfl, hI4⟩ := hT4 hp2; rw [ite_eq_right (by decide), ite_eq_left (by decide)]
        exact akf_decObj_ok (extInv := extInv) hExtM hExtF
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI4
          fun H5 m5 hMs5 hI5 => ⟨H5, khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs04 hMs5,
            (fun h => by cases h), fun _ => ⟨rfl, hI5⟩⟩

/-- Step 4 of Call 5: `lean__tc_lazy_delta_reduction(valTy, thmType)` (depth `3`). -/
private theorem kfc5_valTy_lazyDelta_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv} {kB : Nat}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hkB3 : minFloor + 3 * stepCost ≤ kB) (hkBmax : kB ≤ maxB)
    {progBytes fuelBytes : List UInt8} {pinWorkCap : Nat}
    {bud env oc lkenv cfgMs rawBase extInv H5 R A F kf1 claimRet t s m5}
    (hExtM : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hEqFind : cfgMs.lkenv.find? (lkStrName1 "Eq") = some (.inductInfo lkEqIndValW))
    (hI5 : AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv
      cfgMs rawBase extInv H5
      (rcAdd1 (rcAdd1 R t) s) A F 0 kf1 m5)
    (ht5 : LiveExprIn H5 t (akfValTy claimRet))
    (hs5 : LiveExprIn H5 s ((akfThmType (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap
      claimRet))) :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    let Γext := semAt Γ1b kB
    leanTcLazyDeltaReductionSpec (lkTcFullStepPrev Γext 2) (cfgMs.rt, cfgMs.tc, t, s, ()) m5
      (fun (tN, sN, dSt, dErr, ()) m6 => ∃ H6,
        MsStep cfgMs.R_env R (lkHeapMaskTwoZone H5) (lkHeapMaskTwoZone H6) ∧
        ((dErr ≠ 0#32 ∨ dSt = 3#32) → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H6
          (rcAdd1 (rcAdd1 R tN) sN) A F 0 kf1 m6) ∧
        (dErr = 0#32 → dSt ≠ 3#32 → tN = t ∧ sN = s ∧ dSt = 2#32 ∧
          AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv cfgMs
            rawBase extInv H6
            (rcAdd1 (rcAdd1 R t) s) A F 0 kf1 m6))
      (fun _ _ _ _ => False) := by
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
  have hFnLDS : lean__tc_lazy_delta_reduction_step ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mfn
  have hFnRN : lk_tc_reduce_nat ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mfn
  have hFnOff : lean__tc_is_def_eq_offset ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  let Qld : Post [i64, i64, i32, i32] := fun (tN, sN, dSt, dErr, ()) m6 => ∃ H6,
    MsStep cfgMs.R_env R (lkHeapMaskTwoZone H5) (lkHeapMaskTwoZone H6) ∧
    ((dErr ≠ 0#32 ∨ dSt = 3#32) → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H6
      (rcAdd1 (rcAdd1 R tN) sN) A F 0 kf1 m6) ∧
    (dErr = 0#32 → dSt ≠ 3#32 → tN = t ∧ sN = s ∧ dSt = 2#32 ∧
      AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv cfgMs
        rawBase extInv H6 (rcAdd1 (rcAdd1 R t) s) A F 0 kf1 m6)
  change leanTcLazyDeltaReductionSpec (lkTcFullStepPrev Γext 2)
    (cfgMs.rt, cfgMs.tc, t, s, ()) m5 Qld (fun _ _ _ _ => False)
  refine ⟨1, ?_⟩; dsimp only [leanTcLazyDeltaLoop]
  obtain ⟨fl, Rfl, hmfl, hflStep⟩ : ∃ fl Rfl,
      (cell64 (cfgMs.tc + 64#64) fl ⋆ Rfl) m5 ∧
      (fl ≠ 0#64 → ∀ m5', (cell64 (cfgMs.tc + 64#64) (fl - 1#64) ⋆ Rfl) m5' →
        AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv cfgMs
          rawBase extInv H5
          (rcAdd1 (rcAdd1 R t) s) A F 0 kf1 m5') := by
    rcases hI5 with ⟨mF, mExt, mEnv, Hr, dy, cs, Rp, Re, Ae, np, ni, pn, nd,
      hC0, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hd1, hd2, hd3, hd4, hwf,
      hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, h1d, h2d,
      h3d, hlen, hch, hlp, hng, hngIdx, hmem⟩
    refine ⟨dy.fl, _, (by
        unfold msTcFixedMem TypeChecker.EngineProofs.lkTypeCheckerMem at hmem
        fperm hmem), fun hne m5' hm5' => ?_⟩
    have hflLt : (dy.fl - 1#64).toNat ≤ kf1 := by
      have h0 : 0 < dy.fl.toNat := Nat.pos_of_ne_zero (fun h => hne (BitVec.eq_of_toNat_eq h))
      have hsub1 : (dy.fl - 1#64).toNat = dy.fl.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ dy.fl.toNat; omega))]; rfl
      omega
    exact ⟨mF, mExt, mEnv, Hr, { dy with fl := dy.fl - 1#64 }, cs, Rp, Re, Ae, np, ni, pn, nd, hC0,
      hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hd1, hd2, hd3, hd4, hwf, hnd, hmd, hmpz, hmpzLe,
      hcsSz, hrc, hLive, hcsWf, hflLt, herr0, h1d, h2d, h3d, hlen, hch, hlp, hng, hngIdx,
      by unfold msTcFixedMem TypeChecker.EngineProofs.lkTypeCheckerMem; fperm hm5'⟩
  refine ⟨fl, Rfl, hmfl, ?_⟩
  by_cases hfl0 : fl = 0#64
  · rw [ite_eq_left hfl0]
    exact ⟨_, hLiftP (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
      (by mext) (hLiftExt (ex := Extern.mk "lk_tc_set_err"
        [i64, i32, i64, i64, i64] []) (by mext) (by decide) (by decide)
        (sfMpzBoundLe_lift_asm hC.hLower.hSetErr _ _ _ _
          (msReach_setErr_spec (extInv := extInv) (akf_inv_to_ms hI5) hExtM
            (by decide) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
            fun H6 m6 hext hI6 => UnivV2LiveKissatHitDefEqBase.khd_rdErr hI6 fun err6 =>
              kf_dec1N_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) 4
                ⟨H6, msStep_weaken_add1 (x := t) (msStep_weaken_add1 (x := s)
                  (msStep_mask (UnivTcTotalTermBase.msStep_of_heapExt
                    (R := rcAdd1 (rcAdd1 R t) s) hext))), fun _ => hI6,
                  fun _ h => absurd rfl h⟩))),
      fun _ _ hp => hp⟩
  · rw [ite_eq_right hfl0]; intro m5' hm5'
    have hI5' := hflStep hfl0 m5' hm5'
    refine ⟨fun (okO, rO, _, ()) m' => m' = m5' ∧ (okO = true → rO = 2#32),
      Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnOff),
        (lkTcFullRecBelow_iff Γext 3 _ _ _ _ _ _ _).mpr ⟨1, by omega,
          akf_offsetUndef_nonNat_ok hLiftExt (akf_inv_to_ms hI5') ht5 hs5
            (Or.inr (by simp [akfValTy, lkExprAppNumArgs]))
            (Or.inr (by simp [akfThmType, lkExprAppNumArgs]))
            (fun _ => ⟨rfl, fun h => by cases h⟩) ⟨rfl, fun _ => rfl⟩⟩⟩, ?_⟩
    rintro ⟨okO, rO, ecO, ⟨⟩⟩ m5a ⟨hm5a, hrO⟩; subst m5a
    cases okO
    · simp only [↓reduceIte]
      exact kf_dec1N_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) 4
        ⟨H5, msStep_refl _ _ _, fun _ => akf_inv_to_ms hI5', fun _ h => absurd rfl h⟩
    simp only [Bool.true_eq_false, ↓reduceIte]; rw [hrO rfl, ite_eq_right (by decide)]
    have hNoFv : ∀ {p eE}, LiveExprIn H5 p eE → lkDataHasFVar eE.data = false →
        lkTcFullStepPrev Γext 2 "lk_expr_has_fvar" [i64] [i32] (p, ()) m5'
          (fun x m' => x.1 = 0#32 ∧ m' = m5') (fun _ _ _ _ => False) :=
      fun hp hfv => hLiftP (ex := Extern.mk "lk_expr_has_fvar" [i64] [i32])
        (by mext) (hLiftExt (ex := Extern.mk "lk_expr_has_fvar" [i64] [i32])
          (by mext) (by decide) (by decide) (kf_hasFVar_zero_ok
            (Q := fun x m' => x.1 = 0#32 ∧ m' = m5') (akf_inv_to_ms hI5')
            hp hfv ⟨rfl, rfl⟩))
    refine ⟨_, hNoFv ht5 (kf_dataHasFVar_app (kf_dataHasFVar_app (kf_dataHasFVar_app
      (kf_dataHasFVar_const _ _) (kf_dataHasFVar_const _ _)) (kf_dataHasFVar_lit _))
      (kf_dataHasFVar_lit _)), ?_⟩
    rintro ⟨_, ⟨⟩⟩ m5b ⟨rfl, hm5b⟩; subst m5b; rw [ite_eq_right (by decide)]
    refine ⟨_, hNoFv hs5 (kf_dataHasFVar_app (kf_dataHasFVar_app (kf_dataHasFVar_app
      (kf_dataHasFVar_const _ _) (kf_dataHasFVar_const _ _))
      (kf_dataHasFVar_app (kf_dataHasFVar_app (kf_dataHasFVar_app (kf_dataHasFVar_app
        (kf_dataHasFVar_app (kf_dataHasFVar_const _ _) (kf_dataHasFVar_lit _))
        (kf_dataHasFVar_app (kf_dataHasFVar_const _ _) (kf_dataHasFVar_lit _)))
        (kf_dataHasFVar_app (kf_dataHasFVar_const _ _) (kf_dataHasFVar_lit _)))
        (kf_dataHasFVar_lit _)) (kf_dataHasFVar_const _ _))) (kf_dataHasFVar_lit _)), ?_⟩
    rintro ⟨_, ⟨⟩⟩ m5c ⟨rfl, hm5c⟩; subst m5c; rw [ite_eq_right (by decide)]
    refine ⟨fun x m' => x.1 = 0#64 ∧ m' = m5',
      Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_whnfRem hFnRN),
        (lkTcFullRecBelow_iff Γext 3 _ _ _ _ _ _ _).mpr ⟨2, by omega,
          khd_reduceNatNone_ok hLiftExt (akf_inv_to_ms hI5') ht5
            (by simp [akfValTy, lkExprAppNumArgs])
            (by simp [akfValTy, lkExprAppNumArgs]) ⟨rfl, rfl⟩⟩⟩, ?_⟩
    rintro ⟨_, ⟨⟩⟩ m5d ⟨rfl, hm5d⟩; subst m5d
    dsimp only [TypeChecker.EngineWpCore.mAdoptTcOptRes]
    refine UnivV2LiveKissatHitDefEqBase.khd_rdErr (akf_inv_to_ms hI5')
      fun err1 => ?_
    by_cases he1 : err1 ≠ 0#32
    · rw [ite_eq_left he1, ite_eq_right (by decide)]
      exact kf_dec1N_ok
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) 4
        ⟨H5, msStep_refl _ _ _, fun _ => akf_inv_to_ms hI5', fun _ h => absurd rfl h⟩
    rw [ite_eq_right he1, ite_eq_left rfl]
    refine ⟨fun x m' => x.1 = 0#64 ∧ m' = m5',
      Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_whnfRem hFnRN),
        (lkTcFullRecBelow_iff Γext 3 _ _ _ _ _ _ _).mpr ⟨2, by omega,
          khd_reduceNatNone_ok hLiftExt (akf_inv_to_ms hI5') hs5
            (by simp [akfThmType, lkExprAppNumArgs])
            (by simp [akfThmType, lkExprAppNumArgs]) ⟨rfl, rfl⟩⟩⟩, ?_⟩
    rintro ⟨_, ⟨⟩⟩ m5e ⟨rfl, hm5e⟩; subst m5e
    dsimp only [TypeChecker.EngineWpCore.mAdoptTcOptRes]
    refine UnivV2LiveKissatHitDefEqBase.khd_rdErr (akf_inv_to_ms hI5')
      fun err2 => ?_
    by_cases he2 : err2 ≠ 0#32
    · rw [ite_eq_left he2, ite_eq_right (by decide)]
      exact kf_dec1N_ok
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) 4
        ⟨H5, msStep_refl _ _ _, fun _ => akf_inv_to_ms hI5', fun _ h => absurd rfl h⟩
    rw [ite_eq_right he2, ite_eq_left rfl]
    let Qs0 : Post [i64, i64, i32, i32] := fun x m' =>
      x = (t, s, 1#32, 0#32, ()) ∧ m' = m5'
    refine ⟨Qs0, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_defEqExt hFnLDS),
      (lkTcFullRecBelow_iff Γext 3 _ _ _ _ _ _ _).mpr ⟨2, by omega,
        lkTcFullRecEnv_defEqExt_intro hFnLDS ?_⟩⟩, ?_⟩
    · change leanTcLazyDeltaReductionStepSpec (lkTcFullStepPrev Γext 1)
        (cfgMs.rt, cfgMs.tc, t, s, ()) m5' Qs0 (fun _ _ _ _ => False)
      dsimp only [leanTcLazyDeltaReductionStepSpec]
      obtain ⟨Rp1, Rp2, hmp1, hmp2⟩ := khds_tcStPool (akf_inv_to_ms hI5')
      refine ⟨cfgMs.st, Rp1, hmp1, cfgMs.pool, Rp2, hmp2, ?_⟩
      have hDt0 := hLiftExt (ex := Extern.mk "lk_tc_is_delta" [i64, i64] [i64])
        (by mext) (by decide) (by decide)
        (kf_isDelta_induct_zero_ok (Q := fun x m' => x.1 = 0#64 ∧ m' = m5') (akf_inv_to_ms hI5') ht5
          (by unfold akfValTy lkExprGetAppFn; rfl) hEqFind ⟨rfl, rfl⟩)
      refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_is_delta" [i64, i64] [i64])
        (by mext) hDt0, ?_⟩
      rintro ⟨_, ⟨⟩⟩ m5f ⟨rfl, hm5f⟩; subst m5f
      have hDs0 := hLiftExt (ex := Extern.mk "lk_tc_is_delta" [i64, i64] [i64])
        (by mext) (by decide) (by decide)
        (kf_isDelta_induct_zero_ok (Q := fun x m' => x.1 = 0#64 ∧ m' = m5') (akf_inv_to_ms hI5') hs5
          (by unfold akfThmType lkExprGetAppFn; rfl) hEqFind ⟨rfl, rfl⟩)
      refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_is_delta" [i64, i64] [i64])
        (by mext) hDs0, ?_⟩
      rintro ⟨_, ⟨⟩⟩ m5g ⟨rfl, hm5g⟩; subst m5g
      rw [ite_eq_left ⟨rfl, rfl⟩]
      exact kf_dec1N_ok
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) 4
        ⟨rfl, rfl⟩
    · rintro ⟨_, _, _, _, ⟨⟩⟩ m5h ⟨hEqS, hm5h⟩
      injection hEqS with ha1 ha2; subst ha1; injection ha2 with hb1 hb2
      subst hb1; injection hb2 with hs1 hs2; subst hs1; injection hs2 with he1' _
      subst he1'; subst m5h
      exact kf_dec1N_ok
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) 4
        (by dsimp only; rw [ite_eq_right (by decide), ite_eq_left rfl]
            exact kf_dec1N_ok (fun {_} hex h1 h2 {_ _ _} h =>
              hLiftP hex (hLiftExt hex h1 h2 h)) 4
              (kf_dec1N_ok (fun {_} hex h1 h2 {_ _ _} h =>
                hLiftP hex (hLiftExt hex h1 h2 h)) 2
                ⟨H5, msStep_refl _ _ _, (fun h => by
                  rcases h with h | h; exact absurd rfl h; cases h),
                  fun _ _ => ⟨rfl, rfl, rfl, hI5'⟩⟩))

/-- Tail fallbacks of Call 5 (`etaExp`×2, `etaStruct`×2, `strLit`×2, `unitLike`) when
`is_def_eq_app` returns `false`. -/
private theorem kfc5_valTy_tailFallbacks_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv} {kB : Nat}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hkB3 : minFloor + 3 * stepCost ≤ kB) (hkBmax : kB ≤ maxB)
    {progBytes fuelBytes : List UInt8} {pinWorkCap stubRet : Nat}
    {bud env oc lkenv cfgMs rawBase extInv H H11 R A F kf kf1 claimRet t s m m11}
    {Qln : Post [.bool, .bool, i32]}
    (hM0 : cfgMs.M = 0) (hLkenv : cfgMs.lkenv = lkenv)
    (hExtM : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hExtF : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes)
      pinWorkCap stubRet))
    (hEqEnv : KfEqEnvOk bud lkenv)
    (hEqNotRec : ∀ ci, cfgMs.lkenv.find? (lkStrName1 "Eq") = some ci → ∀ rv, ci ≠ .recInfo rv)
    (hEqNotCtor : ∀ ci, cfgMs.lkenv.find? (lkStrName1 "Eq") = some ci → ∀ cv, ci ≠ .ctorInfo cv)
    (hm : AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv cfgMs
      rawBase extInv H R A F 0 kf m)
    (ht : LiveExprIn H t (akfValTy claimRet)) (hs : LiveExprIn H s ((akfThmType (encodeBytes
      progBytes) (encodeBytes fuelBytes) pinWorkCap claimRet)))
    (hRt : RcReachMs cfgMs.R_env R H t) (hRs : RcReachMs cfgMs.R_env R H s)
    (hMs011 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H11))
    (hI11 : AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv
      cfgMs rawBase extInv H11
      (rcAdd1 (rcAdd1 R t) s) A F 0 kf1 m11)
    (hCleanMs : ∀ {H' m' res},
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H'
        (rcAdd1 (rcAdd1 R t) s) A F 0 kf1 m' →
      (res.1 = false ∨ res.2.1 = false) →
      TypeChecker.EngineWpDefEq3.leanTcDefEqCoreClean
        (lkTcFullStepPrev (semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro)
          lkSfAccHookMod.fns) kB) 12) cfgMs.rt cfgMs.tc t s Qln res m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    let Γext := semAt Γ1b kB
    let clean := TypeChecker.EngineWpDefEq3.leanTcDefEqCoreClean
      (lkTcFullStepPrev Γext 12) cfgMs.rt cfgMs.tc t s Qln
    TypeChecker.EngineWpCore.cCall (lkTcFullStepPrev Γext 12) "lean__tc_try_eta_expansion_core"
      [i64, i64, i64, i64] [.bool, .bool, i32] (cfgMs.rt, cfgMs.tc, t, s, ())
      (fun (ok2, e2, err2, ()) m12 =>
        if ok2 = false then clean (false, false, err2, ()) m12
        else if e2 = true then clean (true, true, 0#32, ()) m12
        else TypeChecker.EngineWpCore.cCall (lkTcFullStepPrev Γext 12)
          "lean__tc_try_eta_expansion_core" [i64, i64, i64, i64] [.bool, .bool, i32]
          (cfgMs.rt, cfgMs.tc, s, t, ()) (fun (ok3, e3, err3, ()) m13 =>
            if ok3 = false then clean (false, false, err3, ()) m13
            else if e3 = true then clean (true, true, 0#32, ()) m13
            else TypeChecker.EngineWpCore.cCall (lkTcFullStepPrev Γext 12)
              "lean__tc_try_eta_struct_core" [i64, i64, i64, i64] [.bool, .bool, i32]
              (cfgMs.rt, cfgMs.tc, t, s, ()) (fun (ok4, e4, err4, ()) m14 =>
                if ok4 = false then clean (false, false, err4, ()) m14
                else if e4 = true then clean (true, true, 0#32, ()) m14
                else TypeChecker.EngineWpCore.cCall (lkTcFullStepPrev Γext 12)
                  "lean__tc_try_eta_struct_core" [i64, i64, i64, i64] [.bool, .bool, i32]
                  (cfgMs.rt, cfgMs.tc, s, t, ()) (fun (ok5, e5, err5, ()) m15 =>
                    if ok5 = false then clean (false, false, err5, ()) m15
                    else if e5 = true then clean (true, true, 0#32, ()) m15
                    else TypeChecker.EngineWpCore.cCall (lkTcFullStepPrev Γext 12)
                      "lean__tc_try_string_lit_expansion_core" [i64, i64, i64, i64]
                      [.bool, i32, i32] (cfgMs.rt, cfgMs.tc, t, s, ())
                      (fun (ok6, r6, err6, ()) m15a =>
                        if ok6 = false then clean (false, false, err6, ()) m15a
                        else if r6 ≠ 2#32 then clean (true, decide (r6 = 1#32), 0#32, ()) m15a
                        else TypeChecker.EngineWpCore.cCall (lkTcFullStepPrev Γext 12)
                          "lean__tc_try_string_lit_expansion_core" [i64, i64, i64, i64]
                          [.bool, i32, i32] (cfgMs.rt, cfgMs.tc, s, t, ())
                          (fun (ok7, r7, err7, ()) m15b =>
                            if ok7 = false then clean (false, false, err7, ()) m15b
                            else if r7 ≠ 2#32 then clean (true, decide (r7 = 1#32), 0#32, ()) m15b
                            else TypeChecker.EngineWpCore.cCall (lkTcFullStepPrev Γext 12)
                              "lean__tc_is_def_eq_unit_like" [i64, i64, i64, i64]
                              [.bool, .bool, i32] (cfgMs.rt, cfgMs.tc, t, s, ()) clean m15b)
                          m15a) m15) m14) m13) m12)
      m11 := by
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
  -- Remaining fallbacks: `etaExp`×2, `etaStruct`×2, `strLit`×2, `unitLike`
  have ht11 : LiveExprIn H11 t (akfValTy claimRet) :=
    liveExprIn_mask_iff.mp (liveExprIn_msStep hMs011
      (rcReachMs_mask_iff.mpr hRt) (liveExprIn_mask_iff.mpr ht))
  have hs11 : LiveExprIn H11 s ((akfThmType (encodeBytes progBytes) (encodeBytes fuelBytes)
    pinWorkCap claimRet)) :=
    liveExprIn_mask_iff.mp (liveExprIn_msStep hMs011
      (rcReachMs_mask_iff.mpr hRs) (liveExprIn_mask_iff.mpr hs))
  have hRt11 : RcReachMs cfgMs.R_env (rcAdd1 (rcAdd1 R t) s) H11 t :=
    TwoZoneReach.root
      (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
  have hRs11 : RcReachMs cfgMs.R_env (rcAdd1 (rcAdd1 R t) s) H11 s :=
    TwoZoneReach.root
      (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
  let Qfb (H0 : LkHeapMap) : Post [.bool, .bool, i32] :=
    fun (ok, eq, _, ()) m' => ∃ H',
      MsStep cfgMs.R_env (rcAdd1 (rcAdd1 R t) s)
        (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H') ∧
      (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H'
        (rcAdd1 (rcAdd1 R t) s) A F 0 kf1 m') ∧
      (ok = true → eq = false ∧ AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap
        bud env oc lkenv cfgMs rawBase
        extInv H' (rcAdd1 (rcAdd1 R t) s) A F 0 kf1 m')
  refine ⟨Qfb H11, Or.inl ⟨List.mem_map_of_mem
    (lkTcFullRecMod_mem_defEqExt hFnEta),
    (lkTcFullRecBelow_iff Γext 13 _ _ _ _ _ _ _).mpr ⟨2, by omega,
      akf_etaExp_nonRec_ok (extInv := extInv) hExtM hExtF hLiftExt hI11 ht11
        (by simp [akfValTy, lkExprTag]) hs11 hRs11
        (Or.inr ⟨_, _, by unfold akfThmType lkExprGetAppFn; rfl,
          hEqNotRec⟩) fun _ _ _ H' m' hMs' hF' hT' =>
            ⟨H', hMs', hF', hT'⟩⟩⟩, ?_⟩
  rintro ⟨ok2, e2, err2, ⟨⟩⟩ m12 ⟨H12, hMs12, hF12, hT12⟩
  have hMs012 := khd_msStep_mask_trans (akf_inv_to_ms hm) hMs011
    (msStep_weaken_add1 (msStep_weaken_add1 hMs12))
  cases ok2
  · simp only [↓reduceIte]
    exact hCleanMs (res := (false, false, err2, ())) hMs012 (hF12 rfl)
      (Or.inl rfl)
  · simp only [Bool.true_eq_false, ↓reduceIte]
    obtain ⟨rfl, hI12⟩ := hT12 rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    have ht12 : LiveExprIn H12 t (akfValTy claimRet) :=
      liveExprIn_mask_iff.mp (liveExprIn_msStep hMs012
        (rcReachMs_mask_iff.mpr hRt) (liveExprIn_mask_iff.mpr ht))
    have hs12 : LiveExprIn H12 s ((akfThmType (encodeBytes progBytes) (encodeBytes fuelBytes)
      pinWorkCap claimRet)) :=
      liveExprIn_mask_iff.mp (liveExprIn_msStep hMs012
        (rcReachMs_mask_iff.mpr hRs) (liveExprIn_mask_iff.mpr hs))
    have hRt12 : RcReachMs cfgMs.R_env (rcAdd1 (rcAdd1 R t) s) H12 t :=
      TwoZoneReach.root
        (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
    refine ⟨Qfb H12, Or.inl ⟨List.mem_map_of_mem
      (lkTcFullRecMod_mem_defEqExt hFnEta),
      (lkTcFullRecBelow_iff Γext 13 _ _ _ _ _ _ _).mpr ⟨2, by omega,
        akf_etaExp_nonRec_ok (extInv := extInv) hExtM hExtF hLiftExt hI12 hs12
          (by simp [akfThmType, lkExprTag]) ht12 hRt12
          (Or.inr ⟨_, _, by unfold akfValTy lkExprGetAppFn; rfl,
            hEqNotRec⟩) fun _ _ _ H' m' hMs' hF' hT' =>
              ⟨H', hMs', hF', hT'⟩⟩⟩, ?_⟩
    rintro ⟨ok3, e3, err3, ⟨⟩⟩ m13 ⟨H13, hMs13, hF13, hT13⟩
    have hMs013 := khd_msStep_mask_trans (akf_inv_to_ms hm) hMs012
      (msStep_weaken_add1 (msStep_weaken_add1 hMs13))
    cases ok3
    · simp only [↓reduceIte]
      exact hCleanMs (res := (false, false, err3, ())) hMs013
        (hF13 rfl) (Or.inl rfl)
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨rfl, hI13⟩ := hT13 rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      have ht13 : LiveExprIn H13 t (akfValTy claimRet) :=
        liveExprIn_mask_iff.mp (liveExprIn_msStep hMs013
          (rcReachMs_mask_iff.mpr hRt) (liveExprIn_mask_iff.mpr ht))
      have hs13 : LiveExprIn H13 s ((akfThmType (encodeBytes progBytes) (encodeBytes fuelBytes)
        pinWorkCap claimRet)) :=
        liveExprIn_mask_iff.mp (liveExprIn_msStep hMs013
          (rcReachMs_mask_iff.mpr hRs) (liveExprIn_mask_iff.mpr hs))
      have hRt13 : RcReachMs cfgMs.R_env (rcAdd1 (rcAdd1 R t) s)
          H13 t := TwoZoneReach.root
        (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
      have hRs13 : RcReachMs cfgMs.R_env (rcAdd1 (rcAdd1 R t) s)
          H13 s := TwoZoneReach.root
        (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
      refine ⟨Qfb H13, Or.inl ⟨List.mem_map_of_mem
        (lkTcFullRecMod_mem_defEqExt hFnES),
        (lkTcFullRecBelow_iff Γext 13 _ _ _ _ _ _ _).mpr ⟨1, by omega,
          akf_etaStruct_nonCtor_ok (extInv := extInv) hExtM hLiftExt hI13 hs13 hRs13
            (Or.inr ⟨_, _, by unfold akfThmType lkExprGetAppFn; rfl,
              hEqNotCtor⟩) fun _ _ _ H' m' hMs' hF' hT' =>
                ⟨H', hMs', hF', hT'⟩⟩⟩, ?_⟩
      rintro ⟨ok4, e4, err4, ⟨⟩⟩ m14 ⟨H14, hMs14, hF14, hT14⟩
      have hMs014 := khd_msStep_mask_trans (akf_inv_to_ms hm) hMs013
        (msStep_weaken_add1 (msStep_weaken_add1 hMs14))
      cases ok4
      · simp only [↓reduceIte]
        exact hCleanMs (res := (false, false, err4, ())) hMs014
          (hF14 rfl) (Or.inl rfl)
      · simp only [Bool.true_eq_false, ↓reduceIte]
        obtain ⟨rfl, hI14⟩ := hT14 rfl
        simp only [Bool.false_eq_true, ↓reduceIte]
        have ht14 : LiveExprIn H14 t (akfValTy claimRet) :=
          liveExprIn_mask_iff.mp (liveExprIn_msStep hMs014
            (rcReachMs_mask_iff.mpr hRt) (liveExprIn_mask_iff.mpr ht))
        have hRt14 : RcReachMs cfgMs.R_env (rcAdd1 (rcAdd1 R t) s)
            H14 t := TwoZoneReach.root
          (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
        refine ⟨Qfb H14, Or.inl ⟨List.mem_map_of_mem
          (lkTcFullRecMod_mem_defEqExt hFnES),
          (lkTcFullRecBelow_iff Γext 13 _ _ _ _ _ _ _).mpr ⟨1,
            by omega, akf_etaStruct_nonCtor_ok (extInv := extInv) hExtM hLiftExt hI14
              ht14 hRt14 (Or.inr ⟨_, _, by unfold akfValTy lkExprGetAppFn; rfl, hEqNotCtor⟩)
              fun _ _ _ H' m' hMs' hF' hT' => ⟨H', hMs', hF', hT'⟩⟩⟩,
          ?_⟩
        rintro ⟨ok5, e5, err5, ⟨⟩⟩ m15 ⟨H15, hMs15, hF15, hT15⟩
        have hMs015 := khd_msStep_mask_trans (akf_inv_to_ms hm) hMs014
          (msStep_weaken_add1 (msStep_weaken_add1 hMs15))
        cases ok5
        · simp only [↓reduceIte]
          exact hCleanMs (res := (false, false, err5, ())) hMs015
            (hF15 rfl) (Or.inl rfl)
        · simp only [Bool.true_eq_false, ↓reduceIte]
          obtain ⟨rfl, hI15⟩ := hT15 rfl
          simp only [Bool.false_eq_true, ↓reduceIte]
          have ht15 : LiveExprIn H15 t (akfValTy claimRet) :=
            liveExprIn_mask_iff.mp (liveExprIn_msStep hMs015
              (rcReachMs_mask_iff.mpr hRt)
              (liveExprIn_mask_iff.mpr ht))
          have hs15 : LiveExprIn H15 s ((akfThmType (encodeBytes progBytes) (encodeBytes fuelBytes)
            pinWorkCap claimRet)) :=
            liveExprIn_mask_iff.mp (liveExprIn_msStep hMs015
              (rcReachMs_mask_iff.mpr hRs)
              (liveExprIn_mask_iff.mpr hs))
          have hRt15 : RcReachMs cfgMs.R_env (rcAdd1 (rcAdd1 R t) s)
              H15 t := TwoZoneReach.root
            (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
          refine ⟨fun x m' => x = (true, 2#32, 0#32, ()) ∧ m' = m15,
            Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnSL),
              (lkTcFullRecBelow_iff Γext 13 _ _ _ _ _ _ _).mpr ⟨1,
                by omega, kf_tryStrLit_nonLit_ok hLiftExt
                  (akf_inv_to_ms hI15) ht15 (by simp [akfValTy, lkExprTag]) ⟨rfl, rfl⟩⟩⟩,
            ?_⟩
          rintro ⟨_, _, _, ⟨⟩⟩ m15a ⟨hEq6, hm15a⟩
          injection hEq6 with h1 h2; subst h1
          injection h2 with h2 _; subst h2; subst m15a
          simp only [Bool.true_eq_false, ↓reduceIte]
          rw [ite_eq_right (by decide)]
          refine ⟨fun x m' => x = (true, 2#32, 0#32, ()) ∧ m' = m15,
            Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnSL),
              (lkTcFullRecBelow_iff Γext 13 _ _ _ _ _ _ _).mpr ⟨1,
                by omega, kf_tryStrLit_nonLit_ok hLiftExt
                  (akf_inv_to_ms hI15) hs15 (by simp [akfThmType, lkExprTag]) ⟨rfl, rfl⟩⟩⟩,
            ?_⟩
          rintro ⟨_, _, _, ⟨⟩⟩ m15b ⟨hEq7, hm15b⟩
          injection hEq7 with h1 h2; subst h1
          injection h2 with h2 _; subst h2; subst m15b
          simp only [Bool.true_eq_false, ↓reduceIte]
          rw [ite_eq_right (by decide)]
          refine ⟨Qfb H15, Or.inl ⟨List.mem_map_of_mem
            (lkTcFullRecMod_mem_core hFnUL),
            (lkTcFullRecBelow_iff Γext 13 _ _ _ _ _ _ _).mpr ⟨8,
              by omega, akf_unitLike_valTy_false_ok (extInv := extInv) api ro hΨM hΨLe
                hkB3 hkBmax hM0
                hLkenv hExtM hExtF hPins hEqEnv
                hI15 ht15 hRt15 fun _ _ _ H' m' hMs' hF' hT' =>
                  ⟨H', hMs', hF', hT'⟩⟩⟩, ?_⟩
          rintro ⟨okU, eqU, errU, ⟨⟩⟩ m16 ⟨H16, hMs16, hF16, hT16⟩
          have hMs016 := khd_msStep_mask_trans (akf_inv_to_ms hm) hMs015
            (msStep_weaken_add1 (msStep_weaken_add1 hMs16))
          cases okU
          · exact hCleanMs (res := (false, eqU, errU, ())) hMs016
              (hF16 rfl) (Or.inl rfl)
          · obtain ⟨rfl, hI16⟩ := hT16 rfl
            exact hCleanMs (res := (true, false, errU, ())) hMs016
              (akf_inv_to_ms hI16) (Or.inr rfl)

/-- Step 5–6 of Call 5: `AfterDelta` → `is_def_eq_app` (LIVE Kissat HIT) → fallbacks. -/
private theorem kfc5_valTy_afterDelta_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_in Ψ Ψ1b : CodeSpecEnv)
    (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    {kB : Nat} (hkB5 : minFloor + 5 * stepCost ≤ kB) (hkBmax : kB ≤ maxB)
    {progBytes fuelBytes : List UInt8} {pinWorkCap stubRet : Nat}
    (hFit : progBytes.length + fuelBytes.length + pinWorkCap ≤ qbe3MaxBytes)
    (hStub : ∀ rc : UInt64,
      NativeBinAlignedSlabIndep bvSolveVerifiedBin
        (ByteArray.mk progBytes.toArray) (ByteArray.mk fuelBytes.toArray) pinWorkCap rc →
      rc.toNat = stubRet)
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {okV : List LkName → Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv (fun _ => 0) okV)
    (cfgMs : SfTcMemSafeCfg)
    (hCfgEq : cfgMs.tc = cfg.base.tc ∧ cfgMs.st = cfg.base.st ∧ cfgMs.rt = cfg.base.rt ∧
      cfgMs.pool = cfg.base.pool ∧ cfgMs.envP = cfg.base.envP ∧ cfgMs.envVer = cfg.base.envVer ∧
      cfgMs.hooks = cfg.base.hooks ∧ cfgMs.defSafety = cfg.base.defSafety ∧
      cfgMs.natMax = cfg.base.natMax ∧ cfgMs.M = 0 ∧
      cfgMs.R_env = cfg.R_env ∧ cfgMs.lkenv = lkenv)
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec t s : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rest : Bag}
    {rawBase rawOuter A : AllocMap} {F_outer F : Mem 64 → Prop}
    {H H6 : LkHeapMap} {R : BitVec 64 → Nat} {kf kf1 claimRet : Nat} {m m6 : Mem 64}
    (hkf1 : kf1 + 1 ≤ kf)
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hHooksNe : cfg.base.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hEnvPin : ∀ mEnv, cfgMs.envMemPin mEnv →
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv)
    (hEnvProbe : ∀ mEnv, cfgMs.envMemPin mEnv →
      ∀ es cap slots R0, (cell64 cfgMs.envP es ⋆ cell64 (cfgMs.envP + 8#64) cap ⋆
        Env.Spec.lkEnvEntriesMem es slots ⋆ R0) mEnv →
        slots.length = cap.toNat → LkEnvProbeWf (slots.map UnivTcCicEnvWpBase.lkEnvEntryToSlot))
    (hHeapPinOut : ∀ H_r, cfgMs.heapEnvPin H_r)
    (hPinsEq : mvM.pins =
      ((kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet).map fun p
        => ⟨p.name, p.expected, p.pinKind⟩))
    (hEvEq : mvM.evalWpName = some (lkStrName1 "evalNativeBinRc"))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes)
      pinWorkCap stubRet))
    (hRecs : V2ArbKissatPinnedEnvRecsOk (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap
      stubRet bud env) (hEqEnv : KfEqEnvOk bud lkenv)
    (hEqNotRec : ∀ ci, cfgMs.lkenv.find? (lkStrName1 "Eq") = some ci → ∀ rv, ci ≠ .recInfo rv)
    (hEqNotCtor : ∀ ci, cfgMs.lkenv.find? (lkStrName1 "Eq") = some ci → ∀ cv, ci ≠ .ctorInfo cv)
    (hm : AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv cfgMs
      rawBase
      (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
        mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
        rawOuter F_outer 0#32) H R A F 0 kf m)
    (ht : LiveExprIn H t (akfValTy claimRet)) (hs : LiveExprIn H s ((akfThmType (encodeBytes
      progBytes) (encodeBytes fuelBytes) pinWorkCap claimRet)))
    (hRt : RcReachMs cfgMs.R_env R H t) (hRs : RcReachMs cfgMs.R_env R H s)
    (hMs06 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H6))
    (hI6 : AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv
      cfgMs rawBase
      (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
        mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
        rawOuter F_outer 0#32) H6 (rcAdd1 (rcAdd1 R t) s) A F 0 kf1 m6) :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    let Γext := semAt Γ1b kB
    let extInv := SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx
      tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM
      rest rawOuter F_outer 0#32
    let cfgMsOut : SfTcMemSafeCfg :=
      { cfgMs with envMemPin := lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins }
    leanTcDefEqCoreAfterDelta (lkTcFullStepPrev Γext 12) cfgMs.rt cfgMs.tc t s
      (fun (ok, eq, _, ()) m1 => ∃ H1,
        MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) ∧
        ((ok = false ∨ eq = false) →
          SfTcMemSafeInvAtMemReachEx cfgMsOut rawBase extInv H1 R A F 0 kf m1) ∧
        (ok = true → eq = true →
          IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
            (akfValTyV claimRet) ((akfThmTypeV (encodeBytes progBytes) (encodeBytes fuelBytes)
              pinWorkCap claimRet)) (.sort .zero) ∧
          AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv
            cfgMsOut rawBase extInv H1 R A F 0 kf m1)) m6 := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γext := semAt Γ1b kB
  let extInv := SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx
    tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
    rawOuter F_outer 0#32
  let cfgMsOut : SfTcMemSafeCfg :=
    { cfgMs with envMemPin := lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins }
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
  have hFnWC : lk_tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnApp : lean__tc_is_def_eq_app ∈ lkTcDefEqExtFns := by dsimp only [lkTcDefEqExtFns]; mfn
  let Qln : Post [.bool, .bool, i32] := fun (ok, eq, _, ()) m1 => ∃ H1,
    MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) ∧
    ((ok = false ∨ eq = false) →
      SfTcMemSafeInvAtMemReachEx cfgMsOut rawBase extInv H1 R A F 0 kf m1) ∧
    (ok = true → eq = true →
      IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
        (akfValTyV claimRet) ((akfThmTypeV (encodeBytes progBytes) (encodeBytes fuelBytes)
          pinWorkCap claimRet)) (.sort .zero) ∧
      AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv cfgMsOut
        rawBase extInv H1 R A F 0 kf m1)
  -- Step 5: `AfterDelta` (tag 5 ≠ 4, 1, 11) → `Fallbacks`!
  dsimp only [leanTcDefEqCoreAfterDelta]
  obtain ⟨Rp1, Rp2, hmp1, hmp2⟩ := khds_tcStPool (akf_inv_to_ms hI6)
  refine ⟨cfgMs.st, Rp1, hmp1, cfgMs.pool, Rp2, hmp2, ?_⟩
  have ht6 : LiveExprIn H6 t (akfValTy claimRet) :=
    liveExprIn_mask_iff.mp (liveExprIn_msStep hMs06 (rcReachMs_mask_iff.mpr hRt)
      (liveExprIn_mask_iff.mpr ht))
  have hs6 : LiveExprIn H6 s ((akfThmType (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap
    claimRet)) :=
    liveExprIn_mask_iff.mp (liveExprIn_msStep hMs06 (rcReachMs_mask_iff.mpr hRs)
      (liveExprIn_mask_iff.mpr hs))
  have hRt6 : RcReachMs cfgMs.R_env (rcAdd1 (rcAdd1 R t) s) H6 t :=
    TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
  have hRs6 : RcReachMs cfgMs.R_env (rcAdd1 (rcAdd1 R t) s) H6 s :=
    TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
  have hTag5_6 := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32])
    (by mext) (by decide) (by decide) (sfMpzBoundLe_lift_asm
      hC.hRtCore.tag_has _ _ _ _ (liveExprIn_lkObjTagSpec
        (Q := fun x m' => x.1 = 5#32 ∧ m' = m6)
        (msReach_to_liveHeapInv (akf_inv_to_ms hI6)) ht6 ⟨rfl, rfl⟩))
  refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext)
    hTag5_6, ?_⟩; rintro ⟨_, ⟨⟩⟩ m6a ⟨rfl, hm6a⟩; subst m6a
  rw [ite_eq_left (by decide)]
  refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext)
    hTag5_6, ?_⟩; rintro ⟨_, ⟨⟩⟩ m6b ⟨rfl, hm6b⟩; subst m6b
  rw [ite_eq_left (by decide)]
  refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext)
    hTag5_6, ?_⟩; rintro ⟨_, ⟨⟩⟩ m6c ⟨rfl, hm6c⟩; subst m6c
  rw [ite_eq_left (by decide)]
  -- `leanTcDefEqCoreFallbacks`: `whnf_core(0,0)` × 2 → `is_def_eq_app` → fallbacks
  dsimp only [leanTcDefEqCoreFallbacks]
  have hCleanMs : ∀ {H' m' res},
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      SfTcMemSafeInvAtMemReachEx cfgMsOut rawBase extInv H'
        (rcAdd1 (rcAdd1 R t) s) A F 0 kf1 m' →
      (res.1 = false ∨ res.2.1 = false) →
      TypeChecker.EngineWpDefEq3.leanTcDefEqCoreClean
        (lkTcFullStepPrev Γext 12) cfgMs.rt cfgMs.tc t s Qln res m' := by
    intro H' m' res hMs' hI' hrf
    have hI's : SfTcMemSafeInvAtMemReachEx cfgMsOut rawBase extInv H'
        (rcAdd1 (rcAdd1 R s) t) A F 0 kf1 m' := by
      rw [show rcAdd1 (rcAdd1 R s) t = rcAdd1 (rcAdd1 R t) s by
        funext q; simp only [rcAdd1]; omega]; exact hI'
    refine kf_dec1N_ok
      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) 2
      (khds_decObj_inv (cfgMs := cfgMsOut) (extInv := extInv) hExtM hExtF
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI's
        fun H7 m7 hMs7 hI7 => khds_decObj_inv (cfgMs := cfgMsOut) (extInv := extInv) hExtM hExtF
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
          hI7 fun H8 m8 hMs8 hI8 => kf_dec1N_ok
            (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) 2
            (khds_recExit_inv (cfgMs := cfgMsOut) hI8 fun m9 hI9 =>
              ⟨H8, khd_msStep_mask_trans (akf_inv_to_ms hm) hMs'
                (kf_msStep_trans_add2 (cfg := cfgMsOut) hI's (msStep_weaken_add1 hMs7) hMs8),
                fun _ => msReach_fuel_le (by omega) hI9,
                fun h1 h2 => by rcases hrf with h | h <;> simp [h1, h2] at h⟩))
  let Qwt2 : Post [i64] := fun (raw, ()) m7 => ∃ H7,
    MsStep cfgMs.R_env (rcAdd1 (rcAdd1 R t) s) (lkHeapMaskTwoZone H6)
      (lkHeapMaskTwoZone H7) ∧
    (raw = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H7
      (rcAdd1 (rcAdd1 R t) s) A F 0 kf1 m7) ∧
    (raw ≠ 0#64 → raw = t ∧
      AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv cfgMs
        rawBase extInv H7
        (rcAdd1 (rcAdd1 (rcAdd1 R t) s) t) A F 0 kf1 m7)
  refine ⟨Qwt2, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnWC),
    (lkTcFullRecBelow_iff Γext 13 _ _ _ _ _ _ _).mpr ⟨6, by omega,
      akf_whnfCore_appNonRec_ok (extInv := extInv) api ro hΨM hΨLe hkB3 hkBmax hExtM hExtF hI6
        ht6 hRt6 (by simp [akfValTy, lkExprAppNumArgs])
        (by unfold akfValTy lkExprGetAppFn; rfl)
        ⟨(fun h => by unfold lkStrName1 lkStrName2 at h; injection h with h; cases h),
         (fun h => by unfold lkStrName1 lkStrName2 at h; injection h with h; cases h)⟩ hEqNotRec
        fun _ H7 m7 hMs7 hF7 hT7 => ⟨H7, hMs7, hF7, fun hr0 =>
          let ⟨hrEq, _, hkf', hI7⟩ := hT7 hr0
          ⟨hrEq, akf_inv_fuel_le (by omega) hI7⟩⟩⟩⟩, ?_⟩
  rintro ⟨tNN, ⟨⟩⟩ m7 ⟨H7, hMs7, hF7, hT7⟩
  by_cases htNN : tNN = 0#64
  · subst htNN
    exact akf_adoptErrNe0_zero_ms (extInv := extInv) hExtM
      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
      (hF7 rfl) fun ec H8 m8 _ hMs8 hI8 => hCleanMs (res := (false, false, ec, ()))
        (khd_msStep_mask_trans (akf_inv_to_ms hm) hMs06
          (msStep_weaken_add1 (msStep_weaken_add1
            (khd_msStep_mask_trans (akf_inv_to_ms hI6) hMs7 hMs8))))
        (kf_msReach_envPin_mono hEnvPin hI8) (Or.inl rfl)
  · obtain ⟨htNN_eq, hI7⟩ := hT7 htNN; subst tNN
    refine akf_adoptErrNe0_nz (extInv := extInv) hExtM hExtF
      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
      htNN hI7 (fun ec H8 m8 _ hMs8 hI8 => hCleanMs (res := (false, false, ec, ()))
        (khd_msStep_mask_trans (akf_inv_to_ms hm) hMs06
          (msStep_weaken_add1 (msStep_weaken_add1
            (khd_msStep_mask_trans (akf_inv_to_ms hI6) hMs7 hMs8))))
        (kf_msReach_envPin_mono hEnvPin (akf_inv_to_ms hI8)) (Or.inl rfl)) ?_
    have hMs07 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H)
        (lkHeapMaskTwoZone H7) :=
      khd_msStep_mask_trans (akf_inv_to_ms hm) hMs06
        (msStep_weaken_add1 (msStep_weaken_add1 hMs7))
    have hs7 : LiveExprIn H7 s ((akfThmType (encodeBytes progBytes) (encodeBytes fuelBytes)
      pinWorkCap claimRet)) :=
      liveExprIn_mask_iff.mp (liveExprIn_msStep hMs07
        (rcReachMs_mask_iff.mpr hRs) (liveExprIn_mask_iff.mpr hs))
    have hRs7 : RcReachMs cfgMs.R_env (rcAdd1 (rcAdd1 (rcAdd1 R t) s) t)
        H7 s :=
      TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
    let Qws2 : Post [i64] := fun (raw, ()) m8 => ∃ H8,
      MsStep cfgMs.R_env (rcAdd1 (rcAdd1 (rcAdd1 R t) s) t)
        (lkHeapMaskTwoZone H7) (lkHeapMaskTwoZone H8) ∧
      (raw = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H8
        (rcAdd1 (rcAdd1 (rcAdd1 R t) s) t) A F 0 kf1 m8) ∧
      (raw ≠ 0#64 → raw = s ∧
        AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv cfgMs
          rawBase extInv H8
          (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R t) s) t) s) A F 0 kf1 m8)
    refine ⟨Qws2, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnWC),
      (lkTcFullRecBelow_iff Γext 13 _ _ _ _ _ _ _).mpr ⟨6, by omega,
        akf_whnfCore_appNonRec_ok (extInv := extInv) api ro hΨM hΨLe hkB3 hkBmax hExtM hExtF hI7
          hs7 hRs7 (by simp [akfThmType, lkExprAppNumArgs])
          (by unfold akfThmType lkExprGetAppFn; rfl)
          ⟨(fun h => by unfold lkStrName1 lkStrName2 at h; injection h with h; cases h),
           (fun h => by unfold lkStrName1 lkStrName2 at h; injection h with h; cases h)⟩ hEqNotRec
          fun _ H8 m8 hMs8 hF8 hT8 => ⟨H8, hMs8, hF8, fun hr0 =>
            let ⟨hrEq, _, hkf', hI8⟩ := hT8 hr0
            ⟨hrEq, akf_inv_fuel_le (by omega) hI8⟩⟩⟩⟩, ?_⟩
    rintro ⟨sNN, ⟨⟩⟩ m8 ⟨H8, hMs8, hF8, hT8⟩
    by_cases hsNN : sNN = 0#64
    · subst hsNN
      exact akf_adoptErrNe0_zero_ms (extInv := extInv) hExtM
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
        (hF8 rfl) fun ec H9 m9 _ hMs9 hI9 => khds_decObj_inv (extInv := extInv)
          hExtM hExtF (fun {_} hex h1 h2 {_ _ _} h =>
            hLiftP hex (hLiftExt hex h1 h2 h)) hI9
          fun H10 m10 hMs10 hI10 => hCleanMs (res := (false, false, ec, ()))
            (khd_msStep_mask_trans (akf_inv_to_ms hm) hMs07
              (msStep_weaken_add1 (msStep_weaken_add1
                (khd_msStep_mask_trans_add1 (akf_inv_to_ms hI7) (msStep_weaken_add1 hMs8)
                  (khd_msStep_mask_trans_add1 (hF8 rfl) (msStep_weaken_add1 hMs9) hMs10)))))
            (kf_msReach_envPin_mono hEnvPin hI10) (Or.inl rfl)
    · obtain ⟨hsNN_eq, hI8⟩ := hT8 hsNN; subst sNN
      refine akf_adoptErrNe0_nz (extInv := extInv) hExtM hExtF
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
        hsNN hI8 (fun ec H9 m9 _ hMs9 hI9 => khds_decObj_inv (extInv := extInv)
          hExtM hExtF (fun {_} hex h1 h2 {_ _ _} h =>
            hLiftP hex (hLiftExt hex h1 h2 h)) (akf_inv_to_ms hI9)
          fun H10 m10 hMs10 hI10 => hCleanMs (res := (false, false, ec, ()))
            (khd_msStep_mask_trans (akf_inv_to_ms hm) hMs07
              (msStep_weaken_add1 (msStep_weaken_add1
                (khd_msStep_mask_trans_add1 (akf_inv_to_ms hI7) (msStep_weaken_add1 hMs8)
                  (kf_msStep_trans_add2 (akf_inv_to_ms hI8) (msStep_weaken_add1 hMs9) hMs10)))))
            (kf_msReach_envPin_mono hEnvPin hI10) (Or.inl rfl)) ?_
      rw [ite_eq_right (by simp)]
      refine akf_decObj_ok (extInv := extInv) hExtM hExtF
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI8
        fun H9 m9 hMs9 hI9 => akf_decObj_ok (extInv := extInv) hExtM hExtF
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
          hI9 fun H10 m10 hMs10 hI10 => ?_
      have hMs010 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H)
          (lkHeapMaskTwoZone H10) :=
        khd_msStep_mask_trans (akf_inv_to_ms hm) hMs07
          (msStep_weaken_add1 (msStep_weaken_add1
            (khd_msStep_mask_trans_add1 (akf_inv_to_ms hI7) (msStep_weaken_add1 hMs8)
              (kf_msStep_trans_add2 (akf_inv_to_ms hI8) (msStep_weaken_add1 hMs9) hMs10))))
      have ht10 : LiveExprIn H10 t (akfValTy claimRet) :=
        liveExprIn_mask_iff.mp (liveExprIn_msStep hMs010
          (rcReachMs_mask_iff.mpr hRt) (liveExprIn_mask_iff.mpr ht))
      have hs10 : LiveExprIn H10 s ((akfThmType (encodeBytes progBytes) (encodeBytes fuelBytes)
        pinWorkCap claimRet)) :=
        liveExprIn_mask_iff.mp (liveExprIn_msStep hMs010
          (rcReachMs_mask_iff.mpr hRs) (liveExprIn_mask_iff.mpr hs))
      have hRt10 : RcReachMs cfgMs.R_env (rcAdd1 (rcAdd1 R t) s) H10 t :=
        TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
      have hRs10 : RcReachMs cfgMs.R_env (rcAdd1 (rcAdd1 R t) s) H10 s :=
        TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
      -- **Step 6: `lean__tc_is_def_eq_app(valTy, thmType)`** (depth `12`, LIVE KISSAT HIT)!
      let Qapp : Post [.bool, .bool, i32] := fun (okA, eqA, _, ()) m11 =>
        ∃ H11, MsStep cfgMs.R_env (rcAdd1 (rcAdd1 R t) s)
          (lkHeapMaskTwoZone H10) (lkHeapMaskTwoZone H11) ∧
        (okA = false → SfTcMemSafeInvAtMemReachEx cfgMsOut rawBase extInv H11
          (rcAdd1 (rcAdd1 R t) s) A F 0 kf1 m11) ∧
        (okA = true → AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc
          lkenv cfgMsOut rawBase extInv H11
          (rcAdd1 (rcAdd1 R t) s) A F 0 kf1 m11 ∧
          (eqA = true → IsDefEqCastB (fun k => k ≤ 8) bud env oc 0
            (fun _ => 0) [] (akfValTyV claimRet) ((akfThmTypeV (encodeBytes progBytes) (encodeBytes
              fuelBytes) pinWorkCap claimRet))
            (.sort .zero)))
      refine ⟨Qapp, Or.inl ⟨List.mem_map_of_mem
        (lkTcFullRecMod_mem_defEqExt hFnApp),
        (lkTcFullRecBelow_iff Γext 13 _ _ _ _ _ _ _).mpr ⟨12, by omega,
          kfc5_isDefEqApp_valTy_thmType_liveHit_ok api apiP ro Ψ_in Ψ Ψ1b
            hΨinM hΨM hΨLe hΨNb hCkM hDqM hkB5 hkBmax hFit hStub cfg cfgMs hCfgEq hTr
            hmE hBP hHooksNe hCb0 hCbBind hEnvPin hEnvProbe
            hHeapPinOut hPinsEq hEvEq hPins hRecs hEqEnv hI10 ht10 hs10
            hRt10 hRs10 fun _ _ _ H11 m11 hMs11 hF11 hT11 =>
              ⟨H11, hMs11, hF11, hT11⟩⟩⟩, ?_⟩
      rintro ⟨okA, eqA, errA, ⟨⟩⟩ m11 ⟨H11, hMs11, hF11, hT11⟩
      have hMs011 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H)
          (lkHeapMaskTwoZone H11) :=
        khd_msStep_mask_trans (akf_inv_to_ms hm) hMs010
          (msStep_weaken_add1 (msStep_weaken_add1 hMs11))
      cases okA
      · simp only [↓reduceIte]
        exact hCleanMs (res := (false, false, errA, ())) hMs011 (hF11 rfl)
          (Or.inl rfl)
      · simp only [Bool.true_eq_false, ↓reduceIte]
        obtain ⟨hI11, hDefA⟩ := hT11 rfl
        cases eqA
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact kfc5_valTy_tailFallbacks_ok (cfgMs := cfgMsOut) (extInv := extInv) api ro hΨM hΨLe
            hkB3 hkBmax hCfgEq.2.2.2.2.2.2.2.2.2.1 hCfgEq.2.2.2.2.2.2.2.2.2.2.2 hExtM hExtF hPins
            hEqEnv hEqNotRec hEqNotCtor (akf_tcInv_envPin_mono hEnvPin hm) ht hs hRt hRs hMs011 hI11
            hCleanMs
        · simp only [↓reduceIte]
          have hI11s : AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env
            oc lkenv cfgMsOut rawBase extInv H11
              (rcAdd1 (rcAdd1 R s) t) A F 0 kf1 m11 := by
            rw [show rcAdd1 (rcAdd1 R s) t = rcAdd1 (rcAdd1 R t) s by
              funext q; simp only [rcAdd1]; omega]; exact hI11
          exact akf_clean_ok (cfgMs := cfgMsOut) (extInv := extInv) hExtM hExtF
            (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
            hI11s fun H12 m12 hMs12 hI12 =>
              ⟨H12, khd_msStep_mask_trans (akf_inv_to_ms hm) hMs011 hMs12,
                (fun h => by cases h with | inl h => cases h | inr h => cases h),
                fun _ _ => ⟨hDefA rfl, akf_inv_fuel_le (by omega) hI12⟩⟩

private theorem kfc5_dropMs_clean
    {Γext Ψ cfgMs rawBase extInv H H6 R A F kf kf1 tN sN m m6} {Qln : Post [.bool, .bool, i32]}
    (hExtM : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hExtF : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hLift : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        lkTcFullStepPrev Γext 12 ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hkf1 : kf1 + 1 ≤ kf)
    (hm : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H R A F 0 kf m)
    (hMs06 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H6))
    (hf : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H6 (rcAdd1 (rcAdd1 R tN) sN) A F 0 kf1 m6)
    {ok' eq' : Bool} {ec' : BitVec 32} (_hrf : ok' = false ∨ eq' = false)
    (hQln : ∀ H8 m9, MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H8) →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H8 R A F 0 kf m9 →
      Qln (ok', eq', ec', ()) m9) :
    TypeChecker.EngineWpDefEq3.leanTcDefEqCoreClean
      (lkTcFullStepPrev Γext 12) cfgMs.rt cfgMs.tc tN sN Qln (ok', eq', ec', ()) m6 := by
  have hF6s : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H6
      (rcAdd1 (rcAdd1 R sN) tN) A F 0 kf1 m6 := by
    rw [show rcAdd1 (rcAdd1 R sN) tN = rcAdd1 (rcAdd1 R tN) sN by
      funext q; simp only [rcAdd1]; omega]; exact hf
  exact kf_dec1N_ok hLift 2
    (khds_decObj_inv (extInv := extInv) hExtM hExtF hLift hF6s fun H7 m7 hMs7 hI7 =>
      khds_decObj_inv (extInv := extInv) hExtM hExtF hLift hI7 fun H8 m8 hMs8 hI8 =>
        kf_dec1N_ok hLift 2 (khds_recExit_inv hI8 fun m9 hI9 =>
          hQln H8 m9 (khd_msStep_mask_trans hm hMs06
            (kf_msStep_trans_add2 hF6s (msStep_weaken_add1 hMs7) hMs8))
            (msReach_fuel_le (by omega) hI9)))

/-- **Call 5 (`semL2 Γ1b "lk_tc_is_def_eq"` on `(akfValTy claimRet, (akfThmType (encodeBytes
    progBytes) (encodeBytes fuelBytes) pinWorkCap claimRet))`)**
with REAL LIVE Kissat Mode-V `bv_solve_bytes_buf` HIT at unrestricted `kf` (including `kf = 128`)
and **ZERO `hToCic`, ZERO `hHitToDyn`, ZERO `hPrfTy`**:
- On `res = 1#32` (`LK_TC_TRUE`): proves Full-CIC
  `IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] (akfValTyV claimRet)
  ((akfThmTypeV (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap claimRet)) (.sort .zero)`
    AND preserves `AkfTcInv`!
- On `res ≠ 1#32` (`0#32` or `2#32`): preserves `SfTcMemSafeInvAtMemReachEx`! -/
public theorem akf_tcIsDefEq_valTy_thmType_liveHit_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_in Ψ Ψ1b : CodeSpecEnv) (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hCkM : SpecMono (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (hB20 : minFloor + 20 * stepCost ≤ maxB)
    {progBytes fuelBytes : List UInt8} {pinWorkCap stubRet : Nat}
    (hFit : progBytes.length + fuelBytes.length + pinWorkCap ≤ qbe3MaxBytes)
    (hStub : ∀ rc : UInt64, NativeBinAlignedSlabIndep bvSolveVerifiedBin
        (ByteArray.mk progBytes.toArray) (ByteArray.mk fuelBytes.toArray) pinWorkCap rc →
      rc.toNat = stubRet)
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {okV : List LkName → Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv (fun _ => 0) okV)
    (cfgMs : SfTcMemSafeCfg)
    (hCfgEq : cfgMs.tc = cfg.base.tc ∧ cfgMs.st = cfg.base.st ∧ cfgMs.rt = cfg.base.rt ∧
      cfgMs.pool = cfg.base.pool ∧ cfgMs.envP = cfg.base.envP ∧ cfgMs.envVer = cfg.base.envVer ∧
      cfgMs.hooks = cfg.base.hooks ∧ cfgMs.defSafety = cfg.base.defSafety ∧
      cfgMs.natMax = cfg.base.natMax ∧ cfgMs.M = 0 ∧ cfgMs.R_env = cfg.R_env ∧ cfgMs.lkenv = lkenv)
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec t s : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rest : Bag}
    {rawBase rawOuter A : AllocMap} {F_outer F : Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {kf claimRet : Nat} {m : Mem 64} {Q : Post [i32]}
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hHooksNe : cfg.base.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hEnvPin : ∀ mEnv, cfgMs.envMemPin mEnv →
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv)
    (hEnvProbe : ∀ mEnv, cfgMs.envMemPin mEnv →
      ∀ es cap slots R0, (cell64 cfgMs.envP es ⋆ cell64 (cfgMs.envP + 8#64) cap ⋆
        Env.Spec.lkEnvEntriesMem es slots ⋆ R0) mEnv → slots.length = cap.toNat →
        LkEnvProbeWf (slots.map UnivTcCicEnvWpBase.lkEnvEntryToSlot))
    (hHeapPinOut : ∀ H_r, cfgMs.heapEnvPin H_r)
    (hPinsEq : mvM.pins =
      ((kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet).map fun p
        => ⟨p.name, p.expected, p.pinKind⟩))
    (hEvEq : mvM.evalWpName = some (lkStrName1 "evalNativeBinRc"))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes)
      pinWorkCap stubRet))
    (hRecs : V2ArbKissatPinnedEnvRecsOk (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap
      stubRet bud env) (hEqEnv : KfEqEnvOk bud lkenv)
    (hm : AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv cfgMs
      rawBase
      (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
        mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
        rawOuter F_outer 0#32) H R A F 0 kf m)
    (ht : LiveExprIn H t (akfValTy claimRet)) (hs : LiveExprIn H s ((akfThmType (encodeBytes
      progBytes) (encodeBytes fuelBytes) pinWorkCap claimRet)))
    (hRt : RcReachMs cfgMs.R_env R H t) (hRs : RcReachMs cfgMs.R_env R H s)
    (hQ : ∀ res H' m',
      let cfgMsOut : SfTcMemSafeCfg :=
        { cfgMs with envMemPin := lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins }
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') → (res = 1#32 →
        IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
          (akfValTyV claimRet) ((akfThmTypeV (encodeBytes progBytes) (encodeBytes fuelBytes)
            pinWorkCap claimRet)) (.sort .zero) ∧
        AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv
          cfgMsOut rawBase
          (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt
            hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM
            rest rawOuter F_outer 0#32) H' R A F 0 kf m') →
      (res ≠ 1#32 → SfTcMemSafeInvAtMemReachEx cfgMsOut rawBase
        (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
          mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
          rawOuter F_outer 0#32) H' R A F 0 kf m') → Q (res, ()) m') :
    semL2 (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
      "lk_tc_is_def_eq" [i64, i64, i64] [i32] (cfgMs.tc, t, s, ()) m Q
      (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let kB := minFloor + 5 * stepCost
  let Γext := semAt Γ1b kB
  let extInv := SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx
    tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
    rawOuter F_outer 0#32
  let cfgMsOut : SfTcMemSafeCfg :=
    { cfgMs with envMemPin := lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins }
  have hkB5 : minFloor + 5 * stepCost ≤ kB := le_refl _
  have hkB3 : minFloor + 3 * stepCost ≤ kB := by dsimp only [kB]; omega
  have hkBmax : kB ≤ maxB := by dsimp only [kB]; omega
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
  have hLP : ∀ {n : Nat} {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        lkTcFullStepPrev Γext n ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {_ _} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)
  have hExtM : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0 := fun hle h => khd_extInv_mono hle h
  have hExtF : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0) :=
    fun h => khd_extInv_framed h
  have hFnLk : lk_tc_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnLn : lean__tc_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnCore : lean__tc_is_def_eq_core ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mfn
  have hFnQ : lean__tc_quick_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnPI : lean__tc_is_def_eq_proof_irrel ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mfn
  have hFnWC : lk_tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnLD : lean__tc_lazy_delta_reduction ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mfn
  have hTfacts := akfThm_tr_and_types hTr hPins hRecs hEqEnv claimRet
  have hTrValTy : TrExprS env lkenv [] .empty (akfValTy claimRet) (akfValTyV claimRet) :=
    hTfacts.2.2.2.1
  have hTrThmTy :
      TrExprS env lkenv [] .empty ((akfThmType (encodeBytes progBytes) (encodeBytes fuelBytes)
        pinWorkCap claimRet)) ((akfThmTypeV (encodeBytes progBytes) (encodeBytes fuelBytes)
        pinWorkCap claimRet)) :=
    hTfacts.2.1
  have hValTyProp : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (akfValTyV claimRet) (.sort .zero) := hTfacts.2.2.2.2.2.2.2.1
  have hEqFind : cfgMs.lkenv.find? (lkStrName1 "Eq") = some (.inductInfo lkEqIndValW) := by
    rw [hCfgEq.2.2.2.2.2.2.2.2.2.2.2]; exact hEqEnv.1
  have hEqNotRec : ∀ ci, cfgMs.lkenv.find? (lkStrName1 "Eq") = some ci → ∀ rv, ci ≠ .recInfo rv :=
    fun ci hci rv hrv => by rw [hEqFind] at hci; injection hci with h; rw [← h] at hrv; cases hrv
  have hEqNotCtor : ∀ ci, cfgMs.lkenv.find? (lkStrName1 "Eq") = some ci → ∀ cv, ci ≠ .ctorInfo cv :=
    fun ci hci cv hcv => by rw [hEqFind] at hci; injection hci with h; rw [← h] at hcv; cases hcv
  have hRec15 : lkTcFullRecEnv Γext 15 "lk_tc_is_def_eq" [i64, i64, i64] [i32]
      (cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
    refine lkTcFullRecEnv_core_intro hFnLk ?_
    change lkTcIsDefEqSpec (lkTcFullStepPrev Γext 14) (cfgMs.tc, t, s, ()) m Q
      (fun _ _ _ _ => False)
    dsimp only [lkTcIsDefEqSpec, cWrapExpB, mTcRt]
    obtain ⟨R1, R2, hm1, hm2⟩ := khds_tcStRt (akf_inv_to_ms hm)
    refine ⟨cfgMs.st, R1, hm1, cfgMs.rt, R2, hm2, ?_⟩
    let Qln : Post [.bool, .bool, i32] := fun (ok, eq, _, ()) m1 => ∃ H1,
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) ∧
      ((ok = false ∨ eq = false) →
        SfTcMemSafeInvAtMemReachEx cfgMsOut rawBase extInv H1 R A F 0 kf m1) ∧
      (ok = true → eq = true → IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
          (akfValTyV claimRet) ((akfThmTypeV (encodeBytes progBytes) (encodeBytes fuelBytes)
            pinWorkCap claimRet)) (.sort .zero) ∧
        AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv
          cfgMsOut rawBase extInv H1 R A F 0 kf m1)
    refine ⟨Qln, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnLn),
      (lkTcFullRecBelow_iff Γext 15 _ _ _ _ _ _ _).mpr ⟨14, by omega,
        lkTcFullRecEnv_core_intro hFnLn ?_⟩⟩, ?_⟩
    · change leanTcIsDefEqSpec (lkTcFullStepPrev Γext 13) (cfgMs.rt, cfgMs.tc, t, s, ()) m Qln
        (fun _ _ _ _ => False)
      dsimp only [leanTcIsDefEqSpec]
      refine ⟨Qln, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_defEqExt hFnCore),
        (lkTcFullRecBelow_iff Γext 14 _ _ _ _ _ _ _).mpr ⟨13, by omega,
          lkTcFullRecEnv_defEqExt_intro hFnCore ?_⟩⟩, ?_⟩
      · change leanTcIsDefEqCoreSpec (lkTcFullStepPrev Γext 12) (cfgMs.rt, cfgMs.tc, t, s, ()) m Qln
          (fun _ _ _ _ => False)
        dsimp only [leanTcIsDefEqCoreSpec]
        refine akf_scopedEnter_ok hLP hm (fun m1 hI1 => akf_tcErrCode_ok hLP hI1 (by decide)
            fun _ m2 hI2 => ⟨H, msStep_refl _ _ _,
              fun _ => kf_msReach_envPin_mono hEnvPin (akf_inv_to_ms hI2),
              fun h => by cases h⟩) fun kf1 m1 hkf1 hI1 => ?_
        have hSync := hLP (n := 12) (ex := Extern.mk "lk_tc_sync_env" [i64] []) (by mext)
          (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hLower.hSyncEnv _ _ _ _
            (msReach_syncEnv_spec (Q := fun () m' => m' = m1) (akf_inv_to_ms hI1) rfl))
        refine ⟨_, hSync, ?_⟩
        rintro ⟨⟩ m1a hm1a; subst m1a
        let Qq0 : Post [.bool, i32, i32] := fun (okQ, rQ, _, ()) m2 =>
          AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv cfgMs
            rawBase extInv H R A F 0 kf1 m2 ∧ (okQ = true → rQ = 1#32 ∨ rQ = 2#32) ∧
          (okQ = true → rQ = 1#32 → IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
            (akfValTyV claimRet) ((akfThmTypeV (encodeBytes progBytes) (encodeBytes fuelBytes)
              pinWorkCap claimRet)) (.sort .zero))
        refine ⟨Qq0, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnQ),
          (lkTcFullRecBelow_iff Γext 13 _ _ _ _ _ _ _).mpr ⟨1, by omega,
            akf_quickDefEq_ok hLiftExt hI1 ht hs (Or.inr (Or.inr (by simp [akfValTy, lkExprTag])))
              fun okQ rQ _ m2 hI2 hr _ hHit => ⟨hI2, hr, fun hok hr1 => by
                rcases hHit hok hr1 with heqv | ⟨t', s', T, ht', hs', hDef⟩
                · unfold akfValTy akfThmType akfCallExpr lkMkAppSpine
                    LkExpr.eqv LkExpr.eqWith at heqv
                  simp [LkExpr.eqWith] at heqv
                · have h1 := kfh_tr_det ht' hTrValTy ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩
                  have h2 := kfh_tr_det hs' hTrThmTy ⟨⟨⟨trivial, trivial⟩,
                    ⟨⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, ⟨trivial, trivial⟩⟩, trivial⟩,
                      trivial⟩⟩, trivial⟩; subst h1; subst h2
                  exact .defeq_cast hDef hValTyProp⟩⟩⟩, ?_⟩
        rintro ⟨okQ, rQ, _, ⟨⟩⟩ m2 ⟨hI2, hrQ, hDefQ⟩
        cases okQ
        · simp only [↓reduceIte]; exact akf_recExit_ok hI2 fun m3 hI3 =>
            ⟨H, msStep_refl _ _ _,
              fun _ => kf_msReach_envPin_mono hEnvPin (msReach_fuel_le (by omega)
                (akf_inv_to_ms hI3)), fun h => by cases h⟩
        · simp only [Bool.true_eq_false, ↓reduceIte]; by_cases hr2 : rQ ≠ 2#32
          · rw [ite_eq_left hr2]; have hr1 : rQ = 1#32 := (hrQ rfl).resolve_right hr2; subst hr1
            exact akf_recExit_ok hI2 fun m3 hI3 =>
              ⟨H, msStep_refl _ _ _,
                (fun h => by cases h with | inl h => cases h | inr h => cases h),
                fun _ _ => ⟨hDefQ rfl rfl,
                  akf_tcInv_envPin_mono hEnvPin (akf_inv_fuel_le (by omega) hI3)⟩⟩
          · have hrEq2 : rQ = 2#32 := Decidable.of_not_not hr2; subst hrEq2
            rw [ite_eq_right (by decide)]
            have hNoFvT : lkTcFullStepPrev Γext 12 "lk_expr_has_fvar" [i64] [i32] (t, ()) m2
                (fun x m' => x.1 = 0#32 ∧ m' = m2) (fun _ _ _ _ => False) :=
              hLiftP (ex := Extern.mk "lk_expr_has_fvar" [i64] [i32]) (by mext)
                (hLiftExt (ex := Extern.mk "lk_expr_has_fvar" [i64] [i32]) (by mext) (by decide)
                  (by decide) (kf_hasFVar_zero_ok (Q := fun x m' => x.1 = 0#32 ∧ m' = m2)
                    (akf_inv_to_ms hI2) ht (kf_dataHasFVar_app (kf_dataHasFVar_app
                      (kf_dataHasFVar_app (kf_dataHasFVar_const _ _) (kf_dataHasFVar_const _ _))
                      (kf_dataHasFVar_lit _)) (kf_dataHasFVar_lit _)) ⟨rfl, rfl⟩))
            refine ⟨_, hNoFvT, ?_⟩; rintro ⟨_, ⟨⟩⟩ m2a ⟨rfl, hm2a⟩; subst m2a
            rw [ite_eq_right (by decide)]
            have hNotBT := hLiftExt (ex := Extern.mk "lk_tc_is_bool_true" [i64] [i32]) (by mext)
              (by decide) (by decide) (kf_isBoolTrue_nonConst_zero_ok
                (Q := fun (b, ()) m' => m' = m2 ∧ b = 0#32) (akf_inv_to_ms hI2) hs
                (by simp [akfThmType, lkExprTag]) ⟨rfl, rfl⟩)
            refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_is_bool_true" [i64] [i32]) (by mext) hNotBT,
              ?_⟩
            rintro ⟨_, ⟨⟩⟩ m2b ⟨hm2b, rfl⟩; subst m2b; rw [ite_eq_left rfl]
            dsimp only [leanTcDefEqCoreAfterBool]
            let Qpi : Post [.bool, i32, i32] := fun (okP, piR, _, ()) m3 => ∃ H3,
              MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H3) ∧
              (okP = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H3 R A F 0 kf1 m3) ∧
              (okP = true → piR = 2#32 ∧
                AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv
                  cfgMs rawBase extInv H3 R A F 0 kf1 m3)
            refine ⟨Qpi, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnPI),
              (lkTcFullRecBelow_iff Γext 13 _ _ _ _ _ _ _).mpr ⟨8, by omega,
                lkTcFullRecEnv_core_intro hFnPI ?_⟩⟩, ?_⟩
            · exact kfc5_valTy_proofIrrel_ok api ro hΨM hΨLe hkB3 hkBmax
                hCfgEq.2.2.2.2.2.2.2.2.2.1 hCfgEq.2.2.2.2.2.2.2.2.2.2.2 hExtM hExtF hPins
                hEqEnv hI2 ht hRt
            · rintro ⟨okP, piR, _, ⟨⟩⟩ m3 ⟨H3, hMs3, hF3, hT3⟩
              cases okP
              · simp only [↓reduceIte]; exact khds_recExit_inv (hF3 rfl) fun m4 hI4 =>
                  ⟨H3, hMs3,
                    fun _ => kf_msReach_envPin_mono hEnvPin (msReach_fuel_le (by omega) hI4),
                    fun h => by cases h⟩
              · simp only [Bool.true_eq_false, ↓reduceIte]
                obtain ⟨rfl, hI3⟩ := hT3 rfl; rw [ite_eq_right (by decide)]
                have ht3 : LiveExprIn H3 t (akfValTy claimRet) :=
                  liveExprIn_mask_iff.mp (liveExprIn_msStep hMs3 (rcReachMs_mask_iff.mpr hRt)
                    (liveExprIn_mask_iff.mpr ht))
                have hRt3 : RcReachMs cfgMs.R_env R H3 t :=
                  kf_rcReachMs_step (akf_inv_to_ms hm) hMs3 hRt
                let Qwt : Post [i64] := fun (raw, ()) m4 => ∃ H4,
                  MsStep cfgMs.R_env R (lkHeapMaskTwoZone H3) (lkHeapMaskTwoZone H4) ∧
                  (raw = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H4 R A F 0 kf1 m4) ∧
                  (raw ≠ 0#64 → raw = t ∧
                    AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc
                      lkenv cfgMs rawBase extInv H4 (rcAdd1 R t) A F 0 kf1 m4)
                refine ⟨Qwt, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnWC),
                  (lkTcFullRecBelow_iff Γext 13 _ _ _ _ _ _ _).mpr ⟨6, by omega,
                    akf_whnfCore_appNonRec_ok (extInv := extInv) api ro hΨM hΨLe hkB3 hkBmax hExtM
                      hExtF hI3 ht3 hRt3 (by simp [akfValTy, lkExprAppNumArgs])
                      (by unfold akfValTy lkExprGetAppFn; rfl)
                      ⟨(fun h => by unfold lkStrName1 lkStrName2 at h; injection h with h; cases h),
                       (fun h => by unfold lkStrName1 lkStrName2 at h; injection h with h; cases h)⟩
                      hEqNotRec
                      fun _ H4 m4 hMs4 hF4 hT4 => ⟨H4, hMs4, hF4, fun hr0 =>
                        let ⟨hrEq, _, hkf', hI4⟩ := hT4 hr0
                        ⟨hrEq, akf_inv_fuel_le (by omega) hI4⟩⟩⟩⟩, ?_⟩
                rintro ⟨tN0, ⟨⟩⟩ m4 ⟨H4, hMs4, hF4, hT4⟩
                by_cases htN0 : tN0 = 0#64
                · subst htN0; exact akf_adoptErrNe0_zero_ms (extInv := extInv) hExtM hLP (hF4 rfl)
                    fun _ H5 m5 _ hMs5 hI5 => khds_recExit_inv hI5 fun m6 hI6 =>
                      ⟨H5, khd_msStep_mask_trans (akf_inv_to_ms hm) hMs3
                        (khd_msStep_mask_trans (akf_inv_to_ms hI3) hMs4 hMs5),
                        fun _ => kf_msReach_envPin_mono hEnvPin (msReach_fuel_le (by omega) hI6),
                        fun h => by cases h⟩
                · obtain ⟨htEq, hI4⟩ := hT4 htN0; subst tN0
                  refine akf_adoptErrNe0_nz (extInv := extInv) hExtM hExtF hLP htN0 hI4
                    (fun _ H5 m5 _ hMs5 hI5 => khds_recExit_inv (akf_inv_to_ms hI5) fun m6 hI6 =>
                      ⟨H5, khd_msStep_mask_trans (akf_inv_to_ms hm) hMs3
                        (khd_msStep_mask_trans (akf_inv_to_ms hI3) hMs4 hMs5),
                        fun _ => kf_msReach_envPin_mono hEnvPin (msReach_fuel_le (by omega) hI6),
                        fun h => by cases h⟩) ?_
                  have hMs04 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H4) :=
                    khd_msStep_mask_trans (akf_inv_to_ms hm) hMs3 hMs4
                  have hs4 : LiveExprIn H4 s ((akfThmType (encodeBytes progBytes) (encodeBytes
                    fuelBytes) pinWorkCap claimRet)) :=
                    liveExprIn_mask_iff.mp (liveExprIn_msStep hMs04 (rcReachMs_mask_iff.mpr hRs)
                      (liveExprIn_mask_iff.mpr hs))
                  have hRs4 : RcReachMs cfgMs.R_env (rcAdd1 R t) H4 s :=
                    UnivTcTotalTermBase.rcReachMs_add1
                      (kf_rcReachMs_step (akf_inv_to_ms hm) hMs04 hRs)
                  let Qws : Post [i64] := fun (raw, ()) m5 => ∃ H5,
                    MsStep cfgMs.R_env (rcAdd1 R t) (lkHeapMaskTwoZone H4) (lkHeapMaskTwoZone H5) ∧
                    (raw = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H5
                      (rcAdd1 R t) A F 0 kf1 m5) ∧ (raw ≠ 0#64 → raw = s ∧
                      AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc
                        lkenv cfgMs rawBase extInv H5
                        (rcAdd1 (rcAdd1 R t) s) A F 0 kf1 m5)
                  refine ⟨Qws, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnWC),
                    (lkTcFullRecBelow_iff Γext 13 _ _ _ _ _ _ _).mpr ⟨6, by omega,
                      akf_whnfCore_appNonRec_ok (extInv := extInv) api ro hΨM hΨLe hkB3 hkBmax
                        hExtM hExtF hI4 hs4 hRs4 (by simp [akfThmType, lkExprAppNumArgs])
                        (by unfold akfThmType lkExprGetAppFn; rfl)
                        ⟨(fun h => by
                            unfold lkStrName1 lkStrName2 at h; injection h with h; cases h),
                         (fun h => by
                            unfold lkStrName1 lkStrName2 at h; injection h with h; cases h)⟩
                        hEqNotRec
                        fun _ H5 m5 hMs5 hF5 hT5 => ⟨H5, hMs5, hF5, fun hr0 =>
                          let ⟨hrEq, _, hkf', hI5⟩ := hT5 hr0
                          ⟨hrEq, akf_inv_fuel_le (by omega) hI5⟩⟩⟩⟩, ?_⟩
                  rintro ⟨sN0, ⟨⟩⟩ m5 ⟨H5, hMs5, hF5, hT5⟩
                  by_cases hsN0 : sN0 = 0#64
                  · subst hsN0; exact akf_adoptErrNe0_zero_ms (extInv := extInv) hExtM hLP (hF5 rfl)
                      fun _ H6 m6 _ hMs6 hI6 => khds_decObj_inv (extInv := extInv) hExtM hExtF hLP
                        hI6 fun H7 m7 hMs7 hI7 => khds_recExit_inv hI7 fun m8 hI8 =>
                          ⟨H7, khd_msStep_mask_trans (akf_inv_to_ms hm) hMs04
                            (khd_msStep_mask_trans_add1 (akf_inv_to_ms hI4) (msStep_weaken_add1
                              hMs5)
                              (khd_msStep_mask_trans_add1 (hF5 rfl)
                                (msStep_weaken_add1 hMs6) hMs7)),
                            fun _ => kf_msReach_envPin_mono hEnvPin (msReach_fuel_le (by omega)
                              hI8), fun h => by cases h⟩
                  · obtain ⟨hsEq, hI5⟩ := hT5 hsN0; subst sN0
                    refine akf_adoptErrNe0_nz (extInv := extInv) hExtM hExtF hLP hsN0 hI5
                      (fun _ H6 m6 _ hMs6 hI6 => khds_decObj_inv (extInv := extInv) hExtM hExtF hLP
                        (akf_inv_to_ms hI6) fun H7 m7 hMs7 hI7 => khds_recExit_inv hI7 fun m8 hI8 =>
                          ⟨H7, khd_msStep_mask_trans (akf_inv_to_ms hm) hMs04
                            (khd_msStep_mask_trans_add1 (akf_inv_to_ms hI4) (msStep_weaken_add1
                              hMs5)
                              (kf_msStep_trans_add2 (akf_inv_to_ms hI5)
                                (msStep_weaken_add1 hMs6) hMs7)),
                            fun _ => kf_msReach_envPin_mono hEnvPin (msReach_fuel_le (by omega)
                              hI8), fun h => by cases h⟩) ?_
                    rw [ite_eq_right (by simp)]
                    have hMs05 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H)
                        (lkHeapMaskTwoZone H5) :=
                      khd_msStep_mask_trans (akf_inv_to_ms hm) hMs04 (msStep_weaken_add1 hMs5)
                    have ht5 : LiveExprIn H5 t (akfValTy claimRet) :=
                      liveExprIn_mask_iff.mp (liveExprIn_msStep hMs05 (rcReachMs_mask_iff.mpr hRt)
                        (liveExprIn_mask_iff.mpr ht))
                    have hs5 : LiveExprIn H5 s ((akfThmType (encodeBytes progBytes) (encodeBytes
                      fuelBytes) pinWorkCap claimRet)) :=
                      liveExprIn_mask_iff.mp (liveExprIn_msStep hMs05 (rcReachMs_mask_iff.mpr hRs)
                        (liveExprIn_mask_iff.mpr hs))
                    have hRt5 : RcReachMs cfgMs.R_env (rcAdd1 (rcAdd1 R t) s) H5 t :=
                      TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
                    have hRs5 : RcReachMs cfgMs.R_env (rcAdd1 (rcAdd1 R t) s) H5 s :=
                      TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
                    let Qld : Post [i64, i64, i32, i32] := fun (tN, sN, dSt, dErr, ()) m6 => ∃ H6,
                      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H5) (lkHeapMaskTwoZone H6) ∧
                      ((dErr ≠ 0#32 ∨ dSt = 3#32) → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv
                        H6 (rcAdd1 (rcAdd1 R tN) sN) A F 0 kf1 m6) ∧
                      (dErr = 0#32 → dSt ≠ 3#32 → tN = t ∧ sN = s ∧ dSt = 2#32 ∧
                        AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env
                          oc lkenv cfgMs rawBase extInv H6
                          (rcAdd1 (rcAdd1 R t) s) A F 0 kf1 m6)
                    refine ⟨Qld, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_defEqExt hFnLD),
                      (lkTcFullRecBelow_iff Γext 13 _ _ _ _ _ _ _).mpr ⟨3, by omega,
                        lkTcFullRecEnv_defEqExt_intro hFnLD ?_⟩⟩, ?_⟩
                    · exact kfc5_valTy_lazyDelta_ok api ro hΨM hΨLe hkB3 hkBmax hExtM
                        hEqFind hI5 ht5 hs5
                    · rintro ⟨tN, sN, dSt, dErr, ⟨⟩⟩ m6 ⟨H6, hMs6, hF6, hT6⟩
                      refine kf_dec1N_ok hLP 4 ?_
                      have hMs06 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H)
                          (lkHeapMaskTwoZone H6) :=
                        khd_msStep_mask_trans (akf_inv_to_ms hm) hMs05 hMs6
                      have hDropMs := fun (hf : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H6
                          (rcAdd1 (rcAdd1 R tN) sN) A F 0 kf1 m6) {ok' eq' ec'} hrf =>
                        kfc5_dropMs_clean (extInv := extInv) (Qln := Qln) hExtM hExtF hLP
                          hkf1 (akf_inv_to_ms hm) hMs06 hf (ok' := ok') (eq' := eq') (ec' := ec')
                            hrf
                          fun H8 m9 hMs08 hI9 => ⟨H8, hMs08,
                            fun _ => kf_msReach_envPin_mono hEnvPin hI9,
                            fun h1 h2 => by rcases hrf with h | h <;> simp [h1, h2] at h⟩
                      dsimp only
                      by_cases herr0 : dErr ≠ 0#32
                      · rw [ite_eq_left herr0]; exact hDropMs (hF6 (Or.inl herr0)) (Or.inl rfl)
                      · have herrEq : dErr = 0#32 := Decidable.of_not_not herr0; subst herrEq
                        rw [ite_eq_right (by decide)]
                        by_cases hd3 : dSt = 3#32
                        · subst hd3; rw [ite_eq_left (by decide)]
                          exact hDropMs (hF6 (Or.inr rfl)) (Or.inr rfl)
                        · obtain ⟨rfl, rfl, rfl, hI6⟩ := hT6 rfl hd3
                          rw [ite_eq_right (by decide)]
                          exact kfc5_valTy_afterDelta_ok api apiP ro Ψ_in Ψ Ψ1b hΨinM hΨM
                            hΨLe hΨNb hCkM hDqM hkB5 hkBmax hFit hStub cfg cfgMs hCfgEq hTr hmE hkf1
                            hBP
                            hHooksNe hCb0 hCbBind hEnvPin hEnvProbe hHeapPinOut hPinsEq
                            hEvEq hPins hRecs hEqEnv hEqNotRec hEqNotCtor hm ht hs hRt hRs
                            hMs06 hI6
      · rintro ⟨ok, eq, ec, ⟨⟩⟩ m1 ⟨H1, hMs1, hF1, hT1⟩
        cases ok
        · simp only [↓reduceIte]; exact ⟨H1, hMs1, fun _ => hF1 (Or.inl rfl), fun h => by cases h⟩
        · simp only [Bool.true_eq_false, ↓reduceIte]; cases eq
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨H1, hMs1, fun _ => hF1 (Or.inr rfl), fun _ h => by cases h⟩
          · simp only [↓reduceIte]; obtain ⟨hDef1, hI1⟩ := hT1 rfl rfl
            obtain ⟨Rp1, Rp2, hmp1, hmp2⟩ := khds_tcStPool (akf_inv_to_ms hI1)
            refine ⟨cfgMs.st, Rp1, hmp1, cfgMs.pool, Rp2, hmp2, ?_⟩
            have ht1 : LiveExprIn H1 t (akfValTy claimRet) :=
              liveExprIn_mask_iff.mp (liveExprIn_msStep hMs1 (rcReachMs_mask_iff.mpr hRt)
                (liveExprIn_mask_iff.mpr ht))
            have hs1 : LiveExprIn H1 s ((akfThmType (encodeBytes progBytes) (encodeBytes fuelBytes)
              pinWorkCap claimRet)) :=
              liveExprIn_mask_iff.mp (liveExprIn_msStep hMs1 (rcReachMs_mask_iff.mpr hRs)
                (liveExprIn_mask_iff.mpr hs))
            exact ⟨_, hLiftP (ex := Extern.mk "lk_expr_pset_insert" [i64, i64, i64, i64, i64] [i32])
              (by mext) (hLiftExt (ex := Extern.mk "lk_expr_pset_insert"
                [i64, i64, i64, i64, i64] [i32]) (by mext) (by decide) (by decide)
                (UnivMpzBoundLeEnv.sfMpzBoundLe_lift_extra (by
                  unfold UnivMpzBoundLeEnv.sfMpzBoundLeExtraSpecs
                  iterate 36 apply List.mem_cons_of_mem
                  exact List.mem_cons_self) _ _ _ _
                  (akf_psetInsert_defEq_ok (cfg := cfgMsOut) (extInv := extInv) hI1 hExtM ht1 hs1
                    hTrValTy hTrThmTy hDef1 fun ins H2 m2 hMs2 hI2 => by
                      dsimp only
                      have hMs02 := khd_msStep_mask_trans (akf_inv_to_ms hm) hMs1 hMs2
                      by_cases hi2 : ins = 2#32
                      · rw [ite_eq_left hi2]; exact akf_failOom_ok (cfgMs := cfgMsOut) hLP hI2
                          fun _ m3 hI3 => ⟨H2, hMs02, fun _ => akf_inv_to_ms hI3,
                            (fun h _ => by cases h)⟩
                      · rw [ite_eq_right hi2]; exact ⟨H2, hMs02,
                          fun h => (by cases h with | inl h => cases h | inr h => cases h),
                          fun _ _ => ⟨hDef1, hI2⟩⟩))), fun _ _ hp => hp⟩
    · rintro ⟨ok, eq, _, ⟨⟩⟩ m1 ⟨H1, hMs1, hF1, hT1⟩
      cases ok
      · simp only [↓reduceIte]; exact khds_ensureErr_inv (cfgMs := cfgMsOut) hLP (hF1 (Or.inl rfl))
          fun m2 hI2 => hQ 2#32 H1 m2 hMs1 (fun h => by cases h) (fun _ => hI2)
      · simp only [Bool.true_eq_false, ↓reduceIte]; cases eq
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hQ 0#32 H1 m1 hMs1 (fun h => by cases h) fun _ => hF1 (Or.inr rfl)
        · simp only [↓reduceIte]; obtain ⟨hDef1, hI1⟩ := hT1 rfl rfl
          exact hQ 1#32 H1 m1 hMs1 (fun _ => ⟨hDef1, hI1⟩) fun h => absurd rfl h
  exact lkTcFullRecEnv_self_le_semL2 api (by dsimp only [kB]; omega) (by dsimp only [kB]; omega)
    (lkTcFullRecMod_mem_core hFnLk) hRec15

#assert_std3 akf_tcIsDefEq_valTy_thmType_liveHit_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksCall5
