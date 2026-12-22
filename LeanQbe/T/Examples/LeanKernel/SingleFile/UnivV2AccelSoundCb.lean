/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundModeVWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundNb5
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictDispatch
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Unified `lk_sf_v2_accel_cb` & `lk_tc_accel_dispatch` Soundness
(`SingleFile/UnivV2AccelSoundCb`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`,
**ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`**) algebraic bridge combining:
1. 4-arg NativeBin (`lk_sf_v2_native_bin_cb`, `[bvSolveVerifiedBin]`)
2. 5-arg NativeBin (`lk_sf_v2_native_bin5_cb`, `[bvSolveVerifiedBin]` + pinned `"ByteArray.mk"`)
3. Mode-V (`lk_sf_v2_mode_v_cb`, BOTH `lk_sf_corevm_exec_cb` AND any `JitWpBackend` / `JitWpX64`!)
directly into **`SfStrictModeVAccelSound cfg Ψ`** and real compiled **`lk_tc_accel_dispatch`** in
`sfFullCompiledTcEnv Ψ` & `sfMasterTcCbClosedEnv ro Ψ`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundCb

open _root_.Std _root_.Std.ExtHashMap LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel
open LeanQbe.T.Std.Alloc.Spec
open Runtime.ProofsTwoZoneExt Core.Spec Core.ProofsTwoZone Env.Spec Env.AddDeclProofs
open Spec Spec.Model Spec.Cert Spec.Consistency Spec.CallSafeAdequacy
open Spec.TcEnvMetaCastCore Spec.TcEnvMetaCastInv Spec.TcEnvMetaSound
open TypeChecker.Spec TypeChecker.EngineWpState TypeChecker.EngineProofs
open TypeChecker.LiveAccelWp
open Accel Accel.Qbe3WpKernelSound Accel.CoreVM Accel.JitCommon Accel.JitWp
open SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.KernelV2
open SingleFile.Wp SingleFile.Wp2 SingleFile.NativeBinCb SingleFile.NativeBinMulti
open SingleFile.NativeBinWpCore SingleFile.NativeBinWp
open SingleFile.UnivNativeBinSlabIndepBitblast SingleFile.UnivModeVRootedCbSafeKissat
open SingleFile.UnivV2AccelSoundBase SingleFile.UnivV2AccelSoundNb5Recog
open SingleFile.UnivV2AccelSoundNb5 SingleFile.UnivV2AccelSoundModeVWp
open SingleFile.UnivHeapDen SingleFile.UnivTcCicEnvWpBase SingleFile.UnivTcCicUnifiedWpBase
open SingleFile.UnivTcWhnfDeepWpBase SingleFile.UnivTcFullCicBase
open SingleFile.UnivTcFullCicCastEnv SingleFile.UnivTcZeroAlgBase
open SingleFile.UnivTcCbUnifiedBase SingleFile.UnivTcFullAssemblyWpBase
open SingleFile.UnivTcStrictBridgeBase
open SingleFile.UnivModeVAccelStrictBase SingleFile.UnivModeVAccelStrictDispatch
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2AccelSoundCb leaked arch imports: {arch.toList}"

public section

/-- **Unified V2 Hit Witness Predicate (`V2AccelHitWitnessB8`, pure `def`, `0` Open Structures!):**
disjunction of all `4` valid acceleration hits of `lk_sf_v2_accel_cb` (4-arg NativeBin on
`bvSolveVerifiedBin`, 5-arg NativeBin on `bvSolveVerifiedBin`, Mode-V `runSafeLqb0Wp`, Mode-V
`evalWpLqb0`)! -/
@[expose] def V2AccelHitWitnessB8
    (nsQ : Qbe3KernelNames) (C : NativeBinSyntaxCodec) (evalWpName wpHeadName : LkName)
    (nsL : LkAccelNames) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) (lps : List LkName) (Δ : VLCtx)
    (vRunSafeWp : Nat → Nat → Nat → Nat → VExpr → VExpr)
    (vEvalWp : Nat → Nat → Nat → VExpr → VExpr)
    (vResOkPair vPairNat : Nat → Nat → VExpr) (execRel : Nat → Nat → Nat → Nat → Nat → Prop)
    (H' : LkHeapMap) (eE : LkExpr) (r : BitVec 64) : Prop :=
  (∃ (b0 b1 : ByteArray) (workCap : Nat) (h : LkExpr) (rc : UInt64),
    eE = lkMkEvalNativeBinRcApp C bvSolveVerifiedBin b0 b1 workCap h ∧
    b0.size + b1.size + workCap ≤ qbe3MaxBytes ∧
    lkQbe3ProofGateB8 bud env lkenv true h
      (lkMkNbExpectedSingletonType nsQ C bvSolveVerifiedBin b0 b1 workCap) ∧
    (∀ rc', NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc' → rc = rc') ∧
    (∀ h', TrExprS env lkenv [] .empty h h' → h'.WF 0 0) ∧
    LiveExprIn H' r (C.lkUInt64 rc) ∧ lkExprLC (C.lkUInt64 rc) ∧
    TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v Δ (C.lkUInt64 rc) ∧
    TrExprS env lkenv lps Δ (C.lkUInt64 rc) (C.vUInt64 rc) ∧
    (∀ h', TrExprS env lkenv [] .empty h h' →
      TrExprS env lkenv lps Δ (lkMkEvalNativeBinRcApp C bvSolveVerifiedBin b0 b1 workCap h)
        (vMkEvalNativeBinRcApp C bvSolveVerifiedBin b0 b1 workCap h'))) ∨
  (∃ (symBs : List UInt8) (b0 b1 : ByteArray) (workCap : Nat) (h : LkExpr) (rc : UInt64),
    V2SymMatchesBin symBs bvSolveVerifiedBin ∧
    eE = lkV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h ∧
    b0.size + b1.size + workCap ≤ qbe3MaxBytes ∧
    lkQbe3ProofGateB8 bud env lkenv true h
      (lkV2Nb5ExpectedType wpHeadName C symBs b0 b1 workCap) ∧
    (∀ rc', NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc' → rc = rc') ∧
    LiveExprIn H' r (lkV2Nb5OutExpr rc) ∧ lkExprLC (lkV2Nb5OutExpr rc) ∧
    TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v Δ (lkV2Nb5OutExpr rc) ∧
    TrExprS env lkenv lps Δ (lkV2Nb5OutExpr rc) (vV2Nb5OutExpr rc) ∧
    (∀ h', TrExprS env lkenv [] .empty h h' →
      TrExprS env lkenv lps Δ (lkV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h)
        (vV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h'))) ∨
  (∃ (prog inBuf scrLen fuel rc outBuf : Nat) (h : LkExpr),
    eE = lkMkRunSafeLqb0WpApp nsL prog inBuf scrLen fuel h ∧
    lkTrSpecGateB8 bud env lkenv h (lkMkCallSafeWithinType nsL prog inBuf scrLen fuel) ∧
    execRel prog inBuf scrLen rc outBuf ∧
    LiveExprIn H' r (lkMkResOkPairExpr nsL rc outBuf) ∧
    lkExprLC (lkMkResOkPairExpr nsL rc outBuf) ∧
    TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v Δ (lkMkResOkPairExpr nsL rc outBuf) ∧
    TrExprS env lkenv lps Δ (lkMkResOkPairExpr nsL rc outBuf) (vResOkPair rc outBuf) ∧
    (∀ h', TrExprS env lkenv [] .empty h h' →
      TrExprS env lkenv lps Δ (lkMkRunSafeLqb0WpApp nsL prog inBuf scrLen fuel h)
        (vRunSafeWp prog inBuf scrLen fuel h'))) ∨
  (∃ (prog inBuf scrLen rc outBuf : Nat) (h : LkExpr),
    eE = lkMkEvalWpLqb0App nsL prog inBuf scrLen h ∧
    lkTrSpecGateB8 bud env lkenv h (lkMkCallSafeType nsL prog inBuf scrLen) ∧
    execRel prog inBuf scrLen rc outBuf ∧
    LiveExprIn H' r (lkMkPairNatExpr nsL rc outBuf) ∧
    lkExprLC (lkMkPairNatExpr nsL rc outBuf) ∧
    TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v Δ (lkMkPairNatExpr nsL rc outBuf) ∧
    TrExprS env lkenv lps Δ (lkMkPairNatExpr nsL rc outBuf) (vPairNat rc outBuf) ∧
    (∀ h', TrExprS env lkenv [] .empty h h' →
      TrExprS env lkenv lps Δ (lkMkEvalWpLqb0App nsL prog inBuf scrLen h)
        (vEvalWp prog inBuf scrLen h')))

/-- **Compiled Unified `lk_sf_v2_accel_cb` Functional `DefEq` Soundness (`0` Open Structures!):**
whenever compiled unified `lk_sf_v2_accel_cb` returns a non-null `r` on any of its `4` hit paths
(4-arg NativeBin, 5-arg NativeBin, Mode-V `runSafeLqb0Wp`, Mode-V `evalWpLqb0`), both `IsDefEqB`
and `LkDefEqRel` hold between `eE` and the returned expression! -/
theorem lk_sf_v2_accel_cb_defEq_sound (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {nsQ : Qbe3KernelNames} {C : NativeBinSyntaxCodec} {evalWpName wpHeadName : LkName}
    {nsL : LkAccelNames} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {lps : List LkName} {Δ : VLCtx}
    {vRunSafeWp : Nat → Nat → Nat → Nat → VExpr → VExpr}
    {vEvalWp : Nat → Nat → Nat → VExpr → VExpr}
    {vResOkPair vPairNat : Nat → Nat → VExpr} {vResPairTy vPairTy : VExpr}
    {execRel : Nat → Nat → Nat → Nat → Nat → Prop}
    (hpin4 : LkEnvPinnedForNativeBins nsQ C [bvSolveVerifiedBin]
      (lkTrSpecGateB8 bud env lkenv) lkenv)
    (hfaith4 : VEnvFaithfulNativeBins.{10} (fun k => k ≤ 8) nsQ C [bvSolveVerifiedBin] bud env)
    (hPF5 : V2Nb5EnvPinnedFaithfulB8 nsQ C evalWpName wpHeadName [bvSolveVerifiedBin] bud env lkenv)
    (hFMv : V2ModeVEnvFaithfulB8 nsL bud env lkenv vRunSafeWp vEvalWp vResOkPair vPairNat
      vResPairTy vPairTy)
    (hExecSound : V2ModeVJitExecSound execRel)
    {S_nb4 : Spec [i64, i64, i64, i64] [i64]} {S_nb5 : Spec [i64, i64, i64, i64, i64] [i64]}
    {S_mv : Spec [i64, i64, i64, i64] [i64]}
    (h4M : SpecMono S_nb4) (h5M : SpecMono S_nb5) (hMvM : SpecMono S_mv)
    (hNb4 : Γ.Has "lk_sf_v2_native_bin_cb" S_nb4)
    (hNb5 : Γ.Has "lk_sf_v2_native_bin5_cb" S_nb5)
    (hMv : Γ.Has "lk_sf_v2_mode_v_cb" S_mv)
    {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64} {eE : LkExpr}
    {Q : Post [i64]} {X : XPost}
    (hSpec : lkSfV2AccelCbSpec S_nb4 S_nb5 S_mv xs m
      (fun (r, ()) m' =>
        (r ≠ 0#64 → ∃ H',
          V2AccelHitWitnessB8 nsQ C evalWpName wpHeadName nsL bud env oc lkenv v lps Δ
            vRunSafeWp vEvalWp vResOkPair vPairNat execRel H' eE r) ∧
        ((r ≠ 0#64 → ∃ (outE : LkExpr) (eV outV outTy : VExpr),
          (∀ U v0, IsDefEqB (fun k => k ≤ 8) bud env U v0 [] eV outV outTy) ∧
          LkDefEqRel lkenv eE outE) → Q (r, ()) m')) X) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_accel_cb.body xs m Q X := by
  refine lk_sf_v2_accel_cb_wp ro Γ Ψ h4M h5M hMvM hNb4 hNb5 hMv xs m Q X ?_
  refine lkSfV2AccelCbSpec_mono h4M h5M hMvM _ _ _ _ _ _ hSpec ?_
  rintro ⟨r, ⟨⟩⟩ m' ⟨hHit, hQ⟩
  refine hQ fun hr => ?_
  obtain ⟨_, hW⟩ := hHit hr
  rcases hW with h4 | h5 | hMv2 | hMv3
  · obtain ⟨b0, b1, workCap, h, rc, heEq, hfit, hgate, hrcMatch, hhWf, _, _, _, _, _⟩ := h4
    have ⟨rcSl, hSl⟩ := bvSolve_universal_alignedSlabIndep_uncond b0 b1 workCap hfit
    obtain ⟨_, h', _, _, hdefB, hLkDef, _⟩ :=
      lk_sf_native_bin_cb_sound_bounded8 hPF5.1 hpin4 hfaith4 List.mem_cons_self hgate
        (fun hwpSem => (hrcMatch rcSl hSl).trans
          (evalNativeBinRc_eq_of_alignedSlabIndep hSl hwpSem).symm) hhWf
    exact ⟨C.lkUInt64 rc, vMkEvalNativeBinRcApp C bvSolveVerifiedBin b0 b1 workCap h',
      C.vUInt64 rc, C.vUInt64Type, hdefB, heEq ▸ hLkDef⟩
  · obtain ⟨symBs, b0, b1, workCap, h, rc, hSym, heEq, hfit, hgate, hrcMatch, _, _, _, _, _⟩ := h5
    obtain ⟨_, h', _, _, hdefB, hLkDef⟩ :=
      v2Nb5_cb_sound_bvSolve_bounded8 hPF5 hSym hfit hgate hrcMatch
    exact ⟨lkV2Nb5OutExpr rc, vV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h',
      vV2Nb5OutExpr rc, vV2Nb5OutType, hdefB, heEq ▸ hLkDef⟩
  · obtain ⟨prog, inBuf, scrLen, fuel, rc, outBuf, h, heEq, hgate, hEx, _, _, _, _, _⟩ := hMv2
    obtain ⟨_, h', _, _, hdefB, hLkDef⟩ :=
      v2ModeV_runSafeLqb0Wp_sound_bounded8 hFMv hExecSound hgate hEx
    exact ⟨lkMkResOkPairExpr nsL rc outBuf, vRunSafeWp prog inBuf scrLen fuel h',
      vResOkPair rc outBuf, vResPairTy, hdefB, heEq ▸ hLkDef⟩
  · obtain ⟨prog, inBuf, scrLen, rc, outBuf, h, heEq, hgate, hEx, _, _, _, _, _⟩ := hMv3
    obtain ⟨_, h', _, _, hdefB, hLkDef⟩ :=
      v2ModeV_evalWpLqb0_sound_bounded8 hFMv hExecSound hgate hEx
    exact ⟨lkMkPairNatExpr nsL rc outBuf, vEvalWp prog inBuf scrLen h',
      vPairNat rc outBuf, vPairTy, hdefB, heEq ▸ hLkDef⟩

/-- **Unified `lk_sf_v2_accel_cb` → `SfStrictModeVAccelSound` Master Discharger (`0` Open
Structures!):**
combines 4-arg NativeBin (`[bvSolveVerifiedBin]`), 5-arg NativeBin (`[bvSolveVerifiedBin]` +
pinned `"ByteArray.mk"`), AND Mode-V (`CoreVm` / `JitWpBackend` / `JitWpX64`) into ONE single
**`SfStrictModeVAccelSound cfg Ψ`** theorem + unconditional `bvSolveVerifiedBin` `ModuleOk`! -/
theorem sfV2Accel_strictModeVAccelSound
    {nsQ : Qbe3KernelNames} {C : NativeBinSyntaxCodec} {evalWpName wpHeadName : LkName}
    {nsL : LkAccelNames} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {okV : List LkName → Prop}
    {vRunSafeWp : Nat → Nat → Nat → Nat → VExpr → VExpr}
    {vEvalWp : Nat → Nat → Nat → VExpr → VExpr}
    {vResOkPair vPairNat : Nat → Nat → VExpr} {vResPairTy vPairTy : VExpr}
    {execRel : Nat → Nat → Nat → Nat → Nat → Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV) {Ψ : CodeSpecEnv}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hpin4 : LkEnvPinnedForNativeBins nsQ C [bvSolveVerifiedBin]
      (lkTrSpecGateB8 bud env lkenv) lkenv)
    (hfaith4 : VEnvFaithfulNativeBins.{10} (fun k => k ≤ 8) nsQ C [bvSolveVerifiedBin] bud env)
    (hPF5 : V2Nb5EnvPinnedFaithfulB8 nsQ C evalWpName wpHeadName [bvSolveVerifiedBin] bud env lkenv)
    (hFMv : V2ModeVEnvFaithfulB8 nsL bud env lkenv vRunSafeWp vEvalWp vResOkPair vPairNat
      vResPairTy vPairTy)
    (hExecSound : V2ModeVJitExecSound execRel)
    (hResTyWf : vResPairTy.WF 0 0) (hPairTyWf : vPairTy.WF 0 0)
    (hCb : ∀ (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
      (headPin : Option (BitVec 64)) (ngPfx ngIdx : BitVec 64) (pfxNm : LkName)
      (Δ : VLCtx) (lps : List LkName) (k : Nat)
      (raw e : BitVec 64) (eE : LkExpr) (cb cbCtx : BitVec 64)
      (inHook wpMode : BitVec 32) (hits misses rej fuel0 : BitVec 64) (capRaw : Nat)
      (Fcall : Mem 64 → Prop) (m2 : Mem 64) (Q : Post [i64]),
      okV lps → LkExtFramed A Fcall → LiveExprIn H e eE →
      cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
      raw ≠ 0#64 → 96 ≤ capRaw → fuel0.toNat ≤ k →
      SfStrictModeVCoreInv cfg fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
        (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
           fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
         region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m2 →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (cb' cbCtx' : BitVec 64) (ih' wm' : BitVec 32)
        (hi' mi' rj' : BitVec 64) (werr uc' pi' cpi' : BitVec 32)
        (ew' wcE wcC wcL dcE dcC dcL fuelN cenv' cver' : BitVec 64) (m3 : Mem 64),
        LkHeapLeOn (sfRcReach cfg H R) H H' → fuelN.toNat ≤ k →
        (werr ≠ 0#32 → r = 0#64) →
        (werr = 0#32 → r ≠ 0#64 →
          V2AccelHitWitnessB8 nsQ C evalWpName wpHeadName nsL bud env oc lkenv v lps Δ
            vRunSafeWp vEvalWp vResOkPair vPairNat execRel H' eE r) →
        SfStrictModeVCoreInv cfg fvSt H' (if werr = 0#32 ∧ r ≠ 0#64 then rcAdd1 R r else R) A
          headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
          (lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem raw ew' wcE wcC wcL dcE dcC dcL fuelN werr uc' pi'
             cpi' cenv' cver' ⋆ region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m3 →
        Q (r, ()) m3) →
      lkCpp0TryReduceAccelGatedSpec Ψ (cfg.base.rt, raw, cfg.base.hooks, e, 1#32, ()) m2 Q
        (fun _ _ _ _ => False)) :
    SfStrictModeVAccelSound cfg Ψ ∧
    (∀ (body : Func qbe3Sig [i64]),
      (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
          Func.wp Γ body xs m Q X) := by
  refine ⟨?_, fun _ hmem =>
    nativeBinRcSpecCore_of_alignedSlabIndep bvSolveVerifiedBin
      bvSolve_universal_alignedSlabIndep hmem⟩
  intro fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e e' Aty cb cbCtx inHook wpMode hits
    misses rej fuel0 capRaw Fcall m2 Q hv hFr ⟨eE, he, _, hcohE, htrE⟩ heT hcb0 hwp0 hin0
    hraw0 h96 hfl0 hCore hQ
  refine hCb fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e eE cb cbCtx inHook wpMode hits
    misses rej fuel0 capRaw Fcall m2 Q hv hFr he hcb0 hwp0 hin0 hraw0 h96 hfl0 hCore
    fun r H' cb' cbCtx' ih' wm' hi' mi' rj' werr uc' pi' cpi' ew' wcE wcC wcL dcE dcC dcL
      fuelN cenv' cver' m3 hle hflN herr hhit hCore' =>
    hQ r H' cb' cbCtx' ih' wm' hi' mi' rj' werr uc' pi' cpi' ew' wcE wcC wcL dcE dcC dcL
      fuelN cenv' cver' m3 hle hflN herr (fun hw0 hr0 => ?_) hCore'
  have hLift : ∀ {eV outV outTy : VExpr} {outE : LkExpr},
      outTy.WF 0 0 →
      (∀ U v0, IsDefEqB (fun k => k ≤ 8) bud env U v0 [] eV outV outTy) →
      TrExprS env lkenv lps Δ eE eV →
      LiveExprIn H' r outE → lkExprLC outE →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v Δ outE →
      TrExprS env lkenv lps Δ outE outV →
      ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ r r' ∧
        IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty := by
    intro eV outV outTy outE hTyWf hdefB htrApp' hrLive hlcR hcohR htrR
    have hcast0 : IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v [] eV outV outTy :=
      isDefEqB_to_castB (hdefB lps.length v)
    have hcastΔ : IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx eV outV outTy :=
      isDefEqCastB_lift_closed0 hmE.metaCast.closed hmE.curIdx_lt hcast0 hTyWf.2
    have heEq : IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' eV Aty :=
      hmE.metaCast.tr_defeq (p := e) trivial (VLCtxDefEqCastB.refl Δ) htrE htrApp'
        (hcohE.top _ _ htrE htrApp') heT
    have hcastAty := hmE.metaCast.defeq_cast hcastΔ (IsDefEqCastB.refl_r heEq)
    exact ⟨outV, ⟨outE, hrLive, hlcR, hcohR, htrR⟩, .trans heEq hcastAty⟩
  rcases hhit hw0 hr0 with h4 | h5 | hMv2 | hMv3
  · obtain ⟨b0, b1, workCap, h, rc, heEq, hfit, hgate, hrcMatch, hhWf, hrLive, hlcR, hcohR,
      htrR, htrApp⟩ := h4
    have ⟨rcSl, hSl⟩ := bvSolve_universal_alignedSlabIndep_uncond b0 b1 workCap hfit
    obtain ⟨_, h', _, htrH, hdefB, _, _⟩ :=
      lk_sf_native_bin_cb_sound_bounded8 hPF5.1 hpin4 hfaith4 List.mem_cons_self hgate
        (fun hwpSem => (hrcMatch rcSl hSl).trans
          (evalNativeBinRc_eq_of_alignedSlabIndep hSl hwpSem).symm) hhWf
    exact hLift C.vUInt64Type_wf hdefB (heEq ▸ htrApp h' htrH) hrLive hlcR hcohR htrR
  · obtain ⟨symBs, b0, b1, workCap, h, rc, hSym, heEq, hfit, hgate, hrcMatch, hrLive, hlcR, hcohR,
      htrR, htrApp⟩ := h5
    obtain ⟨_, h', _, htrH, hdefB, _⟩ :=
      v2Nb5_cb_sound_bvSolve_bounded8 hPF5 hSym hfit hgate hrcMatch
    have hNatTyWf : vV2Nb5OutType.WF 0 0 := by
      refine ⟨?_, trivial⟩
      intro _ hm; cases hm
    exact hLift hNatTyWf hdefB (heEq ▸ htrApp h' htrH) hrLive hlcR hcohR htrR
  · obtain ⟨prog, inBuf, scrLen, fuel, rc, outBuf, h, heEq, hgate, hEx, hrLive, hlcR, hcohR,
      htrR, htrApp⟩ := hMv2
    obtain ⟨_, h', _, htrH, hdefB, _⟩ :=
      v2ModeV_runSafeLqb0Wp_sound_bounded8 hFMv hExecSound hgate hEx
    exact hLift hResTyWf hdefB (heEq ▸ htrApp h' htrH) hrLive hlcR hcohR htrR
  · obtain ⟨prog, inBuf, scrLen, rc, outBuf, h, heEq, hgate, hEx, hrLive, hlcR, hcohR,
      htrR, htrApp⟩ := hMv3
    obtain ⟨_, h', _, htrH, hdefB, _⟩ :=
      v2ModeV_evalWpLqb0_sound_bounded8 hFMv hExecSound hgate hEx
    exact hLift hPairTyWf hdefB (heEq ▸ htrApp h' htrH) hrLive hlcR hcohR htrR

/-- **Direct Live `lk_tc_accel_dispatch` Functional Soundness in `sfFullCompiledTcEnv Ψ` &
`sfMasterTcCbClosedEnv ro Ψ` (`0` Open Structures!):**
discharges compiled `lk_tc_accel_dispatch` for unified V2 `lk_sf_v2_accel_cb` (4-arg NativeBin +
5-arg NativeBin + Mode-V CoreVM/JIT)! -/
theorem sfV2Accel_tcAccelDispatch_sound {ro : RoState}
    {bud : VBudget} {env : SpecVEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop}
    {cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV} {Ψ : CodeSpecEnv}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    {fvSt H R Fr Δ lps k e e' Aty m} {Q : Post [i64]}
    (hv : okV lps) (hModeV : SfStrictModeVAccelSound cfg Ψ)
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m)
    (hd : denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty)
    (hQ : ∀ ar H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if ar = 0#64 then R else rcAdd1 R ar) Fr Δ lps k m' →
      (ar ≠ 0#64 → ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ ar r' ∧
        IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty) →
      Q (ar, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False) ∧
    sfMasterTcCbClosedEnv ro Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False) :=
  ⟨sfStrict_accel_modeV_selfClosed_full_sound hv hModeV hm hd heT hQ,
   sfStrict_accel_modeV_selfClosed_sound hΨM hv hModeV hm hd heT hQ⟩

end

#assert_std3 V2AccelHitWitnessB8
#assert_std3 lk_sf_v2_accel_cb_defEq_sound
#assert_std3 sfV2Accel_strictModeVAccelSound
#assert_std3 sfV2Accel_tcAccelDispatch_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundCb
