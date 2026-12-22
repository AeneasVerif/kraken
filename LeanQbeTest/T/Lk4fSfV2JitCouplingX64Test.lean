/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Native.NatBytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Examples.LeanKernel.Accel.Lqb0
import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.EmitC0Cert
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblast
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTopWp
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundModeVWp
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatPosWitBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatPosWitTop
import LeanQbeTest.T.Lk4fSingleFileCommon
import LeanQbeTest.T.Lk4fSfV2X64Emit
import LeanQbeTest.T.Lk4fSfV2KissatImgBuilt
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Wave-E6 V2 `JitWpX64` Coupling & Dual-Entrypoint X64 Realization Leaf Test
(`Lk4fSfV2JitCouplingX64Test`)

Strictly X64-isolated `[M6]` leaf test (`0` `public import`s, `checkEnvNoArm`, `checkAllowedAxioms`,
`isForall = false` guard, `100%` `#assert_std3`, `0` `sorry`/`native_decide`/`maxHeartbeats`,
**ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`**): connects `MR 129`'s
`v2ModeVJitExecSound_of_jitWpEmitC0` directly to `JitWpX64.jitWpX64Emit_realized_sound` and proves
closed `0`-hyp `lkSfV2KissatX64_jitCoupling_zero_hyp` realizing BOTH
`lk_sf_v2_check_single_file_std3` (baked-in `.rodata` `mv_kissat` + `bvSolveVerifiedBin` on
`Amd64.Native.byteSemRoRel8M`) AND `lk_sf_v2_check_file_mode_v_with_jit` on `lkSfV2KissatX64Img`
(`1,345` fns, `8 MiB` stack).
-/

set_option autoImplicit false
set_option framecalc.check true
namespace LeanQbeTest.T.Lk4fSfV2JitCouplingX64Test
open _root_.Std _root_.Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native LeanQbe.T.Examples.LeanKernel
open Core.Spec Env.Spec Env.AddDecl Spec Spec.Model Spec.Consistency Spec.TcEnvMetaCastCore
open Spec.CallSafeAdequacy TypeChecker.Spec TypeChecker.EngineWpState
open Accel Accel.Lqb0 Accel.Cert Accel.JitCommon Accel.JitWp Accel.JitWpX64
open SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.KernelV2 SingleFile.ByteSemBridge
open SingleFile.Wp2 SingleFile.ConcreteWitnesses SingleFile.KissatWitness SingleFile.FullWpPlain
open SingleFile.NativeBinCb SingleFile.NativeBinWpCore SingleFile.NativeBinWp
open SingleFile.NativeBinMulti SingleFile.FullWpCanon SingleFile.UnivNativeBinSlabIndepBitblast
open SingleFile.UnivDecodeSpec SingleFile.UnivModeVRootedCbSafeGate4
open SingleFile.UnivKissatGEnvEnv SingleFile.UnivKissat10ModeVStepsBase
open SingleFile.UnivSingleFileTopWp SingleFile.UnivV2AccelSoundBase
open SingleFile.UnivV2AccelSoundModeVWp SingleFile.UnivV2KissatPosWitBase
open SingleFile.UnivV2KissatPosWitTop
open LeanQbeTest.T.Lk4fSingleFileCommon LeanQbeTest.T.Lk4fSingleFileX64RtCert
open LeanQbeTest.T.Lk4fSfV2X64TcPlan LeanQbeTest.T.Lk4fSfV2X64TcFlat LeanQbeTest.T.Lk4fSfV2X64TcCert
open LeanQbeTest.T.Lk4fSfV2X64AdPlan LeanQbeTest.T.Lk4fSfV2X64AdCert LeanQbeTest.T.Lk4fSfV2X64Emit
open LeanQbeTest.T.Lk4fSfV2KissatImgBuilt
open scoped LeanQbe.T.FC
#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2JitCouplingX64Test"
/-! ## 1. Direct `MR 129` `V2ModeVJitExecSound` ↔ `JitWpX64.jitWpX64Emit_realized_sound` -/

/-- Two-stage realized C0 `JitWpX64` execution relation (`emit` under ANY `Realization sem
`jitWpX64EmitUnit` followed by execution of emitted x86-64 bytes under `Amd64.Native.byteSem`). -/
def jitWpX64RealizedExecRel {sem : NativeSem} (R : Realization sem jitWpX64EmitUnit) :
    Nat → Nat → Nat → Nat → Nat → Prop :=
  fun prog inBuf scrLen rc outBuf =>
    ∃ (progBs inBs : List UInt8) (outCap workWords : Nat) (emitObs jitObs : NativeObs),
      prog = Accel.JitCommon.encodeBytesU8 progBs ∧ inBuf = Accel.JitCommon.encodeBytesU8 inBs ∧
      requiredWpWorkWords progBs.length ≤ workWords ∧
      progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes ∧
      R.image.Returns sem "jitwpx64_emit" (jitWpX64EmitAbi outCap workWords) #[progBs] emitObs ∧
      emitObs.rc.toNat = emitStatusOk ∧
      (jitWpX64EmitCodeImage (jitWpX64EmitEmittedBytes emitObs)).Returns
        Amd64.Native.byteSem jitWpEntrySym
        (jitWpAbi inBs.length (decodeWpEmitMeta emitObs.outs[1]!).effOutLen scrLen
          (decodeWpEmitMeta emitObs.outs[1]!).effMaxDepth) #[inBs] jitObs ∧
      (rc, outBuf) =
        decodeJitWpOk inBs.length (decodeWpEmitMeta emitObs.outs[1]!).effOutLen jitObs

/-- **Direct `MR 129` ↔ `JitWpX64.jitWpX64Emit_realized_sound` Coupling Theorem (`<= std3`):** -/
theorem v2ModeVJitExecSound_of_jitWpX64Emit_realized {sem : NativeSem}
    (R : Realization sem jitWpX64EmitUnit) (hexp : "jitwpx64_emit" ∈ R.exports) :
    V2ModeVJitExecSound (jitWpX64RealizedExecRel R) := by
  intro prog inBuf scrLen rc outBuf hrel hsafe
  rcases hrel with ⟨progBs, inBs, outCap, workWords, emitObs, jitObs,
    rfl, rfl, hws, hfit, hEmit, hrc, hJit, hres⟩
  have hPost := jitWpX64Emit_realized_sound R hexp (Nat.le_trans (Nat.le_max_left _ _) hws)
    hfit hEmit
  have hMetaRel : JitWpEmitMetaRelOf jitWpX64Backend.compileMod progBs outCap emitStatusOk
      (decodeWpEmitMeta emitObs.outs[1]!) emitObs.outs[0]! := by
    have hwork := hPost.2.2.2; unfold JitWpEmitWorkRel at hwork
    have hmeta : JitWpEmitMetaRel progBs outCap emitObs.rc.toNat
        (decodeWpEmitMeta emitObs.outs[1]!) emitObs.outs[0]! := by simpa [hws] using hwork
    rw [hrc] at hmeta; exact hmeta
  exact v2ModeVJitExecSound_of_jitWpEmitC0 jitWpX64Backend
    (Accel.JitCommon.encodeBytesU8 progBs) (Accel.JitCommon.encodeBytesU8 inBs) scrLen rc outBuf
    ⟨progBs, inBs, emitObs.outs[0]!, outCap, decodeWpEmitMeta emitObs.outs[1]!, jitObs,
      rfl, rfl, hMetaRel, hJit, hres⟩ hsafe

/-- **Closed `0`-Hypothesis SysV x86-64 `V2ModeVJitExecSound` on `jitWpX64EmitX64Real`:** -/
theorem v2ModeVJitExecSound_jitWpX64EmitX64 :
    V2ModeVJitExecSound (jitWpX64RealizedExecRel jitWpX64EmitX64Real) :=
  v2ModeVJitExecSound_of_jitWpX64Emit_realized jitWpX64EmitX64Real List.mem_cons_self
/-- **Compiled `lk_sf_v2_mode_v_cb` Coupled Directly to `JitWpX64.jitWpX64Emit_realized_sound`:** -/
theorem lk_sf_v2_mode_v_cb_jitWpX64_realized_sound {sem : NativeSem}
    (R : Realization sem jitWpX64EmitUnit) (hexp : "jitwpx64_emit" ∈ R.exports)
    (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {ns : LkAccelNames} {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {vRunSafeWp : Nat → Nat → Nat → Nat → VExpr → VExpr}
    {vEvalWp : Nat → Nat → Nat → VExpr → VExpr}
    {vResOkPair vPairNat : Nat → Nat → VExpr} {vResPairTy vPairTy : VExpr}
    (hF : V2ModeVEnvFaithfulB8 ns bud env lkenv vRunSafeWp vEvalWp vResOkPair vPairNat
      vResPairTy vPairTy)
    {S_recog : Spec [i64, i64, i64, i64] [i32]} {S_gates : Spec [i64, i64, i64, i32] [i64]}
    (hRcM : TypeChecker.EngineWpState.SpecMono S_recog)
    (hGtM : TypeChecker.EngineWpState.SpecMono S_gates)
    (hRecog : Γ.Has "lk_ro_recognize_wp_trigger" S_recog)
    (hGates : Γ.Has "lk_sf_v2_mode_v_cb_gates" S_gates)
    {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64} {eE : LkExpr} {Q : Post [i64]} {X : XPost}
    (hSpec : lkSfModeVCbSpec S_recog S_gates xs m (fun (r, ()) m' =>
      (r ≠ 0#64 → (∃ prog inBuf scrLen fuel h rc outBuf,
          eE = lkMkRunSafeLqb0WpApp ns prog inBuf scrLen fuel h ∧
          lkTrSpecGateB8 bud env lkenv h (lkMkCallSafeWithinType ns prog inBuf scrLen fuel) ∧
          jitWpX64RealizedExecRel R prog inBuf scrLen rc outBuf) ∨
        (∃ prog inBuf scrLen h rc outBuf, eE = lkMkEvalWpLqb0App ns prog inBuf scrLen h ∧
          lkTrSpecGateB8 bud env lkenv h (lkMkCallSafeType ns prog inBuf scrLen) ∧
          jitWpX64RealizedExecRel R prog inBuf scrLen rc outBuf)) ∧
      ((r ≠ 0#64 → (∃ prog inBuf scrLen fuel h h' rc outBuf,
          eE = lkMkRunSafeLqb0WpApp ns prog inBuf scrLen fuel h ∧ TrExprS env lkenv [] .empty h h' ∧
          (∀ U v, IsDefEqB (fun k => k ≤ 8) bud env U v [] (vRunSafeWp prog inBuf scrLen fuel h')
            (vResOkPair rc outBuf) vResPairTy) ∧
          LkDefEqRel lkenv eE (lkMkResOkPairExpr ns rc outBuf)) ∨
        (∃ prog inBuf scrLen h h' rc outBuf, eE = lkMkEvalWpLqb0App ns prog inBuf scrLen h ∧
          TrExprS env lkenv [] .empty h h' ∧
          (∀ U v, IsDefEqB (fun k => k ≤ 8) bud env U v [] (vEvalWp prog inBuf scrLen h')
            (vPairNat rc outBuf) vPairTy) ∧
          LkDefEqRel lkenv eE (lkMkPairNatExpr ns rc outBuf))) → Q (r, ()) m')) X) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_mode_v_cb.body xs m Q X :=
  lk_sf_v2_mode_v_cb_sound_gen ro Γ Ψ hF (v2ModeVJitExecSound_of_jitWpX64Emit_realized R hexp)
    hRcM hGtM hRecog hGates hSpec
/-- Positive 2-stage SysV x86-64 execution witness on `progCopyXor`. -/
theorem jitWpX64RealizedExecRel_copyXor_pos :
    jitWpX64RealizedExecRel jitWpX64EmitX64Real (encodeMod0 progCopyXor) sampleInBuf 8 4
      sampleOutBuf := by
  let inBs : List UInt8 := [0x10, 0x20, 0x30, 0x40]
  let progBs : List UInt8 := LeanQbe.T.Native.decodeBytes (encodeMod0 progCopyXor)
  have hsbl : sizedBytesLen? (encodeMod0 progCopyXor) = some 184 := by decide
  have henc : Accel.JitCommon.encodeBytesU8 progBs = encodeMod0 progCopyXor :=
    encodeBytesU8_decodeBytes (sizedBytesLen?_iff_native.mp hsbl).2.1
  have hlen : progBs.length = 184 := by
    rw [LeanQbe.T.Native.decodeBytes_length]; exact (sizedBytesLen?_iff_native.mp hsbl).2.2
  have hin : Accel.JitCommon.encodeBytesU8 inBs = sampleInBuf := by decide
  have hrun : runSafeLqb0 (Accel.JitCommon.encodeBytesU8 progBs)
      (Accel.JitCommon.encodeBytesU8 inBs) 8 (2 ^ 6) = .ok (4, sampleOutBuf) := by
    rw [henc, hin]; exact nv_progCopyXor_runSafe
  obtain ⟨emitObs, jitObs, hEmit, hrc, hJit, hEq⟩ := emitC0X64_wp_two_stage_exists
    (by rw [henc]; decide) (runSafeLqb0_complete hrun).toSafe
    (by decide : wpTotalX64Bytes progCopyXor < wpMaxBytes)
    (by decide : wpTotalX64Bytes progCopyXor ≤ 8192) (Nat.le_refl _) (by rw [hlen]; decide)
  rw [evalFuelFree_eq_of_runSafe (e := 6) hrun] at hEq
  exact ⟨progBs, inBs, 8192, requiredWpWorkWords progBs.length, emitObs, jitObs,
    henc.symm, hin.symm, Nat.le_refl _, by rw [hlen]; decide, hEmit, hrc, hJit, hEq.symm⟩

/-! ## 2. Canonical 2-Pass `v2X64Γplain`/`v2X64Γ` & Dual-Entrypoint X64 Realization -/
noncomputable abbrev v2X64Host (baseAddr : Int64) : x64Target.mach.Host :=
  x64RoHostOfBuild {} lkSfV2RoExports lkSfV2KissatAllX64Code lkSfV2KissatRoDefs
    lkSfV2KissatX64Img lkSfV2KissatX64Img_built.1 baseAddr
noncomputable abbrev v2X64Ro (baseAddr : Int64) : RoState :=
  lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
noncomputable abbrev v2X64BaseOk (baseAddr : Int64) : Prop :=
  baseAddr.toUInt64.toNat % 4096 = 0 ∧
  baseAddr.toUInt64.toNat + lkSfV2KissatX64Img.text.size < 2 ^ 64
def v2X64ΓpL1P (L1fns : List Fn) (ro : RoState) : Env :=
  foldFnEnv ro lkSfBotCodeSpec (fun _ _ _ _ _ _ _ => False) L1fns
def v2X64ΓpL1bP (L1fns : List Fn) (ro : RoState) : Env :=
  foldFnEnv ro lkSfBotCodeSpec (v2X64ΓpL1P L1fns ro) lkSfAccHookMod.fns
def v2X64ΓpL2P (L1fns : List Fn) (l2PNames : List Sym) (semP : Env → Env) (ro : RoState) : Env :=
  extendSemEnv l2PNames semP (v2X64ΓpL1bP L1fns ro)
def v2X64ΓpL2nbP (L1fns : List Fn) (l2PNames : List Sym) (semP : Env → Env) (ro : RoState) : Env :=
  foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (v2X64ΓpL2P L1fns l2PNames semP ro) lkSfV2NbHelperMod.fns
def v2X64ΓpSyncP (L1fns : List Fn) (l2PNames : List Sym) (semP : Env → Env) (ro : RoState) : Env :=
  foldFnEnv ro lkSfBotCodeSpec (v2X64ΓpL2nbP L1fns l2PNames semP ro) lkSfV2SyncMod.fns
def v2X64ΓpCbCoreP (L1fns : List Fn) (l2PNames : List Sym) (semP : Env → Env)
    (Ψjit : RoState → CodeSpecEnv) (ro : RoState) : Env :=
  foldFnEnv ro (lkSfV2CbCoreCodeSpec Ψjit ro)
    (v2X64ΓpSyncP L1fns l2PNames semP ro) lkSfV2CbCoreMod.fns
def v2X64ΓplainP (L1fns : List Fn) (l2PNames : List Sym) (semP : Env → Env)
    (Ψjit : RoState → CodeSpecEnv) (ro : RoState) : Env :=
  foldFnEnv ro lkSfBotCodeSpec (v2X64ΓpCbCoreP L1fns l2PNames semP Ψjit ro) lkSfV2AccelCbMod.fns
def v2X64ΓL1bP (L1fns : List Fn) (l2PNames : List Sym) (semP : Env → Env)
    (Ψjit : RoState → CodeSpecEnv) (ro : RoState) : Env :=
  foldFnEnv ro (lkSfV2AccelCodeSpec (v2X64ΓplainP L1fns l2PNames semP Ψjit) ro)
    (v2X64ΓpL1P L1fns ro) lkSfAccHookMod.fns
def v2X64ΓL2P (L1fns : List Fn) (l2PNames l2Names : List Sym) (semP sem2 : Env → Env)
    (Ψjit : RoState → CodeSpecEnv) (ro : RoState) : Env :=
  extendSemEnv l2Names sem2 (v2X64ΓL1bP L1fns l2PNames semP Ψjit ro)
def v2X64ΓL2nbP (L1fns : List Fn) (l2PNames l2Names : List Sym) (semP sem2 : Env → Env)
    (Ψjit : RoState → CodeSpecEnv) (ro : RoState) : Env :=
  foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (v2X64ΓL2P L1fns l2PNames l2Names semP sem2 Ψjit ro) lkSfV2NbHelperMod.fns
def v2X64ΓAdPreP (L1fns adPreFns : List Fn) (l2PNames l2Names : List Sym) (semP sem2 : Env → Env)
    (Ψjit : RoState → CodeSpecEnv) (ro : RoState) : Env :=
  foldFnEnv ro lkSfBotCodeSpec
    (v2X64ΓL2nbP L1fns l2PNames l2Names semP sem2 Ψjit ro) adPreFns
def v2X64ΓP (L1fns adPreFns adPostFns : List Fn) (l2PNames l2Names : List Sym)
    (semP sem2 : Env → Env) (Ψjit : RoState → CodeSpecEnv) (ro : RoState) : Env :=
  foldFnEnv ro
    (lkSfV2AdCodeSpec (v2X64ΓplainP L1fns l2PNames semP Ψjit)
      (v2X64ΓAdPreP L1fns adPreFns l2PNames l2Names semP sem2 Ψjit) Ψjit ro)
    (v2X64ΓAdPreP L1fns adPreFns l2PNames l2Names semP sem2 Ψjit ro) adPostFns

private noncomputable abbrev v2L2PN := lkSfV2TcX64PlainBudgetMod.toModule.fns.map Fn.name
private noncomputable abbrev v2L2N := lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name
private abbrev v2SemP : Env → Env := fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀
private abbrev v2Sem2 : Env → Env := fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀
noncomputable abbrev v2X64Γplain (Ψjit : RoState → CodeSpecEnv) : RoState → Env :=
  v2X64ΓplainP lkSfRtLiveMod.fns v2L2PN v2SemP Ψjit
noncomputable abbrev v2X64Γ (Ψjit : RoState → CodeSpecEnv) : RoState → Env :=
  v2X64ΓP lkSfRtLiveMod.fns lkSfV2AdPre_fns lkSfV2AdPost_fns v2L2PN v2L2N v2SemP v2Sem2 Ψjit
noncomputable abbrev v2X64ΓplainCore : RoState → Env :=
  v2X64Γplain (lkSfCoreVmCodeSpec (v2X64ΓpL1P lkSfRtLiveMod.fns))
noncomputable abbrev v2X64ΓCore : RoState → Env :=
  v2X64Γ (lkSfCoreVmCodeSpec (v2X64ΓpL1P lkSfRtLiveMod.fns))

section DisjAndNodup
private abbrev v2N1b := lkSfAccHookMod.fns.map Fn.name
private abbrev v2N2 := lkSfTcEngine_fns.map Fn.name
private abbrev v2N2nb := lkSfV2NbHelperMod.fns.map Fn.name
private abbrev v2NSync := lkSfV2SyncMod.fns.map Fn.name
private abbrev v2NCb := lkSfV2CbCoreMod.fns.map Fn.name
private abbrev v2NAcc := lkSfV2AccelCbMod.fns.map Fn.name
private abbrev v2FnsOk (Γ : RoState → Env) (Ψ : RoState → CodeSpecEnv) (fns : List Fn) : Prop :=
  ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
    ∀ f ∈ fns, f.Wf ∧
      ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E → Func.wpRoInd ro (Γ ro) (Ψ ro) f.body xs m P E
private abbrev v2NoEx (Γ : RoState → Env) : Prop :=
  ∀ ro g as bs xs m Q X, Γ ro g as bs xs m Q X → Γ ro g as bs xs m Q (fun _ _ _ _ => False)
private abbrev v2SemOk (Γ : RoState → Env) (names : List Sym) (sem : Env → Env) : Prop :=
  ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
    ∀ (f : Fn), f.name ∈ names →
      ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E → sem (Γ ro) f.name f.as f.rs xs m P E
private theorem v2Full_names_nodup :
    ((lkSfRtLiveMod.fns ++ lkSfAccHookMod.fns ++ lkSfTcEngine_fns ++
      lkSfV2NbHelperMod.fns ++ (lkSfV2AdPre_fns ++ lkSfV2AdPost_fns)).map Fn.name).Nodup := by
  have h0 := lkSfV2KissatAllX64_namesNodup; rw [List.map_append] at h0
  have heq : lkSfV2FullMod.fns = lkSfRtLiveMod.fns ++ lkSfAccHookMod.fns ++ lkSfTcEngine_fns ++
      lkSfV2NbHelperMod.fns ++ (lkSfV2AdPre_fns ++ lkSfV2AdPost_fns) := by
    dsimp only [lkSfV2FullMod, lkSfRtLiveMod, lkSfAccHookMod, lkSfV2NbHelperMod,
      lkSfV2AdLayer_fns, lkSfV2AdPre_fns, lkSfV2AdPost_fns]; simp only [List.append_assoc]
  rw [← heq]; exact (List.nodup_append.mp h0).1

private theorem v2_nodup_split {α : Type _} {a b : List α} (h : (a ++ b).Nodup) :
    a.Nodup ∧ b.Nodup ∧ (∀ x ∈ a, x ∉ b) ∧ (∀ x ∈ b, x ∉ a) := by
  obtain ⟨ha, hb, hab⟩ := List.nodup_append.mp h
  exact ⟨ha, hb, fun x hx hy => hab x hx x hy rfl, fun x hx hy => hab x hy x hx rfl⟩
private theorem v2_l2_sub_of {fns : List Fn} (hEq : fns = (sccOrder lkSfTcEngine_fns).flatten)
    (s : Sym) (hs : s ∈ fns.map Fn.name) : s ∈ v2N2 := by
  rw [hEq] at hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
  exact List.mem_map.mpr ⟨f, mem_of_mem_flatten_sccOrder_sf hf, rfl⟩
private theorem v2_l2Plain_sub_tc : ∀ s ∈ v2L2PN, s ∈ v2N2 :=
  v2_l2_sub_of lkSfV2TcX64PlainBudgetMod_fns_scc_eq
private theorem v2_l2_sub_tc : ∀ s ∈ v2L2N, s ∈ v2N2 :=
  v2_l2_sub_of lkSfV2TcX64BudgetMod_fns_scc_eq
private theorem v2_sync_sub_adPre (s : Sym) (hs : s ∈ v2NSync) :
    s ∈ lkSfV2AdPre_fns.map Fn.name := by
  have h1 : s = lk_sf_v2_sync_ctx_env.name := by simpa [v2NSync, lkSfV2SyncMod] using hs
  subst h1; refine List.mem_map.mpr ⟨lk_sf_v2_sync_ctx_env, ?_, rfl⟩
  dsimp only [lkSfV2AdPre_fns]; refine List.mem_append_left _ (List.mem_append_left _ ?_)
  dsimp only [lkSfV2SimpleInd_fns]; refine List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ ?_))); dsimp only [lkSfV2SyncSrc_fns]; simp
private theorem v2_cbCore_sub_adPost (s : Sym) (hs : s ∈ v2NCb) :
    s ∈ lkSfV2AdPost_fns.map Fn.name := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs; refine List.mem_map.mpr ⟨f, ?_, rfl⟩
  dsimp only [lkSfV2CbCoreMod, lkSfV2CbCore_fns] at hf; dsimp only [lkSfV2AdPost_fns]
  rcases List.mem_append.mp hf with h1 | h2
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ h1))))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ h2)))
private theorem v2_accelCb_sub_adPost (s : Sym) (hs : s ∈ v2NAcc) :
    s ∈ lkSfV2AdPost_fns.map Fn.name := by
  have h1 : s = lk_sf_v2_accel_cb.name := by simpa [v2NAcc, lkSfV2AccelCbMod] using hs
  subst h1; refine List.mem_map.mpr ⟨lk_sf_v2_accel_cb, ?_, rfl⟩
  dsimp only [lkSfV2AdPost_fns]; refine List.mem_append_right _ ?_
  dsimp only [lkSfV2EntrySrc_fns]; simp
private theorem v2_p1_tail_nodup : ((v2NSync ++ v2NCb) ++ v2NAcc).Nodup := by
  have h : (v2NSync ++ v2NCb) ++ v2NAcc =
      ["lk_sf_v2_sync_ctx_env", "lk_sf_v2_mk_cs_app3", "lk_sf_v2_mk_expected_cs_type",
       "lk_sf_v2_mode_v_check_proof", "lk_sf_v2_mode_v_run_jit", "lk_sf_v2_mode_v_exec",
       "lk_sf_v2_mode_v_cb_gates", "lk_sf_v2_mode_v_cb", "lk_sf_v2_nb_verify_exp_ty",
       "lk_sf_v2_nb_check_proof", "lk_sf_v2_nb_cb_gates", "lk_sf_v2_native_bin_cb",
       "lk_sf_v2_is_ba_mk_name", "lk_sf_v2_nb5_table_find", "lk_sf_v2_nb5_recognize",
       "lk_sf_v2_nb5_check_proof", "lk_sf_v2_nb5_run_bin", "lk_sf_v2_native_bin5_cb",
       "lk_sf_v2_accel_cb"] := rfl
  rw [h]; decide

private theorem m3_1 {α} {a b c : List α} {x : α} (h : x ∈ a) : x ∈ a ++ b ++ c :=
  List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h)))
private theorem m3_2 {α} {a b c : List α} {x : α} (h : x ∈ b) : x ∈ a ++ b ++ c :=
  List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr h)))
private theorem m4_1 {α} {a b c d : List α} {x : α} (h : x ∈ a) : x ∈ a ++ b ++ c ++ d :=
  List.mem_append.mpr (Or.inl (m3_1 h))
private theorem m4_2 {α} {a b c d : List α} {x : α} (h : x ∈ b) : x ∈ a ++ b ++ c ++ d :=
  List.mem_append.mpr (Or.inl (m3_2 h))
private theorem m4_3 {α} {a b c d : List α} {x : α} (h : x ∈ c) : x ∈ a ++ b ++ c ++ d :=
  List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr h)))
private theorem m4_4 {α} {a b c d : List α} {x : α} (h : x ∈ d) : x ∈ a ++ b ++ c ++ d :=
  List.mem_append.mpr (Or.inr h)

private theorem v2_stages_nodup_disj_param {L1fns adPreFns adPostFns : List Fn}
    (h0 : ((L1fns ++ lkSfAccHookMod.fns ++ lkSfTcEngine_fns ++
      lkSfV2NbHelperMod.fns ++ (adPreFns ++ adPostFns)).map Fn.name).Nodup) :
    let n1 := L1fns.map Fn.name; let nPre := adPreFns.map Fn.name
    let nPost := adPostFns.map Fn.name
    n1.Nodup ∧ v2N1b.Nodup ∧ v2N2.Nodup ∧ v2N2nb.Nodup ∧ nPre.Nodup ∧ nPost.Nodup ∧
    (∀ x ∈ v2N1b, x ∉ n1) ∧ (∀ x ∈ v2N2, x ∉ v2N1b ++ n1) ∧
    (∀ x ∈ v2N2nb, x ∉ v2N2 ++ v2N1b ++ n1) ∧ (∀ x ∈ nPre, x ∉ v2N2nb ++ v2N2 ++ v2N1b ++ n1) ∧
    (∀ x ∈ nPost, x ∉ nPre ++ v2N2nb ++ v2N2 ++ v2N1b ++ n1) := by
  simp only [List.map_append] at h0
  obtain ⟨h1234, hAd, _, hAdD⟩ := v2_nodup_split h0
  obtain ⟨hPre, hPost, _, hPostPre⟩ := v2_nodup_split hAd
  obtain ⟨h123, h2nb, _, h2nbD⟩ := v2_nodup_split h1234
  obtain ⟨h12, h2, _, h2D⟩ := v2_nodup_split h123
  obtain ⟨h1, h1b, _, h1bD⟩ := v2_nodup_split h12
  have to4 : ∀ {x}, x ∈ v2N2nb ++ v2N2 ++ v2N1b ++ L1fns.map Fn.name →
      x ∈ L1fns.map Fn.name ++ v2N1b ++ v2N2 ++ v2N2nb := fun {x} hm => by
    simp only [List.mem_append] at hm ⊢
    exact hm.elim (fun h => h.elim (fun h => h.elim Or.inr (Or.inl ∘ Or.inr))
      (Or.inl ∘ Or.inl ∘ Or.inr)) (Or.inl ∘ Or.inl ∘ Or.inl)
  refine ⟨h1, h1b, h2, h2nb, hPre, hPost, h1bD,
    fun x hx hm => h2D x hx (List.mem_append.mpr (List.mem_append.mp hm).symm),
    fun x hx hm => by
      simp only [List.mem_append] at hm
      exact hm.elim (fun h => h.elim (h2nbD x hx ∘ List.mem_append.mpr ∘ Or.inr)
        (h2nbD x hx ∘ m3_2)) (h2nbD x hx ∘ m3_1),
    fun x hx hm => hAdD x (List.mem_append.mpr (Or.inl hx)) (to4 hm),
    fun x hx hm => by
      have hxa : x ∈ adPreFns.map Fn.name ++ adPostFns.map Fn.name :=
        List.mem_append.mpr (Or.inr hx)
      simp only [List.mem_append] at hm
      exact hm.elim (fun h => h.elim (fun h => h.elim (fun h => h.elim (hPostPre x hx)
        (hAdD x hxa ∘ to4 ∘ m4_1)) (hAdD x hxa ∘ to4 ∘ m4_2)) (hAdD x hxa ∘ to4 ∘ m4_3))
        (hAdD x hxa ∘ to4 ∘ m4_4)⟩
private theorem v2_le_tr {Γ₁ Γ₂ Γ₃ : Env} (h1 : Env.le Γ₁ Γ₂) (h2 : Env.le Γ₂ Γ₃) :
    Env.le Γ₁ Γ₃ := fun g a b xs m P E hg => h2 g a b xs m P E (h1 g a b xs m P E hg)
private theorem v2_wp_lift {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ : CodeSpecEnv} {as bs : List Ty}
    {body : Func as bs} {xs : Tup Val as} {m : Mem 64} {P : Post bs} {E : XPost}
    (hle : Env.le Γ₁ Γ₂) (hwp : Func.wpRoInd ro Γ₁ Ψ body xs m P (fun _ _ _ _ => False)) :
    Func.wpRoInd ro Γ₂ Ψ body xs m P E :=
  wpRoInd_conseq (RoState.CodeExtends.refl ro) hle (fun _ _ _ _ _ _ _ hp => hp)
    (fun _ _ hq => hq) (fun _ _ _ _ hFalse => False.elim hFalse) _ m hwp
private theorem v2_adCodeSpec_mono_Γ {Γp Γ₁ Γ₂ : RoState → Env} {Ψjit : RoState → CodeSpecEnv}
    {ro : RoState} (hle : Env.le (Γ₁ ro) (Γ₂ ro)) :
    ∀ p a b xs m Q X, lkSfV2AdCodeSpec Γp Γ₁ Ψjit ro p a b xs m Q X →
      lkSfV2AdCodeSpec Γp Γ₂ Ψjit ro p a b xs m Q X := fun _ _ _ xs m Q X hcs =>
  hcs.elim (fun ⟨g, hg, ha, has, hbs, hG⟩ =>
      Or.inl ⟨g, hg, ha, has, hbs, hle g.name g.as g.rs (has ▸ xs) m (hbs ▸ Q) X hG⟩)
    fun h => h.elim (fun ⟨ha, has, hbs, hG⟩ => Or.inr (Or.inl ⟨ha, has, hbs,
      hle "lk_sf_v2_ad_add_inductive" _ _ (has ▸ xs) m (hbs ▸ Q) X hG⟩))
    fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inl)
    fun h => h.elim (fun ⟨ha, has, hbs, hG⟩ => Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, has, hbs,
      hle "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]
        (has ▸ xs) m (hbs ▸ Q) X hG⟩)))) (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr)

section ParamCanon

variable (L1fns adPreFns adPostFns : List Fn) (l2PNames l2Names : List Sym) (semP sem2 : Env → Env)
variable (hFullNd : ((L1fns ++ lkSfAccHookMod.fns ++ lkSfTcEngine_fns ++
  lkSfV2NbHelperMod.fns ++ (adPreFns ++ adPostFns)).map Fn.name).Nodup)
variable (hPSub : ∀ s ∈ l2PNames, s ∈ v2N2) (h2Sub : ∀ s ∈ l2Names, s ∈ v2N2)
variable (hSyncPre : ∀ s ∈ v2NSync, s ∈ adPreFns.map Fn.name)
variable (hCbPost : ∀ s ∈ v2NCb, s ∈ adPostFns.map Fn.name)
variable (hAccPost : ∀ s ∈ v2NAcc, s ∈ adPostFns.map Fn.name)

private theorem v2_dom_pL1 (ro : RoState) :
    EnvDomSub (v2X64ΓpL1P L1fns ro) (L1fns.map Fn.name) := by
  rw [← List.append_nil (L1fns.map Fn.name)]
  exact envDomSub_foldFn (ro := ro) (Ψ := lkSfBotCodeSpec) envDomSub_bot (fns := L1fns)
private theorem v2_dom_L2_gen {names : List Sym} {sem : Env → Env} {Γ1b : Env}
    (hsub : ∀ s ∈ names, s ∈ v2N2) (h1b : EnvDomSub Γ1b (v2N1b ++ L1fns.map Fn.name)) :
    EnvDomSub (extendSemEnv names sem Γ1b) (v2N2 ++ v2N1b ++ L1fns.map Fn.name) :=
  fun g a b xs m P E hg => by
    have h0 := envDomSub_extendSem h1b g a b xs m P E hg; simp only [List.mem_append] at h0 ⊢
    rcases h0 with h | h | h
    · exact Or.inl (Or.inl (hsub g h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
private theorem v2_dom_L2nb_gen {names : List Sym} {sem : Env → Env} {Γ1b : Env} {ro : RoState}
    (hsub : ∀ s ∈ names, s ∈ v2N2) (h1b : EnvDomSub Γ1b (v2N1b ++ L1fns.map Fn.name)) :
    EnvDomSub (foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
      (extendSemEnv names sem Γ1b) lkSfV2NbHelperMod.fns)
      (v2N2nb ++ v2N2 ++ v2N1b ++ L1fns.map Fn.name) := fun g a b xs m P E hg => by
  have h0 := envDomSub_foldFn (v2_dom_L2_gen L1fns hsub h1b) g a b xs m P E hg
  simp only [List.append_assoc] at h0 ⊢; exact h0
private theorem v2_p1_doms (hPSub : ∀ s ∈ l2PNames, s ∈ v2N2) (Ψjit : RoState → CodeSpecEnv)
    (ro : RoState) : EnvDomSub (v2X64ΓpL1bP L1fns ro) (v2N1b ++ L1fns.map Fn.name) ∧
    EnvDomSub (v2X64ΓpL2nbP L1fns l2PNames semP ro)
      (v2N2nb ++ v2N2 ++ v2N1b ++ L1fns.map Fn.name) ∧
    EnvDomSub (v2X64ΓpSyncP L1fns l2PNames semP ro)
      (v2NSync ++ (v2N2nb ++ v2N2 ++ v2N1b ++ L1fns.map Fn.name)) ∧
    EnvDomSub (v2X64ΓpCbCoreP L1fns l2PNames semP Ψjit ro)
      (v2NCb ++ v2NSync ++ (v2N2nb ++ v2N2 ++ v2N1b ++ L1fns.map Fn.name)) := by
  have h1b : EnvDomSub (v2X64ΓpL1bP L1fns ro) (v2N1b ++ L1fns.map Fn.name) :=
    envDomSub_foldFn (v2_dom_pL1 L1fns ro)
  have h2nb : EnvDomSub (v2X64ΓpL2nbP L1fns l2PNames semP ro)
      (v2N2nb ++ v2N2 ++ v2N1b ++ L1fns.map Fn.name) := v2_dom_L2nb_gen L1fns hPSub h1b
  have hS : EnvDomSub (v2X64ΓpSyncP L1fns l2PNames semP ro)
      (v2NSync ++ (v2N2nb ++ v2N2 ++ v2N1b ++ L1fns.map Fn.name)) := envDomSub_foldFn h2nb
  exact ⟨h1b, h2nb, hS, fun g a b xs m P E hg => by
    have h0 := envDomSub_foldFn hS g a b xs m P E hg; simp only [List.append_assoc] at h0 ⊢
    exact h0⟩
private theorem v2_dom_AdPre (h2Sub : ∀ s ∈ l2Names, s ∈ v2N2) (Ψjit : RoState → CodeSpecEnv)
    (ro : RoState) : EnvDomSub (v2X64ΓAdPreP L1fns adPreFns l2PNames l2Names semP sem2 Ψjit ro)
      (adPreFns.map Fn.name ++ v2N2nb ++ v2N2 ++ v2N1b ++ L1fns.map Fn.name) :=
  fun g a b xs m P E hg => by
    have h0 := envDomSub_foldFn
      (v2_dom_L2nb_gen L1fns h2Sub (envDomSub_foldFn (v2_dom_pL1 L1fns ro))) g a b xs m P E hg
    simp only [List.append_assoc] at h0 ⊢; exact h0

section WithFullNd
include hFullNd
private theorem v2_l1_to_l2nb_wp_ok (hL1Wf : ∀ f ∈ L1fns, f.Wf)
    {Ψ1b : RoState → CodeSpecEnv} {names : List Sym} {sem : Env → Env} {Γtop : RoState → Env}
    (hSub : ∀ s ∈ names, s ∈ v2N2)
    (hMono : ∀ {Γ₁ Γ₂}, Env.le Γ₁ Γ₂ → Env.le (sem Γ₁) (sem Γ₂))
    (hXMono : ∀ {Γ₀}, EnvXMono Γ₀ → EnvXMono (sem Γ₀))
    (hStrip : ∀ ro g, g ∈ v2N2nb ++ v2N2 ++ v2N1b ++ L1fns.map Fn.name →
      ∀ as bs xs m P E, Γtop ro g as bs xs m P E →
        foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
          (extendSemEnv names sem (foldFnEnv ro (Ψ1b ro) (v2X64ΓpL1P L1fns ro) lkSfAccHookMod.fns))
          lkSfV2NbHelperMod.fns g as bs xs m P (fun _ _ _ _ => False))
    (hLeTop : ∀ ro, Env.le (foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
        (extendSemEnv names sem (foldFnEnv ro (Ψ1b ro) (v2X64ΓpL1P L1fns ro) lkSfAccHookMod.fns))
        lkSfV2NbHelperMod.fns) (Γtop ro)) :
    v2FnsOk Γtop (fun _ => lkSfBotCodeSpec) L1fns ∧ v2FnsOk Γtop Ψ1b lkSfAccHookMod.fns ∧
    v2SemOk Γtop names sem ∧
    v2FnsOk Γtop (fun ro => lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
      lkSfV2NbHelperMod.fns := by
  obtain ⟨h1N, h1bN, _, h2nbN, _, _, h1bD, h2D, h2nbD, _, _⟩ := v2_stages_nodup_disj_param hFullNd
  have hStep : ∀ ro,
      let Γ1b := foldFnEnv ro (Ψ1b ro) (v2X64ΓpL1P L1fns ro) lkSfAccHookMod.fns
      let Γ2 := extendSemEnv names sem Γ1b
      let Γ2nb := foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
        Γ2 lkSfV2NbHelperMod.fns
      Env.le (v2X64ΓpL1P L1fns ro) Γ1b ∧ Env.le Γ1b Γ2 ∧ Env.le Γ2 Γ2nb := fun ro =>
    ⟨foldFnEnv_le (foldFnEnv_xFree _ _ _ _) (v2_dom_pL1 L1fns ro) h1bN h1bD,
     extendSemEnv_le (foldFnEnv_xFree _ _ _ _) (envDomSub_foldFn (v2_dom_pL1 L1fns ro))
       (fun x hx => h2D x (hSub x hx)),
     foldFnEnv_le (extendSemEnv_xFree _ _ _)
       (v2_dom_L2_gen L1fns hSub (envDomSub_foldFn (v2_dom_pL1 L1fns ro))) h2nbN h2nbD⟩
  refine ⟨fun ro _ _ f hf => ⟨hL1Wf f hf, fun xs m P E hF => ?_⟩,
    fun ro _ _ f hf => ⟨lkSfAccHook_fns_wf f hf, fun xs m P E hF => ?_⟩,
    fun ro _ _ f hf2 xs m P E hF => ?_,
    fun ro _ _ f hf => ⟨lkSfV2NbHelper_fns_wf f hf, fun xs m P E hF => ?_⟩⟩
  · obtain ⟨hL1, hL2, hL3⟩ := hStep ro
    have hf1 : f.name ∈ L1fns.map Fn.name := List.mem_map.mpr ⟨f, hf, rfl⟩
    have hF' := hStrip ro _ (m4_4 hf1) _ _ _ _ _ _ hF
    have hnb : f.name ∉ v2N2nb := fun hm => h2nbD _ hm (List.mem_append.mpr (Or.inr hf1))
    rw [foldFnEnv_eq_of_not_mem hnb, extendSemEnv,
      ite_eq_right (fun hm => h2D _ (hSub _ hm) (List.mem_append.mpr (Or.inr hf1))),
      foldFnEnv_eq_of_not_mem (fun hm => h1bD _ hm hf1)] at hF'
    exact v2_wp_lift (v2_le_tr hL1 (v2_le_tr hL2 (v2_le_tr hL3 (hLeTop ro))))
      (foldFnEnv_wp (fun _ _ _ _ _ _ _ _ h => h) envDomSub_bot h1N (fun _ _ h => nomatch h)
        f hf xs m P _ hF')
  · obtain ⟨_, hL2, hL3⟩ := hStep ro
    have hf1b : f.name ∈ v2N1b := List.mem_map.mpr ⟨f, hf, rfl⟩
    have hF' := hStrip ro _ (m4_3 hf1b) _ _ _ _ _ _ hF
    rw [foldFnEnv_eq_of_not_mem (fun hm => h2nbD _ hm (m3_2 hf1b)), extendSemEnv,
      ite_eq_right (fun hm => h2D _ (hSub _ hm) (List.mem_append.mpr (Or.inl hf1b)))] at hF'
    exact v2_wp_lift (v2_le_tr hL2 (v2_le_tr hL3 (hLeTop ro)))
      (foldFnEnv_wp (foldFnEnv_xFree _ _ _ _) (v2_dom_pL1 L1fns ro) h1bN h1bD f hf xs m P _ hF')
  · obtain ⟨_, hL2, hL3⟩ := hStep ro
    have hf2t : f.name ∈ v2N2 := hSub f.name hf2
    have hF' := hStrip ro _ (m4_2 hf2t) _ _ _ _ _ _ hF
    rw [foldFnEnv_eq_of_not_mem (fun hm => h2nbD _ hm (m3_1 hf2t)),
      extendSemEnv, ite_eq_left hf2] at hF'
    exact hMono (v2_le_tr hL2 (v2_le_tr hL3 (hLeTop ro))) _ _ _ _ _ _ _
      (hXMono (envXFree_to_xMono (foldFnEnv_xFree _ _ _ _))
        _ _ _ _ _ _ _ E (fun _ _ _ _ hFalse => False.elim hFalse) hF')
  · have hF' := hStrip ro _ (m4_1 (List.mem_map.mpr ⟨f, hf, rfl⟩)) _ _ _ _ _ _ hF
    exact v2_wp_lift (hLeTop ro) (foldFnEnv_wp (extendSemEnv_xFree _ _ _)
      (v2_dom_L2_gen L1fns hSub (envDomSub_foldFn (v2_dom_pL1 L1fns ro))) h2nbN h2nbD f hf xs m P _
      hF')
private theorem v2_post_not4 :
    ∀ x ∈ adPostFns.map Fn.name, x ∉ v2N2nb ++ v2N2 ++ v2N1b ++ L1fns.map Fn.name :=
  fun x hx hm => (v2_stages_nodup_disj_param hFullNd).2.2.2.2.2.2.2.2.2.2 x hx (by
    simp only [List.mem_append] at hm ⊢; rcases hm with ((h | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h)
private theorem v2_p2_strip2 {Ψjit : RoState → CodeSpecEnv} {ro : RoState} {g : Sym}
    (hg : g ∈ v2N2nb ++ v2N2 ++ v2N1b ++ L1fns.map Fn.name) {as bs xs m P E} :
    v2X64ΓP L1fns adPreFns adPostFns l2PNames l2Names semP sem2 Ψjit ro g as bs xs m P E ↔
      v2X64ΓL2nbP L1fns l2PNames l2Names semP sem2 Ψjit ro g as bs xs m P
        (fun _ _ _ _ => False) := by
  have hnPost : g ∉ adPostFns.map Fn.name := fun hm =>
    v2_post_not4 L1fns adPreFns adPostFns hFullNd g hm hg
  have hnPre : g ∉ adPreFns.map Fn.name := fun hm =>
    (v2_stages_nodup_disj_param hFullNd).2.2.2.2.2.2.2.2.2.1 g hm hg
  rw [v2X64ΓP, foldFnEnv_eq_of_not_mem hnPost, v2X64ΓAdPreP, foldFnEnv_eq_of_not_mem hnPre]
section WithPSub
include hSyncPre hCbPost hAccPost
private theorem v2_p1_strip3 {Ψjit : RoState → CodeSpecEnv} {ro : RoState} {g : Sym}
    (hg : g ∈ v2N2nb ++ v2N2 ++ v2N1b ++ L1fns.map Fn.name) {as bs xs m P E} :
    v2X64ΓplainP L1fns l2PNames semP Ψjit ro g as bs xs m P E ↔
      v2X64ΓpL2nbP L1fns l2PNames semP ro g as bs xs m P (fun _ _ _ _ => False) := by
  have hna : g ∉ v2NAcc := fun hm =>
    v2_post_not4 L1fns adPreFns adPostFns hFullNd g (hAccPost g hm) hg
  have hnc : g ∉ v2NCb := fun hm =>
    v2_post_not4 L1fns adPreFns adPostFns hFullNd g (hCbPost g hm) hg
  have hns : g ∉ v2NSync := fun hm =>
    (v2_stages_nodup_disj_param hFullNd).2.2.2.2.2.2.2.2.2.1 g (hSyncPre g hm) hg
  rw [v2X64ΓplainP, foldFnEnv_eq_of_not_mem hna, v2X64ΓpCbCoreP, foldFnEnv_eq_of_not_mem hnc,
    v2X64ΓpSyncP, foldFnEnv_eq_of_not_mem hns]
include hPSub
private theorem v2_p1_chain_le (Ψjit : RoState → CodeSpecEnv) (ro : RoState) :
    Env.le (v2X64ΓpL1P L1fns ro) (v2X64ΓpL1bP L1fns ro) ∧
    Env.le (v2X64ΓpL1bP L1fns ro) (v2X64ΓpL2P L1fns l2PNames semP ro) ∧
    Env.le (v2X64ΓpL2P L1fns l2PNames semP ro) (v2X64ΓpL2nbP L1fns l2PNames semP ro) ∧
    Env.le (v2X64ΓpL2nbP L1fns l2PNames semP ro) (v2X64ΓpSyncP L1fns l2PNames semP ro) ∧
    Env.le (v2X64ΓpSyncP L1fns l2PNames semP ro) (v2X64ΓpCbCoreP L1fns l2PNames semP Ψjit ro) ∧
    Env.le (v2X64ΓpCbCoreP L1fns l2PNames semP Ψjit ro)
      (v2X64ΓplainP L1fns l2PNames semP Ψjit ro) := by
  obtain ⟨_, h1b, _, h2nb, _, _, h1bD, h2D, h2nbD, hPreD, _⟩ := v2_stages_nodup_disj_param hFullNd
  obtain ⟨hSC, hAccN, _, hAccD⟩ := v2_nodup_split v2_p1_tail_nodup
  obtain ⟨hSyncN, hCbN, _, hCbD⟩ := v2_nodup_split hSC
  obtain ⟨hd1b, hd2nb, hdS, hdCb⟩ := v2_p1_doms L1fns l2PNames semP hPSub Ψjit ro
  refine ⟨foldFnEnv_le (foldFnEnv_xFree _ _ _ _) (v2_dom_pL1 L1fns ro) h1b h1bD,
    extendSemEnv_le (foldFnEnv_xFree _ _ _ _) hd1b (fun x hx => h2D x (hPSub x hx)),
    foldFnEnv_le (extendSemEnv_xFree _ _ _) (v2_dom_L2_gen L1fns hPSub hd1b) h2nb h2nbD,
    foldFnEnv_le (foldFnEnv_xFree _ _ _ _) hd2nb hSyncN (fun x hx => hPreD x (hSyncPre x hx)),
    foldFnEnv_le (foldFnEnv_xFree _ _ _ _) hdS hCbN (fun x hx hm =>
      (List.mem_append.mp hm).elim (hCbD x hx)
        (v2_post_not4 L1fns adPreFns adPostFns hFullNd x (hCbPost x hx))),
    foldFnEnv_le (foldFnEnv_xFree _ _ _ _) hdCb hAccN (fun x hx hm =>
      (List.mem_append.mp hm).elim
        (fun h12 => (List.mem_append.mp h12).elim
          (fun h1 => hAccD x hx (List.mem_append.mpr (Or.inr h1)))
          (fun h2 => hAccD x hx (List.mem_append.mpr (Or.inl h2))))
        (v2_post_not4 L1fns adPreFns adPostFns hFullNd x (hAccPost x hx)))⟩
private theorem v2_p1_wp_hyps (hL1Wf : ∀ f ∈ L1fns, f.Wf)
    (hPMono : ∀ {Γ₁ Γ₂}, Env.le Γ₁ Γ₂ → Env.le (semP Γ₁) (semP Γ₂))
    (hPXMono : ∀ {Γ₀}, EnvXMono Γ₀ → EnvXMono (semP Γ₀)) (Ψjit : RoState → CodeSpecEnv) :
    let Γp := v2X64ΓplainP L1fns l2PNames semP Ψjit
    v2NoEx Γp ∧ v2FnsOk Γp (fun _ => lkSfBotCodeSpec) L1fns ∧
    v2FnsOk Γp (fun _ => lkSfBotCodeSpec) lkSfAccHookMod.fns ∧ v2SemOk Γp l2PNames semP ∧
    v2FnsOk Γp (fun ro => lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) lkSfV2NbHelperMod.fns ∧
    v2FnsOk Γp (fun _ => lkSfBotCodeSpec) lkSfV2SyncMod.fns ∧
    v2FnsOk Γp (lkSfV2CbCoreCodeSpec Ψjit) lkSfV2CbCoreMod.fns ∧
    v2FnsOk Γp (fun _ => lkSfBotCodeSpec) lkSfV2AccelCbMod.fns := by
  have hPreD := (v2_stages_nodup_disj_param hFullNd).2.2.2.2.2.2.2.2.2.1
  obtain ⟨hSC, hAccN, _, hAccD⟩ := v2_nodup_split v2_p1_tail_nodup
  obtain ⟨hSyncN, hCbN, _, hCbD⟩ := v2_nodup_split hSC
  have hCh := v2_p1_chain_le L1fns adPreFns adPostFns l2PNames semP hFullNd hPSub hSyncPre hCbPost
    hAccPost Ψjit
  have hDm := v2_p1_doms L1fns l2PNames semP hPSub Ψjit
  obtain ⟨h1, h1b, h2, h2nb⟩ := v2_l1_to_l2nb_wp_ok L1fns adPreFns adPostFns hFullNd hL1Wf
    (Ψ1b := fun _ => lkSfBotCodeSpec) hPSub hPMono hPXMono
    (fun ro g hg as bs xs m P E =>
      (@v2_p1_strip3 L1fns adPreFns adPostFns l2PNames semP hFullNd hSyncPre hCbPost hAccPost
        Ψjit ro g hg as bs xs m P E).mp)
    (fun ro => let ⟨_, _, _, h4, h5, h6⟩ := hCh ro; v2_le_tr h4 (v2_le_tr h5 h6))
  refine ⟨fun ro => foldFnEnv_xFree ro lkSfBotCodeSpec _ _ (E' := fun _ _ _ _ => False),
    h1, h1b, h2, h2nb, fun ro _ _ f hf => ⟨lkSfV2Sync_fns_wf f hf, fun xs m P E hF => ?_⟩,
    fun ro _ _ f hf => ⟨lkSfV2CbCore_fns_wf f hf, fun xs m P E hF => ?_⟩,
    fun ro _ _ f hf => ⟨lkSfV2AccelCb_fns_wf f hf, fun xs m P E hF => ?_⟩⟩
  · obtain ⟨_, _, _, _, hL5, hL6⟩ := hCh ro
    have hfs : f.name ∈ v2NSync := List.mem_map.mpr ⟨f, hf, rfl⟩
    have hna : f.name ∉ v2NAcc := fun hm => hAccD _ hm (List.mem_append.mpr (Or.inl hfs))
    rw [v2X64ΓplainP, foldFnEnv_eq_of_not_mem hna,
      v2X64ΓpCbCoreP, foldFnEnv_eq_of_not_mem (fun hm => hCbD _ hm hfs)] at hF
    exact v2_wp_lift (v2_le_tr hL5 hL6) (foldFnEnv_wp (foldFnEnv_xFree _ _ _ _) (hDm ro).2.1 hSyncN
      (fun x hx => hPreD x (hSyncPre x hx)) f hf xs m P _ hF)
  · obtain ⟨_, _, _, _, _, hL6⟩ := hCh ro
    have hfc : f.name ∈ v2NCb := List.mem_map.mpr ⟨f, hf, rfl⟩
    have hna : f.name ∉ v2NAcc := fun hm => hAccD _ hm (List.mem_append.mpr (Or.inr hfc))
    rw [v2X64ΓplainP, foldFnEnv_eq_of_not_mem hna] at hF
    exact v2_wp_lift hL6 (foldFnEnv_wp (foldFnEnv_xFree _ _ _ _) (hDm ro).2.2.1 hCbN
      (fun x hx hm => (List.mem_append.mp hm).elim (hCbD x hx)
        (v2_post_not4 L1fns adPreFns adPostFns hFullNd x (hCbPost x hx))) f hf xs m P _ hF)
  · exact foldFnEnv_wp (foldFnEnv_xFree _ _ _ _) (hDm ro).2.2.2 hAccN (fun x hx hm =>
      (List.mem_append.mp hm).elim
        (fun h12 => (List.mem_append.mp h12).elim
          (fun h1 => hAccD x hx (List.mem_append.mpr (Or.inr h1)))
          (fun h2 => hAccD x hx (List.mem_append.mpr (Or.inl h2))))
        (v2_post_not4 L1fns adPreFns adPostFns hFullNd x (hAccPost x hx))) f hf xs m P E hF
private theorem v2_coreVmCodeSpec_le (ro : RoState) :
    ∀ p as bs xs m Q X, lkSfCoreVmCodeSpec (v2X64ΓpL1P L1fns) ro p as bs xs m Q X →
      lkSfCoreVmCodeSpec
        (v2X64ΓplainP L1fns l2PNames semP (lkSfCoreVmCodeSpec (v2X64ΓpL1P L1fns)))
        ro p as bs xs m Q X := by
  intro p as bs xs m Q X ⟨has, hbs, ha, hG⟩
  obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6⟩ := v2_p1_chain_le L1fns adPreFns adPostFns l2PNames semP
    hFullNd hPSub hSyncPre hCbPost hAccPost (lkSfCoreVmCodeSpec (v2X64ΓpL1P L1fns)) ro
  have hle := v2_le_tr hL1 (v2_le_tr hL2 (v2_le_tr hL3 (v2_le_tr hL4 (v2_le_tr hL5 hL6))))
  exact ⟨has, hbs, ha,
    hle "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32] (has ▸ xs) m (hbs ▸ Q) X hG⟩
end WithPSub
section With2Sub
include h2Sub
private theorem v2_p2_chain_le (Ψjit : RoState → CodeSpecEnv) (ro : RoState) :
    Env.le (v2X64ΓL2nbP L1fns l2PNames l2Names semP sem2 Ψjit ro)
      (v2X64ΓAdPreP L1fns adPreFns l2PNames l2Names semP sem2 Ψjit ro) ∧
    Env.le (v2X64ΓAdPreP L1fns adPreFns l2PNames l2Names semP sem2 Ψjit ro)
      (v2X64ΓP L1fns adPreFns adPostFns l2PNames l2Names semP sem2 Ψjit ro) := by
  obtain ⟨_, _, _, _, hPre, hPost, _, _, _, hPreD, hPostD⟩ := v2_stages_nodup_disj_param hFullNd
  exact ⟨foldFnEnv_le (foldFnEnv_xFree _ _ _ _)
      (v2_dom_L2nb_gen L1fns h2Sub (envDomSub_foldFn (v2_dom_pL1 L1fns ro))) hPre hPreD,
    foldFnEnv_le (foldFnEnv_xFree _ _ _ _)
      (v2_dom_AdPre L1fns adPreFns l2PNames l2Names semP sem2 h2Sub Ψjit ro) hPost hPostD⟩
private theorem v2_p2_wp_hyps (hL1Wf : ∀ f ∈ L1fns, f.Wf)
    (hPreWf : ∀ f ∈ adPreFns, f.Wf) (hPostWf : ∀ f ∈ adPostFns, f.Wf)
    (h2Mono : ∀ {Γ₁ Γ₂}, Env.le Γ₁ Γ₂ → Env.le (sem2 Γ₁) (sem2 Γ₂))
    (h2XMono : ∀ {Γ₀}, EnvXMono Γ₀ → EnvXMono (sem2 Γ₀)) (Ψjit : RoState → CodeSpecEnv) :
    let Γ := v2X64ΓP L1fns adPreFns adPostFns l2PNames l2Names semP sem2 Ψjit
    v2NoEx Γ ∧ v2FnsOk Γ (fun _ => lkSfBotCodeSpec) L1fns ∧
    v2FnsOk Γ (lkSfV2AccelCodeSpec (v2X64ΓplainP L1fns l2PNames semP Ψjit)) lkSfAccHookMod.fns ∧
    v2SemOk Γ l2Names sem2 ∧
    v2FnsOk Γ (fun ro => lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) lkSfV2NbHelperMod.fns ∧
    v2FnsOk Γ (fun _ => lkSfBotCodeSpec) adPreFns ∧
    v2FnsOk Γ (lkSfV2AdCodeSpec (v2X64ΓplainP L1fns l2PNames semP Ψjit) Γ Ψjit) adPostFns := by
  obtain ⟨_, _, _, _, hPreN, hPostN, _, _, _, hPreD, hPostD⟩ := v2_stages_nodup_disj_param hFullNd
  have hCh := v2_p2_chain_le L1fns adPreFns adPostFns l2PNames l2Names semP sem2 hFullNd h2Sub Ψjit
  obtain ⟨h1, h1b, h2, h2nb⟩ := v2_l1_to_l2nb_wp_ok L1fns adPreFns adPostFns hFullNd hL1Wf
    (Ψ1b := lkSfV2AccelCodeSpec (v2X64ΓplainP L1fns l2PNames semP Ψjit)) h2Sub h2Mono h2XMono
    (fun ro g hg as bs xs m P E =>
      (@v2_p2_strip2 L1fns adPreFns adPostFns l2PNames l2Names semP sem2 hFullNd
        Ψjit ro g hg as bs xs m P E).mp)
    (fun ro => let ⟨h4, h5⟩ := hCh ro; v2_le_tr h4 h5)
  refine ⟨fun ro => foldFnEnv_xFree ro _ _ _ (E' := fun _ _ _ _ => False),
    h1, h1b, h2, h2nb, fun ro _ _ f hf => ⟨hPreWf f hf, fun xs m P E hF => ?_⟩,
    fun ro _ _ f hf => ⟨hPostWf f hf, fun xs m P E hF => ?_⟩⟩
  · have hfPre : f.name ∈ adPreFns.map Fn.name := List.mem_map.mpr ⟨f, hf, rfl⟩
    rw [v2X64ΓP, foldFnEnv_eq_of_not_mem
      (fun hm => hPostD _ hm (List.mem_append.mpr (Or.inl (m4_1 hfPre))))] at hF
    exact v2_wp_lift (hCh ro).2 (foldFnEnv_wp (foldFnEnv_xFree _ _ _ _)
      (v2_dom_L2nb_gen L1fns h2Sub (envDomSub_foldFn (v2_dom_pL1 L1fns ro)))
      hPreN hPreD f hf xs m P _ hF)
  · exact wpRoInd_conseq (RoState.CodeExtends.refl ro) (Env.le_refl _)
      (v2_adCodeSpec_mono_Γ (Γp := v2X64ΓplainP L1fns l2PNames semP Ψjit)
        (Γ₁ := v2X64ΓAdPreP L1fns adPreFns l2PNames l2Names semP sem2 Ψjit)
        (Γ₂ := v2X64ΓP L1fns adPreFns adPostFns l2PNames l2Names semP sem2 Ψjit) (hCh ro).2)
      (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m
      (foldFnEnv_wp (foldFnEnv_xFree _ _ _ _)
        (v2_dom_AdPre L1fns adPreFns l2PNames l2Names semP sem2 h2Sub Ψjit ro)
        hPostN hPostD f hf xs m P E hF)
end With2Sub
end WithFullNd
end ParamCanon

private theorem v2_adSplit_wf :
    (∀ f ∈ lkSfV2AdPre_fns, f.Wf) ∧ (∀ f ∈ lkSfV2AdPost_fns, f.Wf) := by
  have heq : lkSfV2AdLayer_fns = lkSfV2AdPre_fns ++ lkSfV2AdPost_fns := by
    dsimp only [lkSfV2AdLayer_fns, lkSfV2AdPre_fns, lkSfV2AdPost_fns]; simp only [List.append_assoc]
  exact ⟨fun f hf => lkSfV2AdLayer_fns_wf f (heq ▸ List.mem_append.mpr (Or.inl hf)),
    fun f hf => lkSfV2AdLayer_fns_wf f (heq ▸ List.mem_append.mpr (Or.inr hf))⟩

private theorem v2_x64_wp_pair (Ψjit : RoState → CodeSpecEnv) :
    (v2NoEx (v2X64Γplain Ψjit) ∧ v2FnsOk (v2X64Γplain Ψjit) (fun _ => lkSfBotCodeSpec)
      lkSfRtLiveMod.fns ∧ v2FnsOk (v2X64Γplain Ψjit) (fun _ => lkSfBotCodeSpec) lkSfAccHookMod.fns ∧
      v2SemOk (v2X64Γplain Ψjit) v2L2PN v2SemP ∧
      v2FnsOk (v2X64Γplain Ψjit) (fun ro => lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
        lkSfV2NbHelperMod.fns ∧ v2FnsOk (v2X64Γplain Ψjit) (fun _ => lkSfBotCodeSpec)
        lkSfV2SyncMod.fns ∧ v2FnsOk (v2X64Γplain Ψjit) (lkSfV2CbCoreCodeSpec Ψjit)
        lkSfV2CbCoreMod.fns ∧
      v2FnsOk (v2X64Γplain Ψjit) (fun _ => lkSfBotCodeSpec) lkSfV2AccelCbMod.fns) ∧
    (v2NoEx (v2X64Γ Ψjit) ∧ v2FnsOk (v2X64Γ Ψjit) (fun _ => lkSfBotCodeSpec) lkSfRtLiveMod.fns ∧
      v2FnsOk (v2X64Γ Ψjit) (lkSfV2AccelCodeSpec (v2X64Γplain Ψjit)) lkSfAccHookMod.fns ∧
      v2SemOk (v2X64Γ Ψjit) v2L2N v2Sem2 ∧
      v2FnsOk (v2X64Γ Ψjit) (fun ro => lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
        lkSfV2NbHelperMod.fns ∧ v2FnsOk (v2X64Γ Ψjit) (fun _ => lkSfBotCodeSpec) lkSfV2AdPre_fns ∧
      v2FnsOk (v2X64Γ Ψjit) (lkSfV2AdCodeSpec (v2X64Γplain Ψjit) (v2X64Γ Ψjit) Ψjit)
        lkSfV2AdPost_fns) :=
  ⟨v2_p1_wp_hyps lkSfRtLiveMod.fns lkSfV2AdPre_fns lkSfV2AdPost_fns v2L2PN v2SemP
      v2Full_names_nodup v2_l2Plain_sub_tc v2_sync_sub_adPre v2_cbCore_sub_adPost
      v2_accelCb_sub_adPost lkSfRtLive_fns_wf
      (fun h => linkedCertSccTables_sem_mono lkSfV2TcX64PlainSccCert h)
      (fun h => linkedCertSccTables_sem_xMono lkSfV2TcX64PlainSccCert h) Ψjit,
    v2_p2_wp_hyps lkSfRtLiveMod.fns lkSfV2AdPre_fns lkSfV2AdPost_fns v2L2PN v2L2N v2SemP v2Sem2
      v2Full_names_nodup v2_l2_sub_tc lkSfRtLive_fns_wf v2_adSplit_wf.1 v2_adSplit_wf.2
      (fun h => linkedCertSccTables_sem_mono lkSfV2TcX64SccCert h)
      (fun h => linkedCertSccTables_sem_xMono lkSfV2TcX64SccCert h) Ψjit⟩

private theorem v2_x64_cv_le (ro : RoState) :
    ∀ p as bs xs m Q X, lkSfCoreVmCodeSpec (v2X64ΓpL1P lkSfRtLiveMod.fns) ro p as bs xs m Q X →
      lkSfCoreVmCodeSpec v2X64ΓplainCore ro p as bs xs m Q X :=
  v2_coreVmCodeSpec_le lkSfRtLiveMod.fns lkSfV2AdPre_fns lkSfV2AdPost_fns v2L2PN v2SemP
    v2Full_names_nodup v2_l2Plain_sub_tc v2_sync_sub_adPre v2_cbCore_sub_adPost
    v2_accelCb_sub_adPost ro

private theorem v2_mem_modeVWithJit :
    lk_sf_v2_check_file_mode_v_with_jit ∈ lkSfV2AdLayerMod.fns := by
  dsimp only [lkSfV2AdLayerMod, lkSfV2AdLayer_fns]; refine List.mem_append_right _ ?_
  dsimp only [lkSfV2EntrySrc_fns]; simp
end DisjAndNodup

private theorem lkSfV2KissatX64_fnSpecGen_8M_canon (Ψjit : RoState → CodeSpecEnv)
    (hcsJit : ∀ baseAddr, v2X64BaseOk baseAddr →
      x64Target.CodeAddrOk (v2X64Host baseAddr) (v2X64Ro baseAddr) →
      x64Target.FnSpecRo (v2X64Host baseAddr) (v2X64Ro baseAddr) "lk_sf_corevm_exec_cb"
        (v2X64Γplain Ψjit (v2X64Ro baseAddr) "lk_sf_corevm_exec_cb"
          [i64, i64, i64, i64, i64, i64] [i32]) 1024 0 →
      x64Target.CodeSpecOk (v2X64Host baseAddr) (v2X64Ro baseAddr) (Ψjit (v2X64Ro baseAddr)) 4096 0)
    {f : Fn} (hf : f ∈ lkSfV2AdLayerMod.fns) (baseAddr : Int64) (hb : v2X64BaseOk baseAddr) :
    x64Target.FnSpecGen (v2X64Host baseAddr) (some (v2X64Ro baseAddr))
      (x64Target.mach.labelAddr (v2X64Host baseAddr) f.name)
      (v2X64Γ Ψjit (v2X64Ro baseAddr) f.name f.as f.rs) (lkSfV2AdX64Cert.bound f.name) 0 := by
  obtain ⟨⟨hnp, h1p, h1bp, h2p, h2nbp, hsp, hcbp, hacp⟩, ⟨hn, h1, h1b, h2, h2nb, hpre, hpost⟩⟩ :=
    v2_x64_wp_pair Ψjit
  exact lkSfV2KissatX64_fnSpecGen_8M lkSfV2KissatX64Img lkSfV2KissatX64Img_built
    (v2X64Γplain Ψjit) (v2X64Γ Ψjit) Ψjit hnp hn h1p h1bp
    (fun ro hc hA f hf => h2p ro hc hA f (List.mem_map.mpr ⟨f, hf, rfl⟩)) h2nbp hsp hcbp hacp
    h1 h1b (fun ro hc hA f hf => h2 ro hc hA f (List.mem_map.mpr ⟨f, hf, rfl⟩)) h2nb hpre hpost
    bvSolve_universal_alignedSlabIndep (fun ba hal hfit => hcsJit ba ⟨hal, hfit⟩) hf
    baseAddr hb.1 hb.2

private theorem lkSfV2KissatX64_modeVWithJit_fnSpecGen_8M (baseAddr : Int64)
    (hb : v2X64BaseOk baseAddr) :
    x64Target.FnSpecGen (v2X64Host baseAddr) (some (v2X64Ro baseAddr))
      (x64Target.mach.labelAddr (v2X64Host baseAddr) "lk_sf_v2_check_file_mode_v_with_jit")
      (v2X64ΓCore (v2X64Ro baseAddr) "lk_sf_v2_check_file_mode_v_with_jit"
        lk_sf_v2_check_file_mode_v_with_jit.as lk_sf_v2_check_file_mode_v_with_jit.rs)
      (lkSfV2AdX64Cert.bound "lk_sf_v2_check_file_mode_v_with_jit") 0 := by
  refine lkSfV2KissatX64_fnSpecGen_8M_canon
    (lkSfCoreVmCodeSpec (v2X64ΓpL1P lkSfRtLiveMod.fns)) ?_ v2_mem_modeVWithJit baseAddr hb
  intro ba _ hca hcv
  have hcs := lkSf_csMv_of_singleton hca
    (hcv.mono_bound (by omega : 1024 ≤ 4096) (by change 4096 + 8 ≤ 2 ^ 64; omega))
  exact fun p as bs xs m Q X h1 =>
    hcs p as bs xs m Q X (v2_x64_cv_le (v2X64Ro ba) p as bs xs m Q X h1)

/-! ## 3. Live `Amd64.Native.byteSemRoRel8M` Realization of `lk_sf_v2_check_single_file_std3` -/

/-- True 1-input ABI for `lk_sf_v2_check_single_file_std3` (ZERO `trusted_mv_ptr` side-input). -/
def v2SingleFileAbi (slabLen : Nat) : NativeAbi :=
  NativeAbi.ofArgs #[.scratchPtr 0, .scratchLen 0, .ptr 0, .len 0, .scratchPtr 1]
    #[slabLen, 8] #[(1, 8)]
/-- Decidable non-empty domain for 1-input `lk_sf_v2_check_single_file_std3` with `slabLen = 8`. -/
def v2SingleFileSmallSlabDom : NativeDom := nativeArenaDom (v2SingleFileAbi 8) maxNativeArenaBytes
/-- Postcondition: `rc = 15#64` (after loading baked-in `mv_kissat`) and `8` zero bytes. -/
def v2SingleFileSmallSlabPost : NativePost :=
  fun _ obs => obs.rc = 15#64 ∧ obs.outs = #[List.replicate 8 0]

private theorem lk_sf_v2_check_arena_native_smallSlab_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (slabPtr filePtr fileLen mvPtr outHitsPtr : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq ((List.replicate 8 0).At outHitsPtr) ⋆ R) m) (Q : Post [i64]) (X : XPost)
    (hQ : ∀ m', (Eq ((List.replicate 8 0).At outHitsPtr) ⋆ R) m' → Q (15#64, ()) m') :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_check_arena_native.body
      (slabPtr, 8#64, filePtr, fileLen, mvPtr, outHitsPtr, ()) m Q X := by
  have h0 : cell64 outHitsPtr 0#64 = Eq ((List.replicate 8 0).At outHitsPtr) := by
    funext m'; dsimp only [cell64, cell, bytes]
    rw [show Int.toBytes 8 (0#64 : BitVec 64).toInt = List.replicate 8 0 by decide]
  dsimp [lk_sf_v2_check_arena_native]; unfold Func.wpRoInd lk_sf_v2_check_arena_native_body
  apply FC.Head.wpRoInd_unroll_group; intro J hJ
  have hJ_of : ∀ m', (Eq ((List.replicate 8 0).At outHitsPtr) ⋆ R) m' → J () m' := fun m' hm' => by
    apply hJ; apply FC.Head.head_wpRoInd_let
    simp only [Op.wp, OpCode.wp_cmp, vals, Arg.val, liftCmp, CmpOp.evalBits]
    refine ⟨fun _ => hQ m' hm', fun _ => ?_⟩; apply FC.Head.head_wpRoInd_let
    simp only [Op.wp, OpCode.wp_cmp, vals, Arg.val, liftCmp, CmpOp.evalBits]
    exact ⟨fun _ => hQ m' hm', fun hf => by simp at hf⟩
  apply FC.Head.head_wpRoInd_let
  simp only [Op.wp, OpCode.wp_cmp, vals, Arg.val, liftCmp, CmpOp.evalBits]
  exact ⟨fun _ => FC.Head.head_wpRoInd_store rfl rfl (store_cell64 0#64 (h0 ▸ hm))
    (fun m' hm' => hJ_of m' (h0 ▸ hm')), fun _ => hJ_of m hm⟩

private theorem v2_foldFnEnv_intro_mem {ro : RoState} {Ψ : CodeSpecEnv} {Γ₀ : Env}
    (hx0 : EnvXFree Γ₀) {fns : List Fn} (hnd : (fns.map Fn.name).Nodup)
    {f : Fn} (hmem : f ∈ fns) {xs : Tup Val f.as} {m : Mem 64} {P : Post f.rs} {E : XPost}
    (hwp : ∀ Γ, Func.wpRoInd ro Γ Ψ f.body xs m P (fun _ _ _ _ => False)) :
    foldFnEnv ro Ψ Γ₀ fns f.name f.as f.rs xs m P E := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hmem; rw [List.map_append, List.map_cons] at hnd
  exact foldFnEnv_intro_split hx0 (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 (hwp _)

private theorem v2_single_file_std3_hbodySpec_param (L1fns adPreFns preStd3 : List Fn)
    (l2PNames l2Names : List Sym) (semP sem2 : Env → Env) (hPreN : (preStd3.map Fn.name).Nodup)
    (hMemLen : lk_sf_v2_builtin_mv_len ∈ preStd3) (hMemPtr : lk_sf_v2_builtin_mv_ptr ∈ preStd3)
    (hMemArena : lk_sf_v2_check_arena_native ∈ preStd3)
    (ro : RoState) (hconf : RoConformsAt lkSfV2KissatMod ro) (_ : LkSfV2CodeAddrsNonNull ro)
    (ins : NativeInputs) (_ : v2SingleFileSmallSlabDom ins = true)
    (inBufs scrBufs : List (BitVec 64 × List UInt8)) (_ : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (v2SingleFileAbi 8).scratch)
    (_ : ArenaNoWrap inBufs) (_ : ArenaNoWrap scrBufs)
    (m : Mem 64) (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) (hdisj : ro.mem.inter m = ∅) :
    v2X64ΓP L1fns adPreFns (preStd3 ++ [lk_sf_v2_check_single_file_std3]) l2PNames l2Names
      semP sem2 (lkSfCoreVmCodeSpec (v2X64ΓpL1P L1fns)) ro
      "lk_sf_v2_check_single_file_std3" (nativeSig (v2SingleFileAbi 8).args.toList) [i64]
      (nativeArgs inBufs scrBufs (v2SingleFileAbi 8).args.toList) m
      (fun rets m' => ∃ outs : NativeOutputs,
        ArenaReadsOuts m' scrBufs (v2SingleFileAbi 8).outs outs ∧
        v2SingleFileSmallSlabPost ins ⟨rets.1, outs⟩) (fun _ _ _ _ => False) := by
  obtain ⟨mvPtr, mvLenPtr, Rro, haMv, haMvL, _, hmRo⟩ := rodataMemAt_extract_v2BuiltinMv hconf
  have hmRoLen : (cell64 mvLenPtr 2018#64 ⋆ (bytes mvPtr mv_kissat ⋆ Rro)) ro.mem := by fperm hmRo
  have hdisj' : m.inter ro.mem = ∅ := by
    rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hdisj ⊢
    exact fun k hk => hdisj k (by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk ⊢; exact hk.symm)
  obtain ⟨hlenScr, hScrAt⟩ := hscr; have hScr2 : scrBufs.length = 2 := hlenScr
  rcases scrBufs with _ | ⟨⟨slabPtr, slabBs⟩, rest⟩; · simp at hScr2
  rcases rest with _ | ⟨⟨outHitsPtr, outBs⟩, rest2⟩; · simp at hScr2
  rcases rest2 with _ | ⟨_, _⟩
  · have hSlabLen : slabBs.length = 8 := by
      have h0 := hScrAt 0 (by decide); simp only [List.getElem_cons_zero] at h0; rw [h0]; rfl
    have hOutBs : outBs = List.replicate 8 0 := by
      have h1 := hScrAt 1 (by decide)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1; exact h1
    subst hOutBs
    have hOutMem : (Eq ((List.replicate 8 0).At outHitsPtr) ⋆
        (arenaMem inBufs ⋆ Eq (slabBs.At slabPtr))) m := by dsimp only [arenaMem] at hm; fperm hm
    let Ψcv := lkSfCoreVmCodeSpec (v2X64ΓpL1P L1fns)
    let Ψad := lkSfV2AdCodeSpec (v2X64ΓplainP L1fns l2PNames semP Ψcv)
      (v2X64ΓAdPreP L1fns adPreFns l2PNames l2Names semP sem2 Ψcv) Ψcv ro
    dsimp only [v2X64ΓP]
    rw [foldFnEnv_append ro Ψad
      (Γ₀ := v2X64ΓAdPreP L1fns adPreFns l2PNames l2Names semP sem2 Ψcv ro)
      (foldFnEnv_xFree _ _ _ _), foldFnEnv_cons]; dsimp only [foldFnEnv, extendFnEnv]
    have hNmEq : "lk_sf_v2_check_single_file_std3" = lk_sf_v2_check_single_file_std3.name := rfl
    rw [ite_eq_left hNmEq]; refine ⟨rfl, rfl, ?_⟩
    have hArgs : nativeArgs inBufs [(slabPtr, slabBs), (outHitsPtr, List.replicate 8 0)]
        (v2SingleFileAbi 8).args.toList = (slabPtr, 8#64, (inBufs.getD 0 (0#64, [])).1,
          BitVec.ofNat 64 (inBufs.getD 0 (0#64, [])).2.length, outHitsPtr, ()) := by
      dsimp only [v2SingleFileAbi, NativeAbi.ofArgs, nativeArgs, evalNativeArg,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      rw [hSlabLen]
    rw [hArgs]; dsimp [lk_sf_v2_check_single_file_std3]
    unfold Func.wpRoInd lk_sf_v2_check_single_file_std3_body
    apply FC.Head.head_wpRoInd_call rfl
    refine v2_foldFnEnv_intro_mem (foldFnEnv_xFree _ _ _ _) hPreN hMemLen
      (fun Γ' => lk_sf_v2_builtin_mv_len_wp ro Γ' Ψad haMvL hmRoLen m hdisj' _ _ ?_)
    apply FC.Head.wpRoInd_unroll_group; intro J hJ; apply FC.Head.head_wpRoInd_let
    simp only [Op.wp, OpCode.wp_cmp, vals, Arg.val, liftCmp, CmpOp.evalBits]
    refine ⟨fun _ => ?_, fun hf => by simp at hf⟩; apply FC.Head.head_wpRoInd_call rfl
    refine v2_foldFnEnv_intro_mem (foldFnEnv_xFree _ _ _ _) hPreN hMemPtr
      (fun Γ' => lk_sf_v2_builtin_mv_ptr_wp ro Γ' Ψad haMv m _ _ ?_)
    apply hJ; apply FC.Head.head_wpRoInd_call_ret rfl rfl
    refine v2_foldFnEnv_intro_mem (foldFnEnv_xFree _ _ _ _) hPreN hMemArena
      (fun Γ' => lk_sf_v2_check_arena_native_smallSlab_wp ro Γ' Ψad slabPtr _ _ mvPtr outHitsPtr _
        m hOutMem _ _ fun m'' hm'' => ⟨#[List.replicate 8 0], ⟨rfl, fun k hk => ?_⟩, rfl, rfl⟩)
    have hk0 : k = 0 := by simp [v2SingleFileAbi, NativeAbi.ofArgs] at hk; omega
    subst hk0; dsimp only [v2SingleFileAbi, NativeAbi.ofArgs, List.getD, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some]; exact loadBytes_sep_At (by decide) hm''
  · simp at hScr2

private theorem lkSfV2KissatX64_singleFileStd3_spec_8M :
    lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M v2SingleFileSmallSlabDom
      "lk_sf_v2_check_single_file_std3" (v2SingleFileAbi 8) v2SingleFileSmallSlabPost := by
  obtain ⟨⟨hnp, h1p, h1bp, h2p, h2nbp, hsp, hcbp, hacp⟩, ⟨hn, h1, h1b, h2, h2nb, hpre, hpost⟩⟩ :=
    v2_x64_wp_pair (lkSfCoreVmCodeSpec (v2X64ΓpL1P lkSfRtLiveMod.fns))
  have hcbpCore : v2FnsOk v2X64ΓplainCore
      (lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec v2X64ΓplainCore)) lkSfV2CbCoreMod.fns :=
    fun ro hc hA f hf => let ⟨hwf, hwp⟩ := hcbp ro hc hA f hf
      ⟨hwf, fun xs m P E hF => wpRoInd_conseq (RoState.CodeExtends.refl ro) (Env.le_refl _)
        (fun p a b xs' m' Q' X' hcs => hcs.elim Or.inl
          (fun hCv => Or.inr (v2_x64_cv_le ro p a b xs' m' Q' X' hCv)))
        (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m (hwp xs m P E hF)⟩
  have hpostCore : v2FnsOk v2X64ΓCore
      (lkSfV2AdCodeSpec v2X64ΓplainCore v2X64ΓCore (lkSfCoreVmCodeSpec v2X64ΓplainCore))
      lkSfV2AdPost_fns := fun ro hc hA f hf => let ⟨hwf, hwp⟩ := hpost ro hc hA f hf
    ⟨hwf, fun xs m P E hF => wpRoInd_conseq (RoState.CodeExtends.refl ro) (Env.le_refl _)
      (fun p a b xs' m' Q' X' hcs => hcs.elim Or.inl fun h => h.elim (Or.inr ∘ Or.inl) fun h =>
        h.elim (Or.inr ∘ Or.inr ∘ Or.inl) fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl)
        fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl)
          (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ v2_x64_cv_le ro p a b xs' m' Q' X'))
      (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m (hwp xs m P E hF)⟩
  have hmemFn : (⟨"lk_sf_v2_check_single_file_std3", nativeSig (v2SingleFileAbi 8).args.toList,
      [i64], lk_sf_v2_check_single_file_std3.body⟩ : Fn) ∈ lkSfV2AdLayerMod.fns := by
    change lk_sf_v2_check_single_file_std3 ∈ lkSfV2AdLayerMod.fns
    dsimp only [lkSfV2AdLayerMod, lkSfV2AdLayer_fns]; refine List.mem_append_right _ ?_
    dsimp only [lkSfV2EntrySrc_fns]; simp
  let entryPre12 : List Fn := [lk_sf_v2_accel_cb, lk_sf_v2_check_decl_hooks, lk_sf_v2_check_decl,
    lk_sf_v2_check_decls_hooks, lk_sf_v2_check_decls, lk_sf_v2_check_file_from_empty,
    lk_sf_v2_check_decls_native, lk_sf_v2_check_file_native, lk_sf_v2_check_file_mode_v_with_jit,
    lk_sf_v2_check_file_mode_v, lk_sf_v2_run_arena_decoded, lk_sf_v2_check_arena_native]
  let preStd3 : List Fn := lkAddDecl_fns ++ lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++
    lkSfV2NbRoAccessor_fns ++ lkSfV2Std3Src_fns ++ entryPre12
  have hSplitLast : lkSfV2AdPost_fns = preStd3 ++ [lk_sf_v2_check_single_file_std3] := by
    dsimp only [preStd3, lkSfV2AdPost_fns]
    rw [show lkSfV2EntrySrc_fns = entryPre12 ++ [lk_sf_v2_check_single_file_std3] from rfl,
      ← List.append_assoc]
  have hPostN : (lkSfV2AdPost_fns.map Fn.name).Nodup :=
    (v2_stages_nodup_disj_param v2Full_names_nodup).2.2.2.2.2.1
  rw [hSplitLast, List.map_append] at hPostN
  have hPreN : (preStd3.map Fn.name).Nodup := (List.nodup_append.mp hPostN).1
  have hMemAcc : ∀ g ∈ lkSfV2NbRoAccessor_fns, g ∈ preStd3 := fun g hg =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hg))
  exact lkSfV2KissatX64_spec_byteSemRoRel8M lkSfV2KissatX64Img lkSfV2KissatX64Img_built
    v2X64ΓplainCore v2X64ΓCore hnp hn h1p h1bp
    (fun ro hc hA f hf => h2p ro hc hA f (List.mem_map.mpr ⟨f, hf, rfl⟩)) h2nbp hsp hcbpCore hacp
    h1 h1b (fun ro hc hA f hf => h2 ro hc hA f (List.mem_map.mpr ⟨f, hf, rfl⟩)) h2nb hpre hpostCore
    bvSolve_universal_alignedSlabIndep (by decide) lk_sf_v2_check_single_file_std3.body hmemFn
    rfl (fun _ h => h) (fun ro hc hA ins hd inB scrB hin hscr hnwi hnws m hm hdisj => by
      dsimp only [v2X64ΓCore, v2X64Γ]; rw [hSplitLast]
      exact v2_single_file_std3_hbodySpec_param lkSfRtLiveMod.fns lkSfV2AdPre_fns preStd3
        v2L2PN v2L2N v2SemP v2Sem2 hPreN
        (hMemAcc _ (by dsimp only [lkSfV2NbRoAccessor_fns]; simp))
        (hMemAcc _ (by dsimp only [lkSfV2NbRoAccessor_fns]; simp))
        (List.mem_append_right _ (by dsimp only [entryPre12]; simp))
        ro hc hA ins hd inB scrB hin hscr hnwi hnws m hm hdisj)

/-! ## 4. Flagship `0`-Hypothesis (`isForall = false`) X64 Coupling Theorem -/
/-- **Flagship `0`-Hypothesis (`isForall = false`) V2 X64 `JitWpX64` Coupling & Dual-Entrypoint
Realization Theorem (`1,345` fns, `8 MiB` stack, `<= std3`, `0` `sorry`, `0` open structures):** -/
theorem lkSfV2KissatX64_jitCoupling_zero_hyp :
    (lkSfV2KissatX64Built lkSfV2KissatX64Img ∧
      ∀ baseAddr, v2X64BaseOk baseAddr →
        let ro := v2X64Ro baseAddr
        LkSfV2CodeAddrsNonNull ro ∧ RoConformsAt lkSfV2KissatMod ro ∧
        ∃ (tblPtr cntPtr fnPtr mvPtr mvLenPtr : BitVec 64) (R : Mem 64 → Prop),
          ro.addr "lk_sf_native_bin_table" = some tblPtr ∧
          ro.addr "lk_sf_native_bin_count" = some cntPtr ∧
          ro.codeAddr "bv_solve_bytes_buf" = some fnPtr ∧ fnPtr ≠ 0#64 ∧
          ro.addr "lk_sf_v2_builtin_mv_bytes" = some mvPtr ∧
          ro.addr "lk_sf_v2_builtin_mv_len_val" = some mvLenPtr ∧ mv_kissat.length = 2018 ∧
          ((SfNativeBinTableMem ro [bvSolveVerifiedBin] tblPtr ⋆ cell64 cntPtr 1#64) ⋆
           (bytes mvPtr mv_kissat ⋆ cell64 mvLenPtr 2018#64) ⋆ R) ro.mem) ∧
    (lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M v2SingleFileSmallSlabDom
        "lk_sf_v2_check_single_file_std3" (v2SingleFileAbi 8) v2SingleFileSmallSlabPost ∧
      (¬ lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M v2SingleFileSmallSlabDom
        "lk_sf_v2_check_single_file_std3" (v2SingleFileAbi 8) (fun _ _ => False)) ∧
      (∃ obs : NativeObs, lkSfV2KissatX64Img.Returns Amd64.Native.byteSemRoRel8M
          "lk_sf_v2_check_single_file_std3" (v2SingleFileAbi 8) #[bs_kissat] obs ∧
        obs.rc = 15#64 ∧ obs.outs = #[List.replicate 8 0])) ∧
    ((∀ baseAddr, v2X64BaseOk baseAddr →
        x64Target.FnSpecGen (v2X64Host baseAddr) (some (v2X64Ro baseAddr))
          (x64Target.mach.labelAddr (v2X64Host baseAddr) "lk_sf_v2_check_file_mode_v_with_jit")
          (v2X64ΓCore (v2X64Ro baseAddr) "lk_sf_v2_check_file_mode_v_with_jit"
            lk_sf_v2_check_file_mode_v_with_jit.as lk_sf_v2_check_file_mode_v_with_jit.rs)
          (lkSfV2AdX64Cert.bound "lk_sf_v2_check_file_mode_v_with_jit") 0) ∧
      (∀ (Ψjit : RoState → CodeSpecEnv),
        (∀ baseAddr, v2X64BaseOk baseAddr →
          x64Target.CodeAddrOk (v2X64Host baseAddr) (v2X64Ro baseAddr) →
          x64Target.FnSpecRo (v2X64Host baseAddr) (v2X64Ro baseAddr) "lk_sf_corevm_exec_cb"
            (v2X64Γplain Ψjit (v2X64Ro baseAddr) "lk_sf_corevm_exec_cb"
              [i64, i64, i64, i64, i64, i64] [i32]) 1024 0 →
          x64Target.CodeSpecOk (v2X64Host baseAddr) (v2X64Ro baseAddr)
            (Ψjit (v2X64Ro baseAddr)) 4096 0) →
        ∀ baseAddr, v2X64BaseOk baseAddr →
          x64Target.FnSpecGen (v2X64Host baseAddr) (some (v2X64Ro baseAddr))
            (x64Target.mach.labelAddr (v2X64Host baseAddr) "lk_sf_v2_check_file_mode_v_with_jit")
            (v2X64Γ Ψjit (v2X64Ro baseAddr) "lk_sf_v2_check_file_mode_v_with_jit"
              lk_sf_v2_check_file_mode_v_with_jit.as lk_sf_v2_check_file_mode_v_with_jit.rs)
            (lkSfV2AdX64Cert.bound "lk_sf_v2_check_file_mode_v_with_jit") 0)) ∧
    (V2ModeVJitExecSound (jitWpX64RealizedExecRel jitWpX64EmitX64Real) ∧
      (∀ (sem : NativeSem) (R : Realization sem jitWpX64EmitUnit),
        "jitwpx64_emit" ∈ R.exports → V2ModeVJitExecSound (jitWpX64RealizedExecRel R)) ∧
      jitWpX64RealizedExecRel jitWpX64EmitX64Real
        (encodeMod0 progCopyXor) sampleInBuf 8 4 sampleOutBuf) ∧
    (sfDecodeFilePure bs_kissat = some bs_kissat_decls ∧ bs_kissat_decls.length = 10 ∧
      mv_kissat.length = 2018 ∧
      (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) budKissat10 envKissat10 ocKissat10 0 (fun _ => 0) [] t
        (.const stdFalseName []))) := by
  have hSpec := lkSfV2KissatX64_singleFileStd3_spec_8M
  have hDomKissat : v2SingleFileSmallSlabDom #[bs_kissat] = true := by
    have hfit : bs_kissat.length + 16 ≤ maxNativeArenaBytes := by
      have h := bs_kissat_arena_fits; have h16 : 16 ≤ sfSlabLen := (by decide); omega
    have hwf : (v2SingleFileAbi 8).wellFormed 1 = true := by decide
    have hgen : ∀ (bs : List UInt8), bs.length + 16 ≤ maxNativeArenaBytes →
        v2SingleFileSmallSlabDom #[bs] = true := fun bs hbs => by
      dsimp only [v2SingleFileSmallSlabDom, nativeArenaDom, NativeAbi.guardDom]
      rw [Bool.and_eq_true]
      exact ⟨hwf, decide_eq_true (by simpa [v2SingleFileAbi, NativeAbi.ofArgs] using hbs)⟩
    exact hgen bs_kissat hfit
  obtain ⟨obsK, hretK, hrcK, houtsK⟩ := RoCodeImage.total_of_spec hSpec hDomKissat
  have hNonVac : ¬ lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M v2SingleFileSmallSlabDom
      "lk_sf_v2_check_single_file_std3" (v2SingleFileAbi 8) (fun _ _ => False) := fun hF =>
    RoCodeImage.post_of_returns hF hDomKissat hretK
  obtain ⟨⟨hSf, hLen10, _⟩, ⟨hMvLen, _⟩, _, ⟨_, _, hNoF, _⟩⟩ := v2_kissat10_posWit_top_bundle
  exact ⟨⟨lkSfV2KissatX64Img_built,
      fun ba hb => ro_v2_codeAddrs_and_rodata_of_built lkSfV2KissatX64Img_built ba hb.1 hb.2⟩,
    ⟨hSpec, hNonVac, ⟨obsK, hretK, hrcK, houtsK⟩⟩,
    ⟨lkSfV2KissatX64_modeVWithJit_fnSpecGen_8M,
      fun Ψjit hcs ba hb => lkSfV2KissatX64_fnSpecGen_8M_canon Ψjit hcs v2_mem_modeVWithJit ba hb⟩,
    ⟨v2ModeVJitExecSound_jitWpX64EmitX64,
      fun _ R hexp => v2ModeVJitExecSound_of_jitWpX64Emit_realized R hexp,
      jitWpX64RealizedExecRel_copyXor_pos⟩, ⟨hSf, hLen10, hMvLen, hNoF⟩⟩

/-! ## 5. Compile-Time `isForall = false` & `100%` `#assert_std3` / Axiom Audit -/
#eval show Lean.MetaM Unit from do
  for nm in [``jitWpX64RealizedExecRel_copyXor_pos, ``lkSfV2KissatX64_jitCoupling_zero_hyp] do
    let some ci := (← Lean.getEnv).find? nm | throwError "missing {nm}"
    if ci.type.isForall || (← Lean.Meta.whnf ci.type).isForall then
      throwError "{nm} must be 0-hypothesis (isForall = false), got: {ci.type}"
#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [``lk_sf_v2_mode_v_cb_jitWpX64_realized_sound, ``lkSfV2KissatX64_jitCoupling_zero_hyp]
#assert_std3 v2ModeVJitExecSound_of_jitWpX64Emit_realized
#assert_std3 v2ModeVJitExecSound_jitWpX64EmitX64
#assert_std3 lk_sf_v2_mode_v_cb_jitWpX64_realized_sound
#assert_std3 jitWpX64RealizedExecRel_copyXor_pos
#assert_std3 lkSfV2KissatX64_jitCoupling_zero_hyp
end LeanQbeTest.T.Lk4fSfV2JitCouplingX64Test
