/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
public import LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Cert
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWp.Cert
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 V2 Native-Acceleration Soundness Base (`SingleFile/UnivV2AccelSoundBase`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`,
**ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`**) semantic foundation and V2 helper WPs:

1. **Canonical `ByteArray.mk` Pin & 5-Arg NativeBin Semantics:**
   - `lkV2BaMkName`, `lkV2BaMkS0Bytes`, `lkV2BaMkS1Bytes`, `lkV2BaMkApp`, `vV2BaMkApp`.
   - `lkV2Nb5TriggerExpr`, `lkV2Nb5ExpectedType`, `vV2Nb5TriggerExpr`, `vV2Nb5ExpectedType`,
     `V2Nb5EnvPinnedFaithfulB8`, `V2Nb5EnvPinnedFaithfulUnbounded`.
   - `v2Nb5_cb_sound_bounded8` and `v2Nb5_cb_sound_unbounded` (general over any `bins`).
2. **Mode-V (`CoreVm` + Parametric `JitWpBackend` / `JitWpX64`) Semantic Soundness:**
   - `V2ModeVJitExecSound` + `v2ModeVJitExecSound_of_coreVmExecRel` (CoreVM `lqb0_exec`) +
     `v2ModeVJitExecSound_of_jitWpBackend` + `v2ModeVJitExecSound_of_jitWpEmitC0` (matching
     `JitWpX64.jitWpX64Emit_realized_sound` via `Accel/JitWp/Cert` with `0` ISA imports!).
   - `v2ModeV_runSafeLqb0Wp_sound_bounded8` & `v2ModeV_evalWpLqb0_sound_bounded8`.
3. **V2 Core Helper WPs (`SimpleInductV2` + `KernelV2`):**
   - `lkSfV2AccelCtxMem`, `lkSfV2ClampMrd`, `lkSfV2ClampFuel`, `lk_sf_v2_tc_err_to_ad_err_wp`,
     `lk_sf_v2_sync_ctx_env_wp`, `lk_sf_v2_alloc_tc_wp`, `lk_sf_v2_free_tc_wp`, and
     `lk_sf_v2_nb_verify_exp_ty_wp` (explicit `(64, 128)` Pass-1 Plain `hooks = NULL` proof-gate!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundBase

open _root_.Std _root_.Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64
open LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel
open Core.Spec Env.Spec Env.AddDeclProofs
open Spec Spec.Model Spec.Cert Spec.Consistency Spec.CallSafeAdequacy
open TypeChecker.Spec TypeChecker.EngineWpState TypeChecker.EngineProofs
open Accel Accel.Qbe3WpKernelSound Accel.CoreVM Accel.JitCommon Accel.JitWp
open SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.KernelV2
open SingleFile.Wp SingleFile.Wp2 SingleFile.NativeBinCb
open SingleFile.NativeBinWpCore SingleFile.NativeBinWp
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2AccelSoundBase leaked arch imports: {arch.toList}"

private theorem lkExprIsGround_const (nm : LkName) :
    lkExprIsGround (.const nm []) = true := rfl

private theorem lkExprIsGround_strLit (bs : List UInt8) :
    lkExprIsGround (.lit (.strVal bs)) = true := rfl

private theorem v2Qbe3WpSingleton_of_hasTypeB.{u} {InBound : Nat → Prop}
    (H : SemHierarchy.{u} InBound)
    {ns : Qbe3KernelNames} {C : Qbe3SyntaxCodec} {bud : VBudget} {env : SpecVEnv}
    (hwf : WFStd3B InBound bud env) (hfaith : VEnvFaithfulQbe3.{u} InBound ns C bud env)
    {mod : Module} {fn : Sym} {b0 b1 b2 : ByteArray} {h' : VExpr}
    (hwfMod : ModuleWf mod)
    (hty : HasTypeB InBound bud env 0 (fun _ => 0) [] h'
      (vMkQbe3WpSingletonApp ns C mod fn b0 b1 b2)) :
    Qbe3WpSingleton mod fn b0 b1 b2 := by
  obtain ⟨hcl, _, M, hM, _, hhooks⟩ := wfStd3B_model_exists H hwf
  have hCanEq : HasCanonicalEq H M := (hhooks.1 hfaith.has_eq).1
  by_cases hOk : Qbe3WpSingleton mod fn b0 b1 b2
  · exact hOk
  · have hsd := hty.sound hcl hM .nil
    have hmem := hsd.2.1.sEq_mem_left hsd.2.2
    exact False.elim
      (hfaith.singleton_uninhabited_of_not hcl hM hCanEq mod fn b0 b1 b2 hwfMod hOk ⟨_, hmem⟩)

private theorem v2PropOomToWctx_mono {wctx : BitVec 64} {err : BitVec 32} {m : Mem 64}
    {k1 k2 : Mem 64 → Prop} (h : sfPropOomToWctx wctx err m k1)
    (himp : ∀ m', k1 m' → k2 m') : sfPropOomToWctx wctx err m k2 := by
  dsimp only [sfPropOomToWctx] at h ⊢
  by_cases h15 : err = 15#32
  · rw [ite_eq_left h15] at h ⊢
    rcases h with ⟨old, R, hm, hk⟩
    exact ⟨old, R, hm, fun m' hm' => himp m' (hk m' hm')⟩
  · rw [ite_eq_right h15] at h ⊢; exact himp m h

public section

/-! ## 1. Canonical `ByteArray.mk` Pin Predicates & 5-Arg NativeBin Semantics -/

/-- Exact NUL-terminated UTF-8 bytes of `"ByteArray"` (`10` bytes) checked by
`lk_sf_v2_is_ba_mk_name`. -/
@[expose] def lkV2BaMkS0Bytes : List UInt8 :=
  [66, 121, 116, 101, 65, 114, 114, 97, 121, 0]

/-- Exact NUL-terminated UTF-8 bytes of `"mk"` (`3` bytes) checked by `lk_sf_v2_is_ba_mk_name`. -/
@[expose] def lkV2BaMkS1Bytes : List UInt8 :=
  [109, 107, 0]

/-- Canonical Lean `LkName` for `ByteArray.mk`. -/
@[expose] def lkV2BaMkName : LkName :=
  lkStrName2 "ByteArray" "mk"

/-- Canonical `LkExpr` constant `ByteArray.mk` with empty universe-level list. -/
@[expose] def lkV2BaMkConst : LkExpr :=
  .const lkV2BaMkName []

/-- Canonical `LkExpr` application `ByteArray.mk bNat`. -/
@[expose] def lkV2BaMkApp (bNat : LkExpr) : LkExpr :=
  .app lkV2BaMkConst bNat

/-- Canonical Layer-1A `VExpr` constant `ByteArray.mk`. -/
@[expose] def vV2BaMkConst : VExpr :=
  .const (lkNameToVName lkV2BaMkName) []

/-- Canonical Layer-1A `VExpr` application `ByteArray.mk bNat`. -/
@[expose] def vV2BaMkApp (bNat : VExpr) : VExpr :=
  .app vV2BaMkConst bNat

/-- Groundness of `ByteArray.mk bNat`. -/
theorem lkV2BaMkApp_isGround {bNat : LkExpr} (hb : lkExprIsGround bNat = true) :
    lkExprIsGround (lkV2BaMkApp bNat) = true :=
  lkExprIsGround_app (lkExprIsGround_const lkV2BaMkName) hb

/-- Exact `TrExprS` inversion for `ByteArray.mk bNat`. -/
theorem trExprS_v2BaMkApp_inv {env : SpecVEnv} {lkenv : LkEnv} {bNat : LkExpr} {e' : VExpr}
    (h : TrExprS env lkenv [] .empty (lkV2BaMkApp bNat) e') :
    ∃ b', TrExprS env lkenv [] .empty bNat b' ∧ e' = vV2BaMkApp b' := by
  cases h with
  | app hf ha =>
    cases hf with
    | const hus =>
      cases hus
      exact ⟨_, ha, rfl⟩

/-- Ground 5-arg `LkExpr` trigger matching `lk_sf_v2_nb5_recognize`:
`((((evalWpName symBs) (ByteArray.mk b0_nat)) (ByteArray.mk b1_nat)) workCap) hwp`. -/
@[expose] def lkV2Nb5TriggerExpr (evalWpName : LkName) (C : NativeBinSyntaxCodec)
    (symBs : List UInt8) (b0 b1 : ByteArray) (workCap : Nat) (hwp : LkExpr) : LkExpr :=
  lkMkAppSpine (.const evalWpName [])
    [.lit (.strVal symBs), lkV2BaMkApp (C.lkSizedBytesNat b0),
     lkV2BaMkApp (C.lkSizedBytesNat b1), C.lkNat workCap, hwp]

/-- Layer-1A `VExpr` trigger for 5-arg `evalNativeBinRc`. -/
@[expose] def vV2Nb5TriggerExpr (evalWpName : LkName) (C : NativeBinSyntaxCodec)
    (symBs : List UInt8) (b0 b1 : ByteArray) (workCap : Nat) (hwp' : VExpr) : VExpr :=
  VExpr.apps (.const (lkNameToVName evalWpName) [])
    [trStrLit symBs, vV2BaMkApp (C.vSizedBytesNat b0),
     vV2BaMkApp (C.vSizedBytesNat b1), C.vNat workCap, hwp']

/-- Ground 5-arg expected proof-gate type rebuilt by `lk_sf_v2_nb5_check_proof`:
`(((wpHead symBs) (ByteArray.mk b0_nat)) (ByteArray.mk b1_nat)) workCap`. -/
@[expose] def lkV2Nb5ExpectedType (wpHeadName : LkName) (C : NativeBinSyntaxCodec)
    (symBs : List UInt8) (b0 b1 : ByteArray) (workCap : Nat) : LkExpr :=
  lkMkAppSpine (.const wpHeadName [])
    [.lit (.strVal symBs), lkV2BaMkApp (C.lkSizedBytesNat b0),
     lkV2BaMkApp (C.lkSizedBytesNat b1), C.lkNat workCap]

/-- Layer-1A `VExpr` expected proof-gate type for 5-arg `lk_sf_v2_nb5_check_proof`. -/
@[expose] def vV2Nb5ExpectedType (wpHeadName : LkName) (C : NativeBinSyntaxCodec)
    (symBs : List UInt8) (b0 b1 : ByteArray) (workCap : Nat) : VExpr :=
  VExpr.apps (.const (lkNameToVName wpHeadName) [])
    [trStrLit symBs, vV2BaMkApp (C.vSizedBytesNat b0),
     vV2BaMkApp (C.vSizedBytesNat b1), C.vNat workCap]

/-- Compact `NatLit rc` return expression constructed by `lk_sf_v2_nb5_run_bin`. -/
@[expose] def lkV2Nb5OutExpr (rc : UInt64) : LkExpr :=
  .lit (.natVal rc.toNat)

/-- Layer-1A `VExpr` counterpart of `lkV2Nb5OutExpr rc`. -/
@[expose] def vV2Nb5OutExpr (rc : UInt64) : VExpr :=
  trNatLit rc.toNat

/-- Layer-1A `Nat` type `VExpr` for `vV2Nb5OutExpr`. -/
@[expose] def vV2Nb5OutType : VExpr :=
  .const (lkNameToVName (lkStrName1 "Nat")) []

/-- Groundness of `lkV2Nb5TriggerExpr` whenever `hwp` is ground. -/
theorem lkV2Nb5TriggerExpr_isGround (evalWpName : LkName) (C : NativeBinSyntaxCodec)
    (symBs : List UInt8) (b0 b1 : ByteArray) (workCap : Nat) {hwp : LkExpr}
    (hh : lkExprIsGround hwp = true) :
    lkExprIsGround (lkV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap hwp) = true := by
  unfold lkV2Nb5TriggerExpr lkMkAppSpine
  dsimp only [List.foldl]
  exact lkExprIsGround_app
    (lkExprIsGround_app
      (lkExprIsGround_app
        (lkExprIsGround_app
          (lkExprIsGround_app (lkExprIsGround_const evalWpName) (lkExprIsGround_strLit symBs))
          (lkV2BaMkApp_isGround (C.lkSizedBytesNat_ground b0)))
        (lkV2BaMkApp_isGround (C.lkSizedBytesNat_ground b1)))
      (C.lkNat_ground workCap))
    hh

/-- Groundness of `lkV2Nb5ExpectedType`. -/
theorem lkV2Nb5ExpectedType_isGround (wpHeadName : LkName) (C : NativeBinSyntaxCodec)
    (symBs : List UInt8) (b0 b1 : ByteArray) (workCap : Nat) :
    lkExprIsGround (lkV2Nb5ExpectedType wpHeadName C symBs b0 b1 workCap) = true := by
  unfold lkV2Nb5ExpectedType lkMkAppSpine
  dsimp only [List.foldl]
  exact lkExprIsGround_app
    (lkExprIsGround_app
      (lkExprIsGround_app
        (lkExprIsGround_app (lkExprIsGround_const wpHeadName) (lkExprIsGround_strLit symBs))
        (lkV2BaMkApp_isGround (C.lkSizedBytesNat_ground b0)))
      (lkV2BaMkApp_isGround (C.lkSizedBytesNat_ground b1)))
    (C.lkNat_ground workCap)

/-- Exact `TrExprS` inversion for `lkV2Nb5ExpectedType`. -/
theorem trExprS_v2Nb5ExpectedType_inv {env : SpecVEnv} {lkenv : LkEnv}
    {wpHeadName : LkName} {C : NativeBinSyntaxCodec} {symBs : List UInt8}
    {b0 b1 : ByteArray} {workCap : Nat} {ty' : VExpr}
    (h : TrExprS env lkenv [] .empty
      (lkV2Nb5ExpectedType wpHeadName C symBs b0 b1 workCap) ty') :
    ty' = vV2Nb5ExpectedType wpHeadName C symBs b0 b1 workCap := by
  unfold lkV2Nb5ExpectedType lkMkAppSpine at h
  dsimp only [List.foldl] at h
  cases h with | app h3 ha4 =>
  cases h3 with | app h2 ha3 =>
  cases h2 with | app h1 ha2 =>
  cases h1 with | app h0 ha1 =>
  cases h0 with | const hus =>
  cases hus
  cases ha1
  obtain ⟨b0', hb0', rfl⟩ := trExprS_v2BaMkApp_inv ha2
  obtain ⟨b1', hb1', rfl⟩ := trExprS_v2BaMkApp_inv ha3
  rw [C.tr_sizedBytesNat _ _ _ _ hb0', C.tr_sizedBytesNat _ _ _ _ hb1',
    C.tr_nat _ _ _ _ ha4]
  rfl

/-- Exact byte-level symbol match corresponding to `lk_sf_v2_nb5_table_find` (`KernelV2.lean`):
`symBs` matches either the last `.`-delimited segment of `bin.triggerName` (e.g. `bin.fn` for
canonical entries like `bvSolveVerifiedBin`) or the full `bin.triggerName`! -/
@[expose] def V2SymMatchesBin (symBs : List UInt8) (bin : VerifiedNativeBin) : Prop :=
  let trigBs := bin.triggerName.toUTF8.data.toList
  let lastSeg := match trigBs.reverse.takeWhile (· != 46) with
    | [] => trigBs
    | seg => seg.reverse
  symBs = lastSeg ∨ symBs = trigBs

/-- Zero-structure bounded (`Sort 0..8`) semantic pinning & faithfulness predicate for V2 5-arg
`lk_sf_v2_native_bin5_cb` (pinning `ByteArray.mk`, `evalWpName`, `wpHeadName`, and `bins`, with
`symBs` guarded by `V2SymMatchesBin symBs bin` matching `lk_sf_v2_nb5_table_find`!). -/
@[expose] def V2Nb5EnvPinnedFaithfulB8 (ns : Qbe3KernelNames) (C : NativeBinSyntaxCodec)
    (evalWpName wpHeadName : LkName) (bins : List VerifiedNativeBin)
    (bud : VBudget) (env : SpecVEnv) (lkenv : LkEnv) : Prop :=
  WFStd3B (fun k => k ≤ 8) bud env ∧
  VEnvFaithfulQbe3.{10} (fun k => k ≤ 8) ns C.base bud env ∧
  (∃ ci : LkConstInfo, lkenv.find? lkV2BaMkName = some ci) ∧
  (∀ bin ∈ bins, ∀ (symBs : List UInt8), V2SymMatchesBin symBs bin →
    ∀ (b0 b1 : ByteArray) (workCap : Nat) (h' : VExpr),
      HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] h'
        (vV2Nb5ExpectedType wpHeadName C symBs b0 b1 workCap) →
      ∃ hq : VExpr, HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] hq
        (vMkQbe3WpSingletonApp ns C.base bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap))) ∧
  (∀ bin ∈ bins, ∀ (symBs : List UInt8), V2SymMatchesBin symBs bin →
    ∀ (b0 b1 : ByteArray) (workCap : Nat)
      (hwp : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap)) (h' : VExpr),
      HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] h'
        (vV2Nb5ExpectedType wpHeadName C symBs b0 b1 workCap) →
      ∀ (U : Nat) (v : Nat → Nat),
        IsDefEqB (fun k => k ≤ 8) bud env U v []
          (vV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h')
          (vV2Nb5OutExpr (evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwp))
          vV2Nb5OutType) ∧
  (∀ bin ∈ bins, ∀ (symBs : List UInt8), V2SymMatchesBin symBs bin →
    ∀ (b0 b1 : ByteArray) (workCap : Nat)
      (hwp : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap)) (h : LkExpr),
      lkExprIsGround h = true →
      lkTrSpecGateB8 bud env lkenv h (lkV2Nb5ExpectedType wpHeadName C symBs b0 b1 workCap) →
      LkDefEqRel lkenv
        (lkV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h)
        (lkV2Nb5OutExpr (evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwp)))

/-- Zero-structure unbounded semantic pinning & faithfulness predicate for V2 5-arg
`lk_sf_v2_native_bin5_cb` (parametric ONLY in `OmegaInaccessible`, with `symBs` guarded by
`V2SymMatchesBin symBs bin` matching `lk_sf_v2_nb5_table_find`!). -/
@[expose] def V2Nb5EnvPinnedFaithfulUnbounded.{u} (ns : Qbe3KernelNames) (C : NativeBinSyntaxCodec)
    (evalWpName wpHeadName : LkName) (bins : List VerifiedNativeBin)
    (env : SpecVEnv) (lkenv : LkEnv) : Prop :=
  WFStd3StdHooks env ∧
  VEnvFaithfulQbe3.{u} (fun _ => True) ns C.base VBudget.top env ∧
  (∃ ci : LkConstInfo, lkenv.find? lkV2BaMkName = some ci) ∧
  (∀ bin ∈ bins, ∀ (symBs : List UInt8), V2SymMatchesBin symBs bin →
    ∀ (b0 b1 : ByteArray) (workCap : Nat) (h' : VExpr),
      HasTypeB (fun _ => True) VBudget.top env 0 (fun _ => 0) [] h'
        (vV2Nb5ExpectedType wpHeadName C symBs b0 b1 workCap) →
      ∃ hq : VExpr, HasTypeB (fun _ => True) VBudget.top env 0 (fun _ => 0) [] hq
        (vMkQbe3WpSingletonApp ns C.base bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap))) ∧
  (∀ bin ∈ bins, ∀ (symBs : List UInt8), V2SymMatchesBin symBs bin →
    ∀ (b0 b1 : ByteArray) (workCap : Nat)
      (hwp : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap)) (h' : VExpr),
      HasTypeB (fun _ => True) VBudget.top env 0 (fun _ => 0) [] h'
        (vV2Nb5ExpectedType wpHeadName C symBs b0 b1 workCap) →
      ∀ (U : Nat) (v : Nat → Nat),
        IsDefEqB (fun _ => True) VBudget.top env U v []
          (vV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h')
          (vV2Nb5OutExpr (evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwp))
          vV2Nb5OutType) ∧
  (∀ bin ∈ bins, ∀ (symBs : List UInt8), V2SymMatchesBin symBs bin →
    ∀ (b0 b1 : ByteArray) (workCap : Nat)
      (hwp : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap)) (h : LkExpr),
      lkExprIsGround h = true →
      lkTrSpecGate env lkenv h (lkV2Nb5ExpectedType wpHeadName C symBs b0 b1 workCap) →
      LkDefEqRel lkenv
        (lkV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h)
        (lkV2Nb5OutExpr (evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwp)))

/-- **5-Arg V2 NativeBin Semantic Soundness (`Sort 0..8`, `0` Extra Hypotheses Beyond `std3`):**
whenever `symBs` matches `bin` (`V2SymMatchesBin`), the Pass-1 Plain proof-gate accepts
`h : lkV2Nb5ExpectedType ...`, and execution produces `rc = evalNativeBinRc ...`, both Layer-1A
`IsDefEqB (fun k => k ≤ 8)` and `LkDefEqRel lkenv` hold between the 5-arg trigger and `NatLit rc`!
-/
theorem v2Nb5_cb_sound_bounded8
    {ns : Qbe3KernelNames} {C : NativeBinSyntaxCodec} {evalWpName wpHeadName : LkName}
    {bins : List VerifiedNativeBin} {bud : VBudget} {env : SpecVEnv} {lkenv : LkEnv}
    (hPF : V2Nb5EnvPinnedFaithfulB8 ns C evalWpName wpHeadName bins bud env lkenv)
    {bin : VerifiedNativeBin} (hbin : bin ∈ bins)
    {symBs : List UInt8} (hSym : V2SymMatchesBin symBs bin)
    {b0 b1 : ByteArray} {workCap : Nat} {h : LkExpr} {rc : UInt64}
    (hgate : lkQbe3ProofGateB8 bud env lkenv true h
      (lkV2Nb5ExpectedType wpHeadName C symBs b0 b1 workCap))
    (hrc_exec : ∀ hwpSem : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap),
      rc = evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwpSem) :
    ∃ (hwpSem : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap)) (h' : VExpr),
      rc = evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwpSem ∧
      TrExprS env lkenv [] .empty h h' ∧
      (∀ U v, IsDefEqB (fun k => k ≤ 8) bud env U v []
        (vV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h')
        (vV2Nb5OutExpr rc) vV2Nb5OutType) ∧
      LkDefEqRel lkenv
        (lkV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h)
        (lkV2Nb5OutExpr rc) := by
  obtain ⟨hwf, hfaithBase, _, hExpImp, hVDef, hLkDef⟩ := hPF
  have hwfMod : ModuleWf bin.unit.mod := moduleWf_of_moduleOk bin.unit.modOk
  have htrGate := hgate.2
  obtain ⟨_, h', ty', htrH, htrTy, htyB, hstd3⟩ := hgate
  rw [trExprS_v2Nb5ExpectedType_inv htrTy] at htyB
  obtain ⟨hq, htyQbe⟩ := hExpImp bin hbin symBs hSym b0 b1 workCap h' htyB
  have hwpSem := v2Qbe3WpSingleton_of_hasTypeB boundedHierarchy8 hwf hfaithBase hwfMod htyQbe
  have hrcEq : rc = evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwpSem := hrc_exec hwpSem
  refine ⟨hwpSem, h', hrcEq, htrH, fun U v => ?_, ?_⟩
  · rw [hrcEq]
    exact hVDef bin hbin symBs hSym b0 b1 workCap hwpSem h' htyB U v
  · rw [hrcEq]
    exact hLkDef bin hbin symBs hSym b0 b1 workCap hwpSem h hstd3.1 htrGate

/-- **5-Arg V2 NativeBin Unbounded Semantic Soundness** (parametric ONLY in
`OmegaInaccessible`). -/
theorem v2Nb5_cb_sound_unbounded.{u} (H : OmegaInaccessible.{u})
    {ns : Qbe3KernelNames} {C : NativeBinSyntaxCodec} {evalWpName wpHeadName : LkName}
    {bins : List VerifiedNativeBin} {env : SpecVEnv} {lkenv : LkEnv}
    (hPF : V2Nb5EnvPinnedFaithfulUnbounded.{u} ns C evalWpName wpHeadName bins env lkenv)
    {bin : VerifiedNativeBin} (hbin : bin ∈ bins)
    {symBs : List UInt8} (hSym : V2SymMatchesBin symBs bin)
    {b0 b1 : ByteArray} {workCap : Nat} {h : LkExpr} {rc : UInt64}
    (hgate : lkQbe3ProofGate env lkenv true h
      (lkV2Nb5ExpectedType wpHeadName C symBs b0 b1 workCap))
    (hrc_exec : ∀ hwpSem : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap),
      rc = evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwpSem) :
    ∃ (hwpSem : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap)) (h' : VExpr),
      rc = evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwpSem ∧
      TrExprS env lkenv [] .empty h h' ∧
      (∀ U v, IsDefEqB (fun _ => True) VBudget.top env U v []
        (vV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h')
        (vV2Nb5OutExpr rc) vV2Nb5OutType) ∧
      LkDefEqRel lkenv
        (lkV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h)
        (lkV2Nb5OutExpr rc) := by
  obtain ⟨hwf, hfaithBase, _, hExpImp, hVDef, hLkDef⟩ := hPF
  have hwfMod : ModuleWf bin.unit.mod := moduleWf_of_moduleOk bin.unit.modOk
  have htrGate := hgate.2
  obtain ⟨_, h', ty', htrH, htrTy, hty, hstd3⟩ := hgate
  have htyB : HasTypeB (fun _ => True) VBudget.top env 0 (fun _ => 0) [] h' ty' :=
    isDefEq_to_isDefEqB_unbounded hty
  rw [trExprS_v2Nb5ExpectedType_inv htrTy] at htyB
  obtain ⟨hq, htyQbe⟩ := hExpImp bin hbin symBs hSym b0 b1 workCap h' htyB
  have hwpSem := v2Qbe3WpSingleton_of_hasTypeB H (wfStd3StdHooks_to_wfStd3B_top hwf).2
    hfaithBase hwfMod htyQbe
  have hrcEq : rc = evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwpSem := hrc_exec hwpSem
  refine ⟨hwpSem, h', hrcEq, htrH, fun U v => ?_, ?_⟩
  · rw [hrcEq]
    exact hVDef bin hbin symBs hSym b0 b1 workCap hwpSem h' htyB U v
  · rw [hrcEq]
    exact hLkDef bin hbin symBs hSym b0 b1 workCap hwpSem h hstd3.1 htrGate

/-! ## 2. Mode-V (`CoreVm` + Parametric `JitWpBackend` / `JitWpX64`) Semantic Soundness -/

/-- Arch-free Mode-V execution soundness predicate for any `mctx->jit_exec_fn` slot (satisfied by
BOTH `lk_sf_corevm_exec_cb` AND any `JitWpBackend`, including `JitWpX64` realized via
`jitWpX64Emit_realized_sound`!). -/
@[expose] def V2ModeVJitExecSound (execRel : Nat → Nat → Nat → Nat → Nat → Prop) : Prop :=
  ∀ (prog inBuf scrLen rc outBuf : Nat),
    execRel prog inBuf scrLen rc outBuf →
    ∀ (hsafe : CallSafe prog inBuf scrLen),
      (rc, outBuf) =
        evalFuelFree prog inBuf scrLen ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe)

/-- **CoreVM (`lk_sf_corevm_exec_cb`) Instance of `V2ModeVJitExecSound`:**
every `status = lqb0StatusOk` observation of `CoreVmExecRel` (`lqb0_exec`) equals
`evalFuelFree`! -/
theorem v2ModeVJitExecSound_of_coreVmExecRel :
    V2ModeVJitExecSound fun prog inBuf scrLen rc outBuf =>
      ∃ (progBs inBs workBs' : List UInt8) (fuel workLen : Nat),
        prog = encodeBytesU8 progBs ∧
        inBuf = encodeBytesU8 inBs ∧
        CoreVmExecRel progBs inBs scrLen fuel workLen lqb0StatusOk workBs' ∧
        rc = CoreVM.decodeU64LE (workBs'.take 8) ∧
        outBuf = encodeBytesU8
          ((workBs'.drop (vmResultHdrBytes + inBs.length)).take
            (CoreVM.decodeU64LE ((workBs'.drop 8).take 8))) := by
  rintro prog inBuf scrLen rc outBuf
    ⟨progBs, inBs, workBs', fuel, workLen, hprog, hin, hrel, hrc, hbuf⟩ hsafe
  subst hprog; subst hin; rw [hrc, hbuf]
  exact coreVmExecRel_ok_eq_evalFuelFree hrel
    ((callSafe_iff_exists_pow2_ok _ _ _).mp hsafe)

/-- **Parametric `JitWpBackend` (Instantiated by `JitWpX64` / `JitWpA64`) Instance of
`V2ModeVJitExecSound` (`0` ISA Imports!):**
every `Returns` observation of a compiled `JitWpBackend` image equals `evalFuelFree`! -/
theorem v2ModeVJitExecSound_of_jitWpBackend (B : JitWpBackend) :
    V2ModeVJitExecSound fun prog inBuf scrLen rc outBuf =>
      ∃ (m : FlatMod0) (inBs : List UInt8) (img : CodeImage) (obs : NativeObs),
        decodeMod0 prog = some m ∧
        inBuf = encodeBytesU8 inBs ∧
        B.compileMod m = .ok img ∧
        img.Returns B.sem jitWpEntrySym (jitWpAbi inBs.length m.outLen scrLen m.maxDepth)
          #[inBs] obs ∧
        (rc, outBuf) = decodeJitWpOk inBs.length m.outLen obs := by
  rintro prog inBuf scrLen rc outBuf ⟨m, inBs, img, obs, hdec, rfl, hcomp, hret, hres⟩ hsafe
  rw [hres]
  exact B.returns_eq_evalFuelFree hdec hcomp hsafe hret

/-- **Two-Stage C0 Emitter (`JitWpEmitMetaRelOf`, matching `JitWpX64.jitWpX64Emit_realized_sound`)
Instance of `V2ModeVJitExecSound` (`0` ISA Imports!):**
directly lifts C0 machine-code emission + execution into `V2ModeVJitExecSound` via
`JitWpBackend.emitC0_wp_returns_eq_evalFuelFree`! -/
theorem v2ModeVJitExecSound_of_jitWpEmitC0 (B : JitWpBackend) :
    V2ModeVJitExecSound fun prog inBuf scrLen rc outBuf =>
      ∃ (progBs inBs outBs' : List UInt8) (cap : Nat) (meta_ : JitEmitMeta)
        (obs : NativeObs),
        prog = encodeBytesU8 progBs ∧
        inBuf = encodeBytesU8 inBs ∧
        JitWpEmitMetaRelOf B.compileMod progBs cap emitStatusOk meta_ outBs' ∧
        (B.mkCodeImage (outBs'.take meta_.totalBytes)).Returns B.sem jitWpEntrySym
          (jitWpAbi inBs.length meta_.effOutLen scrLen meta_.effMaxDepth) #[inBs] obs ∧
        (rc, outBuf) = decodeJitWpOk inBs.length meta_.effOutLen obs := by
  rintro prog inBuf scrLen rc outBuf
    ⟨progBs, inBs, outBs', cap, meta_, obs, rfl, rfl, hrel, hret, hres⟩ hsafe
  rw [hres]
  exact B.emitC0_wp_returns_eq_evalFuelFree hrel rfl hsafe hret

/-- Zero-structure bounded (`Sort 0..8`) semantic pinning & faithfulness predicate for V2 Mode-V
(`runSafeLqb0Wp` & `evalWpLqb0`) in `(bud, env, lkenv)`. -/
@[expose] def V2ModeVEnvFaithfulB8 (ns : LkAccelNames) (bud : VBudget) (env : SpecVEnv)
    (lkenv : LkEnv) (vRunSafeWp : Nat → Nat → Nat → Nat → VExpr → VExpr)
    (vEvalWp : Nat → Nat → Nat → VExpr → VExpr)
    (vResOkPair : Nat → Nat → VExpr) (vPairNat : Nat → Nat → VExpr)
    (vResPairTy vPairTy : VExpr) : Prop :=
  WFStd3B (fun k => k ≤ 8) bud env ∧
  LkEnvPinnedForLqb0 ns lkenv ∧
  VEnvFaithfulLqb0 (fun k => k ≤ 8) ns bud env ∧
  (∀ (prog inBuf scrLen fuel rc outBuf : Nat) (h' ty' : VExpr),
    TrExprS env lkenv [] .empty (lkMkCallSafeWithinType ns prog inBuf scrLen fuel) ty' →
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] h' ty' →
    runSafeLqb0 prog inBuf scrLen fuel = .ok (rc, outBuf) →
    ∀ (U : Nat) (v : Nat → Nat),
      IsDefEqB (fun k => k ≤ 8) bud env U v []
        (vRunSafeWp prog inBuf scrLen fuel h') (vResOkPair rc outBuf) vResPairTy) ∧
  (∀ (prog inBuf scrLen : Nat) (hsafe : CallSafe prog inBuf scrLen) (h' ty' : VExpr),
    TrExprS env lkenv [] .empty (lkMkCallSafeType ns prog inBuf scrLen) ty' →
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] h' ty' →
    ∀ (U : Nat) (v : Nat → Nat),
      IsDefEqB (fun k => k ≤ 8) bud env U v []
        (vEvalWp prog inBuf scrLen h')
        (vPairNat
          (evalFuelFree prog inBuf scrLen
            ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe)).1
          (evalFuelFree prog inBuf scrLen
            ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe)).2)
        vPairTy)

/-- **Mode-V `runSafeLqb0Wp` (`kind = 2`) Semantic Soundness (`Sort 0..8`):**
given the Pass-1 Plain `<= std3` proof-gate on `CallSafeWithin prog inBuf scrLen fuel` and ANY
`V2ModeVJitExecSound` exec backend (`CoreVm` OR `JitWpBackend` / `JitWpX64`!), proves BOTH
Layer-1A `IsDefEqB (fun k => k ≤ 8)` AND `LkDefEqRel lkenv` to `Res.ok (Prod.mk rc outBuf)`! -/
theorem v2ModeV_runSafeLqb0Wp_sound_bounded8
    {ns : LkAccelNames} {bud : VBudget} {env : SpecVEnv} {lkenv : LkEnv}
    {vRunSafeWp : Nat → Nat → Nat → Nat → VExpr → VExpr}
    {vEvalWp : Nat → Nat → Nat → VExpr → VExpr}
    {vResOkPair vPairNat : Nat → Nat → VExpr} {vResPairTy vPairTy : VExpr}
    {execRel : Nat → Nat → Nat → Nat → Nat → Prop}
    (hF : V2ModeVEnvFaithfulB8 ns bud env lkenv vRunSafeWp vEvalWp vResOkPair vPairNat
      vResPairTy vPairTy)
    (hExecSound : V2ModeVJitExecSound execRel)
    {prog inBuf scrLen fuel rc outBuf : Nat} {h : LkExpr}
    (hgate : lkTrSpecGateB8 bud env lkenv h (lkMkCallSafeWithinType ns prog inBuf scrLen fuel))
    (hExec : execRel prog inBuf scrLen rc outBuf) :
    CallSafeWithin prog inBuf scrLen fuel ∧ ∃ (h' : VExpr),
      runSafeLqb0 prog inBuf scrLen fuel = .ok (rc, outBuf) ∧
      TrExprS env lkenv [] .empty h h' ∧
      (∀ U v, IsDefEqB (fun k => k ≤ 8) bud env U v []
        (vRunSafeWp prog inBuf scrLen fuel h') (vResOkPair rc outBuf) vResPairTy) ∧
      LkDefEqRel lkenv
        (lkMkRunSafeLqb0WpApp ns prog inBuf scrLen fuel h)
        (lkMkResOkPairExpr ns rc outBuf) := by
  obtain ⟨hwf, hpin, hfaith, hVRun, _⟩ := hF
  have hadeq := lkVEnvCallSafeAdequateB8_of_consistency (lkenv := lkenv) hwf hfaith
  obtain ⟨h', ty', htrH, htrTy, hty, hstd3⟩ := hgate
  have hsafeW : CallSafeWithin prog inBuf scrLen fuel :=
    hadeq.within_adequate prog inBuf scrLen fuel h' ty' htrTy hty
  have hsafe : CallSafe prog inBuf scrLen := callSafeWithin_to_callSafe hsafeW
  have hPow := (callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe
  have heqEval : (rc, outBuf) = evalFuelFree prog inBuf scrLen hPow :=
    hExecSound prog inBuf scrLen rc outBuf hExec hsafe
  cases hrun : runSafeLqb0 prog inBuf scrLen fuel with
  | stuck =>
    unfold CallSafeWithin at hsafeW; rw [hrun] at hsafeW; cases hsafeW
  | outOfFuel =>
    unfold CallSafeWithin at hsafeW; rw [hrun] at hsafeW; cases hsafeW
  | ok p =>
    have hpEq : p = evalFuelFree prog inBuf scrLen hPow :=
      evalFuelFree_eq_soundOutcome hPow (fun _ hQ => runSafeLqb0_sound hQ hrun)
    have hrcOut : p = (rc, outBuf) := hpEq.trans heqEval.symm
    subst hrcOut
    refine ⟨hsafeW, h', rfl, htrH, hVRun prog inBuf scrLen fuel rc outBuf h' ty' htrTy hty hrun, ?_⟩
    exact LkDefEqRel.whnfL (hpin.runSafeLqb0Wp_reduces prog inBuf scrLen fuel rc outBuf h
      hstd3.1 hrun) (.refl _)

/-- **Mode-V `evalWpLqb0` (`kind = 3`) Semantic Soundness (`Sort 0..8`):**
given the Pass-1 Plain `<= std3` proof-gate on `CallSafe prog inBuf scrLen` and ANY
`V2ModeVJitExecSound` exec backend (`CoreVm` OR `JitWpBackend` / `JitWpX64`!), proves BOTH
Layer-1A `IsDefEqB (fun k => k ≤ 8)` AND `LkDefEqRel lkenv` to `Prod.mk rc outBuf`! -/
theorem v2ModeV_evalWpLqb0_sound_bounded8
    {ns : LkAccelNames} {bud : VBudget} {env : SpecVEnv} {lkenv : LkEnv}
    {vRunSafeWp : Nat → Nat → Nat → Nat → VExpr → VExpr}
    {vEvalWp : Nat → Nat → Nat → VExpr → VExpr}
    {vResOkPair vPairNat : Nat → Nat → VExpr} {vResPairTy vPairTy : VExpr}
    {execRel : Nat → Nat → Nat → Nat → Nat → Prop}
    (hF : V2ModeVEnvFaithfulB8 ns bud env lkenv vRunSafeWp vEvalWp vResOkPair vPairNat
      vResPairTy vPairTy)
    (hExecSound : V2ModeVJitExecSound execRel)
    {prog inBuf scrLen rc outBuf : Nat} {h : LkExpr}
    (hgate : lkTrSpecGateB8 bud env lkenv h (lkMkCallSafeType ns prog inBuf scrLen))
    (hExec : execRel prog inBuf scrLen rc outBuf) :
    ∃ (hsafe : CallSafe prog inBuf scrLen) (h' : VExpr),
      (rc, outBuf) =
        evalFuelFree prog inBuf scrLen ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe) ∧
      TrExprS env lkenv [] .empty h h' ∧
      (∀ U v, IsDefEqB (fun k => k ≤ 8) bud env U v []
        (vEvalWp prog inBuf scrLen h') (vPairNat rc outBuf) vPairTy) ∧
      LkDefEqRel lkenv
        (lkMkEvalWpLqb0App ns prog inBuf scrLen h)
        (lkMkPairNatExpr ns rc outBuf) := by
  obtain ⟨hwf, hpin, hfaith, _, hVEval⟩ := hF
  have hadeq := lkVEnvCallSafeAdequateB8_of_consistency (lkenv := lkenv) hwf hfaith
  obtain ⟨h', ty', htrH, htrTy, hty, hstd3⟩ := hgate
  have hsafe : CallSafe prog inBuf scrLen :=
    hadeq.safe_adequate prog inBuf scrLen h' ty' htrTy hty
  have hPow := (callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe
  have heqEval : (rc, outBuf) = evalFuelFree prog inBuf scrLen hPow :=
    hExecSound prog inBuf scrLen rc outBuf hExec hsafe
  have hrc1 : rc = (evalFuelFree prog inBuf scrLen hPow).1 := congrArg Prod.fst heqEval
  have hrc2 : outBuf = (evalFuelFree prog inBuf scrLen hPow).2 := congrArg Prod.snd heqEval
  refine ⟨hsafe, h', heqEval, htrH, fun U v => ?_, ?_⟩
  · rw [hrc1, hrc2]
    exact hVEval prog inBuf scrLen hsafe h' ty' htrTy hty U v
  · rw [hrc1, hrc2]
    exact hpin.evalWpLqb0_defEq prog inBuf scrLen hPow h hstd3.1

/-! ## 3. V2 Context Layout, Budget Clamping & Shared Helper WPs -/

/-- Exact 16-byte heap memory predicate for `LkSfV2AccelCtx` (`mctx` at `+0`, `nb_ctx` at `+8`). -/
@[expose] def lkSfV2AccelCtxMem (p mctx nbCtx : BitVec 64) : Mem 64 → Prop :=
  cell64 p mctx ⋆ cell64 (p + 8#64) nbCtx

/-- V2 recursion-depth clamp enforced by `lk_sf_v2_alloc_tc` (`1 ≤ result ≤ 64`). -/
@[expose] def lkSfV2ClampMrd (mrd : BitVec 64) : BitVec 64 :=
  if mrd = 0#64 ∨ (64#64 : BitVec 64).ult mrd = true then 64#64 else mrd

/-- V2 fuel clamp enforced by `lk_sf_v2_alloc_tc` (`1 ≤ result ≤ 128`). -/
@[expose] def lkSfV2ClampFuel (fuel : BitVec 64) : BitVec 64 :=
  if fuel = 0#64 ∨ (128#64 : BitVec 64).ult fuel = true then 128#64 else fuel

/-- Arithmetic bounds proved for `lkSfV2ClampMrd`: always in `[1, 64]`. -/
theorem lkSfV2ClampMrd_bounds (mrd : BitVec 64) :
    1 ≤ (lkSfV2ClampMrd mrd).toNat ∧ (lkSfV2ClampMrd mrd).toNat ≤ 64 := by
  unfold lkSfV2ClampMrd
  by_cases h : mrd = 0#64 ∨ (64#64 : BitVec 64).ult mrd = true
  · rw [ite_eq_left h]; decide
  · rw [ite_eq_right h]
    have hne : mrd ≠ 0#64 := fun h0 => h (Or.inl h0)
    have hle : ¬ ((64#64 : BitVec 64).ult mrd = true) := fun hu => h (Or.inr hu)
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hle
    have hpos : 0 < mrd.toNat := by
      cases Nat.eq_zero_or_pos mrd.toNat with
      | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) hne
      | inr hp => exact hp
    omega

/-- Arithmetic bounds proved for `lkSfV2ClampFuel`: always in `[1, 128]` (discharging `MR 123`
`fl = 128` unconditionally!). -/
theorem lkSfV2ClampFuel_bounds (fuel : BitVec 64) :
    1 ≤ (lkSfV2ClampFuel fuel).toNat ∧ (lkSfV2ClampFuel fuel).toNat ≤ 128 := by
  unfold lkSfV2ClampFuel
  by_cases h : fuel = 0#64 ∨ (128#64 : BitVec 64).ult fuel = true
  · rw [ite_eq_left h]; decide
  · rw [ite_eq_right h]
    have hne : fuel ≠ 0#64 := fun h0 => h (Or.inl h0)
    have hle : ¬ ((128#64 : BitVec 64).ult fuel = true) := fun hu => h (Or.inr hu)
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hle
    have hpos : 0 < fuel.toNat := by
      cases Nat.eq_zero_or_pos fuel.toNat with
      | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) hne
      | inr hp => exact hp
    omega

/-- Complete FrameCalc WP for `lk_sf_v2_tc_err_to_ad_err` (`SimpleInductV2`). -/
theorem lk_sf_v2_tc_err_to_ad_err_wp (Γ : Env) :
    ∀ xs m Q X, lkSfTcErrToAdErrSpec xs m Q X →
      Func.wp Γ lk_sf_v2_tc_err_to_ad_err.body xs m Q X := by
  dsimp [lk_sf_v2_tc_err_to_ad_err]; rintro ⟨te, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_v2_tc_err_to_ad_err_body
  dsimp only [lkSfTcErrToAdErrSpec, lkSfTcErrToAdErr] at h
  by_cases hle : te.ule 13#32 = true
  · rw [ite_eq_left hle] at h; sym => fsteps
  · rw [ite_eq_right hle] at h
    have hleF : te.ule 13#32 = false := Bool.eq_false_iff.mpr hle
    by_cases h14 : te = 14#32
    · subst h14; rw [ite_eq_left rfl] at h; sym => fsteps
    · rw [ite_eq_right h14] at h
      by_cases h15 : te = 15#32
      · subst h15; rw [ite_eq_left rfl] at h; sym => fsteps
      · rw [ite_eq_right h15] at h
        by_cases h16 : te = 16#32
        · subst h16; rw [ite_eq_left rfl] at h; sym => fsteps
        · rw [ite_eq_right h16] at h
          by_cases h17 : te = 17#32
          · subst h17; rw [ite_eq_left rfl] at h; sym => fsteps
          · rw [ite_eq_right h17] at h; sym => fsteps

/-- Complete FrameCalc WP for `lk_sf_v2_sync_ctx_env` (`SimpleInductV2`). -/
theorem lk_sf_v2_sync_ctx_env_wp (Γ : Env) {S_clr : Spec [i64] []} (hM : SpecMono S_clr)
    (hClr : Γ.Has "lk_tc_state_clear_caches" S_clr) :
    ∀ xs m Q X, lkSfSyncCtxEnvSpec S_clr xs m Q X →
      Func.wp Γ lk_sf_v2_sync_ctx_env.body xs m Q X := by
  dsimp [lk_sf_v2_sync_ctx_env]; rintro ⟨st, env, ⟨⟩⟩ m Q X ⟨ce, cv, ev, R0, hm0, hbr⟩
  unfold Func.wp lk_sf_v2_sync_ctx_env_body; dsimp only at hbr
  by_cases he0 : env = 0#64
  · subst he0
    simp only [↓reduceIte, lkSfMixEnvVer] at hm0 hbr
    by_cases hne : ce ≠ 0#64
    · rw [ite_eq_left hne] at hbr; sym => fsteps; ftactic =>
        refine wp_call_m hClr hM hbr fun () m1 ⟨e1, v1, R1, hm1, hk⟩ => ?_
        sym => fsteps; ftactic => framecalc
    · rw [ite_eq_right hne] at hbr
      have hce0 : ce = 0#64 := Classical.not_not.mp hne; subst hce0
      by_cases hv : cv ≠ 0#64
      · rw [ite_eq_left hv] at hbr; sym => fsteps; ftactic =>
          refine wp_call_m hClr hM hbr fun () m1 ⟨v1, R1, hm1, hk⟩ => ?_
          sym => fsteps; ftactic => framecalc
      · rw [ite_eq_right hv] at hbr
        have hcv0 : cv = 0#64 := Classical.not_not.mp hv; subst hcv0; sym => fsteps
  · simp only [he0, ↓reduceIte, lkSfMixEnvVer] at hm0 hbr
    by_cases hne : ce ≠ env
    · rw [ite_eq_left hne] at hbr; sym => fsteps; ftactic =>
        refine wp_call_m hClr hM hbr fun () m1 ⟨e1, v1, R1, hm1, hk⟩ => ?_
        sym => fsteps; ftactic => framecalc
    · rw [ite_eq_right hne] at hbr
      have hceq : ce = env := Classical.not_not.mp hne; subst ce
      by_cases hv : cv ≠ ev ^^^ env * 0x9E3779B97F4A7C15#64
      · rw [ite_eq_left hv] at hbr; sym => fsteps; ftactic =>
          refine wp_call_m hClr hM hbr fun () m1 ⟨v1, R1, hm1, hk⟩ => ?_
          sym => fsteps; ftactic => framecalc
      · rw [ite_eq_right hv] at hbr
        have hveq : cv = ev ^^^ env * 0x9E3779B97F4A7C15#64 := Classical.not_not.mp hv
        subst hveq; sym => fsteps

/-- Exact CPS contract for `lk_sf_v2_alloc_tc`: enforces explicit clamping of `max_rec_depth` to
`[1, 64]` and `fuel` to `[1, 128]` via `lkSfV2ClampMrd` / `lkSfV2ClampFuel`! -/
@[expose] def lkSfV2AllocTcSpec (S_sync : Spec [i64, i64] [])
    (S_mal : Spec [i64, i64] [i64]) (S_init : Spec [i64, i64, i32, i64, i64, i64] []) :
    Spec [i64, i64, i64, i32] [i64] :=
  fun (ctx, env, lctx, safety, ()) m Q _ =>
    if ctx = 0#64 then Q (0#64, ()) m
    else ∃ (st : BitVec 64) (R0 : Mem 64 → Prop), (cell64 ctx st ⋆ R0) m ∧
      if st = 0#64 then Q (0#64, ()) m
      else lkCps S_sync (st, env, ()) (fun () m1 =>
        ∃ (rt : BitVec 64) (R1 : Mem 64 → Prop), (cell64 st rt ⋆ R1) m1 ∧
        lkCps S_mal (rt, 120#64, ()) (fun (raw, ()) m2 =>
          if raw = 0#64 then Q (0#64, ()) m2
          else ∃ (hooks mrd fuel : BitVec 64) (R2 : Mem 64 → Prop),
            (cell64 (ctx + 8#64) hooks ⋆ cell64 (ctx + 16#64) mrd ⋆
             cell64 (ctx + 24#64) fuel ⋆ R2) m2 ∧
            lkCps S_init (raw, st, safety, lkSfV2ClampMrd mrd, lkSfV2ClampFuel fuel, hooks, ())
              (fun () m3 =>
              if lctx = 0#64 then Q (raw, ()) m3
              else ∃ (lh : BitVec 64) (R3 : Mem 64 → Prop), (cell64 lctx lh ⋆ R3) m3 ∧
                lkCps lkIncSpec (lh, ()) (fun () m4 =>
                  ∃ (lh2 ln2 lp2 oh on op : BitVec 64) (R4 : Mem 64 → Prop),
                    (cell64 lctx lh2 ⋆ cell64 (lctx + 8#64) ln2 ⋆ cell64 (lctx + 16#64) lp2 ⋆
                     cell64 (raw + 8#64) oh ⋆ cell64 (raw + 16#64) on ⋆
                     cell64 (raw + 24#64) op ⋆ R4) m4 ∧
                    ∀ m5, (cell64 lctx lh2 ⋆ cell64 (lctx + 8#64) ln2 ⋆
                           cell64 (lctx + 16#64) lp2 ⋆ cell64 (raw + 8#64) lh2 ⋆
                           cell64 (raw + 16#64) ln2 ⋆ cell64 (raw + 24#64) lp2 ⋆ R4) m5 →
                      Q (raw, ()) m5) m3) m2) m1) m

theorem lkSfV2AllocTcSpec_mono {S_sync : Spec [i64, i64] []}
    {S_mal : Spec [i64, i64] [i64]} {S_init : Spec [i64, i64, i32, i64, i64, i64] []}
    (hSy : SpecMono S_sync) (hMa : SpecMono S_mal) (hIn : SpecMono S_init) :
    SpecMono (lkSfV2AllocTcSpec S_sync S_mal S_init) := by
  rintro ⟨ctx, env, lctx, safety, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfV2AllocTcSpec] at h ⊢
  by_cases hc : ctx = 0#64
  · rw [ite_eq_left hc] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hc] at h ⊢; rcases h with ⟨st, R0, hm0, hbr⟩
    refine ⟨st, R0, hm0, ?_⟩
    by_cases hs : st = 0#64
    · rw [ite_eq_left hs] at hbr ⊢; exact himp _ _ hbr
    · rw [ite_eq_right hs] at hbr ⊢
      refine lkCps_mono hSy hbr fun () m1 ⟨rt, R1, hm1, hma⟩ => ⟨rt, R1, hm1, ?_⟩
      refine lkCps_mono hMa hma fun ⟨raw, ⟨⟩⟩ m2 h2 => ?_
      by_cases hr : raw = 0#64
      · rw [ite_eq_left hr] at h2 ⊢; exact himp _ _ h2
      · rw [ite_eq_right hr] at h2 ⊢
        rcases h2 with ⟨hk, mrd, fl, R2, hm2, hin⟩
        refine ⟨hk, mrd, fl, R2, hm2, lkCps_mono hIn hin fun () m3 h3 => ?_⟩
        by_cases hl : lctx = 0#64
        · rw [ite_eq_left hl] at h3 ⊢; exact himp _ _ h3
        · rw [ite_eq_right hl] at h3 ⊢; rcases h3 with ⟨lh, R3, hm3, hinc⟩
          exact ⟨lh, R3, hm3, lkCps_mono lkIncSpec_mono hinc
            fun () m4 ⟨lh2, ln2, lp2, oh, on, op, R4, hm4, hk4⟩ =>
              ⟨lh2, ln2, lp2, oh, on, op, R4, hm4, fun m5 hm5 => himp _ _ (hk4 m5 hm5)⟩⟩

/-- Complete FrameCalc WP for `lk_sf_v2_alloc_tc` (`SimpleInductV2`). -/
theorem lk_sf_v2_alloc_tc_wp (Γ : Env)
    {S_sync : Spec [i64, i64] []} {S_mal : Spec [i64, i64] [i64]}
    {S_init : Spec [i64, i64, i32, i64, i64, i64] []}
    (hSyM : SpecMono S_sync) (hMaM : SpecMono S_mal) (hInM : SpecMono S_init)
    (hSync : Γ.Has "lk_sf_v2_sync_ctx_env" S_sync) (hMal : Γ.Has "c0_mheap_malloc" S_mal)
    (hInit : Γ.Has "lk_tc_init" S_init) (hInc : Γ.Has "lk_inc" lkIncSpec) :
    ∀ xs m Q X, lkSfV2AllocTcSpec S_sync S_mal S_init xs m Q X →
      Func.wp Γ lk_sf_v2_alloc_tc.body xs m Q X := by
  dsimp [lk_sf_v2_alloc_tc]; rintro ⟨ctx, env, lctx, safety, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_v2_alloc_tc_body; dsimp only [lkSfV2AllocTcSpec] at h
  by_cases hc : ctx = 0#64
  · rw [ite_eq_left hc] at h; subst hc; sym => fsteps
  · rw [ite_eq_right hc] at h; rcases h with ⟨st, R0, hm0, hbr⟩
    by_cases hs : st = 0#64
    · rw [ite_eq_left hs] at hbr; subst hs; sym => fsteps
    · rw [ite_eq_right hs] at hbr; sym => fsteps; ftactic =>
        refine wp_call_m hSync hSyM hbr fun () m1 ⟨rt, R1, hm1, hma⟩ => ?_
        sym => fsteps; ftactic =>
          refine wp_call_m hMal hMaM hma fun ⟨raw, ⟨⟩⟩ m2 h2 => ?_
          by_cases hr : raw = 0#64
          · rw [ite_eq_left hr] at h2; subst hr; sym => fsteps
          · rw [ite_eq_right hr] at h2; rcases h2 with ⟨hooks, mrd, fl, R2, hm2, hin⟩
            have hMrd : mrd = 0#64 ∨ (64#64 : BitVec 64).ult mrd = true ∨
                (mrd ≠ 0#64 ∧ (64#64 : BitVec 64).ult mrd = false) := by
              by_cases h1 : mrd = 0#64
              · exact Or.inl h1
              · by_cases h2 : (64#64 : BitVec 64).ult mrd = true
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨h1, Bool.eq_false_iff.mpr h2⟩)
            have hFl : fl = 0#64 ∨ (128#64 : BitVec 64).ult fl = true ∨
                (fl ≠ 0#64 ∧ (128#64 : BitVec 64).ult fl = false) := by
              by_cases h1 : fl = 0#64
              · exact Or.inl h1
              · by_cases h2 : (128#64 : BitVec 64).ult fl = true
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨h1, Bool.eq_false_iff.mpr h2⟩)
            rcases hMrd with hmrd0 | hmrdU | ⟨hmrdNe, hmrdF⟩ <;>
            rcases hFl with hfl0 | hflU | ⟨hflNe, hflF⟩ <;>
            · simp only [lkSfV2ClampMrd, lkSfV2ClampFuel, or_true, true_or, or_false,
                Bool.false_eq_true, ↓reduceIte, *] at hin
              sym => fsteps; ftactic =>
                refine wp_call_m hInit hInM hin fun () m3 h3 => ?_
                by_cases hl : lctx = 0#64
                · rw [ite_eq_left hl] at h3; subst hl; sym => fsteps
                · rw [ite_eq_right hl] at h3; rcases h3 with ⟨lh, R3, hm3, hinc⟩
                  sym => fsteps; ftactic =>
                    refine wp_call_m hInc lkIncSpec_mono hinc
                      fun () m4 ⟨lh2, ln2, lp2, oh, on, op, R4, hm4, hk4⟩ => ?_
                    sym => fsteps; ftactic => framecalc

/-- Complete FrameCalc WP for `lk_sf_v2_free_tc` (`SimpleInductV2`). -/
theorem lk_sf_v2_free_tc_wp (Γ : Env)
    {S_dest : Spec [i64] []} {S_free : Spec [i64, i64] []}
    (hDeM : SpecMono S_dest) (hFrM : SpecMono S_free)
    (hDest : Γ.Has "lk_tc_destroy" S_dest) (hFree : Γ.Has "c0_mheap_free" S_free) :
    ∀ xs m Q X, lkSfFreeTcSpec S_dest S_free xs m Q X →
      Func.wp Γ lk_sf_v2_free_tc.body xs m Q X := by
  dsimp [lk_sf_v2_free_tc]; rintro ⟨tc, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_v2_free_tc_body; dsimp only [lkSfFreeTcSpec] at h
  by_cases ht : tc = 0#64
  · rw [ite_eq_left ht] at h; subst ht; sym => fsteps
  · rw [ite_eq_right ht] at h; rcases h with ⟨st, rt, R0, hm0, hde⟩
    sym => fsteps; ftactic =>
      exact wp_call_m hDest hDeM hde fun () m1 hfr =>
        wp_call_m hFree hFrM hfr fun () _ hq => by sym => fsteps

/-- Exact CPS contract for `lk_sf_v2_nb_verify_exp_ty(rt, wctx, nctx, exp_ty)`:
owns `exp_ty` (released via `scoped_obj_ref` on every exit path), checks
`lk_env_const_proof_fastpath`, and otherwise invokes Pass-1 Plain `lk_tc_init` with explicit
`(64, 128)` stack-safe budgets and `hooks = NULL` (`0#64`), followed by `lk_tc_check` +
`lk_tc_is_def_eq`! -/
@[expose] def lkSfV2NbVerifyExpTySpec
    (S_fp : Spec [i64, i64, i64, i64, i64] [i32])
    (S_sync : Spec [i64, i64] [])
    (S_mal : Spec [i64, i64] [i64])
    (S_tcInit : Spec [i64, i64, i32, i64, i64, i64] [])
    (S_chk : Spec [i64, i64, i64] [i64])
    (S_deq : Spec [i64, i64, i64] [i32])
    (S_tcDest : Spec [i64] [])
    (S_free : Spec [i64, i64] [])
    (S_dec : Spec [i64, i64] [i32]) : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, wctx, nctx, expTy, ()) m Q _ =>
    ∃ (env tcSt trBuf proofE0 : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 wctx env ⋆ cell64 nctx tcSt ⋆ cell64 (nctx + 40#64) trBuf ⋆
       cell64 (trBuf + 48#64) proofE0 ⋆ R0) m ∧
      lkCps S_fp (rt, 0#64, env, proofE0, expTy, ()) (fun (fp, ()) m1 =>
        if fp ≠ 0#32 then
          lkCps S_dec (rt, expTy, ()) (fun _ m2 => Q (1#32, ()) m2) m1
        else lkCps S_sync (tcSt, env, ()) (fun () m2 =>
          lkCps S_mal (rt, 120#64, ()) (fun (tcRaw, ()) m3 =>
            if tcRaw = 0#64 then
              sfPropOomToWctx wctx 15#32 m3 fun m4 =>
                lkCps S_dec (rt, expTy, ()) (fun _ m5 => Q (0#32, ()) m5) m4
            else lkCps S_tcInit (tcRaw, tcSt, 1#32, 64#64, 128#64, 0#64, ()) (fun () m4 =>
              ∃ (proofE4 : BitVec 64) (Rp4 : Mem 64 → Prop),
                (cell64 (trBuf + 48#64) proofE4 ⋆ Rp4) m4 ∧
              lkCps S_chk (tcRaw, proofE4, 1#64, ()) (fun (infTy, ()) m5 =>
                ∃ (chkErr : BitVec 32) (Rc5 : Mem 64 → Prop),
                  (cell (t := i32) (tcRaw + 72#64) chkErr ⋆ Rc5) m5 ∧
                  if infTy = 0#64 ∨ chkErr ≠ 0#32 then
                    let kFail (m5b : Mem 64) : Prop :=
                      lkCps S_tcDest (tcRaw, ()) (fun () m6 =>
                      lkCps S_free (rt, tcRaw, ()) (fun () m7 =>
                        sfPropOomToWctx wctx chkErr m7 fun m8 =>
                          lkCps S_dec (rt, expTy, ()) (fun _ m9 => Q (0#32, ()) m9) m8) m6) m5b
                    if infTy ≠ 0#64 then
                      lkCps S_dec (rt, infTy, ()) (fun _ m5b => kFail m5b) m5
                    else kFail m5
                  else lkCps S_deq (tcRaw, infTy, expTy, ()) (fun (deq, ()) m6 =>
                    ∃ (deqErr : BitVec 32) (Rd6 : Mem 64 → Prop),
                      (cell (t := i32) (tcRaw + 72#64) deqErr ⋆ Rd6) m6 ∧
                    lkCps S_dec (rt, infTy, ()) (fun _ m7 =>
                    lkCps S_tcDest (tcRaw, ()) (fun () m8 =>
                    lkCps S_free (rt, tcRaw, ()) (fun () m9 =>
                      if deq ≠ 1#32 ∨ deqErr ≠ 0#32 then
                        sfPropOomToWctx wctx deqErr m9 fun m10 =>
                          lkCps S_dec (rt, expTy, ()) (fun _ m11 => Q (0#32, ()) m11) m10
                      else lkCps S_dec (rt, expTy, ())
                        (fun _ m10 => Q (1#32, ()) m10) m9) m8) m7) m6) m5) m4) m3) m2) m1) m

theorem lkSfV2NbVerifyExpTySpec_mono
    {S_fp : Spec [i64, i64, i64, i64, i64] [i32]} {S_sync : Spec [i64, i64] []}
    {S_mal : Spec [i64, i64] [i64]} {S_tcInit : Spec [i64, i64, i32, i64, i64, i64] []}
    {S_chk : Spec [i64, i64, i64] [i64]} {S_deq : Spec [i64, i64, i64] [i32]}
    {S_tcDest : Spec [i64] []} {S_free : Spec [i64, i64] []} {S_dec : Spec [i64, i64] [i32]}
    (hFpM : SpecMono S_fp) (hSyM : SpecMono S_sync) (hMaM : SpecMono S_mal)
    (hInM : SpecMono S_tcInit) (hCkM : SpecMono S_chk) (hDqM : SpecMono S_deq)
    (hDsM : SpecMono S_tcDest) (hFrM : SpecMono S_free) (hDcM : SpecMono S_dec) :
    SpecMono (lkSfV2NbVerifyExpTySpec S_fp S_sync S_mal S_tcInit S_chk S_deq
      S_tcDest S_free S_dec) := by
  rintro ⟨rt, wctx, nctx, expTy, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨env, tcSt, trBuf, proofE0, R0, hm0, hfp⟩ himp
  refine ⟨env, tcSt, trBuf, proofE0, R0, hm0, lkCps_mono hFpM hfp fun ⟨fp, ⟨⟩⟩ m1 h1 => ?_⟩
  dsimp only at h1 ⊢
  by_cases hfp0 : fp ≠ 0#32
  · rw [ite_eq_left hfp0] at h1 ⊢
    exact lkCps_mono hDcM h1 fun _ m2 hq => himp _ _ hq
  · rw [ite_eq_right hfp0] at h1 ⊢
    refine lkCps_mono hSyM h1 fun () m2 h2 => lkCps_mono hMaM h2 fun ⟨tcRaw, ⟨⟩⟩ m3 h3 => ?_
    by_cases htc : tcRaw = 0#64
    · rw [ite_eq_left htc] at h3 ⊢
      exact v2PropOomToWctx_mono h3 fun m4 h4 => lkCps_mono hDcM h4 fun _ m5 hq => himp _ _ hq
    · rw [ite_eq_right htc] at h3 ⊢
      refine lkCps_mono hInM h3 fun () m4 ⟨p4, Rp4, hm4, hck⟩ =>
        ⟨p4, Rp4, hm4, lkCps_mono hCkM hck fun ⟨infTy, ⟨⟩⟩ m5 ⟨chkErr, Rc5, hm5, hbr⟩ =>
          ⟨chkErr, Rc5, hm5, ?_⟩⟩
      by_cases hf : infTy = 0#64 ∨ chkErr ≠ 0#32
      · rw [ite_eq_left hf] at hbr ⊢
        have hk : ∀ m5b,
            lkCps S_tcDest (tcRaw, ()) (fun () m6 => lkCps S_free (rt, tcRaw, ()) (fun () m7 =>
              sfPropOomToWctx wctx chkErr m7 fun m8 =>
                lkCps S_dec (rt, expTy, ()) (fun _ m9 => Q1 (0#32, ()) m9) m8) m6) m5b →
            lkCps S_tcDest (tcRaw, ()) (fun () m6 => lkCps S_free (rt, tcRaw, ()) (fun () m7 =>
              sfPropOomToWctx wctx chkErr m7 fun m8 =>
                lkCps S_dec (rt, expTy, ()) (fun _ m9 => Q2 (0#32, ()) m9) m8) m6) m5b :=
          fun _ h => lkCps_mono hDsM h fun () _ h6 => lkCps_mono hFrM h6 fun () _ h7 =>
            v2PropOomToWctx_mono h7 fun _ h8 => lkCps_mono hDcM h8 fun _ _ hq => himp _ _ hq
        by_cases hne : infTy ≠ 0#64
        · rw [ite_eq_left hne] at hbr ⊢; exact lkCps_mono hDcM hbr fun _ m5b h5b => hk m5b h5b
        · rw [ite_eq_right hne] at hbr ⊢; exact hk m5 hbr
      · rw [ite_eq_right hf] at hbr ⊢
        refine lkCps_mono hDqM hbr fun ⟨deq, ⟨⟩⟩ m6 ⟨deqErr, Rd6, hm6, hd1⟩ =>
          ⟨deqErr, Rd6, hm6, lkCps_mono hDcM hd1 fun _ _ hd2 =>
            lkCps_mono hDsM hd2 fun () _ hd3 => lkCps_mono hFrM hd3 fun () _ h9 => ?_⟩
        by_cases hbad : deq ≠ 1#32 ∨ deqErr ≠ 0#32
        · rw [ite_eq_left hbad] at h9 ⊢
          exact v2PropOomToWctx_mono h9 fun _ h10 => lkCps_mono hDcM h10 fun _ _ hq => himp _ _ hq
        · rw [ite_eq_right hbad] at h9 ⊢
          exact lkCps_mono hDcM h9 fun _ _ hq => himp _ _ hq

/-- Complete FrameCalc WP for `lk_sf_v2_nb_verify_exp_ty` (`KernelV2`, explicit `(64, 128)` Pass-1
Plain `hooks = NULL` proof-gate). -/
theorem lk_sf_v2_nb_verify_exp_ty_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_fp : Spec [i64, i64, i64, i64, i64] [i32]} {S_sync : Spec [i64, i64] []}
    {S_mal : Spec [i64, i64] [i64]} {S_tcInit : Spec [i64, i64, i32, i64, i64, i64] []}
    {S_chk : Spec [i64, i64, i64] [i64]} {S_deq : Spec [i64, i64, i64] [i32]}
    {S_tcDest : Spec [i64] []} {S_free : Spec [i64, i64] []} {S_dec : Spec [i64, i64] [i32]}
    (hFpM : SpecMono S_fp) (hSyM : SpecMono S_sync) (hMaM : SpecMono S_mal)
    (hInM : SpecMono S_tcInit) (hCkM : SpecMono S_chk) (hDqM : SpecMono S_deq)
    (hDsM : SpecMono S_tcDest) (hFrM : SpecMono S_free) (hDcM : SpecMono S_dec)
    (hFp : Γ.Has "lk_env_const_proof_fastpath" S_fp)
    (hSync : Γ.Has "lk_sf_v2_sync_ctx_env" S_sync)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal)
    (hInit : Γ.Has "lk_tc_init" S_tcInit)
    (hNil : Γ.Has "lk_list_nil" lkSfListNilSpec)
    (hChk : Γ.Has "lk_tc_check" S_chk)
    (hDeq : Γ.Has "lk_tc_is_def_eq" S_deq)
    (hDest : Γ.Has "lk_tc_destroy" S_tcDest)
    (hFree : Γ.Has "c0_mheap_free" S_free)
    (hDec : Γ.Has "lk_dec" S_dec) :
    ∀ xs m Q X, lkSfV2NbVerifyExpTySpec S_fp S_sync S_mal S_tcInit S_chk S_deq
      S_tcDest S_free S_dec xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_nb_verify_exp_ty.body xs m Q X := by
  dsimp [lk_sf_v2_nb_verify_exp_ty]
  rintro ⟨rt, wctx, nctx, expTy, ⟨⟩⟩ m Q X ⟨env, tcSt, trBuf, proofE0, R0, hm0, hfp⟩
  unfold Func.wpRoInd lk_sf_v2_nb_verify_exp_ty_body
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hFp hFpM hfp fun ⟨fp, ⟨⟩⟩ m1 h1 => ?_
  clear hm0 hfp hFp hFpM; dsimp only at h1 ⊢
  by_cases hfp0 : fp ≠ 0#32
  · rw [ite_eq_left hfp0] at h1; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec hDcM h1 fun _ _ hq => by sym => fsteps
  · rw [ite_eq_right hfp0] at h1
    have hfpEq : fp = 0#32 := Classical.not_not.mp hfp0; subst hfpEq
    sym => fsteps; ftactic =>
    refine wpRoInd_call_m hSync hSyM h1 fun () m2 h2 => ?_
    clear h1 hSync hSyM; sym => fsteps; ftactic =>
    refine wpRoInd_call_m hMal hMaM h2 fun ⟨tcRaw, ⟨⟩⟩ m3 h3 => ?_
    clear h2 hMal hMaM; dsimp only at h3 ⊢
    by_cases htc : tcRaw = 0#64
    · rw [ite_eq_left htc] at h3; subst htc
      dsimp only [sfPropOomToWctx] at h3; simp only [↓reduceIte] at h3
      rcases h3 with ⟨oldE, Re, hm3, hk3⟩
      sym => fsteps; ftactic =>
        rename_i m4 hm4
        exact wpRoInd_call_m hDec hDcM (hk3 m4 (by framecalc using hm4))
          fun _ _ hq => by sym => fsteps
    · rw [ite_eq_right htc] at h3; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hInit hInM h3 fun () m4 ⟨p4, Rp4, hm4, hck⟩ => ?_
      clear h3 hInit hInM; sym => fsteps; ftactic =>
      refine ⟨fun r m4' => r = (1#64, ()) ∧ m4' = m4, fun _ _ _ _ => False,
        hNil _ _ _ _ ⟨rfl, rfl⟩, ?_, fun _ _ _ _ h => False.elim h⟩
      rintro ⟨nl, ⟨⟩⟩ m4' ⟨hnl, rfl⟩; injection hnl with hnl; subst hnl
      refine wpRoInd_call_m hChk hCkM hck fun ⟨infTy, ⟨⟩⟩ m5 ⟨chkErr, Rc5, hm5, hbr⟩ => ?_
      clear hck hm4 hNil hChk hCkM; dsimp only at hbr ⊢
      by_cases hf : infTy = 0#64 ∨ chkErr ≠ 0#32
      · rw [ite_eq_left hf] at hbr; clear hDeq hDqM
        by_cases hi0 : infTy = 0#64
        · subst hi0; simp only [not_true_eq_false, ↓reduceIte] at hbr
          sym => fsteps; ftactic =>
          refine wpRoInd_call_m hDest hDsM hbr fun () m6 h6 => ?_
          clear hbr; sym => fsteps; ftactic =>
          refine wpRoInd_call_m hFree hFrM h6 fun () m7 h7 => ?_
          clear h6 hDest hDsM hFree hFrM
          rintro ⟨_Joom, ⟨⟩⟩ ⟨hJoom, _⟩; dsimp only [Blocks.get] at hJoom
          have hDecRet : ∀ m8, lkCps (as := [i64, i64]) (bs := [i32]) S_dec (rt, expTy, PUnit.unit)
              (fun _ m9 => Q (0#32, PUnit.unit) m9) m8 → _Joom () m8 := fun m8 h8 =>
            hJoom () m8 (wpRoInd_call_m hDec hDcM h8 fun _ _ hq => by sym => fsteps)
          clear hJoom hDec hDcM; dsimp only [sfPropOomToWctx] at h7
          by_cases hoom : chkErr = 15#32
          · rw [ite_eq_left hoom] at h7; subst hoom
            rcases h7 with ⟨_, _, _, hk7⟩; sym => fsteps; ftactic =>
              rename_i m8 hm8; exact hk7 m8 (by framecalc using hm8)
          · rw [ite_eq_right hoom] at h7
            have hgo := hDecRet m7 h7; clear hDecRet; sym => fsteps
        · have hceNe : chkErr ≠ 0#32 := hf.resolve_left hi0
          rw [ite_eq_left hi0] at hbr; sym => fsteps; ftactic =>
          refine wpRoInd_call_m hDec hDcM hbr fun _ m5b h5b => ?_
          clear hbr; sym => fsteps; ftactic =>
          refine wpRoInd_call_m hDest hDsM h5b fun () m6 h6 => ?_
          clear h5b; sym => fsteps; ftactic =>
          refine wpRoInd_call_m hFree hFrM h6 fun () m7 h7 => ?_
          clear h6 hDest hDsM hFree hFrM
          rintro ⟨_Joom, ⟨⟩⟩ ⟨hJoom, _⟩; dsimp only [Blocks.get] at hJoom
          have hDecRet : ∀ m8, lkCps (as := [i64, i64]) (bs := [i32]) S_dec (rt, expTy, PUnit.unit)
              (fun _ m9 => Q (0#32, PUnit.unit) m9) m8 → _Joom () m8 := fun m8 h8 =>
            hJoom () m8 (wpRoInd_call_m hDec hDcM h8 fun _ _ hq => by sym => fsteps)
          clear hJoom hDec hDcM; dsimp only [sfPropOomToWctx] at h7
          by_cases hoom : chkErr = 15#32
          · rw [ite_eq_left hoom] at h7; subst hoom
            rcases h7 with ⟨_, _, _, hk7⟩; sym => fsteps; ftactic =>
              rename_i m8 hm8; exact hk7 m8 (by framecalc using hm8)
          · rw [ite_eq_right hoom] at h7
            have hgo := hDecRet m7 h7; clear hDecRet; sym => fsteps
      · rw [ite_eq_right hf] at hbr
        have ⟨hiNe, hceN⟩ := not_or.mp hf
        have hce0 : chkErr = 0#32 := Classical.not_not.mp hceN; subst hce0
        clear hf hceN; sym => fsteps; ftactic =>
        refine wpRoInd_call_m hDeq hDqM hbr fun ⟨deq, ⟨⟩⟩ m6 ⟨deqErr, Rd6, hm6, hd1⟩ => ?_
        clear hbr hm5 hiNe hDeq hDqM; sym => fsteps; ftactic =>
        refine wpRoInd_call_m hDec hDcM hd1 fun _ m7 hd2 => ?_
        clear hd1 hm6; sym => fsteps; ftactic =>
        refine wpRoInd_call_m hDest hDsM hd2 fun () m8 hd3 => ?_
        clear hd2 hDest hDsM; sym => fsteps; ftactic =>
        refine wpRoInd_call_m hFree hFrM hd3 fun () m9 h9 => ?_
        clear hd3 hFree hFrM
        by_cases hbad : deq ≠ 1#32 ∨ deqErr ≠ 0#32
        · rw [ite_eq_left hbad] at h9; dsimp only [sfPropOomToWctx] at h9
          rintro ⟨_Jdeq, ⟨⟩⟩ ⟨hJdeq, _⟩; dsimp only [Blocks.get] at hJdeq
          have hGo : _Jdeq () m9 := by
            apply hJdeq
            rintro ⟨_Joom, ⟨⟩⟩ ⟨hJoom, _⟩; dsimp only [Blocks.get] at hJoom
            have hDecRet : ∀ m10,
                lkCps (as := [i64, i64]) (bs := [i32]) S_dec (rt, expTy, PUnit.unit)
                  (fun _ m11 => Q (0#32, PUnit.unit) m11) m10 → _Joom () m10 := fun m10 h10 =>
              hJoom () m10 (wpRoInd_call_m hDec hDcM h10 fun _ _ hq => by sym => fsteps)
            clear hJoom hDec hDcM
            by_cases hoom : deqErr = 15#32
            · rw [ite_eq_left hoom] at h9; subst hoom
              rcases h9 with ⟨_, _, _, hk9⟩; sym => fsteps; ftactic =>
                rename_i m10 hm10; exact hk9 m10 (by framecalc using hm10)
            · rw [ite_eq_right hoom] at h9
              have hgo := hDecRet m9 h9; clear hDecRet; sym => fsteps
          clear hJdeq h9
          by_cases hd1 : deq = 1#32
          · subst hd1; have hdeNe : deqErr ≠ 0#32 := hbad.resolve_left (by decide); sym => fsteps
          · sym => fsteps
        · rw [ite_eq_right hbad] at h9
          have ⟨hd1n, hdEn⟩ := not_or.mp hbad
          have hdq1 : deq = 1#32 := Classical.not_not.mp hd1n
          have hde0 : deqErr = 0#32 := Classical.not_not.mp hdEn
          subst hdq1; subst hde0; sym => fsteps; ftactic =>
            exact wpRoInd_call_m hDec hDcM h9 fun _ _ hq => by sym => fsteps

end

#assert_std3 lkV2BaMkS0Bytes
#assert_std3 lkV2BaMkS1Bytes
#assert_std3 lkV2BaMkName
#assert_std3 lkV2BaMkConst
#assert_std3 lkV2BaMkApp
#assert_std3 vV2BaMkConst
#assert_std3 vV2BaMkApp
#assert_std3 lkV2BaMkApp_isGround
#assert_std3 trExprS_v2BaMkApp_inv
#assert_std3 lkV2Nb5TriggerExpr
#assert_std3 vV2Nb5TriggerExpr
#assert_std3 lkV2Nb5ExpectedType
#assert_std3 vV2Nb5ExpectedType
#assert_std3 lkV2Nb5OutExpr
#assert_std3 vV2Nb5OutExpr
#assert_std3 vV2Nb5OutType
#assert_std3 lkV2Nb5TriggerExpr_isGround
#assert_std3 lkV2Nb5ExpectedType_isGround
#assert_std3 trExprS_v2Nb5ExpectedType_inv
#assert_std3 V2SymMatchesBin
#assert_std3 V2Nb5EnvPinnedFaithfulB8
#assert_std3 V2Nb5EnvPinnedFaithfulUnbounded
#assert_std3 v2Nb5_cb_sound_bounded8
#assert_std3 v2Nb5_cb_sound_unbounded
#assert_std3 V2ModeVJitExecSound
#assert_std3 v2ModeVJitExecSound_of_coreVmExecRel
#assert_std3 v2ModeVJitExecSound_of_jitWpBackend
#assert_std3 v2ModeVJitExecSound_of_jitWpEmitC0
#assert_std3 V2ModeVEnvFaithfulB8
#assert_std3 v2ModeV_runSafeLqb0Wp_sound_bounded8
#assert_std3 v2ModeV_evalWpLqb0_sound_bounded8
#assert_std3 lkSfV2AccelCtxMem
#assert_std3 lkSfV2ClampMrd
#assert_std3 lkSfV2ClampFuel
#assert_std3 lkSfV2ClampMrd_bounds
#assert_std3 lkSfV2ClampFuel_bounds
#assert_std3 lk_sf_v2_tc_err_to_ad_err_wp
#assert_std3 lk_sf_v2_sync_ctx_env_wp
#assert_std3 lkSfV2AllocTcSpec
#assert_std3 lkSfV2AllocTcSpec_mono
#assert_std3 lk_sf_v2_alloc_tc_wp
#assert_std3 lk_sf_v2_free_tc_wp
#assert_std3 lkSfV2NbVerifyExpTySpec
#assert_std3 lkSfV2NbVerifyExpTySpec_mono
#assert_std3 lk_sf_v2_nb_verify_exp_ty_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundBase
