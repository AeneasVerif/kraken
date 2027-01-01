/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Amd64.Native.Qbe3WpByteSem
import LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelSound
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# SysV x86-64 Real `Amd64.Native.byteSem` Instantiation of `Qbe3WpKernelSound`
  (`LkQbe3WpKernelSoundX64Test`)

Strictly x86-64-isolated leaf test (`0` Arm64 / `Kraken.AArch64` imports, `0` `public import`,
`<= std3`, `0` `sorry`, `#assert_std3` + `checkAllowedAxioms`):
1. Compile-time arch-isolation guard (`checkEnvNoArmOrVll`).
2. Instantiates `Qbe3NativeBackend` directly from REAL `Amd64.Native.evalQbe3Wp_conservative_x64`
   (292 verbatim Intel XED blocks `Amd64.Native.byteSem`, verified assembler
   `assembleX64CodeImage`, `LinkedCert x64Target` with `cert.bound fn ≤ maxNativeStack` at
   canonical fixed virtual address `qbe3BaseAddr = 0x1000000000`)!
3. End-to-end bounded (`Sort 0..8`, `0` extra hyps beyond `std3`) & unbounded (`OmegaInaccessible`)
   `evalQbe3Wp` kernel-reduction soundness + `LkQbe3WhnfTopSpec` over real `Amd64.Native.byteSem`!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.LkQbe3WpKernelSoundX64Test

open Kraken.X64
open LeanQbe.T
open LeanQbe.T.Asm
open LeanQbe.T.Native
open LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Amd64
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelSound

/-! ## 1. Compile-Time Arch-Isolation Guard (`0` Arm64 / Vll Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from checkEnvNoArmOrVll "LkQbe3WpKernelSoundX64Test"
end

/-! ## 2. Real `Amd64.Native.byteSem` `Qbe3NativeBackend` at `qbe3BaseAddr = 0x1000000000` -/

/-- Concrete SysV x86-64 `Amd64.Native.byteSem` (`ByteSteps`, 292 XED blocks) execution witness at
canonical `qbe3BaseAddr = 0x1000000000` with `cert.bound fn ≤ maxNativeStack`. -/
private def X64Qbe3ByteSemRun (mod : Module) (fn : Sym) (b0 b1 b2 : ByteArray)
    (obs : Qbe3Out) : Prop :=
  ∃ (nX maxBound : Nat)
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound)
    (_ : cert.bound fn ≤ maxNativeStack)
    (rc : RelaxChoices) (globals : List String) (img : CodeImage)
    (_ : assembleX64CodeImage rc globals cert.code = .ok img)
    (_ : noBareRelLabelProg cert.code = true)
    (_ : (Int64.ofNat qbe3BaseAddr).toUInt64.toNat + img.text.size < 2 ^ 64)
    (off : Nat) (_ : img.entry? fn = some off)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (_ : Qbe3ConformingCall x64Machine img (Int64.ofNat qbe3BaseAddr)
      b0 b1 b2 s ra (cert.bound fn) R)
    (st' : MachineState),
    ByteSteps img (Int64.ofNat qbe3BaseAddr)
      ⟨s, Int64.ofNat qbe3BaseAddr + Int64.ofNat off⟩ st' ∧
    st'.pc = ra ∧
    Qbe3StateMatchesOut x64Machine b0 b1 b2 st' obs

/-- Live x86-64 `Qbe3NativeBackend` backed by REAL `Amd64.Native.evalQbe3Wp_conservative_x64`! -/
private def x64Qbe3ByteSemBackend : Qbe3NativeBackend where
  Runs := X64Qbe3ByteSemRun
  runs_eq_eval := fun hwp w => by
    rcases w with ⟨_, _, cert, _, rc, globals, img, hbuild, hnoRel, hfit, off, hent,
      s, ra, R, hconf, st', hsteps, hpc, hobs⟩
    exact (evalQbe3Wp_conservative_x64 cert hbuild hnoRel hfit hent hwp hconf hsteps hpc hobs).symm

/-! ## 3. End-to-End x86-64 `evalQbe3Wp` Kernel Soundness & `LkQbe3WhnfTopSpec` -/

/-- **x86-64 Bounded (`Sort 0..8`, `0` extra hyps) Kernel-Reduction Soundness:** -/
private theorem x64_evalQbe3Wp_kernel_sound_bounded8
    {ns : Qbe3KernelNames} {C : Qbe3SyntaxCodec} {hasExternOrImpl : LkName → Prop}
    {lkenv : LkEnv} {bud : VBudget} {env : SpecVEnv}
    (hwf : WFStd3B (fun k => k ≤ 8) bud env)
    (hpin : LkEnvPinnedForQbe3 ns C (lkTrSpecGateB8 bud env lkenv) lkenv)
    (hfaith : VEnvFaithfulQbe3.{10} (fun k => k ≤ 8) ns C bud env)
    {mod : Module} {fn : Sym} {b0 b1 b2 : ByteArray} {h : LkExpr} {out : Qbe3Out}
    (hmodClean : LkQbe3ModStd3Clean hasExternOrImpl lkenv C mod)
    (hgate : lkQbe3ProofGateB8 bud env lkenv true h
      (lkMkQbe3WpSingletonType ns C mod fn b0 b1 b2))
    (hrun : X64Qbe3ByteSemRun mod fn b0 b1 b2 out) :
    ∃ (hwpSem : Qbe3WpSingleton mod fn b0 b1 b2) (h' : VExpr),
      out = evalQbe3Wp mod fn b0 b1 b2 hwpSem ∧
      TrExprS env lkenv [] .empty h h' ∧
      (∀ U v, IsDefEqB (fun k => k ≤ 8) bud env U v []
        (vMkEvalQbe3WpApp ns C mod fn b0 b1 b2 h') (C.vOut out) C.vOutType) ∧
      (∀ M : ConstInterp boundedHierarchy8,
        EnvModel boundedHierarchy8 bud env M →
        boundedHierarchy8.sEq
          (evalExpr boundedHierarchy8 M (fun _ => 0) [] C.vOutType)
          (evalExpr boundedHierarchy8 M (fun _ => 0) [] (vMkEvalQbe3WpApp ns C mod fn b0 b1 b2 h'))
          (evalExpr boundedHierarchy8 M (fun _ => 0) [] (C.vOut out))) ∧
      LkDefEqRel lkenv (lkMkEvalQbe3WpApp ns C mod fn b0 b1 b2 h) (C.lkOut out) :=
  evalQbe3Wp_kernel_sound_bounded8 hwf hpin hfaith x64Qbe3ByteSemBackend hmodClean hgate hrun

/-- **x86-64 Unbounded (`OmegaInaccessible`) Kernel-Reduction Soundness via `TcCheckRule`:** -/
private theorem x64_evalQbe3Wp_kernel_sound_unbounded.{u} (H : OmegaInaccessible.{u})
    {ns : Qbe3KernelNames} {C : Qbe3SyntaxCodec} {hasExternOrImpl : LkName → Prop}
    {lkenv : LkEnv} {env : SpecVEnv}
    (htrEnv : TrEnv' lkenv env) (hwf : WFStd3StdHooks env)
    (hpin : LkEnvPinnedForQbe3 ns C (lkTrSpecGate env lkenv) lkenv)
    (hfaith : VEnvFaithfulQbe3.{u} (fun _ => True) ns C VBudget.top env)
    {mod : Module} {fn : Sym} {b0 b1 b2 : ByteArray} {h : LkExpr} {out : Qbe3Out}
    (hmodClean : LkQbe3ModStd3Clean hasExternOrImpl lkenv C mod)
    (hchk : TcCheckRule env lkenv [] .empty h (lkMkQbe3WpSingletonType ns C mod fn b0 b1 b2))
    (hstd3 : LkExprClosedStd3 lkenv h)
    (hrun : X64Qbe3ByteSemRun mod fn b0 b1 b2 out) :
    ∃ (hwpSem : Qbe3WpSingleton mod fn b0 b1 b2) (h' : VExpr),
      out = evalQbe3Wp mod fn b0 b1 b2 hwpSem ∧
      TrExprS env lkenv [] .empty h h' ∧
      (∀ U Γ, env.IsDefEq U Γ
        (vMkEvalQbe3WpApp ns C mod fn b0 b1 b2 h') (C.vOut out) C.vOutType) ∧
      (∀ M : ConstInterp H,
        EnvModel H VBudget.top env M →
        H.sEq
          (evalExpr H M (fun _ => 0) [] C.vOutType)
          (evalExpr H M (fun _ => 0) [] (vMkEvalQbe3WpApp ns C mod fn b0 b1 b2 h'))
          (evalExpr H M (fun _ => 0) [] (C.vOut out))) ∧
      LkDefEqRel lkenv (lkMkEvalQbe3WpApp ns C mod fn b0 b1 b2 h) (C.lkOut out) :=
  evalQbe3Wp_kernel_sound_unbounded H htrEnv hwf hpin hfaith x64Qbe3ByteSemBackend
    hmodClean hchk hstd3 hrun

/-- **x86-64 Top-Spec Instantiation (Bounded & Unbounded) on REAL `Amd64.Native.byteSem`:** -/
private theorem x64_lkVerifiedQbe3Kernel_topSpec.{u} (ns : Qbe3KernelNames) (C : Qbe3SyntaxCodec)
    (hasExternOrImpl : LkName → Prop) :
    (∀ (budOf : LkEnv → VBudget) (envOf : LkEnv → SpecVEnv),
      (∀ lkenv,
        LkEnvPinnedForQbe3 ns C (lkQbe3ProofGateB8 (budOf lkenv) (envOf lkenv) lkenv true) lkenv →
        WFStd3B (fun k => k ≤ 8) (budOf lkenv) (envOf lkenv)) →
      (∀ lkenv,
        LkEnvPinnedForQbe3 ns C (lkQbe3ProofGateB8 (budOf lkenv) (envOf lkenv) lkenv true) lkenv →
        VEnvFaithfulQbe3.{10} (fun k => k ≤ 8) ns C (budOf lkenv) (envOf lkenv)) →
      LkQbe3WhnfTopSpec
        (lkVerifiedQbe3Kernel ns C hasExternOrImpl
          (fun lkenv => lkQbe3ProofGateB8 (budOf lkenv) (envOf lkenv) lkenv)
          x64Qbe3ByteSemBackend)) ∧
    (∀ (_ : OmegaInaccessible.{u}) (envOf : LkEnv → SpecVEnv),
      (∀ lkenv,
        LkEnvPinnedForQbe3 ns C (lkQbe3ProofGate (envOf lkenv) lkenv true) lkenv →
        WFStd3StdHooks (envOf lkenv)) →
      (∀ lkenv,
        LkEnvPinnedForQbe3 ns C (lkQbe3ProofGate (envOf lkenv) lkenv true) lkenv →
        VEnvFaithfulQbe3.{u} (fun _ => True) ns C VBudget.top (envOf lkenv)) →
      LkQbe3WhnfTopSpec
        (lkVerifiedQbe3Kernel ns C hasExternOrImpl
          (fun lkenv => lkQbe3ProofGate (envOf lkenv) lkenv)
          x64Qbe3ByteSemBackend)) :=
  ⟨fun budOf envOf hwf hfaith =>
     lkVerifiedQbe3Kernel_topSpec_bounded8 ns C hasExternOrImpl budOf envOf hwf hfaith
       x64Qbe3ByteSemBackend,
   fun H envOf hwf hfaith =>
     lkVerifiedQbe3Kernel_topSpec_unbounded H ns C hasExternOrImpl envOf hwf hfaith
       x64Qbe3ByteSemBackend⟩

/-! ## 4. `#assert_std3` & `checkAllowedAxioms` Audit -/

#assert_std3 x64Qbe3ByteSemBackend
#assert_std3 x64_evalQbe3Wp_kernel_sound_bounded8
#assert_std3 x64_evalQbe3Wp_kernel_sound_unbounded
#assert_std3 x64_lkVerifiedQbe3Kernel_topSpec

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show MetaM Unit from checkAllowedAxioms
  [ ``x64Qbe3ByteSemBackend
  , ``x64_evalQbe3Wp_kernel_sound_bounded8
  , ``x64_evalQbe3Wp_kernel_sound_unbounded
  , ``x64_lkVerifiedQbe3Kernel_topSpec ]
end

end LeanQbeTest.T.LkQbe3WpKernelSoundX64Test
