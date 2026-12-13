/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.ProofsRun
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWp.Cert
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Mode-V Zero-SFI AArch64 `Wp`-Driven JIT Certificate (`JitWpA64.Cert`)

Instantiates `JitWp.JitWpBackend` for zero-SFI, zero-fuel AArch64 (`jitWpA64Backend`), giving:
1. Direct `Arm64.Native.byteSem` `CodeImage.Spec` from `ModCallSpec` (`jitWpCompileMod_spec_wp`)
   with ZERO SFI checks, ZERO per-op fuel checks, and ZERO `< 2^63` fuel cap!
2. Direct `evalFuelFree` agreement (`jitWpCompileMod_returns_eq_evalFuelFree`), `SoundInterp`
   plug-in (`jitWpA64Interp`), `jitWpA64Interp_eq_evalFuelFree`, and closed `JitWpA64Cert`
   verified `<= std3` via single-pass `#assert_std3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.Accel.JitA64

public theorem jitWpCompileMod_arch_entry {m : FlatMod0} {img : CodeImage}
    (h : jitWpCompileMod m = .ok img) :
    img.arch = .aarch64 ∧ img.entries = [(jitWpEntrySym, 0)] := by
  unfold jitWpCompileMod at h
  split at h
  · cases he : encodeJitInstrs (lowerWpMod m) with
    | error _ => rw [he] at h; cases h
    | ok bs => rw [he] at h; dsimp only [bind, Except.bind] at h; cases h; exact ⟨rfl, rfl⟩
  · cases h

/-- Mode-V zero-SFI, zero-fuel AArch64 `JitWpBackend` instance. -/
@[expose] public def jitWpA64Backend : JitWpBackend where
  arch := .aarch64
  sem := byteSem
  fits m := wpTotalArmInstrs m < wpMaxInstrs
  compileMod := jitWpCompileMod
  compile_ok hh hf := let ⟨img, hc, _⟩ := jitWpCompileMod_ok hh hf; ⟨img, hc⟩
  compile_arch_entry := jitWpCompileMod_arch_entry
  spec_wp := jitWpCompileMod_spec_wp

@[expose] public def JitWpA64Dom (prog inBuf scrLen : Nat) : Prop :=
  jitWpA64Backend.Dom prog inBuf scrLen

@[expose] public noncomputable def jitWpA64Interp : SoundInterp :=
  jitWpA64Backend.toSoundInterp

public theorem jitWpA64_returns_eq_evalFuelFree
    {prog : Nat} {m : FlatMod0} {inBs : List UInt8} {scrLen : Nat}
    {img : CodeImage} {obs : NativeObs}
    (hdec : decodeMod0 prog = some m)
    (hcomp : jitWpCompileMod m = .ok img)
    (hsafe : CallSafe prog (encodeBytesU8 inBs) scrLen)
    (hret : img.Returns byteSem jitWpEntrySym
      (jitWpAbi inBs.length m.outLen scrLen m.maxDepth) #[inBs] obs) :
    decodeJitWpOk inBs.length m.outLen obs =
      evalFuelFree prog (encodeBytesU8 inBs) scrLen
        ((callSafe_iff_exists_pow2_ok prog (encodeBytesU8 inBs) scrLen).mp hsafe) :=
  jitWpA64Backend.returns_eq_evalFuelFree hdec hcomp hsafe hret

public theorem jitWpA64Interp_eq_evalFuelFree
    (prog inBuf scrLen : Nat) (hsafe : CallSafe prog inBuf scrLen)
    (hdom : JitWpA64Dom prog inBuf scrLen) :
    evalFuelFree prog inBuf scrLen ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe) =
      jitWpA64Interp.run prog inBuf scrLen hsafe hdom :=
  jitWpA64Backend.interp_eq_evalFuelFree prog inBuf scrLen hsafe hdom

public structure JitWpA64Cert : Prop where
  compile_ok : ∀ {m : FlatMod0}, headerOk m = true → wpTotalArmInstrs m < wpMaxInstrs →
    ∃ img, jitWpCompileMod m = .ok img
  compile_codeOk : ∀ {m : FlatMod0} {img : CodeImage},
    jitWpCompileMod m = .ok img → headerOk m = true ∧ WpCodeOk m img
  spec_wp : ∀ {m : FlatMod0} {inBs : List UInt8} {scrLen : Nat} {Q : Nat × Nat → Prop}
    {img : CodeImage},
    jitWpCompileMod m = .ok img → ModCallSpec m (encodeBytesU8 inBs) scrLen Q →
    img.Spec byteSem (jitWpDom m inBs scrLen) jitWpEntrySym
      (jitWpAbi inBs.length m.outLen scrLen m.maxDepth)
      (fun _ obs => JitWpPost m inBs scrLen Q obs)
  returns_eq_evalFuelFree : ∀ {prog : Nat} {m : FlatMod0} {inBs : List UInt8} {scrLen : Nat}
    {img : CodeImage} {obs : NativeObs},
    decodeMod0 prog = some m → jitWpCompileMod m = .ok img →
    (hsafe : CallSafe prog (encodeBytesU8 inBs) scrLen) →
    img.Returns byteSem jitWpEntrySym
      (jitWpAbi inBs.length m.outLen scrLen m.maxDepth) #[inBs] obs →
    decodeJitWpOk inBs.length m.outLen obs =
      evalFuelFree prog (encodeBytesU8 inBs) scrLen
        ((callSafe_iff_exists_pow2_ok prog (encodeBytesU8 inBs) scrLen).mp hsafe)
  interp_eq_evalFuelFree : ∀ (prog inBuf scrLen : Nat)
    (hsafe : CallSafe prog inBuf scrLen) (hdom : JitWpA64Dom prog inBuf scrLen),
    evalFuelFree prog inBuf scrLen ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe) =
      jitWpA64Interp.run prog inBuf scrLen hsafe hdom

public theorem jitWpA64Cert : JitWpA64Cert where
  compile_ok := jitWpA64Backend.compile_ok
  compile_codeOk := jitWpCompileMod_codeOk
  spec_wp := jitWpCompileMod_spec_wp
  returns_eq_evalFuelFree := jitWpA64_returns_eq_evalFuelFree
  interp_eq_evalFuelFree := jitWpA64Interp_eq_evalFuelFree

private theorem jitWpA64_std3_bundle : True := by
  let _ := @jitWpA64Backend
  let _ := @jitWpCompileMod_ok
  let _ := @jitWpCompileMod_codeOk
  let _ := @jitWpCompileMod_spec_wp
  let _ := @jitWpA64_returns_eq_evalFuelFree
  let _ := @jitWpA64Interp
  let _ := @jitWpA64Interp_eq_evalFuelFree
  let _ := @jitWpA64Cert
  trivial

#assert_std3 jitWpA64_std3_bundle

end LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64
