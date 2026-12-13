/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.ProofsRun
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWp.Cert
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Mode-V Zero-SFI x86-64 `Wp`-Driven JIT Certificate (`JitWpX64.Cert`)

Instantiates `JitWp.JitWpBackend` for zero-SFI, zero-fuel x86-64 (`jitWpX64Backend`), giving:
1. Direct `Amd64.Native.byteSem` `CodeImage.Spec` from `ModCallSpec` (`jitWpCompileMod_spec_wp`)
   with ZERO SFI checks, ZERO per-op fuel checks, and ZERO `< 2^63` fuel cap!
2. Direct `evalFuelFree` agreement (`jitWpX64_returns_eq_evalFuelFree`), `SoundInterp` plug-in
   (`jitWpX64Interp`), `jitWpX64Interp_eq_evalFuelFree`, and closed `JitWpX64Cert` verified
   `<= std3` via single-pass `#assert_std3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.Accel.JitX64

public theorem jitWpCompileMod_arch_entry {m : FlatMod0} {img : CodeImage}
    (h : jitWpCompileMod m = .ok img) :
    img.arch = .x86_64 ∧ img.entries = [(jitWpEntrySym, 0)] := by
  unfold jitWpCompileMod at h
  split at h
  · cases he : encodeJitInstrs (lowerWpMod m) with
    | error _ => rw [he] at h; cases h
    | ok bs => rw [he] at h; dsimp only [bind, Except.bind] at h; cases h; exact ⟨rfl, rfl⟩
  · cases h

/-- Mode-V zero-SFI, zero-fuel x86-64 `JitWpBackend` instance. -/
@[expose] public def jitWpX64Backend : JitWpBackend where
  arch := .x86_64
  sem := byteSem
  fits m := wpTotalX64Bytes m < wpMaxBytes
  compileMod := jitWpCompileMod
  compile_ok hh hf := let ⟨img, hc, _⟩ := jitWpCompileMod_ok hh hf; ⟨img, hc⟩
  compile_arch_entry := jitWpCompileMod_arch_entry
  spec_wp := jitWpCompileMod_spec_wp

@[expose] public def JitWpX64Dom (prog inBuf scrLen : Nat) : Prop :=
  jitWpX64Backend.Dom prog inBuf scrLen

@[expose] public noncomputable def jitWpX64Interp : SoundInterp :=
  jitWpX64Backend.toSoundInterp

public theorem jitWpX64_returns_eq_evalFuelFree
    {prog : Nat} {m : FlatMod0} {inBs : List UInt8} {scrLen : Nat}
    {img : CodeImage} {obs : NativeObs}
    (hdec : decodeMod0 prog = some m)
    (hcomp : jitWpCompileMod m = .ok img)
    (hsafe : CallSafe prog (JitCommon.encodeBytesU8 inBs) scrLen)
    (hret : img.Returns byteSem jitWpEntrySym
      (jitWpAbi inBs.length m.outLen scrLen m.maxDepth) #[inBs] obs) :
    decodeJitWpOk inBs.length m.outLen obs =
      evalFuelFree prog (JitCommon.encodeBytesU8 inBs) scrLen
        ((callSafe_iff_exists_pow2_ok prog (JitCommon.encodeBytesU8 inBs) scrLen).mp hsafe) :=
  jitWpX64Backend.returns_eq_evalFuelFree hdec hcomp hsafe hret

public theorem jitWpX64Interp_eq_evalFuelFree
    (prog inBuf scrLen : Nat) (hsafe : CallSafe prog inBuf scrLen)
    (hdom : JitWpX64Dom prog inBuf scrLen) :
    evalFuelFree prog inBuf scrLen ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe) =
      jitWpX64Interp.run prog inBuf scrLen hsafe hdom :=
  jitWpX64Backend.interp_eq_evalFuelFree prog inBuf scrLen hsafe hdom

public structure JitWpX64Cert : Prop where
  compile_ok : ∀ {m : FlatMod0}, headerOk m = true → wpTotalX64Bytes m < wpMaxBytes →
    ∃ img, jitWpCompileMod m = .ok img
  compile_codeOk : ∀ {m : FlatMod0} {img : CodeImage},
    jitWpCompileMod m = .ok img → headerOk m = true ∧ WpCodeOk m img
  spec_wp : ∀ {m : FlatMod0} {inBs : List UInt8} {scrLen : Nat} {Q : Nat × Nat → Prop}
    {img : CodeImage},
    jitWpCompileMod m = .ok img → ModCallSpec m (JitCommon.encodeBytesU8 inBs) scrLen Q →
    img.Spec byteSem (jitWpDom m inBs scrLen) jitWpEntrySym
      (jitWpAbi inBs.length m.outLen scrLen m.maxDepth)
      (fun _ obs => JitWpPost m inBs scrLen Q obs)
  returns_eq_evalFuelFree : ∀ {prog : Nat} {m : FlatMod0} {inBs : List UInt8} {scrLen : Nat}
    {img : CodeImage} {obs : NativeObs},
    decodeMod0 prog = some m → jitWpCompileMod m = .ok img →
    (hsafe : CallSafe prog (JitCommon.encodeBytesU8 inBs) scrLen) →
    img.Returns byteSem jitWpEntrySym
      (jitWpAbi inBs.length m.outLen scrLen m.maxDepth) #[inBs] obs →
    decodeJitWpOk inBs.length m.outLen obs =
      evalFuelFree prog (JitCommon.encodeBytesU8 inBs) scrLen
        ((callSafe_iff_exists_pow2_ok prog (JitCommon.encodeBytesU8 inBs) scrLen).mp hsafe)
  interp_eq_evalFuelFree : ∀ (prog inBuf scrLen : Nat)
    (hsafe : CallSafe prog inBuf scrLen) (hdom : JitWpX64Dom prog inBuf scrLen),
    evalFuelFree prog inBuf scrLen ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe) =
      jitWpX64Interp.run prog inBuf scrLen hsafe hdom

public theorem jitWpX64Cert : JitWpX64Cert where
  compile_ok := jitWpX64Backend.compile_ok
  compile_codeOk := jitWpCompileMod_codeOk
  spec_wp := jitWpCompileMod_spec_wp
  returns_eq_evalFuelFree := jitWpX64_returns_eq_evalFuelFree
  interp_eq_evalFuelFree := jitWpX64Interp_eq_evalFuelFree

private theorem jitWpX64_std3_bundle : True := by
  let _ := @jitWpX64Backend
  let _ := @jitWpCompileMod_ok
  let _ := @jitWpCompileMod_codeOk
  let _ := @jitWpCompileMod_spec_wp
  let _ := @jitWpX64_returns_eq_evalFuelFree
  let _ := @jitWpX64Interp
  let _ := @jitWpX64Interp_eq_evalFuelFree
  let _ := @jitWpX64Cert
  trivial

#assert_std3 jitWpX64_std3_bundle

end LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64
