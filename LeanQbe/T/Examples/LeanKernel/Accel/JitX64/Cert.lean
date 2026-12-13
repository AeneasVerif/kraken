/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.ProofsRun
public import LeanQbe.T.Examples.LeanKernel.Accel.JitCommon.Cert
public import LeanQbe.T.Examples.LeanKernel.Accel.Cert
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Option J-A x86-64 Direct JIT Certificate & `SoundFuelInterp` Plug-In (`JitX64.Cert`)

Instantiates the arch-free `JitCommon.JitBackend` interface for Option J-A x86-64
(`jitX64Backend`), obtaining:
1. Total 3-way `Amd64.Native.byteSem` specification (`jitCompileMod_spec_fuel`,
   `jitCompileLqb0_spec_fuel`) on the purely structural domain `jitFuelDomTotal` (runtime fuel in
   `R9` -> `[R14+8]`, dirty-arena tail zeroing, zero `.outOfFuel` loophole).
2. Unconditional `status = 0` reflection (`jitCompileMod_returns_ok_reflect`) into `runSafeLqb0`,
   `Det.CallSpec`, and `Det.evalFuelFree`, plus fail-closed `jitCompileLqb0_malformed_never_ok`.
3. `jitX64FuelInterp : Det.SoundFuelInterp`, `jitX64Interp : Det.SoundInterp`, and
   `jitX64Interp_eq_evalFuelFree`.
4. Closed `JitX64Cert` bundle, witness `jitX64Cert`, and single-pass `#assert_std3` audit.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitX64

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon

/-! ## 1. `JitCommon.JitBackend` Instantiation (`jitX64Backend`) -/

public theorem jitCompileMod_arch_entry {p : FlatMod0} {img : CodeImage}
    (h : jitCompileMod p = .ok img) :
    img.arch = .x86_64 ∧ img.entries = [(jitEntrySym, 0)] := by
  unfold jitCompileMod at h
  dsimp only at h
  split at h
  · cases henc : encodeJitInstrs (lowerMod (sfiWrap p)) with
    | error e => rw [henc] at h; cases h
    | ok bs =>
      rw [henc] at h
      change Except.ok { arch := .x86_64, text := bs, entries := [(jitEntrySym, 0)] } = .ok img
        at h
      cases h
      exact ⟨rfl, rfl⟩
  · cases h

/-- Arch-parametric `JitCommon.JitBackend` instance for Option J-A direct x86-64 JIT. -/
@[expose] public def jitX64Backend : JitCommon.JitBackend where
  arch := .x86_64
  sem := byteSem
  fits m := totalX64Bytes m < jitMaxBytes
  compileMod := jitCompileMod
  compile_ok h :=
    let ⟨img, hcomp, _⟩ := jitCompileMod_ok _ h
    ⟨img, hcomp⟩
  compile_trap_ok := by decide
  compile_arch_entry := jitCompileMod_arch_entry
  spec_fuel_total := jitCompileMod_spec_fuel

public theorem jitX64Backend_compileLqb0_eq (prog : Nat) :
    jitX64Backend.compileLqb0 prog = jitCompileLqb0 prog := rfl

/-! ## 2. Direct `byteSem` Corollaries, Unconditional Reflection, & `SoundFuelInterp` -/

public theorem jitCompileLqb0_ok {prog : Nat} {p : FlatMod0}
    (hdec : decodeMod0 prog = some p)
    (hsize : totalX64Bytes (sfiWrap p) < jitMaxBytes) :
    ∃ img, jitCompileLqb0 prog = .ok img :=
  jitX64Backend.compileLqb0_ok_total prog fun p' h' => by
    have heq : p' = p := Option.some.inj (h'.symm.trans hdec)
    exact heq ▸ hsize

public theorem jitCompileLqb0_spec_fuel {prog : Nat} {p : FlatMod0}
    (inLen scrLen fuel : Nat) {img : CodeImage}
    (hdec : decodeMod0 prog = some p)
    (hcomp : jitCompileLqb0 prog = .ok img) :
    img.Spec byteSem (jitFuelDom p inLen scrLen fuel) jitEntrySym
      (jitAbi inLen (sfiWrap p).outLen scrLen (sfiWrap p).maxDepth fuel)
      (jitFuelPost p scrLen fuel) :=
  jitX64Backend.compileLqb0_spec_fuel_total inLen scrLen fuel hdec hcomp

public theorem jitCompileMod_returns_sound {p : FlatMod0} {inBs : List UInt8} {scrLen fuel : Nat}
    {img : CodeImage} {obs : NativeObs}
    (hcomp : jitCompileMod p = .ok img)
    (hdom : jitFuelDom p inBs.length scrLen fuel #[inBs] = true)
    (hret : img.Returns byteSem jitEntrySym
      (jitAbi inBs.length (sfiWrap p).outLen scrLen (sfiWrap p).maxDepth fuel) #[inBs] obs) :
    JitExecRel (sfiWrap p) inBs scrLen fuel obs :=
  jitX64Backend.returns_sound hcomp hdom hret

public theorem jitCompileMod_exists_returns {p : FlatMod0} {inBs : List UInt8} {scrLen fuel : Nat}
    {img : CodeImage}
    (hcomp : jitCompileMod p = .ok img)
    (hdom : jitFuelDom p inBs.length scrLen fuel #[inBs] = true) :
    ∃ obs,
      img.Returns byteSem jitEntrySym
        (jitAbi inBs.length (sfiWrap p).outLen scrLen (sfiWrap p).maxDepth fuel) #[inBs] obs ∧
      JitExecRel (sfiWrap p) inBs scrLen fuel obs :=
  jitX64Backend.exists_returns hcomp hdom

/-- Unconditional `status = 0` reflection for Option J-A x86-64 (Wave 1 P0-2): zero termination
hypothesis required! -/
public theorem jitCompileMod_returns_ok_reflect {prog : Nat} {p : FlatMod0} {inBs : List UInt8}
    {scrLen fuel : Nat} {img : CodeImage} {obs : NativeObs} {out : Nat × Nat}
    (hdec : decodeMod0 prog = some p)
    (hcomp : jitCompileLqb0 prog = .ok img)
    (hdom : jitFuelDom p inBs.length scrLen fuel #[inBs] = true)
    (hret : img.Returns byteSem jitEntrySym
      (jitAbi inBs.length (sfiWrap p).outLen scrLen (sfiWrap p).maxDepth fuel) #[inBs] obs)
    (hok : decodeJitOk inBs.length (sfiWrap p).outLen obs = some out) :
    runSafeMod0 p (encodeBytesU8 inBs) scrLen fuel = .ok out ∧
    runSafeLqb0 prog (encodeBytesU8 inBs) scrLen fuel = .ok out ∧
    CallSpec prog (encodeBytesU8 inBs) scrLen (Eq out) ∧
    (∀ h : ∃ e, (runSafeLqb0 prog (encodeBytesU8 inBs) scrLen (2 ^ e)).isOk,
      evalFuelFree prog (encodeBytesU8 inBs) scrLen h = out) :=
  jitX64Backend.returns_ok_reflect hdec hcomp hdom hret hok

public theorem jitCompileLqb0_malformed_never_ok {prog : Nat} {inBs : List UInt8}
    {scrLen fuel : Nat} {img : CodeImage} {obs : NativeObs}
    (hdec : decodeMod0 prog = none)
    (hcomp : jitCompileLqb0 prog = .ok img)
    (hdom : jitFuelDom trapMod0 inBs.length scrLen fuel #[inBs] = true)
    (hret : img.Returns byteSem jitEntrySym
      (jitAbi inBs.length (sfiWrap trapMod0).outLen scrLen (sfiWrap trapMod0).maxDepth fuel)
      #[inBs] obs) :
    decodeJitOk inBs.length (sfiWrap trapMod0).outLen obs = none :=
  jitX64Backend.malformed_never_ok hdec hcomp hdom hret

public theorem jitCompileMod_returns_ok_eq_evalFuelFree {prog : Nat} {p : FlatMod0}
    {inBs : List UInt8} {scrLen fuel : Nat} {img : CodeImage} {obs : NativeObs} {res : Nat × Nat}
    (hdec : decodeMod0 prog = some p)
    (hcomp : jitCompileMod p = .ok img)
    (hrun : runSafeMod0 p (encodeBytesU8 inBs) scrLen fuel = .ok res)
    (hdom : jitFuelDom p inBs.length scrLen (2 * fuel) #[inBs] = true)
    (hret : img.Returns byteSem jitEntrySym
      (jitAbi inBs.length (sfiWrap p).outLen scrLen (sfiWrap p).maxDepth (2 * fuel)) #[inBs] obs)
    (h : ∃ e, (runSafeLqb0 prog (encodeBytesU8 inBs) scrLen (2 ^ e)).isOk) :
    decodeJitOk inBs.length (sfiWrap p).outLen obs =
      some (evalFuelFree prog (encodeBytesU8 inBs) scrLen h) := by
  have hrel := jitCompileMod_returns_sound hcomp hdom hret
  have hwrap : runSafeMod0 (sfiWrap p) (encodeBytesU8 inBs) scrLen (2 * fuel) = .ok res :=
    sfiWrap_preserves_ok p (encodeBytesU8 inBs) scrLen fuel res hrun
  rcases res with ⟨rc, outBuf⟩
  obtain ⟨hsz, _, _, hmatch⟩ := hrel
  rw [hwrap] at hmatch
  obtain ⟨hst0, hrc, hout⟩ := hmatch
  have hspec : runSafeLqb0 prog (encodeBytesU8 inBs) scrLen fuel = .ok (rc, outBuf) := by
    unfold runSafeLqb0; rw [hdec]; exact hrun
  have heval : (rc, outBuf) = evalFuelFree prog (encodeBytesU8 inBs) scrLen h :=
    evalFuelFree_eq_soundOutcome h (fun _ hQ => runSafeLqb0_sound hQ hspec)
  unfold decodeJitOk
  simp only [hsz, hst0, beq_self_eq_true, Bool.and_self, ↓reduceIte, hrc, hout, heval]

/-- Supported domain of Option J-A x86-64 direct JIT as an `LK-S0` `SoundFuelInterp`. -/
@[expose] public def JitX64Dom (prog inBuf scrLen : Nat) : Prop :=
  jitX64Backend.Dom prog inBuf scrLen

/-- Fuel-indexed `LK-S0` `SoundFuelInterp` backed directly by `Amd64.Native.byteSem`. -/
@[expose] public noncomputable def jitX64FuelInterp : SoundFuelInterp :=
  jitX64Backend.toSoundFuelInterp

/-- Fuel-free `LK-S0` `SoundInterp` backed directly by `Amd64.Native.byteSem`. -/
@[expose] public noncomputable def jitX64Interp : SoundInterp :=
  jitX64Backend.toSoundInterp

public theorem jitX64Interp_eq_evalFuelFree
    (prog inBuf scrLen : Nat) (hsafe : CallSafe prog inBuf scrLen)
    (hdom : JitX64Dom prog inBuf scrLen) :
    evalFuelFree prog inBuf scrLen ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe) =
      jitX64Interp.run prog inBuf scrLen hsafe hdom :=
  jitX64Backend.interp_eq_evalFuelFree prog inBuf scrLen hsafe hdom

/-! ## 3. Closed `JitX64Cert` Bundle, Witness, & Single-Pass `<= std3` Axiom Audit -/

public structure JitX64Cert : Prop where
  compile_ok : ∀ {p : FlatMod0},
    totalX64Bytes (sfiWrap p) < jitMaxBytes → ∃ img, jitCompileMod p = .ok img
  compile_codeOk : ∀ {p : FlatMod0} {img : CodeImage},
    jitCompileMod p = .ok img → JitCodeOk (sfiWrap p) img
  compile_lqb0_ok : ∀ {prog : Nat} {p : FlatMod0},
    decodeMod0 prog = some p → totalX64Bytes (sfiWrap p) < jitMaxBytes →
    ∃ img, jitCompileLqb0 prog = .ok img
  spec_fuel : ∀ (p : FlatMod0) (inLen scrLen fuel : Nat) {img : CodeImage},
    jitCompileMod p = .ok img →
    img.Spec byteSem (jitFuelDom p inLen scrLen fuel) jitEntrySym
      (jitAbi inLen (sfiWrap p).outLen scrLen (sfiWrap p).maxDepth fuel)
      (jitFuelPost p scrLen fuel)
  returns_sound : ∀ {p : FlatMod0} {inBs : List UInt8} {scrLen fuel : Nat}
    {img : CodeImage} {obs : NativeObs},
    jitCompileMod p = .ok img →
    jitFuelDom p inBs.length scrLen fuel #[inBs] = true →
    img.Returns byteSem jitEntrySym
      (jitAbi inBs.length (sfiWrap p).outLen scrLen (sfiWrap p).maxDepth fuel) #[inBs] obs →
    JitExecRel (sfiWrap p) inBs scrLen fuel obs
  exists_returns : ∀ {p : FlatMod0} {inBs : List UInt8} {scrLen fuel : Nat} {img : CodeImage},
    jitCompileMod p = .ok img →
    jitFuelDom p inBs.length scrLen fuel #[inBs] = true →
    ∃ obs,
      img.Returns byteSem jitEntrySym
        (jitAbi inBs.length (sfiWrap p).outLen scrLen (sfiWrap p).maxDepth fuel) #[inBs] obs ∧
      JitExecRel (sfiWrap p) inBs scrLen fuel obs
  returns_ok_reflect : ∀ {prog : Nat} {p : FlatMod0} {inBs : List UInt8}
    {scrLen fuel : Nat} {img : CodeImage} {obs : NativeObs} {out : Nat × Nat},
    decodeMod0 prog = some p →
    jitCompileLqb0 prog = .ok img →
    jitFuelDom p inBs.length scrLen fuel #[inBs] = true →
    img.Returns byteSem jitEntrySym
      (jitAbi inBs.length (sfiWrap p).outLen scrLen (sfiWrap p).maxDepth fuel) #[inBs] obs →
    decodeJitOk inBs.length (sfiWrap p).outLen obs = some out →
    runSafeMod0 p (encodeBytesU8 inBs) scrLen fuel = .ok out ∧
    runSafeLqb0 prog (encodeBytesU8 inBs) scrLen fuel = .ok out ∧
    CallSpec prog (encodeBytesU8 inBs) scrLen (Eq out) ∧
    (∀ h : ∃ e, (runSafeLqb0 prog (encodeBytesU8 inBs) scrLen (2 ^ e)).isOk,
      evalFuelFree prog (encodeBytesU8 inBs) scrLen h = out)
  malformed_never_ok : ∀ {prog : Nat} {inBs : List UInt8} {scrLen fuel : Nat}
    {img : CodeImage} {obs : NativeObs},
    decodeMod0 prog = none →
    jitCompileLqb0 prog = .ok img →
    jitFuelDom trapMod0 inBs.length scrLen fuel #[inBs] = true →
    img.Returns byteSem jitEntrySym
      (jitAbi inBs.length (sfiWrap trapMod0).outLen scrLen (sfiWrap trapMod0).maxDepth fuel)
      #[inBs] obs →
    decodeJitOk inBs.length (sfiWrap trapMod0).outLen obs = none
  returns_ok_eq_evalFuelFree : ∀ {prog : Nat} {p : FlatMod0} {inBs : List UInt8}
    {scrLen fuel : Nat} {img : CodeImage} {obs : NativeObs} {res : Nat × Nat},
    decodeMod0 prog = some p →
    jitCompileMod p = .ok img →
    runSafeMod0 p (encodeBytesU8 inBs) scrLen fuel = .ok res →
    jitFuelDom p inBs.length scrLen (2 * fuel) #[inBs] = true →
    img.Returns byteSem jitEntrySym
      (jitAbi inBs.length (sfiWrap p).outLen scrLen (sfiWrap p).maxDepth (2 * fuel)) #[inBs] obs →
    ∀ (h : ∃ e, (runSafeLqb0 prog (encodeBytesU8 inBs) scrLen (2 ^ e)).isOk),
      decodeJitOk inBs.length (sfiWrap p).outLen obs =
        some (evalFuelFree prog (encodeBytesU8 inBs) scrLen h)
  interp_eq_evalFuelFree : ∀ (prog inBuf scrLen : Nat)
    (hsafe : CallSafe prog inBuf scrLen) (hdom : JitX64Dom prog inBuf scrLen),
    evalFuelFree prog inBuf scrLen ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe) =
      jitX64Interp.run prog inBuf scrLen hsafe hdom

public theorem jitX64Cert : JitX64Cert where
  compile_ok := jitX64Backend.compile_ok
  compile_codeOk := jitCompileMod_codeOk
  compile_lqb0_ok := jitCompileLqb0_ok
  spec_fuel := jitCompileMod_spec_fuel
  returns_sound := jitCompileMod_returns_sound
  exists_returns := jitCompileMod_exists_returns
  returns_ok_reflect := jitCompileMod_returns_ok_reflect
  malformed_never_ok := jitCompileLqb0_malformed_never_ok
  returns_ok_eq_evalFuelFree := jitCompileMod_returns_ok_eq_evalFuelFree
  interp_eq_evalFuelFree := jitX64Interp_eq_evalFuelFree

private theorem jitX64_std3_bundle : True := by
  let _ := @jitX64Backend
  let _ := @jitCompileMod_ok
  let _ := @jitCompileMod_codeOk
  let _ := @jitCompileLqb0_ok
  let _ := @jitCompileLqb0_spec_fuel
  let _ := @jitCompileMod_spec_fuel
  let _ := @jitCompileMod_returns_sound
  let _ := @jitCompileMod_exists_returns
  let _ := @jitCompileMod_returns_ok_reflect
  let _ := @jitCompileLqb0_malformed_never_ok
  let _ := @jitCompileMod_returns_ok_eq_evalFuelFree
  let _ := @jitX64FuelInterp
  let _ := @jitX64Interp
  let _ := @jitX64Interp_eq_evalFuelFree
  let _ := @jitX64Cert
  trivial

#assert_std3 jitX64_std3_bundle

end LeanQbe.T.Examples.LeanKernel.Accel.JitX64
