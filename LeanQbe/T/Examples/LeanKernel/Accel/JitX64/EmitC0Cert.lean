/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Native.Std3Guard
public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0Bridge
public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0X64Real
public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.Cert
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed SysV x86-64 Realization & End-to-End Transitivity Certificate (`JitX64.EmitC0Cert`)

Packages the closed, host-free SysV x86-64 `Amd64.Native.byteSem` realization of the C0 byte-emitter
`emitC0Unit` (`emitC0X64Real` / `emitC0X64Img`, zero `Arm64` imports, zero `Claims/*` diff,
`<= std3`) and connects it transitively with `JitX64.Cert`:
1. Generic `Realization` soundness, per-input totality, and non-vacuity (`consistent`).
2. Byte-exact SysV x86-64 `emitC0X64_compiled_jit_spec_fuel`: any `byteSem` run of the C0 emitter
   on encoded `LQB0` wire bytes emits a `CodeImage` equal to `JitX64.jitCompileLqb0` and therefore
   satisfies `Amd64.Native.byteSem` fuel-indexed soundness (`JitX64.jitCompileLqb0_spec_fuel`) and
   `evalFuelFree` refinement (`emitC0X64_compiled_jit_returns_ok_eq_evalFuelFree`).
3. Fail-closed `trapMod0` corollaries for undecodable wire streams (`decodeMod0 = none`) and
   rejected module headers (`headerOk p = false`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.JitX64

public section

/-! ## 1. C0-Emitted Image Wrapper & Shape Lemma -/

@[expose] public def emitC0CodeImage (bs : List UInt8) : CodeImage where
  arch := .x86_64
  text := ByteArray.mk ⟨bs⟩
  entries := [(JitX64.jitEntrySym, 0)]

@[expose] public def emitC0EmittedBytes (obs : NativeObs) : List UInt8 :=
  obs.outs[0]!.take (decodeU64LE obs.outs[1]!)

private theorem jitCompileMod_ok_shape {p : FlatMod0} {img : CodeImage}
    (h : JitX64.jitCompileMod p = .ok img) :
    img = emitC0CodeImage img.text.data.toList := by
  unfold JitX64.jitCompileMod at h
  dsimp only at h
  split at h
  · simp only [bind, Except.bind] at h
    cases h1 : JitX64.encodeJitInstrs (JitX64.lowerMod (sfiWrap p)) with
    | error e => rw [h1] at h; cases h
    | ok bs =>
      rw [h1] at h
      simp only [Except.ok.injEq] at h
      subst h
      cases bs with
      | mk data => rfl
  · cases h

private theorem jitCompileLqb0_ok_shape {prog : Nat} {img : CodeImage}
    (h : JitX64.jitCompileLqb0 prog = .ok img) :
    img = emitC0CodeImage img.text.data.toList := by
  unfold JitX64.jitCompileLqb0 at h
  cases hdec : decodeMod0 prog with
  | none =>
    rw [hdec] at h
    exact jitCompileMod_ok_shape h
  | some p =>
    rw [hdec] at h
    exact jitCompileMod_ok_shape h

/-! ## 2. Generic `Realization` Soundness, Totality, & Non-Vacuity -/

public theorem emitC0_realized_sound {sem : NativeSem} (R : Realization sem emitC0Unit)
    (hexp : "jit_x64_emit_lqb0" ∈ R.exports)
    {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs}
    (hw1 : 1 ≤ workWords)
    (hdom : emitC0ExecDom outCap workWords #[progBs] = true)
    (hr : R.image.Returns sem "jit_x64_emit_lqb0"
      (emitC0ExecAbi outCap workWords) #[progBs] obs) :
    obs.outs.size = 2 ∧
    EmitC0Rel progBs outCap workWords obs.rc obs.outs[0]! obs.outs[1]! := by
  have hp := NativeProc.post_of_returns
    (R.returns (P := emitC0ExecProc outCap workWords hw1) hexp hdom hr)
  simpa [emitC0ExecProc, emitC0ExecPost] using hp

public theorem emitC0_realized_ok_eq_jitCompileLqb0 {sem : NativeSem}
    (R : Realization sem emitC0Unit)
    (hexp : "jit_x64_emit_lqb0" ∈ R.exports)
    {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs}
    (hw1 : 1 ≤ workWords)
    (hdom : emitC0ExecDom outCap workWords #[progBs] = true)
    (hr : R.image.Returns sem "jit_x64_emit_lqb0"
      (emitC0ExecAbi outCap workWords) #[progBs] obs)
    (hrc : obs.rc = emitC0StatusOk)
    (hfit : match decodeMod0 (encodeBytesU8 progBs) with
      | some _ => progBs.length < maxArenaLen
      | none => True) :
    ∃ img : CodeImage,
      JitX64.jitCompileLqb0 (encodeBytesU8 progBs) = .ok img ∧
      img = emitC0CodeImage (emitC0EmittedBytes obs) ∧
      img.text.data.toList = specLowerModBytes (targetModOfBytes progBs) := by
  have hrel := (emitC0_realized_sound R hexp hw1 hdom hr).2
  rw [hrc] at hrel
  obtain ⟨img, hcomp, htxt, hspec⟩ := emitC0Rel_ok_eq_jitCompileLqb0 hw1 hrel hfit
  have hsh := jitCompileLqb0_ok_shape hcomp
  refine ⟨img, hcomp, ?_, hspec⟩
  unfold emitC0EmittedBytes
  rw [← htxt]
  exact hsh

public theorem emitC0_realized_exists_returns {sem : NativeSem}
    (R : Realization sem emitC0Unit)
    (hexp : "jit_x64_emit_lqb0" ∈ R.exports)
    {progBs : List UInt8} {outCap workWords : Nat}
    (hw1 : 1 ≤ workWords)
    (hfit : progBs.length + (outCap + 8 * workWords) ≤ maxNativeArenaBytes) :
    ∃ obs : NativeObs,
      R.image.Returns sem "jit_x64_emit_lqb0" (emitC0ExecAbi outCap workWords) #[progBs] obs ∧
      obs.outs.size = 2 ∧
      EmitC0Rel progBs outCap workWords obs.rc obs.outs[0]! obs.outs[1]! := by
  have hdom := emitC0ExecDom_of_len hw1 hfit
  obtain ⟨obs, hret, _, hpost⟩ :=
    R.exists_returns (P := emitC0ExecProc outCap workWords hw1) hexp hdom
  exact ⟨obs, hret, by simpa [emitC0ExecProc, emitC0ExecPost] using hpost⟩

public theorem emitC0_realized_consistent {sem : NativeSem}
    (R : Realization sem emitC0Unit)
    (hexp : "jit_x64_emit_lqb0" ∈ R.exports)
    {progBs : List UInt8} {outCap workWords : Nat}
    (hw1 : 1 ≤ workWords)
    (hfit : progBs.length + (outCap + 8 * workWords) ≤ maxNativeArenaBytes) :
    ¬ QbeCallSpec emitC0Unit "jit_x64_emit_lqb0" (emitC0ExecAbi outCap workWords)
        (emitC0ExecDom outCap workWords) (fun _ _ => False) :=
  R.consistent (P := emitC0ExecProc outCap workWords hw1) hexp
    (emitC0ExecDom_of_len hw1 hfit)

/-! ## 3. Closed SysV x86-64 `emitC0X64Real` & End-to-End Transitivity (`byteSem`) -/

public theorem emitC0X64_image_eq : emitC0X64Real.image = emitC0X64Img := rfl

public theorem emitC0X64_sound
    {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs}
    (hw1 : 1 ≤ workWords)
    (hdom : emitC0ExecDom outCap workWords #[progBs] = true)
    (hr : emitC0X64Img.Returns Amd64.Native.byteSem "jit_x64_emit_lqb0"
      (emitC0ExecAbi outCap workWords) #[progBs] obs) :
    obs.outs.size = 2 ∧
    EmitC0Rel progBs outCap workWords obs.rc obs.outs[0]! obs.outs[1]! :=
  emitC0_realized_sound emitC0X64Real List.mem_cons_self hw1 hdom hr

public theorem emitC0X64_exists_returns
    {progBs : List UInt8} {outCap workWords : Nat}
    (hw1 : 1 ≤ workWords)
    (hfit : progBs.length + (outCap + 8 * workWords) ≤ maxNativeArenaBytes) :
    ∃ obs : NativeObs,
      emitC0X64Img.Returns Amd64.Native.byteSem "jit_x64_emit_lqb0"
        (emitC0ExecAbi outCap workWords) #[progBs] obs ∧
      obs.outs.size = 2 ∧
      EmitC0Rel progBs outCap workWords obs.rc obs.outs[0]! obs.outs[1]! :=
  emitC0_realized_exists_returns emitC0X64Real List.mem_cons_self hw1 hfit

/-- **End-to-End Milestone 2d Transitivity (`<= std3`)**:
Whenever the realized x86-64 C0 emitter `emitC0X64Img` returns `emitC0StatusOk` on encoded `LQB0`
wire bytes `progBs` (`decodeMod0 = some p`), wrapping its C0-emitted slice directly as
`jitImg := emitC0CodeImage (emitC0EmittedBytes obs)` equals `JitX64.jitCompileLqb0` and inherits the
full closed SysV x86-64 `byteSem` fuel-indexed specification (`jitCompileLqb0_spec_fuel`). -/
public theorem emitC0X64_compiled_jit_spec_fuel
    {progBs : List UInt8} {p : FlatMod0} {outCap workWords : Nat} {obs : NativeObs}
    (inLen scrLen fuel : Nat)
    (hw1 : 1 ≤ workWords)
    (hdom : emitC0ExecDom outCap workWords #[progBs] = true)
    (hr : emitC0X64Img.Returns Amd64.Native.byteSem "jit_x64_emit_lqb0"
      (emitC0ExecAbi outCap workWords) #[progBs] obs)
    (hrc : obs.rc = emitC0StatusOk)
    (hdec : decodeMod0 (encodeBytesU8 progBs) = some p)
    (hmax : progBs.length < maxArenaLen) :
    let jitImg := emitC0CodeImage (emitC0EmittedBytes obs)
    JitX64.jitCompileLqb0 (encodeBytesU8 progBs) = .ok jitImg ∧
    jitImg.text.data.toList = specLowerModBytes (sfiWrap p) ∧
    jitImg.Spec Amd64.Native.byteSem (JitX64.jitFuelDom p inLen scrLen fuel)
      JitX64.jitEntrySym (JitX64.jitAbi inLen (sfiWrap p).outLen scrLen (sfiWrap p).maxDepth)
      (JitX64.jitFuelPost p scrLen fuel) := by
  have hfit : match decodeMod0 (encodeBytesU8 progBs) with
      | some _ => progBs.length < maxArenaLen
      | none => True := by
    rw [hdec]; exact hmax
  obtain ⟨img, hcomp, himg, hspec⟩ := emitC0_realized_ok_eq_jitCompileLqb0
    emitC0X64Real List.mem_cons_self hw1 hdom hr hrc hfit
  have hspec' : img.text.data.toList = specLowerModBytes (sfiWrap p) := by
    dsimp only [targetModOfBytes] at hspec; rw [hdec] at hspec; exact hspec
  subst himg
  exact ⟨hcomp, hspec', JitX64.jitCompileLqb0_spec_fuel inLen scrLen fuel hdec hcomp⟩

/-- **End-to-End `evalFuelFree` Refinement (`<= std3`)**:
Executing the C0-emitted machine bytes `emitC0CodeImage (emitC0EmittedBytes obs)` under SysV
x86-64 `Amd64.Native.byteSem` agrees bit-for-bit with pure `evalFuelFree` on every safe,
terminating `LQB0` input. -/
public theorem emitC0X64_compiled_jit_returns_ok_eq_evalFuelFree
    {progBs inBs : List UInt8} {p : FlatMod0} {outCap workWords scrLen fuel : Nat}
    {obs jitObs : NativeObs} {res : Nat × Nat}
    (hw1 : 1 ≤ workWords)
    (hdomEmit : emitC0ExecDom outCap workWords #[progBs] = true)
    (hrEmit : emitC0X64Img.Returns Amd64.Native.byteSem "jit_x64_emit_lqb0"
      (emitC0ExecAbi outCap workWords) #[progBs] obs)
    (hrc : obs.rc = emitC0StatusOk)
    (hdec : decodeMod0 (encodeBytesU8 progBs) = some p)
    (hmax : progBs.length < maxArenaLen)
    (hrun : runSafeMod0 p (encodeBytesU8 inBs) scrLen fuel = .ok res)
    (hdomJit : JitX64.jitFuelDom p inBs.length scrLen (2 * fuel) #[inBs] = true)
    (hrJit : (emitC0CodeImage (emitC0EmittedBytes obs)).Returns Amd64.Native.byteSem
      JitX64.jitEntrySym (JitX64.jitAbi inBs.length (sfiWrap p).outLen scrLen (sfiWrap p).maxDepth)
      #[inBs] jitObs)
    (hsafe : ∃ e, (runSafeLqb0 (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen (2 ^ e)).isOk) :
    JitX64.decodeJitOk inBs.length (sfiWrap p).outLen jitObs =
      some (evalFuelFree (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen hsafe) := by
  obtain ⟨hcompLqb, -, -⟩ :=
    emitC0X64_compiled_jit_spec_fuel inBs.length scrLen (2 * fuel)
      hw1 hdomEmit hrEmit hrc hdec hmax
  have hcompMod : JitX64.jitCompileMod p = .ok (emitC0CodeImage (emitC0EmittedBytes obs)) := by
    simpa [JitX64.jitCompileLqb0, hdec] using hcompLqb
  exact JitX64.jitCompileMod_returns_ok_eq_evalFuelFree hdec hcompMod hrun hdomJit hrJit hsafe

/-- Fail-closed `trapMod0` corollary for undecodable wire bytes (`decodeMod0 = none`): the C0
emitter produces exact `specLowerModBytes trapMod0` bytes whose image satisfies `jitCompileMod
trapMod0` `byteSem` soundness (every run traps cleanly with `status = 1`, `rc = 0`). -/
public theorem emitC0X64_decode_none_trapMod0
    {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs}
    (inLen scrLen fuel : Nat)
    (hw1 : 1 ≤ workWords)
    (hdom : emitC0ExecDom outCap workWords #[progBs] = true)
    (hr : emitC0X64Img.Returns Amd64.Native.byteSem "jit_x64_emit_lqb0"
      (emitC0ExecAbi outCap workWords) #[progBs] obs)
    (hrc : obs.rc = emitC0StatusOk)
    (hnone : decodeMod0 (encodeBytesU8 progBs) = none) :
    let jitImg := emitC0CodeImage (emitC0EmittedBytes obs)
    JitX64.jitCompileLqb0 (encodeBytesU8 progBs) = .ok jitImg ∧
    JitX64.jitCompileMod trapMod0 = .ok jitImg ∧
    jitImg.text.data.toList = specLowerModBytes trapMod0 ∧
    jitImg.Spec Amd64.Native.byteSem (JitX64.jitFuelDom trapMod0 inLen scrLen fuel)
      JitX64.jitEntrySym
      (JitX64.jitAbi inLen (sfiWrap trapMod0).outLen scrLen (sfiWrap trapMod0).maxDepth)
      (JitX64.jitFuelPost trapMod0 scrLen fuel) := by
  have hfit : match decodeMod0 (encodeBytesU8 progBs) with
      | some _ => progBs.length < maxArenaLen
      | none => True := by
    rw [hnone]; trivial
  obtain ⟨img, hcomp, himg, hspec⟩ := emitC0_realized_ok_eq_jitCompileLqb0
    emitC0X64Real List.mem_cons_self hw1 hdom hr hrc hfit
  have hspec' : img.text.data.toList = specLowerModBytes trapMod0 := by
    dsimp only [targetModOfBytes] at hspec; rw [hnone] at hspec; exact hspec
  have htrap : JitX64.jitCompileMod trapMod0 = .ok img := by
    simpa [JitX64.jitCompileLqb0, hnone] using hcomp
  subst himg
  exact ⟨hcomp, htrap, hspec', JitX64.jitCompileMod_spec_fuel trapMod0 inLen scrLen fuel htrap⟩

/-- Fail-closed `trapMod0` corollary for rejected module headers (`headerOk p = false`). -/
public theorem emitC0X64_header_false_trapMod0
    {progBs : List UInt8} {p : FlatMod0} {outCap workWords : Nat} {obs : NativeObs}
    (inLen scrLen fuel : Nat)
    (hw1 : 1 ≤ workWords)
    (hdom : emitC0ExecDom outCap workWords #[progBs] = true)
    (hr : emitC0X64Img.Returns Amd64.Native.byteSem "jit_x64_emit_lqb0"
      (emitC0ExecAbi outCap workWords) #[progBs] obs)
    (hrc : obs.rc = emitC0StatusOk)
    (hdec : decodeMod0 (encodeBytesU8 progBs) = some p)
    (hmax : progBs.length < maxArenaLen)
    (hhdr : headerOk p = false) :
    let jitImg := emitC0CodeImage (emitC0EmittedBytes obs)
    JitX64.jitCompileLqb0 (encodeBytesU8 progBs) = .ok jitImg ∧
    JitX64.jitCompileMod trapMod0 = .ok jitImg ∧
    jitImg.text.data.toList = specLowerModBytes trapMod0 ∧
    jitImg.Spec Amd64.Native.byteSem (JitX64.jitFuelDom trapMod0 inLen scrLen fuel)
      JitX64.jitEntrySym
      (JitX64.jitAbi inLen (sfiWrap trapMod0).outLen scrLen (sfiWrap trapMod0).maxDepth)
      (JitX64.jitFuelPost trapMod0 scrLen fuel) := by
  have hfit : match decodeMod0 (encodeBytesU8 progBs) with
      | some _ => progBs.length < maxArenaLen
      | none => True := by
    rw [hdec]; exact hmax
  obtain ⟨img, hcomp, himg, hspec⟩ := emitC0_realized_ok_eq_jitCompileLqb0
    emitC0X64Real List.mem_cons_self hw1 hdom hr hrc hfit
  have hwrap : sfiWrap p = trapMod0 := by
    unfold sfiWrap
    have hm : moduleOkBool p = false := by
      by_cases hmt : moduleOkBool p = true
      · unfold moduleOkBool at hmt
        have hhd := (Bool.and_eq_true _ _).mp hmt
        rw [hhdr] at hhd; cases hhd.1
      · cases hm' : moduleOkBool p <;> simp_all
    simp [hm, hhdr]
  have hspec' : img.text.data.toList = specLowerModBytes trapMod0 := by
    dsimp only [targetModOfBytes] at hspec
    rw [hdec] at hspec
    dsimp only at hspec
    rw [hwrap] at hspec
    exact hspec
  have htrap : JitX64.jitCompileMod trapMod0 = .ok img := by
    unfold JitX64.jitCompileLqb0 at hcomp
    rw [hdec] at hcomp
    dsimp only at hcomp
    unfold JitX64.jitCompileMod at hcomp ⊢
    rwa [hwrap] at hcomp
  subst himg
  exact ⟨hcomp, htrap, hspec', JitX64.jitCompileMod_spec_fuel trapMod0 inLen scrLen fuel htrap⟩

/-! ## 4. Closed Top-Level Milestone 2d Certificate & `#assert_std3` Guards -/

public structure EmitC0Cert : Prop where
  mod_ok : LeanQbe.T.ModuleOk emitC0Unit.env emitC0Unit.mod
  no_stack_alloc : ModuleNoStackAlloc emitC0Unit.mod
  call_spec : ∀ outCap workWords, 1 ≤ workWords →
    QbeCallSpec emitC0Unit "jit_x64_emit_lqb0" (emitC0ExecAbi outCap workWords)
      (emitC0ExecDom outCap workWords) (emitC0ExecPost outCap workWords)
  byte_eq_jit : ∀ {progBs : List UInt8} {outCap workWords : Nat}
      {outBs outLenWord : List UInt8},
    1 ≤ workWords →
    EmitC0Rel progBs outCap workWords emitC0StatusOk outBs outLenWord →
    (match decodeMod0 (encodeBytesU8 progBs) with
      | some _ => progBs.length < maxArenaLen
      | none => True) →
    ∃ img : CodeImage,
      JitX64.jitCompileLqb0 (encodeBytesU8 progBs) = .ok img ∧
      img.text.data.toList = outBs.take (decodeU64LE outLenWord) ∧
      img.text.data.toList = specLowerModBytes (targetModOfBytes progBs)
  realized_sound : ∀ {sem : NativeSem} (R : Realization sem emitC0Unit),
    "jit_x64_emit_lqb0" ∈ R.exports →
    ∀ {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs},
      1 ≤ workWords →
      emitC0ExecDom outCap workWords #[progBs] = true →
      R.image.Returns sem "jit_x64_emit_lqb0" (emitC0ExecAbi outCap workWords) #[progBs] obs →
      obs.outs.size = 2 ∧ EmitC0Rel progBs outCap workWords obs.rc obs.outs[0]! obs.outs[1]!
  x64_compiled_jit_spec_fuel : ∀ {progBs : List UInt8} {p : FlatMod0}
      {outCap workWords : Nat} {obs : NativeObs} (inLen scrLen fuel : Nat),
    1 ≤ workWords →
    emitC0ExecDom outCap workWords #[progBs] = true →
    emitC0X64Img.Returns Amd64.Native.byteSem "jit_x64_emit_lqb0"
      (emitC0ExecAbi outCap workWords) #[progBs] obs →
    obs.rc = emitC0StatusOk →
    decodeMod0 (encodeBytesU8 progBs) = some p →
    progBs.length < maxArenaLen →
    let jitImg := emitC0CodeImage (emitC0EmittedBytes obs)
    JitX64.jitCompileLqb0 (encodeBytesU8 progBs) = .ok jitImg ∧
    jitImg.text.data.toList = specLowerModBytes (sfiWrap p) ∧
    jitImg.Spec Amd64.Native.byteSem (JitX64.jitFuelDom p inLen scrLen fuel)
      JitX64.jitEntrySym (JitX64.jitAbi inLen (sfiWrap p).outLen scrLen (sfiWrap p).maxDepth)
      (JitX64.jitFuelPost p scrLen fuel)
  x64_decode_none_trapMod0 : ∀ {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs}
      (inLen scrLen fuel : Nat),
    1 ≤ workWords →
    emitC0ExecDom outCap workWords #[progBs] = true →
    emitC0X64Img.Returns Amd64.Native.byteSem "jit_x64_emit_lqb0"
      (emitC0ExecAbi outCap workWords) #[progBs] obs →
    obs.rc = emitC0StatusOk →
    decodeMod0 (encodeBytesU8 progBs) = none →
    let jitImg := emitC0CodeImage (emitC0EmittedBytes obs)
    JitX64.jitCompileLqb0 (encodeBytesU8 progBs) = .ok jitImg ∧
    JitX64.jitCompileMod trapMod0 = .ok jitImg ∧
    jitImg.text.data.toList = specLowerModBytes trapMod0 ∧
    jitImg.Spec Amd64.Native.byteSem (JitX64.jitFuelDom trapMod0 inLen scrLen fuel)
      JitX64.jitEntrySym
      (JitX64.jitAbi inLen (sfiWrap trapMod0).outLen scrLen (sfiWrap trapMod0).maxDepth)
      (JitX64.jitFuelPost trapMod0 scrLen fuel)

public theorem emitC0Cert : EmitC0Cert where
  mod_ok := emitC0Mod_ok
  no_stack_alloc := emitC0Mod_noStackAlloc
  call_spec := emitC0Exec_callSpec
  byte_eq_jit := fun hw1 hrel hfit => emitC0Rel_ok_eq_jitCompileLqb0 hw1 hrel hfit
  realized_sound := fun R hexp => emitC0_realized_sound R hexp
  x64_compiled_jit_spec_fuel := emitC0X64_compiled_jit_spec_fuel
  x64_decode_none_trapMod0 := emitC0X64_decode_none_trapMod0

/-- Single-pass `<= std3` audit bundle covering the staged cert, image, realization, and all
end-to-end transitivity theorems in one closure scan. -/
private theorem emitC0_std3_bundle : True :=
  let _ := @emitC0X64SegCert
  let _ := @emitC0X64Img
  let _ := @emitC0X64Real
  let _ := @emitC0CodeImage
  let _ := @emitC0EmittedBytes
  let _ := @emitC0_realized_sound
  let _ := @emitC0_realized_ok_eq_jitCompileLqb0
  let _ := @emitC0_realized_exists_returns
  let _ := @emitC0_realized_consistent
  let _ := @emitC0X64_image_eq
  let _ := @emitC0X64_sound
  let _ := @emitC0X64_exists_returns
  let _ := @emitC0X64_compiled_jit_spec_fuel
  let _ := @emitC0X64_compiled_jit_returns_ok_eq_evalFuelFree
  let _ := @emitC0X64_decode_none_trapMod0
  let _ := @emitC0X64_header_false_trapMod0
  let _ := @emitC0Cert
  True.intro

#assert_std3 emitC0_std3_bundle

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0
