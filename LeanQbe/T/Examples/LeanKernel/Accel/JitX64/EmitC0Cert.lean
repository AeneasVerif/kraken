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
# Closed SysV x86-64 Realization & Stage T2 Transitivity Certificate (`JitX64.EmitC0Cert`)

Packages the closed, host-free SysV x86-64 `Amd64.Native.byteSem` realization of the unified 6-arg
Stage T2 C0 byte-emitter `emitC0Unit` (`emitC0X64Real` / `emitC0X64Img`, 31 functions = 15 shared
strictly-linear `SfiWrapC0` + 16 x86-64 backend functions, zero `Arm64` imports, `<= std3`) and
connects it transitively with `JitX64.Cert` / `jitX64Backend`:
1. Generic `Realization sem emitC0Unit` Stage T2 lifting theorems (`emitC0_realized_sound`,
   `emitC0_realized_meta`, `emitC0_realized_complete`, `emitC0_realized_exists_returns`,
   `emitC0_realized_consistent`).
2. Native SysV x86-64 `emitC0X64Img` Stage T2 metadata soundness (`emitC0X64_meta_exec_sound`) and
   unconditional two-stage reflection (`emitC0X64_twoStage_reflect` via
   `jitX64Backend.emitC0_meta_returns_ok_reflect`) with ZERO `decodeMod0` or termination hypotheses.
3. Fail-closed `trapMod0` corollaries and closed `EmitC0Cert` bundle under single-pass
   `#assert_std3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.JitX64

public section

/-! ## 1. C0-Emitted Image Wrapper & Slice Helper -/

@[expose] public def emitC0CodeImage (bs : List UInt8) : CodeImage :=
  jitX64Backend.mkCodeImage bs

@[expose] public def emitC0EmittedBytes (obs : NativeObs) : List UInt8 :=
  obs.outs[0]!.take (decodeJitEmitMeta obs.outs[1]!).totalBytes

/-! ## 2. Generic `Realization sem emitC0Unit` Stage T2 Lifting Theorems -/

public theorem emitC0_realized_sound {sem : NativeSem} (R : Realization sem emitC0Unit)
    (hexp : "jit_x64_emit_lqb0" ∈ R.exports)
    {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs}
    (hlen : progBs.length < maxArenaLen) (hw4 : 4 ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hr : R.image.Returns sem "jit_x64_emit_lqb0" (emitC0ExecAbi outCap workWords) #[progBs] obs) :
    emitC0ExecPost outCap workWords #[progBs] obs :=
  CodeImage.post_of_returns (R.lift hexp (emitC0Exec_callSpec outCap workWords hw4))
    (emitC0ExecDom_of_len hlen hw4 hfit) hr

public theorem emitC0_realized_meta {sem : NativeSem} (R : Realization sem emitC0Unit)
    (hexp : "jit_x64_emit_lqb0" ∈ R.exports)
    {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs}
    (hlen : progBs.length < maxArenaLen) (hws : jitX64EmitWsWords progBs.length ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hr : R.image.Returns sem "jit_x64_emit_lqb0" (emitC0ExecAbi outCap workWords) #[progBs] obs) :
    JitEmitMetaRel progBs outCap obs.rc.toNat (decodeJitEmitMeta obs.outs[1]!) obs.outs[0]! := by
  have hw4 : 4 ≤ workWords :=
    Nat.le_trans (by decide : 4 ≤ 9) (Nat.le_trans (Nat.le_max_left _ _) hws)
  have hpost := emitC0_realized_sound R hexp hlen hw4 hfit hr
  have hrel := hpost.2.2.2
  unfold JitEmitWorkRel at hrel
  simpa [hws] using hrel

public theorem emitC0_realized_complete {sem : NativeSem} (R : Realization sem emitC0Unit)
    (hexp : "jit_x64_emit_lqb0" ∈ R.exports)
    {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs} {img : CodeImage}
    (hlen : progBs.length < maxArenaLen) (hws : jitX64EmitWsWords progBs.length ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hr : R.image.Returns sem "jit_x64_emit_lqb0" (emitC0ExecAbi outCap workWords) #[progBs] obs)
    (hc : JitX64.jitCompileLqb0 (encodeBytesU8 progBs) = .ok img)
    (hcap : img.text.size ≤ outCap) :
    obs.rc.toNat = emitStatusOk ∧
    (decodeJitEmitMeta obs.outs[1]!).totalBytes = img.text.size ∧
    obs.outs[0]!.take img.text.size = img.text.toList := by
  have hm := emitC0_realized_meta R hexp hlen hws hfit hr
  obtain ⟨_, _, _, hmatch⟩ := hm
  rw [hc] at hmatch
  obtain ⟨htot, hif⟩ := hmatch
  rw [ite_eq_left hcap] at hif
  exact ⟨hif.1, htot, hif.2⟩

public theorem emitC0_realized_exists_returns {sem : NativeSem} (R : Realization sem emitC0Unit)
    (hexp : "jit_x64_emit_lqb0" ∈ R.exports)
    {progBs : List UInt8} {outCap workWords : Nat}
    (hlen : progBs.length < maxArenaLen) (hw4 : 4 ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes) :
    ∃ obs : NativeObs,
      R.image.Returns sem "jit_x64_emit_lqb0" (emitC0ExecAbi outCap workWords) #[progBs] obs ∧
      (emitC0ExecProc outCap workWords hw4).Returns #[progBs] obs ∧
      emitC0ExecPost outCap workWords #[progBs] obs :=
  R.exists_returns (P := emitC0ExecProc outCap workWords hw4) hexp
    (emitC0ExecDom_of_len hlen hw4 hfit)

public theorem emitC0_realized_consistent {sem : NativeSem} (R : Realization sem emitC0Unit)
    (hexp : "jit_x64_emit_lqb0" ∈ R.exports)
    {progBs : List UInt8} {outCap workWords : Nat}
    (hlen : progBs.length < maxArenaLen) (hw4 : 4 ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes) :
    ¬ QbeCallSpec emitC0Unit "jit_x64_emit_lqb0" (emitC0ExecAbi outCap workWords)
        (emitC0ExecDom outCap workWords) (fun _ _ => False) := by
  intro hfalse
  obtain ⟨obs, hr, _⟩ := emitC0_realized_exists_returns R hexp hlen hw4 hfit
  exact CodeImage.post_of_returns (R.lift hexp hfalse)
    (emitC0ExecDom_of_len hlen hw4 hfit) hr

/-! ## 3. Closed SysV x86-64 `emitC0X64Real` & Stage T2 Two-Stage Reflection (`byteSem`) -/

public theorem emitC0X64_image_eq : emitC0X64Real.image = emitC0X64Img := rfl

public theorem emitC0X64_sound
    {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs}
    (hlen : progBs.length < maxArenaLen) (hw4 : 4 ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hr : emitC0X64Img.Returns Amd64.Native.byteSem "jit_x64_emit_lqb0"
      (emitC0ExecAbi outCap workWords) #[progBs] obs) :
    emitC0ExecPost outCap workWords #[progBs] obs :=
  emitC0_realized_sound emitC0X64Real List.mem_cons_self hlen hw4 hfit hr

public theorem emitC0X64_metaRel
    {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs}
    (hlen : progBs.length < maxArenaLen) (hws : jitX64EmitWsWords progBs.length ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hr : emitC0X64Img.Returns Amd64.Native.byteSem "jit_x64_emit_lqb0"
      (emitC0ExecAbi outCap workWords) #[progBs] obs) :
    JitEmitMetaRel progBs outCap obs.rc.toNat (decodeJitEmitMeta obs.outs[1]!) obs.outs[0]! :=
  emitC0_realized_meta emitC0X64Real List.mem_cons_self hlen hws hfit hr

public theorem emitC0X64_complete
    {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs} {img : CodeImage}
    (hlen : progBs.length < maxArenaLen) (hws : jitX64EmitWsWords progBs.length ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hr : emitC0X64Img.Returns Amd64.Native.byteSem "jit_x64_emit_lqb0"
      (emitC0ExecAbi outCap workWords) #[progBs] obs)
    (hc : JitX64.jitCompileLqb0 (encodeBytesU8 progBs) = .ok img)
    (hcap : img.text.size ≤ outCap) :
    obs.rc.toNat = emitStatusOk ∧
    (decodeJitEmitMeta obs.outs[1]!).totalBytes = img.text.size ∧
    obs.outs[0]!.take img.text.size = img.text.toList :=
  emitC0_realized_complete emitC0X64Real List.mem_cons_self hlen hws hfit hr hc hcap

public theorem emitC0X64_exists_returns
    {progBs : List UInt8} {outCap workWords : Nat}
    (hlen : progBs.length < maxArenaLen) (hw4 : 4 ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes) :
    ∃ obs : NativeObs,
      emitC0X64Img.Returns Amd64.Native.byteSem "jit_x64_emit_lqb0"
        (emitC0ExecAbi outCap workWords) #[progBs] obs ∧
      (emitC0ExecProc outCap workWords hw4).Returns #[progBs] obs ∧
      emitC0ExecPost outCap workWords #[progBs] obs :=
  emitC0_realized_exists_returns emitC0X64Real List.mem_cons_self hlen hw4 hfit

public theorem emitC0X64_consistent {outCap workWords : Nat} (hw4 : 4 ≤ workWords)
    (hfit : outCap + 8 * workWords ≤ maxNativeArenaBytes) :
    ¬ QbeCallSpec emitC0Unit "jit_x64_emit_lqb0" (emitC0ExecAbi outCap workWords)
        (emitC0ExecDom outCap workWords) (fun _ _ => False) :=
  emitC0_realized_consistent emitC0X64Real List.mem_cons_self (progBs := [])
    (by decide) hw4 (by simpa using hfit)

/-- **Two-Stage Stage-T2 Execution Soundness (`<= std3`):**
Whenever `emitC0X64Img` returns `rc = emitStatusOk` (`0`), the emitted slice
`emitC0CodeImage (emitC0EmittedBytes obs)` equals `JitX64.jitCompileLqb0` and satisfies total
3-way `Amd64.Native.byteSem` soundness directly under `(meta_.effOutLen, meta_.effMaxDepth)`. -/
public theorem emitC0X64_meta_exec_sound
    {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs}
    (hlen : progBs.length < maxArenaLen) (hws : jitX64EmitWsWords progBs.length ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hr : emitC0X64Img.Returns Amd64.Native.byteSem "jit_x64_emit_lqb0"
      (emitC0ExecAbi outCap workWords) #[progBs] obs)
    (hrc0 : obs.rc.toNat = emitStatusOk) :
    let meta_ := decodeJitEmitMeta obs.outs[1]!
    let jitImg := emitC0CodeImage (emitC0EmittedBytes obs)
    ∃ img,
      JitX64.jitCompileLqb0 (encodeBytesU8 progBs) = .ok img ∧
      meta_.totalBytes = img.text.size ∧
      jitImg = img ∧
      ∀ (inLen scrLen fuel : Nat),
        jitImg.Spec Amd64.Native.byteSem
          (jitFuelDomTotal
            (match decodeMod0 (encodeBytesU8 progBs) with | none => trapMod0 | some p => p)
            inLen scrLen fuel)
          JitX64.jitEntrySym
          (jitAbiFuel inLen meta_.effOutLen scrLen meta_.effMaxDepth fuel)
          (jitFuelPostTotal
            (match decodeMod0 (encodeBytesU8 progBs) with | none => trapMod0 | some p => p)
            scrLen fuel) :=
  jitX64Backend.emitC0_meta_exec_sound (emitC0X64_metaRel hlen hws hfit hr) hrc0

/-- **Unconditional Hypothesis-Free Stage T2 Reflection (`<= std3`):**
Without assuming `decodeMod0` or termination up front, if `emitC0X64Img` returns `rc = 0` and
executing the emitted bytes under `(meta_.effOutLen, meta_.effMaxDepth)` returns `status = 0`
with `out`, then `meta_.validHeader = true` and `runSafeLqb0`, `CallSpec`, and `evalFuelFree`
all unconditionally agree with `out`! -/
public theorem emitC0X64_twoStage_reflect
    {progBs inBs : List UInt8} {outCap workWords scrLen fuel : Nat}
    {emitObs jitObs : NativeObs} {out : Nat × Nat}
    (hlen : progBs.length < maxArenaLen) (hws : jitX64EmitWsWords progBs.length ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hEmit : emitC0X64Img.Returns Amd64.Native.byteSem "jit_x64_emit_lqb0"
      (emitC0ExecAbi outCap workWords) #[progBs] emitObs)
    (hrc0 : emitObs.rc.toNat = emitStatusOk)
    (hdom : jitFuelDomTotal
      (match decodeMod0 (encodeBytesU8 progBs) with | none => trapMod0 | some p => p)
      inBs.length scrLen fuel #[inBs] = true)
    (hJit :
      let meta_ := decodeJitEmitMeta emitObs.outs[1]!
      (emitC0CodeImage (emitC0EmittedBytes emitObs)).Returns Amd64.Native.byteSem
        JitX64.jitEntrySym
        (jitAbiFuel inBs.length meta_.effOutLen scrLen meta_.effMaxDepth fuel) #[inBs] jitObs)
    (hok : decodeJitOk inBs.length (decodeJitEmitMeta emitObs.outs[1]!).effOutLen jitObs =
      some out) :
    (decodeJitEmitMeta emitObs.outs[1]!).validHeader = true ∧
    runSafeLqb0 (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen fuel = .ok out ∧
    CallSpec (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen (Eq out) ∧
    (∀ h : ∃ e, (runSafeLqb0 (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen (2 ^ e)).isOk,
      evalFuelFree (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen h = out) :=
  jitX64Backend.emitC0_meta_returns_ok_reflect
    (emitC0X64_metaRel hlen hws hfit hEmit) hrc0 hdom hJit hok

/-- Fail-closed `trapMod0` corollary for undecodable wire bytes (`decodeMod0 = none`). -/
public theorem emitC0X64_decode_none_trapMod0
    {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs}
    (inLen scrLen fuel : Nat)
    (hlen : progBs.length < maxArenaLen) (hws : jitX64EmitWsWords progBs.length ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hr : emitC0X64Img.Returns Amd64.Native.byteSem "jit_x64_emit_lqb0"
      (emitC0ExecAbi outCap workWords) #[progBs] obs)
    (hrc0 : obs.rc.toNat = emitStatusOk)
    (hnone : decodeMod0 (encodeBytesU8 progBs) = none) :
    let meta_ := decodeJitEmitMeta obs.outs[1]!
    let jitImg := emitC0CodeImage (emitC0EmittedBytes obs)
    meta_.effOutLen = 0 ∧
    meta_.effMaxDepth = 0 ∧
    meta_.validHeader = false ∧
    JitX64.jitCompileLqb0 (encodeBytesU8 progBs) = .ok jitImg ∧
    JitX64.jitCompileMod trapMod0 = .ok jitImg ∧
    jitImg.Spec Amd64.Native.byteSem (jitFuelDomTotal trapMod0 inLen scrLen fuel)
      JitX64.jitEntrySym
      (jitAbiFuel inLen (sfiWrap trapMod0).outLen scrLen (sfiWrap trapMod0).maxDepth fuel)
      (jitFuelPostTotal trapMod0 scrLen fuel) := by
  have hmr := emitC0X64_metaRel hlen hws hfit hr
  obtain ⟨img, hcomp, _, himgEq, hspec⟩ := emitC0X64_meta_exec_sound hlen hws hfit hr hrc0
  have hout0 : (decodeJitEmitMeta obs.outs[1]!).effOutLen = 0 := by
    rw [hmr.1]; unfold emitMod; rw [hnone]; rfl
  have hdep0 : (decodeJitEmitMeta obs.outs[1]!).effMaxDepth = 0 := by
    rw [hmr.2.1]; unfold emitMod; rw [hnone]; rfl
  have hvalF : (decodeJitEmitMeta obs.outs[1]!).validHeader = false := by
    rw [hmr.2.2.1]; unfold wireHeaderOk; rw [hnone]
  have htrap : JitX64.jitCompileMod trapMod0 = .ok img := by
    simpa [JitX64.jitCompileLqb0, hnone] using hcomp
  dsimp only at himgEq hspec ⊢
  rw [himgEq]
  exact ⟨hout0, hdep0, hvalF, hcomp, htrap,
    JitX64.jitCompileMod_spec_fuel trapMod0 inLen scrLen fuel htrap⟩

/-- Fail-closed `trapMod0` corollary for rejected module headers (`headerOk p = false`). -/
public theorem emitC0X64_header_false_trapMod0
    {progBs : List UInt8} {p : FlatMod0} {outCap workWords : Nat} {obs : NativeObs}
    (inLen scrLen fuel : Nat)
    (hlen : progBs.length < maxArenaLen) (hws : jitX64EmitWsWords progBs.length ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hr : emitC0X64Img.Returns Amd64.Native.byteSem "jit_x64_emit_lqb0"
      (emitC0ExecAbi outCap workWords) #[progBs] obs)
    (hrc0 : obs.rc.toNat = emitStatusOk)
    (hdec : decodeMod0 (encodeBytesU8 progBs) = some p)
    (hhdr : headerOk p = false) :
    let meta_ := decodeJitEmitMeta obs.outs[1]!
    let jitImg := emitC0CodeImage (emitC0EmittedBytes obs)
    meta_.effOutLen = 0 ∧
    meta_.effMaxDepth = 0 ∧
    meta_.validHeader = false ∧
    JitX64.jitCompileLqb0 (encodeBytesU8 progBs) = .ok jitImg ∧
    JitX64.jitCompileMod trapMod0 = .ok jitImg ∧
    jitImg.Spec Amd64.Native.byteSem (jitFuelDomTotal trapMod0 inLen scrLen fuel)
      JitX64.jitEntrySym
      (jitAbiFuel inLen (sfiWrap trapMod0).outLen scrLen (sfiWrap trapMod0).maxDepth fuel)
      (jitFuelPostTotal trapMod0 scrLen fuel) := by
  have hmr := emitC0X64_metaRel hlen hws hfit hr
  obtain ⟨img, hcomp, _, himgEq, _⟩ := emitC0X64_meta_exec_sound hlen hws hfit hr hrc0
  have hwrap : sfiWrap p = trapMod0 := by
    unfold sfiWrap
    have hm : moduleOkBool p = false := by simp [moduleOkBool, hhdr]
    simp [hm, hhdr]
  have hout0 : (decodeJitEmitMeta obs.outs[1]!).effOutLen = 0 := by
    rw [hmr.1]; unfold emitMod; rw [hdec]; dsimp only; rw [hwrap]; rfl
  have hdep0 : (decodeJitEmitMeta obs.outs[1]!).effMaxDepth = 0 := by
    rw [hmr.2.1]; unfold emitMod; rw [hdec]; dsimp only; rw [hwrap]; rfl
  have hvalF : (decodeJitEmitMeta obs.outs[1]!).validHeader = false := by
    rw [hmr.2.2.1]; unfold wireHeaderOk; rw [hdec]; exact hhdr
  have htrap : JitX64.jitCompileMod trapMod0 = .ok img := by
    have htw : sfiWrap trapMod0 = trapMod0 := by decide
    unfold JitX64.jitCompileLqb0 at hcomp
    rw [hdec] at hcomp; dsimp only at hcomp
    unfold JitX64.jitCompileMod at hcomp ⊢
    rw [hwrap] at hcomp; rw [htw]; exact hcomp
  dsimp only at himgEq ⊢
  rw [himgEq]
  exact ⟨hout0, hdep0, hvalF, hcomp, htrap,
    JitX64.jitCompileMod_spec_fuel trapMod0 inLen scrLen fuel htrap⟩

/-! ## 4. Closed Top-Level Stage T2 Certificate & Single-Pass `#assert_std3` Guard -/

public structure EmitC0Cert : Prop where
  mod_ok : LeanQbe.T.ModuleOk emitC0Unit.env emitC0Unit.mod
  no_stack_alloc : ModuleNoStackAlloc emitC0Unit.mod
  call_spec : ∀ outCap workWords, 4 ≤ workWords →
    QbeCallSpec emitC0Unit "jit_x64_emit_lqb0" (emitC0ExecAbi outCap workWords)
      (emitC0ExecDom outCap workWords) (emitC0ExecPost outCap workWords)
  realized_sound : ∀ {sem : NativeSem} (R : Realization sem emitC0Unit),
    "jit_x64_emit_lqb0" ∈ R.exports →
    ∀ {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs},
      progBs.length < maxArenaLen → 4 ≤ workWords →
      progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes →
      R.image.Returns sem "jit_x64_emit_lqb0" (emitC0ExecAbi outCap workWords) #[progBs] obs →
      emitC0ExecPost outCap workWords #[progBs] obs
  realized_meta : ∀ {sem : NativeSem} (R : Realization sem emitC0Unit),
    "jit_x64_emit_lqb0" ∈ R.exports →
    ∀ {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs},
      progBs.length < maxArenaLen → jitX64EmitWsWords progBs.length ≤ workWords →
      progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes →
      R.image.Returns sem "jit_x64_emit_lqb0" (emitC0ExecAbi outCap workWords) #[progBs] obs →
      JitEmitMetaRel progBs outCap obs.rc.toNat (decodeJitEmitMeta obs.outs[1]!) obs.outs[0]!
  x64_twoStage_reflect :
    ∀ {progBs inBs : List UInt8} {outCap workWords scrLen fuel : Nat}
      {emitObs jitObs : NativeObs} {out : Nat × Nat},
      progBs.length < maxArenaLen → jitX64EmitWsWords progBs.length ≤ workWords →
      progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes →
      emitC0X64Img.Returns Amd64.Native.byteSem "jit_x64_emit_lqb0"
        (emitC0ExecAbi outCap workWords) #[progBs] emitObs →
      emitObs.rc.toNat = emitStatusOk →
      jitFuelDomTotal
        (match decodeMod0 (encodeBytesU8 progBs) with | none => trapMod0 | some p => p)
        inBs.length scrLen fuel #[inBs] = true →
      (let meta_ := decodeJitEmitMeta emitObs.outs[1]!
       (emitC0CodeImage (emitC0EmittedBytes emitObs)).Returns Amd64.Native.byteSem
         JitX64.jitEntrySym
         (jitAbiFuel inBs.length meta_.effOutLen scrLen meta_.effMaxDepth fuel)
         #[inBs] jitObs) →
      decodeJitOk inBs.length (decodeJitEmitMeta emitObs.outs[1]!).effOutLen jitObs = some out →
      (decodeJitEmitMeta emitObs.outs[1]!).validHeader = true ∧
      runSafeLqb0 (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen fuel = .ok out ∧
      CallSpec (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen (Eq out) ∧
      (∀ h : ∃ e, (runSafeLqb0 (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen (2 ^ e)).isOk,
        evalFuelFree (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen h = out)

public theorem emitC0Cert : EmitC0Cert where
  mod_ok := emitC0Mod_ok
  no_stack_alloc := emitC0Mod_noStackAlloc
  call_spec := emitC0Exec_callSpec
  realized_sound := fun R hexp => emitC0_realized_sound R hexp
  realized_meta := fun R hexp => emitC0_realized_meta R hexp
  x64_twoStage_reflect := emitC0X64_twoStage_reflect

/-- Single-pass `<= std3` audit bundle covering the staged cert, image, realization, and all
Stage T2 end-to-end theorems in one closure scan. -/
private theorem emitC0_std3_bundle : True :=
  let _ := @emitC0X64SegCert
  let _ := @emitC0X64Img
  let _ := @emitC0X64Real
  let _ := @emitC0CodeImage
  let _ := @emitC0EmittedBytes
  let _ := @emitC0_realized_sound
  let _ := @emitC0_realized_meta
  let _ := @emitC0_realized_complete
  let _ := @emitC0_realized_exists_returns
  let _ := @emitC0_realized_consistent
  let _ := @emitC0X64_image_eq
  let _ := @emitC0X64_sound
  let _ := @emitC0X64_metaRel
  let _ := @emitC0X64_complete
  let _ := @emitC0X64_exists_returns
  let _ := @emitC0X64_consistent
  let _ := @emitC0X64_meta_exec_sound
  let _ := @emitC0X64_twoStage_reflect
  let _ := @emitC0X64_decode_none_trapMod0
  let _ := @emitC0X64_header_false_trapMod0
  let _ := @runJitX64EmitQbe_sound
  let _ := @runJitX64EmitQbeBA_sound
  let _ := @emitC0Cert
  True.intro

#assert_std3 emitC0_std3_bundle

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0
