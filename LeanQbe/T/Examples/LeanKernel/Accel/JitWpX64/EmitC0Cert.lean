/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Native.Std3Guard
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.EmitC0Bridge
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.EmitC0X64Real
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.Cert
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed SysV x86-64 Realization & Stage-T2 Certificate (`JitWpX64.EmitC0Cert`)

Packages the closed, host-free SysV x86-64 `Amd64.Native.byteSem` realization of the Mode-V
zero-SFI, zero-fuel C0 emitter `jitWpX64EmitUnit` (`jitWpX64EmitX64Real` / `jitWpX64EmitX64Img`,
`0` `Arm64` imports, `0` `SfiWrapC0` imports, `<= std3`):
1. Arch-parametric `Realization sem jitWpX64EmitUnit` lifting theorems
   (`jitWpX64Emit_realized_sound`, `jitWpX64Emit_realized_meta`,
   `jitWpX64Emit_realized_complete`, `jitWpX64Emit_realized_exists_returns`,
   `jitWpX64Emit_realized_consistent`).
2. Specialized SysV x86-64 `Amd64.Native.byteSem` certificates (`jitWpX64EmitX64_sound`,
   `jitWpX64EmitX64_meta`, `jitWpX64EmitX64_complete`, `jitWpX64EmitX64_exists_returns`,
   `jitWpX64EmitX64_consistent`).
3. Closed two-stage native-to-native Mode-V x86-64 composition
   (`jitWpX64Emit_realized_wp_compiled_returns_eq_evalFuelFree`,
   `emitC0X64_wp_compiled_returns_eq_evalFuelFree`, `emitC0X64_wp_two_stage_exists`):
   running the realized x86-64 Mode-V C0 emitter on `progBs` and then running the emitted
   zero-SFI x86-64 machine bytes under `Amd64.Native.byteSem` on any `CallSafe` `(inBs, scrLen)`
   returns `evalFuelFree` bit-for-bit!
4. Computable machine-free `FlatInterp` runners (`runJitWpX64EmitQbe`, `runJitWpX64EmitQbeBA`)
   with soundness theorems.
5. Closed `JitWpX64EmitCert` bundle, witness `jitWpX64EmitCert`, and single-pass `#assert_std3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp

public section

/-! ## 1. C0-Emitted Image Wrapper & Shape Helpers -/

/-- Wrap C0-emitted Mode-V x86-64 machine bytes directly as a `CodeImage`. -/
@[expose] public def jitWpX64EmitCodeImage (bs : List UInt8) : CodeImage where
  arch := .x86_64
  text := ByteArray.mk ⟨bs⟩
  entries := [(jitWpEntrySym, 0)]

/-- Extract the emitted machine-code byte slice using `meta.totalBytes` from `outs[1]!`. -/
@[expose] public def jitWpX64EmitEmittedBytes (obs : NativeObs) : List UInt8 :=
  obs.outs[0]!.take (decodeWpEmitMeta obs.outs[1]!).totalBytes

/-! ## 2. Arch-Parametric `Realization sem jitWpX64EmitUnit` Lifting Theorems -/

public theorem jitWpX64Emit_realized_sound {sem : NativeSem}
    (R : Realization sem jitWpX64EmitUnit) (hexp : "jitwpx64_emit" ∈ R.exports)
    {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs}
    (hw4 : 4 ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hret : R.image.Returns sem "jitwpx64_emit" (jitWpX64EmitAbi outCap workWords) #[progBs] obs) :
    jitWpX64EmitPost outCap workWords #[progBs] obs :=
  CodeImage.post_of_returns (R.lift hexp (jitWpX64Emit_callSpec outCap workWords hw4))
    (jitWpX64EmitDom_of_fit hw4 hfit) hret

/-- Stage-T2 `JitWp.JitWpEmitMetaRelOf jitWpCompileMod` contract under ANY `Realization`:
whenever `requiredWpWorkWords progBs.length ≤ workWords`, `work_ptr[0..3]` and `out_ptr` satisfy
`JitWpEmitMetaRel` (`0 = OK`, `1 = CODE_TOO_LARGE`, `2 = OUT_TOO_SMALL`, `4 = INVALID_MOD`). -/
public theorem jitWpX64Emit_realized_meta {sem : NativeSem}
    (R : Realization sem jitWpX64EmitUnit) (hexp : "jitwpx64_emit" ∈ R.exports)
    {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs}
    (hws : requiredWpWorkWords progBs.length ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hret : R.image.Returns sem "jitwpx64_emit" (jitWpX64EmitAbi outCap workWords) #[progBs] obs) :
    JitWpEmitMetaRel progBs outCap obs.rc.toNat (decodeWpEmitMeta obs.outs[1]!) obs.outs[0]! := by
  have hw4 : 4 ≤ workWords := Nat.le_trans (Nat.le_max_left _ _) hws
  have hpost := jitWpX64Emit_realized_sound R hexp hw4 hfit hret
  have hrel := hpost.2.2.2
  unfold JitWpEmitWorkRel at hrel
  simpa [hws] using hrel

/-- Completeness under ANY `Realization`: when `requiredWpWorkWords ≤ workWords`,
`decodeMod0 (encodeBytesU8 progBs) = some m`, `jitWpCompileMod m = .ok img`, and
`img.text.size ≤ outCap`, every native run returns `rc = 0` (`OK`),
`meta = ⟨img.text.size, m.outLen, m.maxDepth, true⟩`, and exact `img.text.toList` bytes. -/
public theorem jitWpX64Emit_realized_complete {sem : NativeSem}
    (R : Realization sem jitWpX64EmitUnit) (hexp : "jitwpx64_emit" ∈ R.exports)
    {progBs : List UInt8} {m : FlatMod0} {outCap workWords : Nat}
    {obs : NativeObs} {img : CodeImage}
    (hws : requiredWpWorkWords progBs.length ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hret : R.image.Returns sem "jitwpx64_emit" (jitWpX64EmitAbi outCap workWords) #[progBs] obs)
    (hdec : decodeMod0 (JitCommon.encodeBytesU8 progBs) = some m)
    (hc : jitWpCompileMod m = .ok img)
    (hcap : img.text.size ≤ outCap) :
    obs.rc.toNat = emitStatusOk ∧
    decodeWpEmitMeta obs.outs[1]! = ⟨img.text.size, m.outLen, m.maxDepth, true⟩ ∧
    obs.outs[0]!.take img.text.size = img.text.toList := by
  have hhdr : headerOk m = true := (jitWpCompileMod_ok_text_eq hc).1
  have hm := jitWpX64Emit_realized_meta R hexp hws hfit hret
  unfold JitWpEmitMetaRel JitWpEmitMetaRelOf at hm
  rw [hdec] at hm
  simp only [hhdr, ↓reduceIte, hc] at hm
  obtain ⟨hout, hdep, hval, htot, hif⟩ := hm
  simp only [hcap, ↓reduceIte] at hif
  refine ⟨hif.1, ?_, hif.2⟩
  cases hmeta : decodeWpEmitMeta obs.outs[1]!
  rw [hmeta] at hout hdep hval htot
  dsimp only at hout hdep hval htot
  rw [htot, hout, hdep, hval]

public theorem jitWpX64Emit_realized_exists_returns {sem : NativeSem}
    (R : Realization sem jitWpX64EmitUnit) (hexp : "jitwpx64_emit" ∈ R.exports)
    {progBs : List UInt8} {outCap workWords : Nat}
    (hw4 : 4 ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes) :
    ∃ obs,
      R.image.Returns sem "jitwpx64_emit" (jitWpX64EmitAbi outCap workWords) #[progBs] obs ∧
      (jitWpX64EmitProc outCap workWords hw4).Returns #[progBs] obs ∧
      jitWpX64EmitPost outCap workWords #[progBs] obs :=
  R.exists_returns (P := jitWpX64EmitProc outCap workWords hw4) hexp
    (jitWpX64EmitDom_of_fit hw4 hfit)

public theorem jitWpX64Emit_realized_consistent {sem : NativeSem}
    (R : Realization sem jitWpX64EmitUnit) (hexp : "jitwpx64_emit" ∈ R.exports)
    {progBs : List UInt8} {outCap workWords : Nat}
    (hw4 : 4 ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes) :
    ¬ QbeCallSpec jitWpX64EmitUnit "jitwpx64_emit" (jitWpX64EmitAbi outCap workWords)
        (jitWpX64EmitDom outCap workWords) (fun _ _ => False) :=
  R.consistent (P := jitWpX64EmitProc outCap workWords hw4) hexp
    (jitWpX64EmitDom_of_fit hw4 hfit)

/-! ## 3. Closed SysV x86-64 `jitWpX64EmitX64Real` Specializations (`byteSem`) -/

public theorem jitWpX64EmitX64_image_eq : jitWpX64EmitX64Real.image = jitWpX64EmitX64Img := rfl

public theorem jitWpX64EmitX64_sound
    {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs}
    (hw4 : 4 ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hret : jitWpX64EmitX64Img.Returns Amd64.Native.byteSem "jitwpx64_emit"
      (jitWpX64EmitAbi outCap workWords) #[progBs] obs) :
    jitWpX64EmitPost outCap workWords #[progBs] obs :=
  jitWpX64Emit_realized_sound jitWpX64EmitX64Real List.mem_cons_self hw4 hfit hret

public theorem jitWpX64EmitX64_meta
    {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs}
    (hws : requiredWpWorkWords progBs.length ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hret : jitWpX64EmitX64Img.Returns Amd64.Native.byteSem "jitwpx64_emit"
      (jitWpX64EmitAbi outCap workWords) #[progBs] obs) :
    JitWpEmitMetaRel progBs outCap obs.rc.toNat (decodeWpEmitMeta obs.outs[1]!) obs.outs[0]! :=
  jitWpX64Emit_realized_meta jitWpX64EmitX64Real List.mem_cons_self hws hfit hret

public theorem jitWpX64EmitX64_complete
    {progBs : List UInt8} {m : FlatMod0} {outCap workWords : Nat}
    {obs : NativeObs} {img : CodeImage}
    (hws : requiredWpWorkWords progBs.length ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hret : jitWpX64EmitX64Img.Returns Amd64.Native.byteSem "jitwpx64_emit"
      (jitWpX64EmitAbi outCap workWords) #[progBs] obs)
    (hdec : decodeMod0 (JitCommon.encodeBytesU8 progBs) = some m)
    (hc : jitWpCompileMod m = .ok img)
    (hcap : img.text.size ≤ outCap) :
    obs.rc.toNat = emitStatusOk ∧
    decodeWpEmitMeta obs.outs[1]! = ⟨img.text.size, m.outLen, m.maxDepth, true⟩ ∧
    obs.outs[0]!.take img.text.size = img.text.toList :=
  jitWpX64Emit_realized_complete jitWpX64EmitX64Real List.mem_cons_self hws hfit hret hdec hc hcap

public theorem jitWpX64EmitX64_exists_returns
    {progBs : List UInt8} {outCap workWords : Nat}
    (hw4 : 4 ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes) :
    ∃ obs,
      jitWpX64EmitX64Img.Returns Amd64.Native.byteSem "jitwpx64_emit"
        (jitWpX64EmitAbi outCap workWords) #[progBs] obs ∧
      (jitWpX64EmitProc outCap workWords hw4).Returns #[progBs] obs ∧
      jitWpX64EmitPost outCap workWords #[progBs] obs :=
  jitWpX64Emit_realized_exists_returns jitWpX64EmitX64Real List.mem_cons_self hw4 hfit

public theorem jitWpX64EmitX64_consistent
    {progBs : List UInt8} {outCap workWords : Nat}
    (hw4 : 4 ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes) :
    ¬ QbeCallSpec jitWpX64EmitUnit "jitwpx64_emit" (jitWpX64EmitAbi outCap workWords)
        (jitWpX64EmitDom outCap workWords) (fun _ _ => False) :=
  jitWpX64Emit_realized_consistent jitWpX64EmitX64Real List.mem_cons_self hw4 hfit

/-! ## 4. Closed Two-Stage Mode-V Native-to-Native `evalFuelFree` Composition -/

/-- **Arch-Parametric Realized Two-Stage Mode-V Composition (`<= std3`, zero SFI, zero fuel)**:
whenever ANY realized C0 emitter `R : Realization sem jitWpX64EmitUnit` returns `emitStatusOk` on
`progBs` and `CallSafe` holds on `(inBs, scrLen)`, running the C0-emitted zero-SFI x86-64 machine
bytes under `Amd64.Native.byteSem` at `(meta_.effOutLen, meta_.effMaxDepth)` agrees bit-for-bit
with `evalFuelFree`! -/
public theorem jitWpX64Emit_realized_wp_compiled_returns_eq_evalFuelFree
    {sem : NativeSem} (R : Realization sem jitWpX64EmitUnit) (hexp : "jitwpx64_emit" ∈ R.exports)
    {progBs inBs : List UInt8} {outCap workWords scrLen : Nat}
    {emitObs jitObs : NativeObs}
    (hws : requiredWpWorkWords progBs.length ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hEmit : R.image.Returns sem "jitwpx64_emit"
      (jitWpX64EmitAbi outCap workWords) #[progBs] emitObs)
    (hrc : emitObs.rc.toNat = emitStatusOk)
    (hsafe : CallSafe (JitCommon.encodeBytesU8 progBs) (JitCommon.encodeBytesU8 inBs) scrLen)
    (hJit : (jitWpX64EmitCodeImage (jitWpX64EmitEmittedBytes emitObs)).Returns
      Amd64.Native.byteSem jitWpEntrySym
      (jitWpAbi inBs.length (decodeWpEmitMeta emitObs.outs[1]!).effOutLen scrLen
        (decodeWpEmitMeta emitObs.outs[1]!).effMaxDepth)
      #[inBs] jitObs) :
    decodeJitWpOk inBs.length (decodeWpEmitMeta emitObs.outs[1]!).effOutLen jitObs =
      evalFuelFree (JitCommon.encodeBytesU8 progBs) (JitCommon.encodeBytesU8 inBs) scrLen
        ((callSafe_iff_exists_pow2_ok _ _ _).mp hsafe) := by
  have hrel := jitWpX64Emit_realized_meta R hexp hws hfit hEmit
  exact jitWpX64Backend.emitC0_wp_returns_eq_evalFuelFree hrel hrc hsafe hJit

/-- **Closed SysV x86-64 Native-to-Native Two-Stage Mode-V Theorem (`<= std3`)**:
running the realized SysV x86-64 C0 emitter `jitWpX64EmitX64Img` under `Amd64.Native.byteSem` on
`progBs` and then running its C0-emitted zero-SFI x86-64 machine bytes directly under
`Amd64.Native.byteSem` on any `CallSafe` `(inBs, scrLen)` returns `evalFuelFree` bit-for-bit! -/
public theorem emitC0X64_wp_compiled_returns_eq_evalFuelFree
    {progBs inBs : List UInt8} {outCap workWords scrLen : Nat}
    {emitObs jitObs : NativeObs}
    (hws : requiredWpWorkWords progBs.length ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hEmit : jitWpX64EmitX64Img.Returns Amd64.Native.byteSem "jitwpx64_emit"
      (jitWpX64EmitAbi outCap workWords) #[progBs] emitObs)
    (hrc : emitObs.rc.toNat = emitStatusOk)
    (hsafe : CallSafe (JitCommon.encodeBytesU8 progBs) (JitCommon.encodeBytesU8 inBs) scrLen)
    (hJit : (jitWpX64EmitCodeImage (jitWpX64EmitEmittedBytes emitObs)).Returns
      Amd64.Native.byteSem jitWpEntrySym
      (jitWpAbi inBs.length (decodeWpEmitMeta emitObs.outs[1]!).effOutLen scrLen
        (decodeWpEmitMeta emitObs.outs[1]!).effMaxDepth)
      #[inBs] jitObs) :
    decodeJitWpOk inBs.length (decodeWpEmitMeta emitObs.outs[1]!).effOutLen jitObs =
      evalFuelFree (JitCommon.encodeBytesU8 progBs) (JitCommon.encodeBytesU8 inBs) scrLen
        ((callSafe_iff_exists_pow2_ok _ _ _).mp hsafe) :=
  jitWpX64Emit_realized_wp_compiled_returns_eq_evalFuelFree jitWpX64EmitX64Real
    List.mem_cons_self hws hfit hEmit hrc hsafe hJit

/-- **Closed End-to-End Two-Stage Totality & Soundness Witness (`<= std3`)**:
for any `CallSafe` module `m` fitting within `outCap` and `wpMaxBytes`, there EXIST BOTH a
Stage-1 `Amd64.Native.byteSem` run `emitObs` of `jitWpX64EmitX64Img` (`rc = 0`) AND a Stage-2
`Amd64.Native.byteSem` run `jitObs` of the C0-emitted zero-SFI x86-64 bytes whose decoded output
agrees bit-for-bit with `evalFuelFree`! -/
public theorem emitC0X64_wp_two_stage_exists
    {progBs inBs : List UInt8} {m : FlatMod0} {outCap workWords scrLen : Nat}
    (hdec : decodeMod0 (JitCommon.encodeBytesU8 progBs) = some m)
    (hsafe : CallSafe (JitCommon.encodeBytesU8 progBs) (JitCommon.encodeBytesU8 inBs) scrLen)
    (hfits : wpTotalX64Bytes m < wpMaxBytes)
    (hcap : wpTotalX64Bytes m ≤ outCap)
    (hws : requiredWpWorkWords progBs.length ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes) :
    ∃ emitObs jitObs : NativeObs,
      jitWpX64EmitX64Img.Returns Amd64.Native.byteSem "jitwpx64_emit"
        (jitWpX64EmitAbi outCap workWords) #[progBs] emitObs ∧
      emitObs.rc.toNat = emitStatusOk ∧
      (jitWpX64EmitCodeImage (jitWpX64EmitEmittedBytes emitObs)).Returns
        Amd64.Native.byteSem jitWpEntrySym
        (jitWpAbi inBs.length (decodeWpEmitMeta emitObs.outs[1]!).effOutLen scrLen
          (decodeWpEmitMeta emitObs.outs[1]!).effMaxDepth)
        #[inBs] jitObs ∧
      decodeJitWpOk inBs.length (decodeWpEmitMeta emitObs.outs[1]!).effOutLen jitObs =
        evalFuelFree (JitCommon.encodeBytesU8 progBs) (JitCommon.encodeBytesU8 inBs) scrLen
          ((callSafe_iff_exists_pow2_ok _ _ _).mp hsafe) := by
  have hw4 : 4 ≤ workWords := Nat.le_trans (Nat.le_max_left _ _) hws
  obtain ⟨m', hdec', hmod⟩ := hsafe
  have hmEq : m' = m := Option.some.inj (hdec'.symm.trans hdec)
  subst hmEq
  have hhdr : headerOk m' = true := (jitWpDom_of_modCallSpec hmod).1
  obtain ⟨img, hcomp⟩ := jitWpX64Backend.compile_ok hhdr hfits
  have hsz : img.text.size = wpTotalX64Bytes m' := (jitWpCompileMod_ok_text_eq hcomp).2.2.2
  obtain ⟨emitObs, hEmit, -, -⟩ := jitWpX64EmitX64_exists_returns hw4 hfit
  obtain ⟨hrc, hmeta, htake⟩ :=
    jitWpX64EmitX64_complete hws hfit hEmit hdec hcomp (hsz ▸ hcap)
  have hImgEq : jitWpX64EmitCodeImage (jitWpX64EmitEmittedBytes emitObs) = img := by
    unfold jitWpX64EmitEmittedBytes
    rw [hmeta]; dsimp only; rw [htake]
    exact (jitWpX64Backend.compileMod_shape hcomp).symm
  obtain ⟨jitObs, hJit0, -⟩ := jitWpX64Backend.exists_returns hcomp hmod
  have hJit : (jitWpX64EmitCodeImage (jitWpX64EmitEmittedBytes emitObs)).Returns
      Amd64.Native.byteSem jitWpEntrySym
      (jitWpAbi inBs.length (decodeWpEmitMeta emitObs.outs[1]!).effOutLen scrLen
        (decodeWpEmitMeta emitObs.outs[1]!).effMaxDepth)
      #[inBs] jitObs := by
    rw [hImgEq, hmeta]; exact hJit0
  exact ⟨emitObs, jitObs, hEmit, hrc, hJit,
    emitC0X64_wp_compiled_returns_eq_evalFuelFree hws hfit hEmit hrc ⟨m', hdec, hmod⟩ hJit⟩

/-! ## 5. Computable Machine-Free QBE Execution (`runJitWpX64EmitQbe`) -/

@[expose] public def runJitWpX64EmitQbe (progBs : List UInt8)
    (outCap workWords qbeFuel : Nat) : InterpCallResult :=
  interpFlatCall jitWpX64EmitFlatMod "jitwpx64_emit"
    (jitWpX64EmitAbi outCap workWords) #[progBs] qbeFuel

@[expose] public def runJitWpX64EmitQbeBA (progBs : List UInt8)
    (outCap workWords qbeFuel : Nat) : InterpCallResult :=
  (interpFlatCallBA jitWpX64EmitFlatMod "jitwpx64_emit"
    (jitWpX64EmitAbi outCap workWords) (inputsToByteArrays #[progBs]) qbeFuel).toCallResult

public theorem runJitWpX64EmitQbe_sound {progBs : List UInt8}
    {outCap workWords qbeFuel : Nat} {obs : NativeObs}
    (hw4 : 4 ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hrun : runJitWpX64EmitQbe progBs outCap workWords qbeFuel = .ok obs) :
    jitWpX64EmitPost outCap workWords #[progBs] obs := by
  have hret := interpFlatCall_returns (P := jitWpX64EmitProc outCap workWords hw4)
    jitWpX64EmitMod_externs (jitWpX64EmitDom_of_fit hw4 hfit) hrun
    (FlatModule.ofModule_refines jitWpX64EmitUnit.mod)
  exact NativeProc.post_of_returns hret

public theorem runJitWpX64EmitQbeBA_sound {progBs : List UInt8}
    {outCap workWords qbeFuel : Nat} {obs : NativeObs}
    (hw4 : 4 ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hrun : runJitWpX64EmitQbeBA progBs outCap workWords qbeFuel = .ok obs) :
    jitWpX64EmitPost outCap workWords #[progBs] obs := by
  unfold runJitWpX64EmitQbeBA at hrun
  rw [interpFlatCallBA_eq_interpFlatCall] at hrun
  exact runJitWpX64EmitQbe_sound hw4 hfit hrun

/-! ## 6. Closed `JitWpX64EmitCert` Bundle & Single-Pass `#assert_std3` Audit -/

public structure JitWpX64EmitCert : Prop where
  mod_ok : LeanQbe.T.ModuleOk jitWpX64EmitEnv jitWpX64Emit_module
  no_stack_alloc : ModuleNoStackAlloc jitWpX64EmitUnit.mod
  call_spec : ∀ outCap workWords, 4 ≤ workWords →
    QbeCallSpec jitWpX64EmitUnit "jitwpx64_emit" (jitWpX64EmitAbi outCap workWords)
      (jitWpX64EmitDom outCap workWords) (jitWpX64EmitPost outCap workWords)
  byte_eq_lower : ∀ {m : FlatMod0} {img : CodeImage},
    jitWpCompileMod m = .ok img →
    headerOk m = true ∧ wpTotalX64Bytes m < wpMaxBytes ∧
    img.text.toList = wpSpecLowerModBytes m ∧ img.text.size = wpTotalX64Bytes m
  x64_sound : ∀ {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs},
    4 ≤ workWords →
    progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes →
    jitWpX64EmitX64Img.Returns Amd64.Native.byteSem "jitwpx64_emit"
      (jitWpX64EmitAbi outCap workWords) #[progBs] obs →
    jitWpX64EmitPost outCap workWords #[progBs] obs
  x64_meta : ∀ {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs},
    requiredWpWorkWords progBs.length ≤ workWords →
    progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes →
    jitWpX64EmitX64Img.Returns Amd64.Native.byteSem "jitwpx64_emit"
      (jitWpX64EmitAbi outCap workWords) #[progBs] obs →
    JitWpEmitMetaRel progBs outCap obs.rc.toNat (decodeWpEmitMeta obs.outs[1]!) obs.outs[0]!
  x64_complete : ∀ {progBs : List UInt8} {m : FlatMod0} {outCap workWords : Nat}
      {obs : NativeObs} {img : CodeImage},
    requiredWpWorkWords progBs.length ≤ workWords →
    progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes →
    jitWpX64EmitX64Img.Returns Amd64.Native.byteSem "jitwpx64_emit"
      (jitWpX64EmitAbi outCap workWords) #[progBs] obs →
    decodeMod0 (JitCommon.encodeBytesU8 progBs) = some m →
    jitWpCompileMod m = .ok img →
    img.text.size ≤ outCap →
    obs.rc.toNat = emitStatusOk ∧
    decodeWpEmitMeta obs.outs[1]! = ⟨img.text.size, m.outLen, m.maxDepth, true⟩ ∧
    obs.outs[0]!.take img.text.size = img.text.toList
  x64_two_stage_evalFuelFree : ∀ {progBs inBs : List UInt8} {outCap workWords scrLen : Nat}
      {emitObs jitObs : NativeObs},
    requiredWpWorkWords progBs.length ≤ workWords →
    progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes →
    jitWpX64EmitX64Img.Returns Amd64.Native.byteSem "jitwpx64_emit"
      (jitWpX64EmitAbi outCap workWords) #[progBs] emitObs →
    emitObs.rc.toNat = emitStatusOk →
    (hsafe : CallSafe (JitCommon.encodeBytesU8 progBs) (JitCommon.encodeBytesU8 inBs) scrLen) →
    (jitWpX64EmitCodeImage (jitWpX64EmitEmittedBytes emitObs)).Returns
      Amd64.Native.byteSem jitWpEntrySym
      (jitWpAbi inBs.length (decodeWpEmitMeta emitObs.outs[1]!).effOutLen scrLen
        (decodeWpEmitMeta emitObs.outs[1]!).effMaxDepth)
      #[inBs] jitObs →
    decodeJitWpOk inBs.length (decodeWpEmitMeta emitObs.outs[1]!).effOutLen jitObs =
      evalFuelFree (JitCommon.encodeBytesU8 progBs) (JitCommon.encodeBytesU8 inBs) scrLen
        ((callSafe_iff_exists_pow2_ok _ _ _).mp hsafe)

public theorem jitWpX64EmitCert : JitWpX64EmitCert where
  mod_ok := jitWpX64EmitMod_ok
  no_stack_alloc := jitWpX64EmitMod_noStackAlloc
  call_spec := jitWpX64Emit_callSpec
  byte_eq_lower := jitWpCompileMod_ok_text_eq
  x64_sound := jitWpX64EmitX64_sound
  x64_meta := jitWpX64EmitX64_meta
  x64_complete := jitWpX64EmitX64_complete
  x64_two_stage_evalFuelFree := emitC0X64_wp_compiled_returns_eq_evalFuelFree

/-- Single-pass `<= std3` audit bundle covering the staged cert, realized x86-64 image,
`Realization`, and all two-stage Mode-V theorems in one closure scan. -/
private theorem jitWpX64Emit_std3_bundle : True :=
  let _ := @jitWpX64EmitX64SegCert
  let _ := @jitWpX64EmitX64Img
  let _ := @jitWpX64EmitX64Real
  let _ := @jitWpX64EmitCodeImage
  let _ := @jitWpX64EmitEmittedBytes
  let _ := @jitWpX64Emit_realized_sound
  let _ := @jitWpX64Emit_realized_meta
  let _ := @jitWpX64Emit_realized_complete
  let _ := @jitWpX64Emit_realized_exists_returns
  let _ := @jitWpX64Emit_realized_consistent
  let _ := @jitWpX64EmitX64_image_eq
  let _ := @jitWpX64EmitX64_sound
  let _ := @jitWpX64EmitX64_meta
  let _ := @jitWpX64EmitX64_complete
  let _ := @jitWpX64EmitX64_exists_returns
  let _ := @jitWpX64EmitX64_consistent
  let _ := @jitWpX64Emit_realized_wp_compiled_returns_eq_evalFuelFree
  let _ := @emitC0X64_wp_compiled_returns_eq_evalFuelFree
  let _ := @emitC0X64_wp_two_stage_exists
  let _ := @runJitWpX64EmitQbe_sound
  let _ := @runJitWpX64EmitQbeBA_sound
  let _ := @jitWpX64EmitCert
  True.intro

#assert_std3 jitWpX64Emit_std3_bundle

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64
