/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.Accel.Cert
import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.Cert
import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.EmitC0Cert
import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.Targ
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
import LeanQbeTest.T.LkM2fJitWpA64EmitC0Arm64Common
import LeanQbeTest.T.LkM2fJitWpA64EmitC0Arm64S0
import LeanQbeTest.T.LkM2fJitWpA64EmitC0Arm64S1
import LeanQbeTest.T.LkM2fJitWpA64EmitC0Arm64S2
import LeanQbeTest.T.LkM2fJitWpA64EmitC0Arm64S3
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.Accel.Cert
meta import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.Cert
meta import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.EmitC0Cert

/-!
# AAPCS64 AArch64 `byteSem` Realization: Mode-V Zero-SFI C0 Emitter (`LkM2fJitWpA64EmitC0Arm64Test`)

Arch-isolated (`0` `Amd64` / `Kraken.X64` imports, `0` `SfiWrapC0`, strict `[M6]` leaf test,
`<= std3`):
- 4-shard `arm64_chain_image` compiling all 17 `JitWpA64.EmitC0` functions to native AArch64 bytes.
- Closed `jitWpEmitArm64Real : Realization byteSem jitWpA64EmitUnit` exporting `["jitwpa64_emit"]`.
- Instantiation of `emitC0A64_wp_compiled_returns_eq_evalFuelFree` and closed hypothesis-free
  Stage-T2 E2E witness on `progCopyXor`.
- Live byte-for-byte parity checks (`FlatInterp` + native AArch64 `stepB` image ==
  `JitWpA64.jitWpCompileMod`) on `progCopyXor`, `progAll30Ops`, `OUT_TOO_SMALL` (`2`),
  `WORK_TOO_SMALL` (`3`), and `INVALID_MOD` (`4`), plus `#assert_std3` kernel guards.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.LkM2fJitWpA64EmitC0Arm64Test

open Kraken.AArch64
open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native
open LeanQbeTest.T.LkM2fJitWpA64EmitC0Arm64Common
open LeanQbeTest.T.LkM2fJitWpA64EmitC0Arm64S0
open LeanQbeTest.T.LkM2fJitWpA64EmitC0Arm64S1
open LeanQbeTest.T.LkM2fJitWpA64EmitC0Arm64S2
open LeanQbeTest.T.LkM2fJitWpA64EmitC0Arm64S3

/-! ## 0. Architecture-Isolation Guard (`0` `Amd64` / `Kraken.X64` Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let x64Mods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64"
  if !x64Mods.isEmpty then
    throwError "LkM2fJitWpA64EmitC0Arm64Test leaked x86-64 imports: {x64Mods.toList}"

/-! ## 1. 4-Shard `arm64_chain_image` & `jitWpEmitArm64Real` -/

private theorem jitWpEmitArm64_fns_eq :
    jitWpA64EmitUnit.mod.fns =
      SegChunks.allFns [s0Cert, s1Cert, s2Cert, s3Cert] := rfl

private theorem ext1_eq : chunksNextExt [] s0Cert.chunks = s1ExtIn := by t_kernel_rfl
private theorem ext2_eq : chunksNextExt s1ExtIn s1Cert.chunks = s2ExtIn := by t_kernel_rfl
private theorem ext3_eq : chunksNextExt s2ExtIn s2Cert.chunks = s3ExtIn := by t_kernel_rfl

private theorem jitWpEmitArm64_chain :
    CheckedSegGroup.chainedFrom []
      [s0Group, s1Group, s2Group, s3Group] := by
  refine ⟨rfl, ?_⟩
  dsimp only [s0Group]; rw [ext1_eq]; refine ⟨rfl, ?_⟩
  dsimp only [s1Group]; rw [ext2_eq]; refine ⟨rfl, ?_⟩
  dsimp only [s2Group]; rw [ext3_eq]; exact ⟨rfl, trivial⟩

private theorem jitWpEmitArm64_meta :
    checkLinkMeta armLayout
      (SegChunks.allChunks [s0Cert, s1Cert, s2Cert, s3Cert]) = true := by
  t_kernel_rfl

private noncomputable def jitWpEmitArm64Cert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean jitWpA64EmitUnit.mod [] [] 0 4096 :=
  LinkedCert.ofCheckedSegGroups
    [s0Group, s1Group, s2Group, s3Group]
    jitWpEmitArm64_fns_eq jitWpEmitArm64_chain jitWpEmitArm64_meta

private noncomputable def vmCs0 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  s0Cert.chunks
private noncomputable def vmCs1 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  s1Cert.chunks
private noncomputable def vmCs2 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  s2Cert.chunks
private noncomputable def vmCs3 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  s3Cert.chunks

private noncomputable def vmDs0 : Kraken.AArch64.Program := chunksCode vmCs0
private noncomputable def vmDs1 : Kraken.AArch64.Program := chunksCode vmCs1
private noncomputable def vmDs2 : Kraken.AArch64.Program := chunksCode vmCs2
private noncomputable def vmDs3 : Kraken.AArch64.Program := chunksCode vmCs3

private theorem jitWpEmitArm64Chunks_eq :
    jitWpEmitArm64Cert.chunks = vmCs0 ++ (vmCs1 ++ (vmCs2 ++ vmCs3)) := rfl

private theorem jitWpEmitArm64Code_eq_flatten :
    jitWpEmitArm64Cert.code = [vmDs0, vmDs1, vmDs2, vmDs3].flatten := by
  change chunksCode jitWpEmitArm64Cert.chunks =
    vmDs0 ++ (vmDs1 ++ (vmDs2 ++ (vmDs3 ++ [])))
  rw [jitWpEmitArm64Chunks_eq, SegChunks.chunksCode_append, SegChunks.chunksCode_append,
    SegChunks.chunksCode_append]
  simp only [vmDs0, vmDs1, vmDs2, vmDs3, List.append_nil]

private theorem jitWpEmitArm64Code_unique : ∀ (i j : Nat) (l : String),
    jitWpEmitArm64Cert.code[i]? = some (.label l) →
    jitWpEmitArm64Cert.code[j]? = some (.label l) → i = j := by
  have hpart := checkLinkList_parts jitWpEmitArm64Cert.linkCheck
  intro i j l hi hj
  have h := compileModule_labelsUnique armLabelClean
    jitWpEmitArm64Cert.compiled.compileModule_eq hpart.2.2.2.1
    (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨hpart.2.1, hpart.2.2.1⟩) i j l
  simp only [List.map_nil, List.append_nil] at h
  exact h hi hj

arm64_meta_shard vmSk0 := vmDs0
arm64_meta_shard vmSk1 := vmDs1
arm64_meta_shard vmSk2 := vmDs2
arm64_meta_shard vmSk3 := vmDs3

arm64_img_meta jitWpEmitArm64Meta := [vmSk0, vmSk1, vmSk2, vmSk3]
  exports ["jitwpa64_emit"]
  allowDup

arm64_encode_shard vmEnc0 := vmDs0 from jitWpEmitArm64Meta at 0
arm64_encode_shard vmEnc1 := vmDs1 from jitWpEmitArm64Meta at 1
arm64_encode_shard vmEnc2 := vmDs2 from jitWpEmitArm64Meta at 2
arm64_encode_shard vmEnc3 := vmDs3 from jitWpEmitArm64Meta at 3

arm64_img_lit jitWpEmitArm64Img := jitWpEmitArm64Meta
  with [vmEnc0, vmEnc1, vmEnc2, vmEnc3]
  exports ["jitwpa64_emit"]

arm64_walk_shard vmWk0 := vmDs0 on jitWpEmitArm64Img using jitWpEmitArm64Meta at 0
arm64_walk_shard vmWk1 := vmDs1 on jitWpEmitArm64Img using jitWpEmitArm64Meta at 1
arm64_walk_shard vmWk2 := vmDs2 on jitWpEmitArm64Img using jitWpEmitArm64Meta at 2
arm64_walk_shard vmWk3 := vmDs3 on jitWpEmitArm64Img using jitWpEmitArm64Meta at 3

arm64_chain_image jitWpEmitArm64Img := jitWpEmitArm64Cert.code
  from [vmDs0, vmDs1, vmDs2, vmDs3]
  with [vmWk0, vmWk1, vmWk2, vmWk3]
  unique jitWpEmitArm64Code_unique
  proof jitWpEmitArm64Code_eq_flatten

private theorem abiClean_ds0 : abiClean vmDs0 = true := by t_kernel_rfl
private theorem abiClean_ds1 : abiClean vmDs1 = true := by t_kernel_rfl
private theorem abiClean_ds2 : abiClean vmDs2 = true := by t_kernel_rfl
private theorem abiClean_ds3 : abiClean vmDs3 = true := by t_kernel_rfl

theorem jitWpEmitArm64_abiClean : abiClean jitWpEmitArm64Cert.code = true := by
  rw [jitWpEmitArm64Code_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, abiClean_append,
    abiClean_ds0, abiClean_ds1, abiClean_ds2, abiClean_ds3, Bool.and_self]

private theorem noLitAddr_ds0 : noLitAddrProg vmDs0 = true := by t_kernel_rfl
private theorem noLitAddr_ds1 : noLitAddrProg vmDs1 = true := by t_kernel_rfl
private theorem noLitAddr_ds2 : noLitAddrProg vmDs2 = true := by t_kernel_rfl
private theorem noLitAddr_ds3 : noLitAddrProg vmDs3 = true := by t_kernel_rfl

private theorem jitWpEmitArm64_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + jitWpEmitArm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf jitWpEmitArm64Img.core base).prog = true :=
  fun base _ => noLitAddrProg_imageHostOf jitWpEmitArm64Img.core (by
    rw [jitWpEmitArm64Code_eq_flatten]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, noLitAddrProg_append,
      noLitAddr_ds0, noLitAddr_ds1, noLitAddr_ds2, noLitAddr_ds3, Bool.and_self]) base

noncomputable def jitWpEmitArm64Real : Realization byteSem jitWpA64EmitUnit :=
  realizeLinked jitWpA64EmitUnit jitWpEmitArm64Cert (by decide)
    jitWpEmitArm64Img.image jitWpA64EmitExports
    (ImageOk.of_checkValidNat (checkImageCore_validNat jitWpEmitArm64Img.core))
    (imageHostOf jitWpEmitArm64Img.core) jitWpEmitArm64Img.hosts
    jitWpEmitArm64_abiClean jitWpEmitArm64_noLitAddr

/-! ## 2. Native AArch64 `byteSem` Lifting & End-to-End `evalFuelFree` Instantiations -/

theorem jitWpEmitArm64_sound {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs}
    (hlen : progBs.length < maxArenaLen) (hw4 : 4 ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hret : jitWpEmitArm64Real.image.Returns byteSem "jitwpa64_emit"
      (jitWpA64EmitAbi outCap workWords) #[progBs] obs) :
    jitWpA64EmitPost outCap workWords #[progBs] obs :=
  jitWpA64Emit_realized_sound jitWpEmitArm64Real (by decide) hlen hw4 hfit hret

theorem jitWpEmitArm64_metaRel {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs}
    (hlen : progBs.length < maxArenaLen) (hws : jitWpA64EmitWsWords progBs.length ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hret : jitWpEmitArm64Real.image.Returns byteSem "jitwpa64_emit"
      (jitWpA64EmitAbi outCap workWords) #[progBs] obs) :
    JitWpEmitMetaRel progBs outCap obs.rc.toNat
      (wpDecodeJitEmitMeta obs.outs[1]!) obs.outs[0]! :=
  jitWpA64Emit_realized_meta jitWpEmitArm64Real (by decide) hlen hws hfit hret

theorem jitWpEmitArm64_complete {progBs : List UInt8} {m : FlatMod0} {outCap workWords : Nat}
    {obs : NativeObs} {img : CodeImage}
    (hlen : progBs.length < maxArenaLen) (hws : jitWpA64EmitWsWords progBs.length ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hret : jitWpEmitArm64Real.image.Returns byteSem "jitwpa64_emit"
      (jitWpA64EmitAbi outCap workWords) #[progBs] obs)
    (hdec : decodeMod0 (JitCommon.encodeBytesU8 progBs) = some m)
    (hc : jitWpCompileMod m = .ok img)
    (hcap : img.text.size ≤ outCap) :
    obs.rc.toNat = emitStatusOk ∧
    (wpDecodeJitEmitMeta obs.outs[1]!).totalBytes = img.text.size ∧
    (wpDecodeJitEmitMeta obs.outs[1]!).effOutLen = m.outLen ∧
    (wpDecodeJitEmitMeta obs.outs[1]!).effMaxDepth = m.maxDepth ∧
    (wpDecodeJitEmitMeta obs.outs[1]!).validHeader = true ∧
    obs.outs[0]!.take img.text.size = img.text.toList :=
  jitWpA64Emit_realized_complete jitWpEmitArm64Real (by decide) hlen hws hfit hret hdec hc hcap

theorem jitWpEmitArm64_exists_returns {progBs : List UInt8} {outCap workWords : Nat}
    (hlen : progBs.length < maxArenaLen) (hw4 : 4 ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes) :
    ∃ obs,
      jitWpEmitArm64Real.image.Returns byteSem "jitwpa64_emit" (jitWpA64EmitAbi outCap workWords)
        #[progBs] obs ∧
      (jitWpA64EmitProc outCap workWords hw4).Returns #[progBs] obs ∧
      jitWpA64EmitPost outCap workWords #[progBs] obs :=
  jitWpA64Emit_realized_exists_returns jitWpEmitArm64Real (by decide) hlen hw4 hfit

theorem jitWpEmitArm64_consistent {outCap workWords : Nat} (hw4 : 4 ≤ workWords)
    (hfit : outCap + 8 * workWords ≤ maxNativeArenaBytes) :
    ¬ QbeCallSpec jitWpA64EmitUnit "jitwpa64_emit" (jitWpA64EmitAbi outCap workWords)
        (jitWpA64EmitDom outCap workWords) (fun _ _ => False) :=
  jitWpA64Emit_realized_consistent jitWpEmitArm64Real (by decide) (progBs := [])
    (by decide) hw4 (by simpa using hfit)

/-- End-to-end two-stage native AArch64 Mode-V theorem: native AArch64 `jitwpa64_emit` +
native AArch64 `byteSem` execution of emitted zero-SFI bytes equals `evalFuelFree`! -/
theorem jitWpEmitArm64_twoStage_evalFuelFree {progBs inBs : List UInt8}
    {outCap workWords scrLen : Nat} {emitObs jitObs : NativeObs}
    (hlen : progBs.length < maxArenaLen) (hws : jitWpA64EmitWsWords progBs.length ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hEmit : jitWpEmitArm64Real.image.Returns byteSem "jitwpa64_emit"
      (jitWpA64EmitAbi outCap workWords) #[progBs] emitObs)
    (hrc0 : emitObs.rc.toNat = emitStatusOk)
    (hsafe : CallSafe (JitCommon.encodeBytesU8 progBs) (JitCommon.encodeBytesU8 inBs) scrLen)
    (hJit :
      let meta_ := wpDecodeJitEmitMeta emitObs.outs[1]!
      (jitWpA64Backend.mkCodeImage (emitObs.outs[0]!.take meta_.totalBytes)).Returns byteSem
        jitWpEntrySym
        (jitWpAbi inBs.length meta_.effOutLen scrLen meta_.effMaxDepth) #[inBs] jitObs) :
    decodeJitWpOk inBs.length (wpDecodeJitEmitMeta emitObs.outs[1]!).effOutLen jitObs =
      evalFuelFree (JitCommon.encodeBytesU8 progBs) (JitCommon.encodeBytesU8 inBs) scrLen
        ((callSafe_iff_exists_pow2_ok _ _ _).mp hsafe) :=
  emitC0A64_wp_compiled_returns_eq_evalFuelFree jitWpEmitArm64Real (by decide)
    hlen hws hfit hEmit hrc0 hsafe hJit

private def copyXorBytes : List UInt8 :=
  LeanQbe.T.Native.decodeBytes (encodeMod0 progCopyXor)

private theorem copyXorBytes_info :
    JitCommon.encodeBytesU8 copyXorBytes = encodeMod0 progCopyXor ∧
    copyXorBytes.length = 8 * (encodeMod0Words progCopyXor).length := by
  have hsz : sizedBytesLen? (encodeMod0 progCopyXor) =
      some (8 * (encodeMod0Words progCopyXor).length) := rfl
  obtain ⟨_, henc, hlen⟩ := sizedBytesLen?_iff_native.mp hsz
  exact ⟨encodeBytesU8_decodeBytes henc,
    by rw [copyXorBytes, LeanQbe.T.Native.decodeBytes_length, hlen]⟩

private theorem copyXor_runSafe :
    runSafeLqb0 (encodeMod0 progCopyXor) sampleInBuf 8 (2 ^ 6) = .ok (4, sampleOutBuf) := rfl

private theorem copyXor_safe :
    CallSafe (JitCommon.encodeBytesU8 copyXorBytes)
      (JitCommon.encodeBytesU8 [0x10, 0x20, 0x30, 0x40]) 8 := by
  rw [copyXorBytes_info.1]
  exact (runSafeLqb0_complete copyXor_runSafe).toSafe

/-- Closed hypothesis-free Stage-T2 Mode-V existence witness on `progCopyXor`:
native AArch64 `jitwpa64_emit` succeeds with `rc = 0`, writes `(effOutLen = 4, effMaxDepth = 4,
validHeader = true)`, and running the emitted zero-SFI bytes directly under `Arm64.Native.byteSem`
returns `(4, sampleOutBuf)` matching `evalFuelFree` bit-for-bit! -/
theorem jitWpEmitArm64_copyXor_closed_e2e :
    ∃ (emitObs jitObs : NativeObs),
      jitWpEmitArm64Real.image.Returns byteSem "jitwpa64_emit"
        (jitWpA64EmitAbi 4096 128) #[copyXorBytes] emitObs ∧
      emitObs.rc.toNat = emitStatusOk ∧
      let meta_ := wpDecodeJitEmitMeta emitObs.outs[1]!
      meta_.effOutLen = 4 ∧ meta_.effMaxDepth = 4 ∧ meta_.validHeader = true ∧
      (jitWpA64Backend.mkCodeImage (emitObs.outs[0]!.take meta_.totalBytes)).Returns byteSem
        jitWpEntrySym
        (jitWpAbi 4 meta_.effOutLen 8 meta_.effMaxDepth)
        #[[0x10, 0x20, 0x30, 0x40]] jitObs ∧
      decodeJitWpOk 4 meta_.effOutLen jitObs = (4, sampleOutBuf) := by
  have hlenEq : copyXorBytes.length = 8 * (encodeMod0Words progCopyXor).length :=
    copyXorBytes_info.2
  have hlen : copyXorBytes.length < maxArenaLen := by rw [hlenEq]; decide
  have hws : jitWpA64EmitWsWords copyXorBytes.length ≤ 128 := by rw [hlenEq]; decide
  have hfit : copyXorBytes.length + 4096 + 8 * 128 ≤ maxNativeArenaBytes := by rw [hlenEq]; decide
  obtain ⟨emitObs, hEmit, _, _⟩ := jitWpEmitArm64_exists_returns (progBs := copyXorBytes)
    (outCap := 4096) (workWords := 128) hlen (by decide) hfit
  have hdec : decodeMod0 (JitCommon.encodeBytesU8 copyXorBytes) = some progCopyXor := by
    rw [copyXorBytes_info.1]; rfl
  obtain ⟨img, hcomp, hcode⟩ := jitWpCompileMod_ok (m := progCopyXor) (by decide) (by decide)
  have hszLe : img.text.size ≤ 4096 := by
    have h1 := hcode.2.2.1
    rw [lowerWpMod_length] at h1
    have hle : wpTotalArmInstrs progCopyXor ≤ 1024 := by decide
    omega
  obtain ⟨hrc0, htot, hout, hdep, hval, htake⟩ :=
    jitWpEmitArm64_complete hlen hws hfit hEmit hdec hcomp hszLe
  have hcompB : jitWpA64Backend.compileMod progCopyXor = .ok img := hcomp
  have hImgEq : jitWpA64Backend.mkCodeImage
      (emitObs.outs[0]!.take (wpDecodeJitEmitMeta emitObs.outs[1]!).totalBytes) = img := by
    rw [htot, htake]
    exact (jitWpA64Backend.compileMod_shape hcompB).symm
  obtain ⟨m', hdec', hmod⟩ := copyXor_safe
  have hmEq : m' = progCopyXor := Option.some.inj (hdec'.symm.trans hdec)
  subst hmEq
  obtain ⟨jitObs, hJit, _⟩ := jitWpA64Backend.exists_returns hcompB hmod
  have hJit' : (jitWpA64Backend.mkCodeImage
      (emitObs.outs[0]!.take (wpDecodeJitEmitMeta emitObs.outs[1]!).totalBytes)).Returns byteSem
        jitWpEntrySym
        (jitWpAbi 4 (wpDecodeJitEmitMeta emitObs.outs[1]!).effOutLen 8
          (wpDecodeJitEmitMeta emitObs.outs[1]!).effMaxDepth)
        #[[0x10, 0x20, 0x30, 0x40]] jitObs := by
    rw [hImgEq, hout, hdep]; exact hJit
  have heval := jitWpEmitArm64_twoStage_evalFuelFree hlen hws hfit hEmit hrc0 copyXor_safe hJit'
  have hres : evalFuelFree (JitCommon.encodeBytesU8 copyXorBytes)
      (JitCommon.encodeBytesU8 [0x10, 0x20, 0x30, 0x40]) 8
      ((callSafe_iff_exists_pow2_ok _ _ _).mp copyXor_safe) = (4, sampleOutBuf) := by
    have hrun' : runSafeLqb0 (JitCommon.encodeBytesU8 copyXorBytes)
        (JitCommon.encodeBytesU8 [0x10, 0x20, 0x30, 0x40]) 8 (2 ^ 6) = .ok (4, sampleOutBuf) := by
      rw [copyXorBytes_info.1]; exact copyXor_runSafe
    exact evalFuelFree_eq_of_runSafe hrun' _
  exact ⟨emitObs, jitObs, hEmit, hrc0, hout, hdep, hval, hJit', heval.trans hres⟩

/-! ## 3. Live `FlatInterp` + Native AArch64 `stepB` Byte-for-Byte Parity Checks (`#eval`) -/

private def progAll30Ops : FlatMod0 :=
  { outLen := 24
    maxDepth := 3
    fns :=
      [ { numArgs := 6
          numRegs := 29
          code :=
            [ mkLoad opLoad32 6 0
            , mkStore opStore32 4 6
            , mkLoad opLoad8 26 4
            , mkConstLo 7 0xFFFFFFF0
            , mkConstHi 7 0xFFFFFFFF
            , mkConstLo 8 2
            , mkBin opAshr 9 7 8
            , mkBin opLshr 10 7 8
            , mkBin opCslt 11 7 8
            , mkBin opCult 12 7 8
            , mkBin opCeq 13 11 12
            , mkConstLo 14 0
            , mkBin opUdiv 15 6 14
            , mkBin opUmod 16 6 14
            , mkBin opUdiv 17 6 8
            , mkBin opUmod 18 6 8
            , mkBin opSub 19 17 15
            , mkBin opMul 20 19 8
            , mkBin opBand 21 20 6
            , mkBin opBor 22 21 11
            , mkBin opBxor 23 22 11
            , mkBin opShl 24 11 8
            , mkMov 25 23
            , mkSfiCheckMem 2 8
            , mkStore opStore64 2 9
            , mkLoad opLoad64 27 2
            , mkStore opStore8 4 26
            , mkJnz 12 29
            , mkJnz 11 30
            , mkTrap
            , mkJmp 32
            , mkTrap
            , mkSfiCheckDepth
            , mkCall 28 24 2 1
            , mkConstLo 14 8
            , mkBin opAdd 15 2 14
            , mkStore opStore64 15 10
            , mkBin opAdd 15 15 14
            , mkStore opStore64 15 28
            , mkBin opAdd 28 28 26
            , mkBin opAdd 28 28 11
            , mkBin opAdd 28 28 16
            , mkBin opAdd 28 28 18
            , mkBin opAdd 28 28 13
            , mkRet 28 ] }
      , { numArgs := 2
          numRegs := 3
          code := [mkBin opAdd 2 0 1, mkRet 2] } ] }

private def all30Bytes : List UInt8 :=
  LeanQbe.T.Native.decodeBytes (encodeMod0 progAll30Ops)

private def badHeaderMod : FlatMod0 :=
  { outLen := 4, maxDepth := 1, fns := [{ numArgs := 2, numRegs := 6, code := [mkRet 0] }] }

private def badHeaderBytes : List UInt8 :=
  LeanQbe.T.Native.decodeBytes (encodeMod0 badHeaderMod)

private def all30InBs : List UInt8 := [0x78, 0x56, 0x34, 0x12, 0, 0, 0, 0]
private def all30ExpectedRc : Nat := 0x2468AD6D
private def all30ExpectedOut : Nat :=
  encodeBytesNat
    [ 0xFC, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF
    , 0xFC, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x3F
    , 0x7C, 0x56, 0x34, 0x12, 0x00, 0x00, 0x00, 0x00 ]

meta def writeMemBytes (dmem : Mem 64) (base : BitVec 64) (bs : List UInt8) : Mem 64 :=
  (bs.zipIdx).foldl (fun m (b, i) => m.insert (base + BitVec.ofNat 64 i) b) dmem

meta def evalEffectsDet : Effects → Except String MachineState
  | .done st => .ok st
  | .require_read_access _ k => evalEffectsDet (k ())
  | .require_write_access _ k => evalEffectsDet (k ())
  | .require_exec_access _ k => evalEffectsDet (k ())
  | .unimplemented msg => .error s!"stepB unimplemented: {msg}"
  | .gp_unaligned addr w => .error s!"stepB gp_unaligned at {addr} w={w}"
  | .divide_error => .error "stepB divide_error"
  | .unaligned_sp sp => .error s!"stepB unaligned_sp {sp}"
  | .nonmem_load _ addr bits _ => .error s!"stepB nonmem_load at {addr} bits={bits}"
  | .nonmem_store _ addr _ _ => .error s!"stepB nonmem_store at {addr}"
  | _ => .error "stepB undefined"

meta def runStepBLoop (img : CodeImage) (baseAddr ra : Int64) (steps : Nat) :
    Nat → MachineState → Except String (Nat × MachineState)
  | 0, st => .error s!"stepB out of fuel at pc={st.pc}"
  | n + 1, st =>
    if st.pc == ra then .ok (steps, st)
    else do
      let st' ← evalEffectsDet (stepB img baseAddr st .done)
      runStepBLoop img baseAddr ra (steps + 1) n st'

/-- Run the native compiled AArch64 `jitwpa64_emit` image via `Arm64.Native.stepB`. -/
meta def runNativeEmitStepB (img : CodeImage) (progBs : List UInt8)
    (outCap workWords : Nat) (maxSteps : Nat := 100000) :
    Except String (Nat × JitEmitMeta × List UInt8 × Nat) := do
  let entryOff ← match img.entry? "jitwpa64_emit" with
    | some off => pure off
    | none => throw "missing jitwpa64_emit entry"
  let baseAddr : Int64 := Int64.ofNat 0x10000000
  let ra : Int64 := Int64.ofNat 0x20000000
  let sp0 : BitVec 64 := BitVec.ofNat 64 0x30000000
  let modPtr : BitVec 64 := BitVec.ofNat 64 0x40000000
  let outPtr : BitVec 64 := BitVec.ofNat 64 0x50000000
  let workPtr : BitVec 64 := BitVec.ofNat 64 0x60000000
  let dmem0 := writeMemBytes ∅ (sp0 - BitVec.ofNat 64 4096) (List.replicate 4096 0)
  let dmem1 := writeMemBytes dmem0 modPtr progBs
  let dmem2 := writeMemBytes dmem1 outPtr (List.replicate outCap 0)
  let dmem3 := writeMemBytes dmem2 workPtr (List.replicate (8 * workWords) 0)
  let regs0 : Reg64s :=
    { X0 := UInt64.ofBitVec modPtr, X1 := UInt64.ofNat progBs.length
      X2 := UInt64.ofBitVec outPtr, X3 := UInt64.ofNat outCap
      X4 := UInt64.ofBitVec workPtr, X5 := UInt64.ofNat (8 * workWords)
      X19 := 0x1919191919191919, X20 := 0x2020202020202020
      X21 := 0x2121212121212121, X22 := 0x2222222222222222
      X23 := 0x2323232323232323, X24 := 0x2424242424242424
      X25 := 0x2525252525252525, X26 := 0x2626262626262626
      X27 := 0x2727272727272727, X28 := 0x2828282828282828
      X29 := 0x2929292929292929, X30 := ra.toUInt64, SP := UInt64.ofBitVec sp0 }
  let st0 : MachineState := ⟨{ regs := regs0, dmem := dmem3 }, baseAddr + Int64.ofNat entryOff⟩
  let (steps, stEnd) ← runStepBLoop img baseAddr ra 0 maxSteps st0
  if stEnd.data.regs.SP != regs0.SP then throw "native emit clobbered SP!"
  for r in [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] do
    if stEnd.data.regs.getXReg r != regs0.getXReg r then
      throw s!"native emit clobbered callee-saved register {repr r}!"
  let outBs ← match stEnd.data.dmem.loadBytes outPtr outCap with
    | some bs => pure bs | none => throw "failed to read outPtr"
  let metaBs ← match stEnd.data.dmem.loadBytes workPtr 32 with
    | some bs => pure bs | none => throw "failed to read workPtr[0..32)"
  pure (stEnd.data.regs.X0.toNat, wpDecodeJitEmitMeta metaBs, outBs, steps)

/-- Execute emitted Mode-V AArch64 bytes via `Arm64.Native.stepB`. -/
meta def runEmittedWpStepB (emittedBs inBs : List UInt8) (outLen scrLen maxDepth : Nat) :
    Except String (Nat × Nat) := do
  let img := jitWpA64Backend.mkCodeImage emittedBs
  let baseAddr : Int64 := Int64.ofNat 0x10000000
  let ra : Int64 := Int64.ofNat 0x20000000
  let sp0 : BitVec 64 := BitVec.ofNat 64 0x30000000
  let inPtr : BitVec 64 := BitVec.ofNat 64 0x40000000
  let arenaBase : BitVec 64 := BitVec.ofNat 64 0x50000000
  let frameBase : BitVec 64 := BitVec.ofNat 64 0x60000000
  let arenaLen := inBs.length + outLen + scrLen
  let dmem0 := writeMemBytes ∅ (sp0 - BitVec.ofNat 64 wpStackBound)
    (List.replicate wpStackBound 0)
  let dmem1 := writeMemBytes dmem0 inPtr inBs
  let dmem2 := writeMemBytes dmem1 arenaBase (List.replicate arenaLen 0xAA)
  let dmem3 := writeMemBytes dmem2 frameBase (List.replicate (jitWpFrameBufBytes maxDepth) 0)
  let regs0 : Reg64s :=
    { X0 := UInt64.ofBitVec inPtr, X1 := UInt64.ofNat inBs.length
      X2 := UInt64.ofBitVec arenaBase, X3 := UInt64.ofNat arenaLen
      X4 := UInt64.ofBitVec frameBase, X30 := ra.toUInt64, SP := UInt64.ofBitVec sp0 }
  let (_, stEnd) ← runStepBLoop img baseAddr ra 0 10000 ⟨{ regs := regs0, dmem := dmem3 }, baseAddr⟩
  let arenaBs ← match stEnd.data.dmem.loadBytes arenaBase arenaLen with
    | some bs => pure bs | none => throw "failed to read arena"
  pure (stEnd.data.regs.X0.toNat,
    JitCommon.encodeBytesU8 ((arenaBs.drop inBs.length).take outLen))

#eval show Lean.CoreM Unit from do
  let nativeImg := jitWpEmitArm64Img.image
  -- 1. `progCopyXor`: FlatInterp + native Arm64 stepB == jitWpCompileMod + live 2-stage execution
  let refCopy ← match jitWpCompileMod progCopyXor with
    | .ok img => pure img | .error e => throwError "jitWpCompileMod progCopyXor failed: {e}"
  match runJitWpA64EmitQbeBA copyXorBytes 4096 128 200000 with
  | .ok obs =>
    let m := wpDecodeJitEmitMeta obs.outs[1]!
    if obs.rc.toNat != 0 || m != ⟨refCopy.text.size, 4, 4, true⟩ ||
        obs.outs[0]!.take m.totalBytes != refCopy.text.toList then
      throwError "FlatInterp progCopyXor mismatch: rc={obs.rc.toNat} meta={repr m}"
  | r => throwError "FlatInterp progCopyXor failed: {repr r}"
  match runNativeEmitStepB nativeImg copyXorBytes 4096 128 with
  | .ok (rc, m, outBs, steps) =>
    if rc != 0 || m != ⟨refCopy.text.size, 4, 4, true⟩ ||
        outBs.take m.totalBytes != refCopy.text.toList then
      throwError "Native Arm64 progCopyXor mismatch: rc={rc} meta={repr m}"
    match runEmittedWpStepB (outBs.take m.totalBytes) [0x10, 0x20, 0x30, 0x40]
        m.effOutLen 8 m.effMaxDepth with
    | .ok (jrc, jout) =>
      if jrc != 4 || jout != sampleOutBuf then
        throwError "Two-stage progCopyXor exec mismatch: rc={jrc} out={jout}"
      IO.println
        s!"[JitWpA64.EmitC0] progCopyXor PASS ({m.totalBytes}B emitted in {steps} Arm64 steps)"
    | .error e => throwError "Two-stage progCopyXor exec failed: {e}"
  | .error e => throwError "Native Arm64 progCopyXor failed: {e}"
  -- 2. `progAll30Ops`: all 30 opcodes (0..29) FlatInterp + native Arm64 stepB + 2-stage exec
  let refAll30 ← match jitWpCompileMod progAll30Ops with
    | .ok img => pure img | .error e => throwError "jitWpCompileMod progAll30Ops failed: {e}"
  match runJitWpA64EmitQbeBA all30Bytes 4096 128 200000 with
  | .ok obs =>
    let m := wpDecodeJitEmitMeta obs.outs[1]!
    if obs.rc.toNat != 0 || m != ⟨refAll30.text.size, 24, 3, true⟩ ||
        obs.outs[0]!.take m.totalBytes != refAll30.text.toList then
      throwError "FlatInterp progAll30Ops mismatch: rc={obs.rc.toNat} meta={repr m}"
  | r => throwError "FlatInterp progAll30Ops failed: {repr r}"
  match runNativeEmitStepB nativeImg all30Bytes 4096 128 with
  | .ok (rc, m, outBs, steps) =>
    if rc != 0 || m != ⟨refAll30.text.size, 24, 3, true⟩ ||
        outBs.take m.totalBytes != refAll30.text.toList then
      throwError "Native Arm64 progAll30Ops mismatch: rc={rc} meta={repr m}"
    match runEmittedWpStepB (outBs.take m.totalBytes) all30InBs
        m.effOutLen 16 m.effMaxDepth with
    | .ok (jrc, jout) =>
      if jrc != all30ExpectedRc || jout != all30ExpectedOut then
        throwError "Two-stage progAll30Ops exec mismatch: rc={jrc} out={jout}"
      IO.println
        s!"[JitWpA64.EmitC0] progAll30Ops PASS ({m.totalBytes}B emitted in {steps} Arm64 steps)"
    | .error e => throwError "Two-stage progAll30Ops exec failed: {e}"
  | .error e => throwError "Native Arm64 progAll30Ops failed: {e}"
  -- 3. `OUT_TOO_SMALL` (`rc = 2`): reports needed `totalBytes` in `work[0]` for 1-retry sizing
  match runJitWpA64EmitQbeBA copyXorBytes 16 128 200000,
      runNativeEmitStepB nativeImg copyXorBytes 16 128 with
  | .ok obs, .ok (nrc, nm, _, _) =>
    let fm := wpDecodeJitEmitMeta obs.outs[1]!
    if obs.rc.toNat != 2 || fm != ⟨refCopy.text.size, 4, 4, true⟩ ||
        nrc != 2 || nm != fm then
      throwError
        "OUT_TOO_SMALL mismatch: flat=({obs.rc.toNat}, {repr fm}) native=({nrc}, {repr nm})"
  | r1, r2 => throwError "OUT_TOO_SMALL failed: flat={repr r1} native={repr r2}"
  -- 4. `WORK_TOO_SMALL` (`rc = 3`): undersized workspace (`4` words) cleanly rejected
  match runJitWpA64EmitQbeBA copyXorBytes 4096 4 200000,
      runNativeEmitStepB nativeImg copyXorBytes 4096 4 with
  | .ok obs, .ok (nrc, nm, _, _) =>
    let fm := wpDecodeJitEmitMeta obs.outs[1]!
    if obs.rc.toNat != 3 || fm != ⟨0, 0, 0, false⟩ || nrc != 3 || nm != fm then
      throwError
        "WORK_TOO_SMALL mismatch: flat=({obs.rc.toNat}, {repr fm}) native=({nrc}, {repr nm})"
  | r1, r2 => throwError "WORK_TOO_SMALL failed: flat={repr r1} native={repr r2}"
  -- 5. `INVALID_MOD` (`rc = 4`): malformed wire stream AND invalid `headerOk = false` module
  for (label, bs) in [("malformed", [0, 1, 2, 3, 4, 5, 6, 7]), ("badHeader", badHeaderBytes)] do
    match runJitWpA64EmitQbeBA bs 4096 16 200000,
        runNativeEmitStepB nativeImg bs 4096 16 with
    | .ok obs, .ok (nrc, nm, _, _) =>
      let fm := wpDecodeJitEmitMeta obs.outs[1]!
      if obs.rc.toNat != 4 || fm != ⟨0, 0, 0, false⟩ || nrc != 4 || nm != fm then
        throwError
          "INVALID_MOD ({label}): flat=({obs.rc.toNat}, {repr fm}) native=({nrc}, {repr nm})"
    | r1, r2 => throwError "INVALID_MOD ({label}) failed: flat={repr r1} native={repr r2}"
  IO.println s!"[JitWpA64.EmitC0] All 5 cases + native Arm64 image ({nativeImg.text.size}B) PASS!"

/-! ## 4. Strict `<= std3` Kernel Axiom Audit -/

private theorem jitWpEmitArm64_std3_bundle : True :=
  let _ := @jitWpEmitArm64Cert
  let _ := @jitWpEmitArm64_abiClean
  let _ := @jitWpEmitArm64Real
  let _ := @jitWpEmitArm64_sound
  let _ := @jitWpEmitArm64_metaRel
  let _ := @jitWpEmitArm64_complete
  let _ := @jitWpEmitArm64_exists_returns
  let _ := @jitWpEmitArm64_consistent
  let _ := @jitWpEmitArm64_twoStage_evalFuelFree
  let _ := @jitWpEmitArm64_copyXor_closed_e2e
  True.intro

#assert_std3 jitWpEmitArm64_std3_bundle

end LeanQbeTest.T.LkM2fJitWpA64EmitC0Arm64Test
