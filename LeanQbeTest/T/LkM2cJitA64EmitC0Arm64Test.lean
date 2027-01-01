/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.Accel.Cert
import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.Cert
import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.EmitC0Cert
import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.Targ
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
import LeanQbeTest.T.LkM2cJitA64EmitC0Arm64Common
import LeanQbeTest.T.LkM2cJitA64EmitC0Arm64S0
import LeanQbeTest.T.LkM2cJitA64EmitC0Arm64S1
import LeanQbeTest.T.LkM2cJitA64EmitC0Arm64S2
import LeanQbeTest.T.LkM2cJitA64EmitC0Arm64S3
import LeanQbeTest.T.LkM2cJitA64EmitC0Arm64S4
import LeanQbeTest.T.LkM2cJitA64EmitC0Arm64S5
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.Accel.Cert
meta import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.Cert
meta import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.EmitC0Cert

/-!
# AAPCS64 AArch64 `byteSem` Realization: C0 `LQBA -> AArch64` Emitter (`LkM2cJitA64EmitC0Arm64Test`)

Arch-isolated (`0` `Amd64` / `Kraken.X64` imports, strict `[M6]` private-import leaf test,
`<= std3`):
- 6-shard `arm64_chain_image` compiling all 29 `JitA64.EmitC0` functions to native AArch64 bytes.
- Closed `jitEmitArm64Real : Realization byteSem jitA64EmitUnit` exporting `["jita64_emit"]`.
- Native AArch64 `byteSem` soundness (`JitEmitRel`), exact `jitCompileLqb0` text agreement,
  completeness, totality, and consistency with `#assert_std3` kernel guards.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.LkM2cJitA64EmitC0Arm64Test

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.JitA64
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native
open LeanQbeTest.T.LkM2cJitA64EmitC0Arm64Common
open LeanQbeTest.T.LkM2cJitA64EmitC0Arm64S0
open LeanQbeTest.T.LkM2cJitA64EmitC0Arm64S1
open LeanQbeTest.T.LkM2cJitA64EmitC0Arm64S2
open LeanQbeTest.T.LkM2cJitA64EmitC0Arm64S3
open LeanQbeTest.T.LkM2cJitA64EmitC0Arm64S4
open LeanQbeTest.T.LkM2cJitA64EmitC0Arm64S5

/-! ## 0. Architecture-Isolation Guard (`0` `Amd64` / `Kraken.X64` Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let x64Mods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64"
  if !x64Mods.isEmpty then
    throwError "LkM2cJitA64EmitC0Arm64Test leaked x86-64 imports: {x64Mods.toList}"

/-! ## 1. 6-Shard `arm64_chain_image` & `jitEmitArm64Real` -/

private theorem jitEmitArm64_fns_eq :
    jitA64EmitUnit.mod.fns =
      SegChunks.allFns [s0Cert, s1Cert, s2Cert, s3Cert, s4Cert, s5Cert] := rfl

private theorem ext1_eq : chunksNextExt [] s0Cert.chunks = s1ExtIn := by t_kernel_rfl
private theorem ext2_eq : chunksNextExt s1ExtIn s1Cert.chunks = s2ExtIn := by t_kernel_rfl
private theorem ext3_eq : chunksNextExt s2ExtIn s2Cert.chunks = s3ExtIn := by t_kernel_rfl
private theorem ext4_eq : chunksNextExt s3ExtIn s3Cert.chunks = s4ExtIn := by t_kernel_rfl
private theorem ext5_eq : chunksNextExt s4ExtIn s4Cert.chunks = s5ExtIn := by t_kernel_rfl

private theorem jitEmitArm64_chain :
    CheckedSegGroup.chainedFrom []
      [s0Group, s1Group, s2Group, s3Group, s4Group, s5Group] := by
  refine ⟨rfl, ?_⟩
  dsimp only [s0Group]; rw [ext1_eq]; refine ⟨rfl, ?_⟩
  dsimp only [s1Group]; rw [ext2_eq]; refine ⟨rfl, ?_⟩
  dsimp only [s2Group]; rw [ext3_eq]; refine ⟨rfl, ?_⟩
  dsimp only [s3Group]; rw [ext4_eq]; refine ⟨rfl, ?_⟩
  dsimp only [s4Group]; rw [ext5_eq]; exact ⟨rfl, trivial⟩

private theorem jitEmitArm64_meta :
    checkLinkMeta armLayout
      (SegChunks.allChunks [s0Cert, s1Cert, s2Cert, s3Cert, s4Cert, s5Cert]) = true := by
  t_kernel_rfl

private noncomputable def jitEmitArm64Cert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean jitA64EmitUnit.mod [] [] 0 4096 :=
  LinkedCert.ofCheckedSegGroups
    [s0Group, s1Group, s2Group, s3Group, s4Group, s5Group]
    jitEmitArm64_fns_eq jitEmitArm64_chain jitEmitArm64_meta

private noncomputable def vmCs0 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  s0Cert.chunks

private noncomputable def vmCs1 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  s1Cert.chunks

private noncomputable def vmCs2 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  s2Cert.chunks

private noncomputable def vmCs3 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  s3Cert.chunks

private noncomputable def vmCs4 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  s4Cert.chunks

private noncomputable def vmCs5 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  s5Cert.chunks

private noncomputable def vmDs0 : Kraken.AArch64.Program := chunksCode vmCs0
private noncomputable def vmDs1 : Kraken.AArch64.Program := chunksCode vmCs1
private noncomputable def vmDs2 : Kraken.AArch64.Program := chunksCode vmCs2
private noncomputable def vmDs3 : Kraken.AArch64.Program := chunksCode vmCs3
private noncomputable def vmDs4 : Kraken.AArch64.Program := chunksCode vmCs4
private noncomputable def vmDs5 : Kraken.AArch64.Program := chunksCode vmCs5

private theorem jitEmitArm64Chunks_eq :
    jitEmitArm64Cert.chunks = vmCs0 ++ (vmCs1 ++ (vmCs2 ++ (vmCs3 ++ (vmCs4 ++ vmCs5)))) := rfl

private theorem jitEmitArm64Code_eq_flatten :
    jitEmitArm64Cert.code = [vmDs0, vmDs1, vmDs2, vmDs3, vmDs4, vmDs5].flatten := by
  change chunksCode jitEmitArm64Cert.chunks =
    vmDs0 ++ (vmDs1 ++ (vmDs2 ++ (vmDs3 ++ (vmDs4 ++ (vmDs5 ++ [])))))
  rw [jitEmitArm64Chunks_eq, SegChunks.chunksCode_append, SegChunks.chunksCode_append,
    SegChunks.chunksCode_append, SegChunks.chunksCode_append, SegChunks.chunksCode_append]
  simp only [vmDs0, vmDs1, vmDs2, vmDs3, vmDs4, vmDs5, List.append_nil]

private theorem jitEmitArm64Code_unique : ∀ (i j : Nat) (l : String),
    jitEmitArm64Cert.code[i]? = some (.label l) →
    jitEmitArm64Cert.code[j]? = some (.label l) → i = j := by
  have hpart := checkLinkList_parts jitEmitArm64Cert.linkCheck
  intro i j l hi hj
  have h := compileModule_labelsUnique armLabelClean
    jitEmitArm64Cert.compiled.compileModule_eq hpart.2.2.2.1
    (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨hpart.2.1, hpart.2.2.1⟩) i j l
  simp only [List.map_nil, List.append_nil] at h
  exact h hi hj

arm64_meta_shard vmSk0 := vmDs0
arm64_meta_shard vmSk1 := vmDs1
arm64_meta_shard vmSk2 := vmDs2
arm64_meta_shard vmSk3 := vmDs3
arm64_meta_shard vmSk4 := vmDs4
arm64_meta_shard vmSk5 := vmDs5

arm64_img_meta jitEmitArm64Meta := [vmSk0, vmSk1, vmSk2, vmSk3, vmSk4, vmSk5]
  exports ["jita64_emit"]
  allowDup

arm64_encode_shard vmEnc0 := vmDs0 from jitEmitArm64Meta at 0
arm64_encode_shard vmEnc1 := vmDs1 from jitEmitArm64Meta at 1
arm64_encode_shard vmEnc2 := vmDs2 from jitEmitArm64Meta at 2
arm64_encode_shard vmEnc3 := vmDs3 from jitEmitArm64Meta at 3
arm64_encode_shard vmEnc4 := vmDs4 from jitEmitArm64Meta at 4
arm64_encode_shard vmEnc5 := vmDs5 from jitEmitArm64Meta at 5

arm64_img_lit jitEmitArm64Img := jitEmitArm64Meta
  with [vmEnc0, vmEnc1, vmEnc2, vmEnc3, vmEnc4, vmEnc5]
  exports ["jita64_emit"]

arm64_walk_shard vmWk0 := vmDs0 on jitEmitArm64Img using jitEmitArm64Meta at 0
arm64_walk_shard vmWk1 := vmDs1 on jitEmitArm64Img using jitEmitArm64Meta at 1
arm64_walk_shard vmWk2 := vmDs2 on jitEmitArm64Img using jitEmitArm64Meta at 2
arm64_walk_shard vmWk3 := vmDs3 on jitEmitArm64Img using jitEmitArm64Meta at 3
arm64_walk_shard vmWk4 := vmDs4 on jitEmitArm64Img using jitEmitArm64Meta at 4
arm64_walk_shard vmWk5 := vmDs5 on jitEmitArm64Img using jitEmitArm64Meta at 5

arm64_chain_image jitEmitArm64Img := jitEmitArm64Cert.code
  from [vmDs0, vmDs1, vmDs2, vmDs3, vmDs4, vmDs5]
  with [vmWk0, vmWk1, vmWk2, vmWk3, vmWk4, vmWk5]
  unique jitEmitArm64Code_unique
  proof jitEmitArm64Code_eq_flatten

private theorem abiClean_ds0 : abiClean vmDs0 = true := by t_kernel_rfl
private theorem abiClean_ds1 : abiClean vmDs1 = true := by t_kernel_rfl
private theorem abiClean_ds2 : abiClean vmDs2 = true := by t_kernel_rfl
private theorem abiClean_ds3 : abiClean vmDs3 = true := by t_kernel_rfl
private theorem abiClean_ds4 : abiClean vmDs4 = true := by t_kernel_rfl
private theorem abiClean_ds5 : abiClean vmDs5 = true := by t_kernel_rfl

theorem jitEmitArm64_abiClean : abiClean jitEmitArm64Cert.code = true := by
  rw [jitEmitArm64Code_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, abiClean_append,
    abiClean_ds0, abiClean_ds1, abiClean_ds2, abiClean_ds3, abiClean_ds4, abiClean_ds5,
    Bool.and_self]

private theorem noLitAddr_ds0 : noLitAddrProg vmDs0 = true := by t_kernel_rfl
private theorem noLitAddr_ds1 : noLitAddrProg vmDs1 = true := by t_kernel_rfl
private theorem noLitAddr_ds2 : noLitAddrProg vmDs2 = true := by t_kernel_rfl
private theorem noLitAddr_ds3 : noLitAddrProg vmDs3 = true := by t_kernel_rfl
private theorem noLitAddr_ds4 : noLitAddrProg vmDs4 = true := by t_kernel_rfl
private theorem noLitAddr_ds5 : noLitAddrProg vmDs5 = true := by t_kernel_rfl

private theorem jitEmitArm64_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + jitEmitArm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf jitEmitArm64Img.core base).prog = true :=
  fun base _ => noLitAddrProg_imageHostOf jitEmitArm64Img.core (by
    rw [jitEmitArm64Code_eq_flatten]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, noLitAddrProg_append,
      noLitAddr_ds0, noLitAddr_ds1, noLitAddr_ds2, noLitAddr_ds3, noLitAddr_ds4, noLitAddr_ds5,
      Bool.and_self]) base


noncomputable def jitEmitArm64Real : Realization byteSem jitA64EmitUnit :=
  realizeLinked jitA64EmitUnit jitEmitArm64Cert (by decide)
    jitEmitArm64Img.image jitA64EmitExports
    (ImageOk.of_checkValidNat (checkImageCore_validNat jitEmitArm64Img.core))
    (imageHostOf jitEmitArm64Img.core) jitEmitArm64Img.hosts
    jitEmitArm64_abiClean jitEmitArm64_noLitAddr

theorem jitEmitArm64_sound {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs}
    (hlen : progBs.length < maxArenaLen) (hw4 : 4 ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hret : jitEmitArm64Real.image.Returns byteSem "jita64_emit"
      (jitA64EmitAbi outCap workWords) #[progBs] obs) :
    jitA64EmitPost outCap workWords #[progBs] obs :=
  jitA64Emit_realized_sound jitEmitArm64Real (by decide) hlen hw4 hfit hret

theorem jitEmitArm64_metaRel {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs}
    (hlen : progBs.length < maxArenaLen) (hws : jitA64EmitWsWords progBs.length ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hret : jitEmitArm64Real.image.Returns byteSem "jita64_emit"
      (jitA64EmitAbi outCap workWords) #[progBs] obs) :
    JitEmitMetaRel progBs outCap obs.rc.toNat (decodeJitEmitMeta obs.outs[1]!) obs.outs[0]! :=
  jitA64Emit_realized_meta jitEmitArm64Real (by decide) hlen hws hfit hret

theorem jitEmitArm64_complete {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs}
    {img : CodeImage}
    (hlen : progBs.length < maxArenaLen) (hws : jitA64EmitWsWords progBs.length ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hret : jitEmitArm64Real.image.Returns byteSem "jita64_emit"
      (jitA64EmitAbi outCap workWords) #[progBs] obs)
    (hc : jitCompileLqb0 (JitCommon.encodeBytesU8 progBs) = .ok img)
    (hcap : img.text.size ≤ outCap) :
    obs.rc.toNat = emitStatusOk ∧
    (decodeJitEmitMeta obs.outs[1]!).totalBytes = img.text.size ∧
    obs.outs[0]!.take img.text.size = img.text.toList :=
  jitA64Emit_realized_complete jitEmitArm64Real (by decide) hlen hws hfit hret hc hcap

theorem jitEmitArm64_exists_returns {progBs : List UInt8} {outCap workWords : Nat}
    (hlen : progBs.length < maxArenaLen) (hw4 : 4 ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes) :
    ∃ obs,
      jitEmitArm64Real.image.Returns byteSem "jita64_emit" (jitA64EmitAbi outCap workWords)
        #[progBs] obs ∧
      (jitA64EmitProc outCap workWords hw4).Returns #[progBs] obs ∧
      jitA64EmitPost outCap workWords #[progBs] obs :=
  jitA64Emit_realized_exists_returns jitEmitArm64Real (by decide) hlen hw4 hfit

theorem jitEmitArm64_consistent {outCap workWords : Nat} (hw4 : 4 ≤ workWords)
    (hfit : outCap + 8 * workWords ≤ maxNativeArenaBytes) :
    ¬ QbeCallSpec jitA64EmitUnit "jita64_emit" (jitA64EmitAbi outCap workWords)
        (jitA64EmitDom outCap workWords) (fun _ _ => False) :=
  jitA64Emit_realized_consistent jitEmitArm64Real (by decide) (progBs := [])
    (by decide) hw4 (by simpa using hfit)

/-- Closed two-stage Stage-T2 end-to-end reflection witness: native AArch64 `jita64_emit`
returning `rc = 0` + native AArch64 execution of the emitted bytes under `(meta.effOutLen,
meta.effMaxDepth)` returning `status = 0` unconditionally reflects into `runSafeLqb0` /
`Det.CallSpec` / `Det.evalFuelFree` with ZERO `decodeMod0` or termination assumptions! -/
theorem jitEmitArm64_twoStage_reflect {progBs inBs : List UInt8}
    {outCap workWords scrLen fuel : Nat} {emitObs jitObs : NativeObs} {out : Nat × Nat}
    (hlen : progBs.length < maxArenaLen) (hws : jitA64EmitWsWords progBs.length ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hEmit : jitEmitArm64Real.image.Returns byteSem "jita64_emit"
      (jitA64EmitAbi outCap workWords) #[progBs] emitObs)
    (hrc0 : emitObs.rc.toNat = emitStatusOk)
    (hdom : jitFuelDomTotal
      (match decodeMod0 (JitCommon.encodeBytesU8 progBs) with | none => trapMod0 | some p => p)
      inBs.length scrLen fuel #[inBs] = true)
    (hJit :
      let meta_ := decodeJitEmitMeta emitObs.outs[1]!
      (jitA64Backend.mkCodeImage (emitObs.outs[0]!.take meta_.totalBytes)).Returns byteSem
        jitEntrySym
        (jitAbiFuel inBs.length meta_.effOutLen scrLen meta_.effMaxDepth fuel) #[inBs] jitObs)
    (hok : decodeJitOk inBs.length (decodeJitEmitMeta emitObs.outs[1]!).effOutLen jitObs =
      some out) :
    (decodeJitEmitMeta emitObs.outs[1]!).validHeader = true ∧
    runSafeLqb0 (JitCommon.encodeBytesU8 progBs) (JitCommon.encodeBytesU8 inBs) scrLen fuel =
      .ok out ∧
    CallSpec (JitCommon.encodeBytesU8 progBs) (JitCommon.encodeBytesU8 inBs) scrLen (Eq out) ∧
    (∀ h : ∃ e, (runSafeLqb0 (JitCommon.encodeBytesU8 progBs) (JitCommon.encodeBytesU8 inBs)
        scrLen (2 ^ e)).isOk,
      evalFuelFree (JitCommon.encodeBytesU8 progBs) (JitCommon.encodeBytesU8 inBs) scrLen h =
        out) :=
  jitA64Backend.emitC0_meta_returns_ok_reflect
    (jitEmitArm64_metaRel hlen hws hfit hEmit) hrc0 hdom hJit hok

/-- Closed hypothesis-free Stage-T2 existence witness on `progCopyXor` (Wave 6 P0-3):
proves there exist conforming native AArch64 observations `emitObs` and `jitObs` such that
`jita64_emit` succeeds with `rc = 0`, writes verified metadata `(effOutLen = 4, effMaxDepth = 4,
validHeader = true)`, and running the emitted bytes returns `status = 0` with `(4, sampleOutBuf)`.
-/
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

theorem jitEmitArm64_copyXor_closed_e2e :
    ∃ (emitObs jitObs : NativeObs),
      jitEmitArm64Real.image.Returns byteSem "jita64_emit"
        (jitA64EmitAbi 4096 128) #[copyXorBytes] emitObs ∧
      emitObs.rc.toNat = emitStatusOk ∧
      let meta_ := decodeJitEmitMeta emitObs.outs[1]!
      meta_.effOutLen = 4 ∧ meta_.effMaxDepth = 4 ∧ meta_.validHeader = true ∧
      (jitA64Backend.mkCodeImage (emitObs.outs[0]!.take meta_.totalBytes)).Returns byteSem
        jitEntrySym
        (jitAbiFuel 4 meta_.effOutLen 8 meta_.effMaxDepth 128)
        #[[0x10, 0x20, 0x30, 0x40]] jitObs ∧
      decodeJitOk 4 meta_.effOutLen jitObs = some (4, sampleOutBuf) := by
  have hlenEq : copyXorBytes.length = 8 * (encodeMod0Words progCopyXor).length :=
    copyXorBytes_info.2
  have hlen : copyXorBytes.length < maxArenaLen := by rw [hlenEq]; decide
  have hws : jitA64EmitWsWords copyXorBytes.length ≤ 128 := by rw [hlenEq]; decide
  have hfit : copyXorBytes.length + 4096 + 8 * 128 ≤ maxNativeArenaBytes := by rw [hlenEq]; decide
  obtain ⟨emitObs, hEmit, _, _⟩ := jitEmitArm64_exists_returns (progBs := copyXorBytes)
    (outCap := 4096) (workWords := 128) hlen (by decide) hfit
  have hmeta := jitEmitArm64_metaRel hlen hws hfit hEmit
  have hcompEx : ∃ img, jitCompileLqb0 (JitCommon.encodeBytesU8 copyXorBytes) = .ok img := by
    rw [copyXorBytes_info.1]
    exact jitCompileLqb0_ok (p := progCopyXor) rfl (by decide)
  obtain ⟨img, hcomp⟩ := hcompEx
  have hszLe : img.text.size ≤ 4096 := by
    have hcomp' : jitCompileMod progCopyXor = .ok img := by
      rw [copyXorBytes_info.1] at hcomp; unfold jitCompileLqb0 at hcomp
      have hd : decodeMod0 (encodeMod0 progCopyXor) = some progCopyXor := rfl
      rwa [hd] at hcomp
    have hcode := jitCompileMod_codeOk hcomp'
    have h1 := hcode.2.2.1
    rw [lowerMod_length] at h1
    have hle : totalArmInstrs (sfiWrap progCopyXor) ≤ 1024 := by decide
    omega
  have ⟨hrc0, _, _⟩ := jitEmitArm64_complete hlen hws hfit hEmit hcomp hszLe
  obtain ⟨img', hcomp', _, hImgEq, hSpec⟩ := jitA64Backend.emitC0_meta_exec_sound hmeta hrc0
  have hdec : decodeMod0 (JitCommon.encodeBytesU8 copyXorBytes) = some progCopyXor := by
    rw [copyXorBytes_info.1]; rfl
  have hdom : jitFuelDomTotal progCopyXor 4 8 128 #[[0x10, 0x20, 0x30, 0x40]] = true := by decide
  have hSpec' := hSpec 4 8 128
  simp only [hdec] at hSpec'
  obtain ⟨jitObs, hJit, hRel⟩ := CodeImage.exists_returns_of_spec hSpec' hdom
  have hrun : runSafeMod0 (sfiWrap progCopyXor) (JitCommon.encodeBytesU8 [0x10, 0x20, 0x30, 0x40])
      8 128 = .ok (4, sampleOutBuf) := rfl
  have hmatch : match runSafeMod0 (sfiWrap progCopyXor)
        (JitCommon.encodeBytesU8 [0x10, 0x20, 0x30, 0x40]) 8 128 with
      | .ok (rc, outBuf) =>
        JitCommon.decodeU64LE jitObs.outs[1]! = 0 ∧ jitObs.rc.toNat = rc ∧
          JitCommon.encodeBytesU8 ((jitObs.outs[0]!.drop 4).take (sfiWrap progCopyXor).outLen) =
            outBuf
      | .stuck => JitCommon.decodeU64LE jitObs.outs[1]! = 1 ∧ jitObs.rc = 0#64
      | .outOfFuel => JitCommon.decodeU64LE jitObs.outs[1]! = 2 ∧ jitObs.rc = 0#64 :=
    hRel.2.2.2
  rw [hrun] at hmatch
  obtain ⟨hst0, hrcJ, houtJ⟩ := hmatch
  have houtEq : (decodeJitEmitMeta emitObs.outs[1]!).effOutLen = 4 := by
    rw [hmeta.1]; unfold emitMod; rw [hdec]; decide
  have hdepEq : (decodeJitEmitMeta emitObs.outs[1]!).effMaxDepth = 4 := by
    rw [hmeta.2.1]; unfold emitMod; rw [hdec]; decide
  have hvalEq : (decodeJitEmitMeta emitObs.outs[1]!).validHeader = true := by
    rw [hmeta.2.2.1]; unfold wireHeaderOk; rw [hdec]; decide
  have hdecOk : decodeJitOk 4 (decodeJitEmitMeta emitObs.outs[1]!).effOutLen jitObs =
      some (4, sampleOutBuf) := by
    rw [houtEq]
    unfold decodeJitOk
    simp only [hRel.1, hst0, beq_self_eq_true, Bool.and_self, ↓reduceIte, hrcJ]
    exact congrArg some (Prod.ext rfl (by exact houtJ))
  exact ⟨emitObs, jitObs, hEmit, hrc0, houtEq, hdepEq, hvalEq, hJit, hdecOk⟩

/-! ## 2. Concrete Computable Stage-T2 `runJitA64EmitQbeBA` Edge-Case Checks (`#eval`) -/

#eval show Lean.CoreM Unit from do
  -- 1. Valid wrapped module (`progCopyXor`): rc = 0, exact byte-for-byte match + 4-word metadata
  match runJitA64EmitQbeBA copyXorBytes 4096 128 200000 with
  | .ok obs =>
    let m := decodeJitEmitMeta obs.outs[1]!
    if obs.rc.toNat != 0 || m.effOutLen != 4 || m.effMaxDepth != 4 || !m.validHeader then
      throwError "progCopyXor meta mismatch: rc={obs.rc.toNat} meta={repr m}"
    match jitCompileLqb0 (encodeMod0 progCopyXor) with
    | .ok img =>
      if m.totalBytes != img.text.size || obs.outs[0]!.take m.totalBytes != img.text.toList then
        throwError "progCopyXor emitted bytes mismatch!"
    | .error e => throwError "jitCompileLqb0 failed: {e}"
  | r => throwError "runJitA64EmitQbeBA progCopyXor failed: {repr r}"
  -- 2. Already-`ModuleOk` fast path (`sfi_copy_mod`)
  let wrappedBs := LeanQbe.T.Native.decodeBytes (encodeMod0 (sfiWrap progCopyXor))
  match runJitA64EmitQbeBA wrappedBs 4096 128 200000 with
  | .ok obs =>
    let m := decodeJitEmitMeta obs.outs[1]!
    if obs.rc.toNat != 0 || !m.validHeader then
      throwError "fast-path ModuleOk failed: rc={obs.rc.toNat} meta={repr m}"
    match jitCompileLqb0 (encodeMod0 (sfiWrap progCopyXor)) with
    | .ok img =>
      if m.totalBytes != img.text.size || obs.outs[0]!.take m.totalBytes != img.text.toList then
        throwError "fast-path ModuleOk bytes mismatch!"
    | .error e => throwError "jitCompileLqb0 wrapped failed: {e}"
  | r => throwError "runJitA64EmitQbeBA fast-path failed: {repr r}"
  -- 3. `OUT_TOO_SMALL` (`rc = 2`): reports needed `totalBytes` in `work_ptr[0]` for 1-retry sizing!
  match runJitA64EmitQbeBA copyXorBytes 16 128 200000 with
  | .ok obs =>
    let m := decodeJitEmitMeta obs.outs[1]!
    match jitCompileLqb0 (encodeMod0 progCopyXor) with
    | .ok img =>
      if obs.rc.toNat != 2 || m.totalBytes != img.text.size || m.effOutLen != 4 then
        throwError "OUT_TOO_SMALL mismatch: rc={obs.rc.toNat} meta={repr m} need={img.text.size}"
    | .error e => throwError "jitCompileLqb0 failed: {e}"
  | r => throwError "runJitA64EmitQbeBA OUT_TOO_SMALL failed: {repr r}"
  -- 4. `WORK_TOO_SMALL` (`rc = 3`): undersized workspace (`4` words) cleanly rejected
  match runJitA64EmitQbeBA copyXorBytes 4096 4 200000 with
  | .ok obs =>
    let m := decodeJitEmitMeta obs.outs[1]!
    if obs.rc.toNat != 3 || m != ⟨0, 0, 0, false⟩ then
      throwError "WORK_TOO_SMALL mismatch: rc={obs.rc.toNat} meta={repr m}"
  | r => throwError "runJitA64EmitQbeBA WORK_TOO_SMALL failed: {repr r}"
  -- 5. Malformed wire bytes (`validHeader = false`, fail-closed to `trapMod0`)
  match runJitA64EmitQbeBA [0, 1, 2, 3, 4, 5, 6, 7] 4096 4 200000 with
  | .ok obs =>
    let m := decodeJitEmitMeta obs.outs[1]!
    if obs.rc.toNat != 0 || m.effOutLen != 0 || m.effMaxDepth != 0 || m.validHeader then
      throwError "malformed fallback meta mismatch: rc={obs.rc.toNat} meta={repr m}"
    match jitCompileMod trapMod0 with
    | .ok img =>
      if m.totalBytes != img.text.size || obs.outs[0]!.take m.totalBytes != img.text.toList then
        throwError "malformed fallback bytes mismatch!"
    | .error e => throwError "jitCompileMod trapMod0 failed: {e}"
  | r => throwError "runJitA64EmitQbeBA malformed failed: {repr r}"

/-! ## 3. Strict `<= std3` Kernel Axiom Audit -/

/-- Single-pass `<= std3` audit bundle covering the AArch64 certificate, image proofs,
realization, Stage T2 two-stage reflection, and closed hypothesis-free E2E witness. -/
private theorem jitEmitArm64_std3_bundle : True :=
  let _ := @jitEmitArm64Cert
  let _ := @jitEmitArm64_abiClean
  let _ := @jitEmitArm64Real
  let _ := @jitEmitArm64_sound
  let _ := @jitEmitArm64_metaRel
  let _ := @jitEmitArm64_complete
  let _ := @jitEmitArm64_exists_returns
  let _ := @jitEmitArm64_consistent
  let _ := @jitEmitArm64_twoStage_reflect
  let _ := @jitEmitArm64_copyXor_closed_e2e
  True.intro

#assert_std3 jitEmitArm64_std3_bundle

end LeanQbeTest.T.LkM2cJitA64EmitC0Arm64Test
