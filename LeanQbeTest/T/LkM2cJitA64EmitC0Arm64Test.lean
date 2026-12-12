/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.Accel.Cert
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

private noncomputable def vmDs0 : _root_.Program := chunksCode vmCs0
private noncomputable def vmDs1 : _root_.Program := chunksCode vmCs1
private noncomputable def vmDs2 : _root_.Program := chunksCode vmCs2
private noncomputable def vmDs3 : _root_.Program := chunksCode vmCs3
private noncomputable def vmDs4 : _root_.Program := chunksCode vmCs4
private noncomputable def vmDs5 : _root_.Program := chunksCode vmCs5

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

theorem jitEmitArm64_sound {progBs : List UInt8} {outCap wsLen : Nat} {obs : NativeObs}
    (hlen : progBs.length < maxArenaLen) (hws : jitA64EmitWsWords progBs.length ≤ wsLen)
    (hfit : progBs.length + outCap + 8 * wsLen ≤ maxNativeArenaBytes)
    (hret : jitEmitArm64Real.image.Returns byteSem "jita64_emit" (jitA64EmitAbi outCap wsLen)
      #[progBs] obs) :
    obs.outs.size = 1 ∧ JitEmitRel progBs outCap obs.rc.toNat obs.outs[0]! :=
  jitA64Emit_realized_sound jitEmitArm64Real (by decide) hlen hws hfit hret

theorem jitEmitArm64_text {progBs : List UInt8} {outCap wsLen : Nat} {obs : NativeObs}
    (hlen : progBs.length < maxArenaLen) (hws : jitA64EmitWsWords progBs.length ≤ wsLen)
    (hfit : progBs.length + outCap + 8 * wsLen ≤ maxNativeArenaBytes)
    (hret : jitEmitArm64Real.image.Returns byteSem "jita64_emit" (jitA64EmitAbi outCap wsLen)
      #[progBs] obs)
    (hnz : obs.rc.toNat ≠ 0) :
    ∃ img, jitCompileLqb0 (CoreVM.encodeBytesU8 progBs) = .ok img ∧
      img.text.size ≤ outCap ∧ obs.rc.toNat = img.text.size ∧
      obs.outs[0]!.take obs.rc.toNat = img.text.toList :=
  jitA64Emit_realized_text jitEmitArm64Real (by decide) hlen hws hfit hret hnz

theorem jitEmitArm64_complete {progBs : List UInt8} {outCap wsLen : Nat} {obs : NativeObs}
    {img : CodeImage}
    (hlen : progBs.length < maxArenaLen) (hws : jitA64EmitWsWords progBs.length ≤ wsLen)
    (hfit : progBs.length + outCap + 8 * wsLen ≤ maxNativeArenaBytes)
    (hret : jitEmitArm64Real.image.Returns byteSem "jita64_emit" (jitA64EmitAbi outCap wsLen)
      #[progBs] obs)
    (hc : jitCompileLqb0 (CoreVM.encodeBytesU8 progBs) = .ok img)
    (hcap : img.text.size ≤ outCap) :
    obs.rc.toNat = img.text.size ∧ obs.outs[0]!.take obs.rc.toNat = img.text.toList :=
  jitA64Emit_realized_complete jitEmitArm64Real (by decide) hlen hws hfit hret hc hcap

theorem jitEmitArm64_exists_returns {progBs : List UInt8} {outCap wsLen : Nat}
    (hlen : progBs.length < maxArenaLen) (hws : jitA64EmitWsWords progBs.length ≤ wsLen)
    (hfit : progBs.length + outCap + 8 * wsLen ≤ maxNativeArenaBytes) :
    ∃ obs,
      jitEmitArm64Real.image.Returns byteSem "jita64_emit" (jitA64EmitAbi outCap wsLen)
        #[progBs] obs ∧
      (jitA64EmitProc outCap wsLen).Returns #[progBs] obs ∧
      jitA64EmitPost outCap #[progBs] obs :=
  jitA64Emit_realized_exists_returns jitEmitArm64Real (by decide) hlen hws hfit

theorem jitEmitArm64_consistent {outCap wsLen : Nat} (hws : 4 ≤ wsLen)
    (hfit : outCap + 8 * wsLen ≤ maxNativeArenaBytes) :
    ¬ QbeCallSpec jitA64EmitUnit "jita64_emit" (jitA64EmitAbi outCap wsLen)
        (jitA64EmitDom outCap wsLen) (fun _ _ => False) :=
  jitA64Emit_realized_consistent jitEmitArm64Real (by decide) (progBs := [])
    (by decide) (by simpa [jitA64EmitWsWords] using hws) (by simpa using hfit)

/-! ## 2. Strict `<= std3` Kernel Axiom Audit -/

/-- Single-pass `<= std3` audit bundle covering the AArch64 certificate, image proofs,
realization, and behavioral theorems in one kernel closure scan. -/
private theorem jitEmitArm64_std3_bundle : True :=
  let _ := @jitEmitArm64Cert
  let _ := @jitEmitArm64_abiClean
  let _ := @jitEmitArm64Real
  let _ := @jitEmitArm64_sound
  let _ := @jitEmitArm64_text
  let _ := @jitEmitArm64_complete
  let _ := @jitEmitArm64_exists_returns
  let _ := @jitEmitArm64_consistent
  True.intro

#assert_std3 jitEmitArm64_std3_bundle

end LeanQbeTest.T.LkM2cJitA64EmitC0Arm64Test
