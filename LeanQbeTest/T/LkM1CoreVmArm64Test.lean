/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.Accel.Cert
import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Cert
import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.Targ
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Cert

/-!
# AAPCS64 AArch64 `byteSem` Realization: `CoreVM` 30-Opcode Interpreter (`LkM1CoreVmArm64Test`)

Arch-isolated (`0` `Amd64` / `Kraken.X64` imports, strict `[M6]` private-import leaf test,
`<= std3`):
- 6-shard `arm64_chain_image` compiling all 15 `CoreVM` functions to native AArch64 machine bytes.
- Closed `coreVmArm64Real : Realization byteSem coreVmUnit` exporting `["lqb0_exec"]`.
- Native AArch64 `byteSem` soundness, totality, consistency, `evalFuelFree` refinement, and
  `LK-S0` `SoundInterp` plug-in (`coreVmArm64Interp`) with `#assert_std3` kernel guards.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.LkM1CoreVmArm64Test

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

/-! ## 0. Architecture-Isolation Guard (`0` `Amd64` / `Kraken.X64` Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let x64Mods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64"
  if !x64Mods.isEmpty then
    throwError "LkM1CoreVmArm64Test leaked x86-64 imports: {x64Mods.toList}"

/-! ## 1. 6-Shard `arm64_chain_image` & `coreVmArm64Real` -/

open scoped LeanQbe.T in
linked_seg_cert! coreVmArm64Cert
  armTarget armLayout armLegalTarget armLabelClean coreVmUnit.mod
  (hints := live) (chunkSize := 1) (maxBound := 4096) (staged := true)

private noncomputable def vmCs0 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨coreVmArm64Cert.aux.c0_ext, coreVmArm64Cert.aux.c0_fns,
      coreVmArm64Cert.aux.c0_hints, 4096, coreVmArm64Cert.aux.c0_compiled⟩
  , ⟨coreVmArm64Cert.aux.c1_ext, coreVmArm64Cert.aux.c1_fns,
      coreVmArm64Cert.aux.c1_hints, 4096, coreVmArm64Cert.aux.c1_compiled⟩
  , ⟨coreVmArm64Cert.aux.c2_ext, coreVmArm64Cert.aux.c2_fns,
      coreVmArm64Cert.aux.c2_hints, 4096, coreVmArm64Cert.aux.c2_compiled⟩
  , ⟨coreVmArm64Cert.aux.c3_ext, coreVmArm64Cert.aux.c3_fns,
      coreVmArm64Cert.aux.c3_hints, 4096, coreVmArm64Cert.aux.c3_compiled⟩ ]

private noncomputable def vmCs1 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨coreVmArm64Cert.aux.c4_ext, coreVmArm64Cert.aux.c4_fns,
      coreVmArm64Cert.aux.c4_hints, 4096, coreVmArm64Cert.aux.c4_compiled⟩
  , ⟨coreVmArm64Cert.aux.c5_ext, coreVmArm64Cert.aux.c5_fns,
      coreVmArm64Cert.aux.c5_hints, 4096, coreVmArm64Cert.aux.c5_compiled⟩
  , ⟨coreVmArm64Cert.aux.c6_ext, coreVmArm64Cert.aux.c6_fns,
      coreVmArm64Cert.aux.c6_hints, 4096, coreVmArm64Cert.aux.c6_compiled⟩ ]

private noncomputable def vmCs2 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨coreVmArm64Cert.aux.c7_ext, coreVmArm64Cert.aux.c7_fns,
      coreVmArm64Cert.aux.c7_hints, 4096, coreVmArm64Cert.aux.c7_compiled⟩
  , ⟨coreVmArm64Cert.aux.c8_ext, coreVmArm64Cert.aux.c8_fns,
      coreVmArm64Cert.aux.c8_hints, 4096, coreVmArm64Cert.aux.c8_compiled⟩
  , ⟨coreVmArm64Cert.aux.c9_ext, coreVmArm64Cert.aux.c9_fns,
      coreVmArm64Cert.aux.c9_hints, 4096, coreVmArm64Cert.aux.c9_compiled⟩ ]

private noncomputable def vmCs3 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨coreVmArm64Cert.aux.c10_ext, coreVmArm64Cert.aux.c10_fns,
      coreVmArm64Cert.aux.c10_hints, 4096, coreVmArm64Cert.aux.c10_compiled⟩
  , ⟨coreVmArm64Cert.aux.c11_ext, coreVmArm64Cert.aux.c11_fns,
      coreVmArm64Cert.aux.c11_hints, 4096, coreVmArm64Cert.aux.c11_compiled⟩ ]

private noncomputable def vmCs4 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨coreVmArm64Cert.aux.c12_ext, coreVmArm64Cert.aux.c12_fns,
      coreVmArm64Cert.aux.c12_hints, 4096, coreVmArm64Cert.aux.c12_compiled⟩ ]

private noncomputable def vmCs5 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨coreVmArm64Cert.aux.c13_ext, coreVmArm64Cert.aux.c13_fns,
      coreVmArm64Cert.aux.c13_hints, 4096, coreVmArm64Cert.aux.c13_compiled⟩
  , ⟨coreVmArm64Cert.aux.c14_ext, coreVmArm64Cert.aux.c14_fns,
      coreVmArm64Cert.aux.c14_hints, 4096, coreVmArm64Cert.aux.c14_compiled⟩ ]

private noncomputable def vmDs0 : Kraken.AArch64.Program := chunksCode vmCs0
private noncomputable def vmDs1 : Kraken.AArch64.Program := chunksCode vmCs1
private noncomputable def vmDs2 : Kraken.AArch64.Program := chunksCode vmCs2
private noncomputable def vmDs3 : Kraken.AArch64.Program := chunksCode vmCs3
private noncomputable def vmDs4 : Kraken.AArch64.Program := chunksCode vmCs4
private noncomputable def vmDs5 : Kraken.AArch64.Program := chunksCode vmCs5

private theorem coreVmArm64Chunks_eq :
    coreVmArm64Cert.chunks = vmCs0 ++ (vmCs1 ++ (vmCs2 ++ (vmCs3 ++ (vmCs4 ++ vmCs5)))) := rfl

private theorem coreVmArm64Code_eq_flatten :
    coreVmArm64Cert.code = [vmDs0, vmDs1, vmDs2, vmDs3, vmDs4, vmDs5].flatten := by
  change chunksCode coreVmArm64Cert.chunks =
    vmDs0 ++ (vmDs1 ++ (vmDs2 ++ (vmDs3 ++ (vmDs4 ++ (vmDs5 ++ [])))))
  rw [coreVmArm64Chunks_eq, SegChunks.chunksCode_append, SegChunks.chunksCode_append,
    SegChunks.chunksCode_append, SegChunks.chunksCode_append, SegChunks.chunksCode_append]
  simp only [vmDs0, vmDs1, vmDs2, vmDs3, vmDs4, vmDs5, List.append_nil]

private theorem coreVmArm64Code_unique : ∀ (i j : Nat) (l : String),
    coreVmArm64Cert.code[i]? = some (.label l) →
    coreVmArm64Cert.code[j]? = some (.label l) → i = j := by
  have hpart := checkLinkList_parts coreVmArm64Cert.linkCheck
  intro i j l hi hj
  have h := compileModule_labelsUnique armLabelClean
    coreVmArm64Cert.compiled.compileModule_eq hpart.2.2.2.1
    (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨hpart.2.1, hpart.2.2.1⟩) i j l
  simp only [List.map_nil, List.append_nil] at h
  exact h hi hj

arm64_meta_shard vmSk0 := vmDs0
arm64_meta_shard vmSk1 := vmDs1
arm64_meta_shard vmSk2 := vmDs2
arm64_meta_shard vmSk3 := vmDs3
arm64_meta_shard vmSk4 := vmDs4
arm64_meta_shard vmSk5 := vmDs5

arm64_img_meta coreVmArm64Meta := [vmSk0, vmSk1, vmSk2, vmSk3, vmSk4, vmSk5]
  exports ["lqb0_exec"]
  allowDup

arm64_encode_shard vmEnc0 := vmDs0 from coreVmArm64Meta at 0
arm64_encode_shard vmEnc1 := vmDs1 from coreVmArm64Meta at 1
arm64_encode_shard vmEnc2 := vmDs2 from coreVmArm64Meta at 2
arm64_encode_shard vmEnc3 := vmDs3 from coreVmArm64Meta at 3
arm64_encode_shard vmEnc4 := vmDs4 from coreVmArm64Meta at 4
arm64_encode_shard vmEnc5 := vmDs5 from coreVmArm64Meta at 5

arm64_img_lit coreVmArm64Img := coreVmArm64Meta
  with [vmEnc0, vmEnc1, vmEnc2, vmEnc3, vmEnc4, vmEnc5]
  exports ["lqb0_exec"]

arm64_walk_shard vmWk0 := vmDs0 on coreVmArm64Img using coreVmArm64Meta at 0
arm64_walk_shard vmWk1 := vmDs1 on coreVmArm64Img using coreVmArm64Meta at 1
arm64_walk_shard vmWk2 := vmDs2 on coreVmArm64Img using coreVmArm64Meta at 2
arm64_walk_shard vmWk3 := vmDs3 on coreVmArm64Img using coreVmArm64Meta at 3
arm64_walk_shard vmWk4 := vmDs4 on coreVmArm64Img using coreVmArm64Meta at 4
arm64_walk_shard vmWk5 := vmDs5 on coreVmArm64Img using coreVmArm64Meta at 5

arm64_chain_image coreVmArm64Img := coreVmArm64Cert.code
  from [vmDs0, vmDs1, vmDs2, vmDs3, vmDs4, vmDs5]
  with [vmWk0, vmWk1, vmWk2, vmWk3, vmWk4, vmWk5]
  unique coreVmArm64Code_unique
  proof coreVmArm64Code_eq_flatten

private theorem abiClean_ds0 : abiClean vmDs0 = true := by t_kernel_rfl
private theorem abiClean_ds1 : abiClean vmDs1 = true := by t_kernel_rfl
private theorem abiClean_ds2 : abiClean vmDs2 = true := by t_kernel_rfl
private theorem abiClean_ds3 : abiClean vmDs3 = true := by t_kernel_rfl
private theorem abiClean_ds4 : abiClean vmDs4 = true := by t_kernel_rfl
private theorem abiClean_ds5 : abiClean vmDs5 = true := by t_kernel_rfl

theorem coreVmArm64_abiClean : abiClean coreVmArm64Cert.code = true := by
  rw [coreVmArm64Code_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, abiClean_append,
    abiClean_ds0, abiClean_ds1, abiClean_ds2, abiClean_ds3, abiClean_ds4, abiClean_ds5,
    Bool.and_self]

private theorem noLitAddr_ds0 : noLitAddrProg vmDs0 = true := by t_kernel_rfl
private theorem noLitAddr_ds1 : noLitAddrProg vmDs1 = true := by t_kernel_rfl
private theorem noLitAddr_ds2 : noLitAddrProg vmDs2 = true := by t_kernel_rfl
private theorem noLitAddr_ds3 : noLitAddrProg vmDs3 = true := by t_kernel_rfl
private theorem noLitAddr_ds4 : noLitAddrProg vmDs4 = true := by t_kernel_rfl
private theorem noLitAddr_ds5 : noLitAddrProg vmDs5 = true := by t_kernel_rfl

private theorem coreVmArm64_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + coreVmArm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf coreVmArm64Img.core base).prog = true :=
  fun base _ => noLitAddrProg_imageHostOf coreVmArm64Img.core (by
    rw [coreVmArm64Code_eq_flatten]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, noLitAddrProg_append,
      noLitAddr_ds0, noLitAddr_ds1, noLitAddr_ds2, noLitAddr_ds3, noLitAddr_ds4, noLitAddr_ds5,
      Bool.and_self]) base

noncomputable def coreVmArm64Real : Realization byteSem coreVmUnit :=
  realizeLinked coreVmUnit coreVmArm64Cert (by decide)
    coreVmArm64Img.image coreVmExports
    (ImageOk.of_checkValidNat (checkImageCore_validNat coreVmArm64Img.core))
    (imageHostOf coreVmArm64Img.core) coreVmArm64Img.hosts
    coreVmArm64_abiClean coreVmArm64_noLitAddr

noncomputable def coreVmArm64FuelInterp : SoundFuelInterp :=
  coreVmRealizedFuelInterp coreVmArm64Real (by decide)

noncomputable def coreVmArm64Interp : SoundInterp :=
  coreVmRealizedInterp coreVmArm64Real (by decide)

theorem coreVmArm64_sound {progBs inBs : List UInt8}
    {scrLen fuel workLen : Nat} {obs : NativeObs}
    (hscr64 : scrLen < u64Mod) (hfuel64 : fuel < u64Mod) (hwork64 : workLen < u64Mod)
    (hfit : progBs.length + inBs.length + 24 + workLen ≤ maxNativeArenaBytes)
    (hret : coreVmArm64Real.image.Returns byteSem "lqb0_exec" (coreVmExecAbi workLen)
      #[progBs, inBs, encodeCoreVmCfg scrLen fuel workLen] obs) :
    obs.outs.size = 1 ∧
    CoreVmExecRel progBs inBs scrLen fuel workLen obs.rc obs.outs[0]! :=
  coreVm_realized_sound coreVmArm64Real (by decide) hscr64 hfuel64 hwork64 hfit hret

theorem coreVmArm64_ok_eq_evalFuelFree {progBs inBs : List UInt8}
    {scrLen fuel workLen : Nat} {obs : NativeObs}
    (hscr64 : scrLen < u64Mod) (hfuel64 : fuel < u64Mod) (hwork64 : workLen < u64Mod)
    (hfit : progBs.length + inBs.length + 24 + workLen ≤ maxNativeArenaBytes)
    (hret : coreVmArm64Real.image.Returns byteSem "lqb0_exec" (coreVmExecAbi workLen)
      #[progBs, inBs, encodeCoreVmCfg scrLen fuel workLen] obs)
    (hok : obs.rc = lqb0StatusOk)
    (h : ∃ e, (runSafeLqb0 (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen (2 ^ e)).isOk) :
    decodeCoreVmOk inBs.length obs =
      some (evalFuelFree (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen h) :=
  coreVm_realized_ok_eq_evalFuelFree coreVmArm64Real (by decide)
    hscr64 hfuel64 hwork64 hfit hret hok h

theorem coreVmArm64_ok_reflect {progBs inBs : List UInt8}
    {scrLen fuel workLen : Nat} {obs : NativeObs}
    (hscr64 : scrLen < u64Mod) (hfuel64 : fuel < u64Mod) (hwork64 : workLen < u64Mod)
    (hfit : progBs.length + inBs.length + 24 + workLen ≤ maxNativeArenaBytes)
    (hret : coreVmArm64Real.image.Returns byteSem "lqb0_exec" (coreVmExecAbi workLen)
      #[progBs, inBs, encodeCoreVmCfg scrLen fuel workLen] obs)
    (hok : obs.rc = lqb0StatusOk) :
    ∃ out,
      decodeCoreVmOk inBs.length obs = some out ∧
      CallSpec (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen (Eq out) :=
  coreVm_realized_ok_reflect coreVmArm64Real (by decide) hscr64 hfuel64 hwork64 hfit hret hok

theorem coreVmArm64_exists_returns {progBs inBs : List UInt8} {scrLen fuel workLen : Nat}
    (hwork64 : workLen < u64Mod)
    (hfit : progBs.length + inBs.length + 24 + workLen ≤ maxNativeArenaBytes) :
    ∃ obs,
      coreVmArm64Real.image.Returns byteSem "lqb0_exec" (coreVmExecAbi workLen)
        #[progBs, inBs, encodeCoreVmCfg scrLen fuel workLen] obs ∧
      (coreVmExecProc workLen).Returns #[progBs, inBs, encodeCoreVmCfg scrLen fuel workLen] obs ∧
      coreVmExecPost workLen #[progBs, inBs, encodeCoreVmCfg scrLen fuel workLen] obs :=
  coreVm_realized_exists_returns coreVmArm64Real (by decide) hwork64 hfit

theorem coreVmArm64_consistent {workLen : Nat}
    (hwork64 : workLen < u64Mod) (hfit : 24 + workLen ≤ maxNativeArenaBytes) :
    ¬ QbeCallSpec coreVmUnit "lqb0_exec" (coreVmExecAbi workLen)
        (coreVmExecDom workLen) (fun _ _ => False) :=
  coreVm_realized_consistent coreVmArm64Real (by decide) (progBs := []) (inBs := [])
    (scrLen := 0) (fuel := 0) hwork64 (by simpa using hfit)

theorem coreVmArm64Interp_eq_evalFuelFree (prog inBuf scrLen : Nat)
    (hsafe : CallSafe prog inBuf scrLen) (hdom : CoreVmDom prog inBuf scrLen) :
    evalFuelFree prog inBuf scrLen ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe) =
      coreVmArm64Interp.run prog inBuf scrLen hsafe hdom :=
  coreVmRealizedInterp_eq_evalFuelFree coreVmArm64Real (by decide) prog inBuf scrLen hsafe hdom

private theorem hCopyXorSafe : CallSafe (encodeMod0 progCopyXor) sampleInBuf 8 :=
  (callSafe_iff_exists_pow2_ok _ _ _).mpr ⟨6, rfl⟩

private theorem hCopyXorDom : CoreVmDom (encodeMod0 progCopyXor) sampleInBuf 8 :=
  ⟨2 ^ 6, by decide, rfl⟩

theorem coreVmArm64_copyXor_eq :
    coreVmArm64Interp.run (encodeMod0 progCopyXor) sampleInBuf 8 hCopyXorSafe hCopyXorDom =
      (4, sampleOutBuf) := by
  rw [← coreVmArm64Interp_eq_evalFuelFree _ _ _ hCopyXorSafe hCopyXorDom]
  exact evalFuelFree_eq_of_runSafe (e := 6) rfl _

/-! ## 2. Strict `<= std3` Kernel Axiom Audit -/

/-- Single-pass `<= std3` audit bundle covering all AArch64 certificates, image proofs,
realizations, and behavioral theorems in one kernel closure scan. -/
private theorem coreVmArm64_std3_bundle : True :=
  let _ := @coreVmArm64Cert
  let _ := @coreVmArm64Img.core
  let _ := @coreVmArm64Img.hosts
  let _ := @coreVmArm64_abiClean
  let _ := @coreVmArm64_noLitAddr
  let _ := @coreVmArm64Real
  let _ := @coreVmArm64FuelInterp
  let _ := @coreVmArm64Interp
  let _ := @coreVmArm64_sound
  let _ := @coreVmArm64_ok_eq_evalFuelFree
  let _ := @coreVmArm64_ok_reflect
  let _ := @coreVmArm64_exists_returns
  let _ := @coreVmArm64_consistent
  let _ := @coreVmArm64Interp_eq_evalFuelFree
  let _ := @coreVmArm64_copyXor_eq
  True.intro

set_option maxHeartbeats 4000000 in
#assert_std3 coreVmArm64_std3_bundle

end LeanQbeTest.T.LkM1CoreVmArm64Test
