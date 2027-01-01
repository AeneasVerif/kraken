/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.Accel.Cert
import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Cert
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Cert

/-!
# SysV x86-64 `byteSem` Realization: `CoreVM` 30-Opcode `LQB0` Interpreter (`LkM1CoreVmX64Test`)

Arch-isolated (`0` `Arm64` imports, strict `[M6]` private-import leaf test, `<= std3`):
- 6-shard `x64_chain_image` compiling all 15 `CoreVM` functions to native x86-64 machine bytes.
- Closed `coreVmX64Real : Realization byteSem coreVmUnit` exporting `["lqb0_exec"]`.
- Native x86-64 `byteSem` soundness, totality, consistency, `evalFuelFree` refinement, and
  `LK-S0` `SoundInterp` plug-in (`coreVmX64Interp`) with `#assert_std3` kernel guards.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.LkM1CoreVmX64Test

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

/-! ## 0. Architecture-Isolation Guard (`0` `Arm64` Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let armMods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !armMods.isEmpty then
    throwError "LkM1CoreVmX64Test leaked Arm64 imports: {armMods.toList}"

/-! ## 1. 6-Shard `x64_chain_image` & `coreVmX64Real` -/

open scoped LeanQbe.T in
linked_seg_cert! coreVmX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean coreVmUnit.mod
  (hints := live) (chunkSize := 1) (maxBound := 4096) (staged := true)

private noncomputable def vmCs0 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨coreVmX64Cert.aux.c0_ext, coreVmX64Cert.aux.c0_fns,
      coreVmX64Cert.aux.c0_hints, 4096, coreVmX64Cert.aux.c0_compiled⟩
  , ⟨coreVmX64Cert.aux.c1_ext, coreVmX64Cert.aux.c1_fns,
      coreVmX64Cert.aux.c1_hints, 4096, coreVmX64Cert.aux.c1_compiled⟩
  , ⟨coreVmX64Cert.aux.c2_ext, coreVmX64Cert.aux.c2_fns,
      coreVmX64Cert.aux.c2_hints, 4096, coreVmX64Cert.aux.c2_compiled⟩
  , ⟨coreVmX64Cert.aux.c3_ext, coreVmX64Cert.aux.c3_fns,
      coreVmX64Cert.aux.c3_hints, 4096, coreVmX64Cert.aux.c3_compiled⟩ ]

private noncomputable def vmCs1 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨coreVmX64Cert.aux.c4_ext, coreVmX64Cert.aux.c4_fns,
      coreVmX64Cert.aux.c4_hints, 4096, coreVmX64Cert.aux.c4_compiled⟩
  , ⟨coreVmX64Cert.aux.c5_ext, coreVmX64Cert.aux.c5_fns,
      coreVmX64Cert.aux.c5_hints, 4096, coreVmX64Cert.aux.c5_compiled⟩
  , ⟨coreVmX64Cert.aux.c6_ext, coreVmX64Cert.aux.c6_fns,
      coreVmX64Cert.aux.c6_hints, 4096, coreVmX64Cert.aux.c6_compiled⟩ ]

private noncomputable def vmCs2 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨coreVmX64Cert.aux.c7_ext, coreVmX64Cert.aux.c7_fns,
      coreVmX64Cert.aux.c7_hints, 4096, coreVmX64Cert.aux.c7_compiled⟩
  , ⟨coreVmX64Cert.aux.c8_ext, coreVmX64Cert.aux.c8_fns,
      coreVmX64Cert.aux.c8_hints, 4096, coreVmX64Cert.aux.c8_compiled⟩
  , ⟨coreVmX64Cert.aux.c9_ext, coreVmX64Cert.aux.c9_fns,
      coreVmX64Cert.aux.c9_hints, 4096, coreVmX64Cert.aux.c9_compiled⟩ ]

private noncomputable def vmCs3 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨coreVmX64Cert.aux.c10_ext, coreVmX64Cert.aux.c10_fns,
      coreVmX64Cert.aux.c10_hints, 4096, coreVmX64Cert.aux.c10_compiled⟩
  , ⟨coreVmX64Cert.aux.c11_ext, coreVmX64Cert.aux.c11_fns,
      coreVmX64Cert.aux.c11_hints, 4096, coreVmX64Cert.aux.c11_compiled⟩ ]

private noncomputable def vmCs4 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨coreVmX64Cert.aux.c12_ext, coreVmX64Cert.aux.c12_fns,
      coreVmX64Cert.aux.c12_hints, 4096, coreVmX64Cert.aux.c12_compiled⟩ ]

private noncomputable def vmCs5 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨coreVmX64Cert.aux.c13_ext, coreVmX64Cert.aux.c13_fns,
      coreVmX64Cert.aux.c13_hints, 4096, coreVmX64Cert.aux.c13_compiled⟩
  , ⟨coreVmX64Cert.aux.c14_ext, coreVmX64Cert.aux.c14_fns,
      coreVmX64Cert.aux.c14_hints, 4096, coreVmX64Cert.aux.c14_compiled⟩ ]

private noncomputable def vmDs0 : Kraken.X64.Program := chunksCode vmCs0
private noncomputable def vmDs1 : Kraken.X64.Program := chunksCode vmCs1
private noncomputable def vmDs2 : Kraken.X64.Program := chunksCode vmCs2
private noncomputable def vmDs3 : Kraken.X64.Program := chunksCode vmCs3
private noncomputable def vmDs4 : Kraken.X64.Program := chunksCode vmCs4
private noncomputable def vmDs5 : Kraken.X64.Program := chunksCode vmCs5

private theorem coreVmX64Chunks_eq :
    coreVmX64Cert.chunks = vmCs0 ++ (vmCs1 ++ (vmCs2 ++ (vmCs3 ++ (vmCs4 ++ vmCs5)))) := rfl

private theorem coreVmX64Code_eq_flatten :
    coreVmX64Cert.code = [vmDs0, vmDs1, vmDs2, vmDs3, vmDs4, vmDs5].flatten := by
  change chunksCode coreVmX64Cert.chunks =
    vmDs0 ++ (vmDs1 ++ (vmDs2 ++ (vmDs3 ++ (vmDs4 ++ (vmDs5 ++ [])))))
  rw [coreVmX64Chunks_eq, SegChunks.chunksCode_append, SegChunks.chunksCode_append,
    SegChunks.chunksCode_append, SegChunks.chunksCode_append, SegChunks.chunksCode_append]
  simp only [vmDs0, vmDs1, vmDs2, vmDs3, vmDs4, vmDs5, List.append_nil]

x64_sketch_shard vmSk0 := vmDs0
x64_sketch_shard vmSk1 := vmDs1
x64_sketch_shard vmSk2 := vmDs2
x64_sketch_shard vmSk3 := vmDs3
x64_sketch_shard vmSk4 := vmDs4
x64_sketch_shard vmSk5 := vmDs5

x64_img_meta coreVmX64Meta := [vmSk0, vmSk1, vmSk2, vmSk3, vmSk4, vmSk5]
  exports ["lqb0_exec"]
  (sortSlices := 6)

x64_encode_shard vmEnc0 := vmDs0 from coreVmX64Meta at 0
x64_encode_shard vmEnc1 := vmDs1 from coreVmX64Meta at 1
x64_encode_shard vmEnc2 := vmDs2 from coreVmX64Meta at 2
x64_encode_shard vmEnc3 := vmDs3 from coreVmX64Meta at 3
x64_encode_shard vmEnc4 := vmDs4 from coreVmX64Meta at 4
x64_encode_shard vmEnc5 := vmDs5 from coreVmX64Meta at 5

x64_img_lit coreVmX64Img := coreVmX64Meta
  with [vmEnc0.rawNat, vmEnc1.rawNat, vmEnc2.rawNat,
    vmEnc3.rawNat, vmEnc4.rawNat, vmEnc5.rawNat]
  exports ["lqb0_exec"]

x64_check_shard vmChk0 := vmDs0 with vmEnc0 on coreVmX64Img using coreVmX64Meta at 0
x64_check_shard vmChk1 := vmDs1 with vmEnc1 on coreVmX64Img using coreVmX64Meta at 1
x64_check_shard vmChk2 := vmDs2 with vmEnc2 on coreVmX64Img using coreVmX64Meta at 2
x64_check_shard vmChk3 := vmDs3 with vmEnc3 on coreVmX64Img using coreVmX64Meta at 3
x64_check_shard vmChk4 := vmDs4 with vmEnc4 on coreVmX64Img using coreVmX64Meta at 4
x64_check_shard vmChk5 := vmDs5 with vmEnc5 on coreVmX64Img using coreVmX64Meta at 5

x64_chain_image coreVmX64Img := coreVmX64Cert.code
  from [vmDs0, vmDs1, vmDs2, vmDs3, vmDs4, vmDs5]
  with [vmChk0, vmChk1, vmChk2, vmChk3, vmChk4, vmChk5]
  using coreVmX64Meta
  proof coreVmX64Code_eq_flatten

private theorem abiClean_ds0 : abiClean vmDs0 = true := by t_kernel_rfl
private theorem abiClean_ds1 : abiClean vmDs1 = true := by t_kernel_rfl
private theorem abiClean_ds2 : abiClean vmDs2 = true := by t_kernel_rfl
private theorem abiClean_ds3 : abiClean vmDs3 = true := by t_kernel_rfl
private theorem abiClean_ds4 : abiClean vmDs4 = true := by t_kernel_rfl
private theorem abiClean_ds5 : abiClean vmDs5 = true := by t_kernel_rfl

theorem coreVmX64_abiClean : abiClean coreVmX64Cert.code = true := by
  rw [coreVmX64Code_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, abiClean_append,
    abiClean_ds0, abiClean_ds1, abiClean_ds2, abiClean_ds3, abiClean_ds4, abiClean_ds5,
    Bool.and_self]

private theorem noBareRel_ds0 : noBareRelLabelProg vmDs0 = true := by t_kernel_rfl
private theorem noBareRel_ds1 : noBareRelLabelProg vmDs1 = true := by t_kernel_rfl
private theorem noBareRel_ds2 : noBareRelLabelProg vmDs2 = true := by t_kernel_rfl
private theorem noBareRel_ds3 : noBareRelLabelProg vmDs3 = true := by t_kernel_rfl
private theorem noBareRel_ds4 : noBareRelLabelProg vmDs4 = true := by t_kernel_rfl
private theorem noBareRel_ds5 : noBareRelLabelProg vmDs5 = true := by t_kernel_rfl

theorem coreVmX64_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + coreVmX64Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (coreVmX64Img.hostOf base).prog = true := by
  intro _ _
  change noBareRelLabelProg coreVmX64Cert.code = true
  rw [coreVmX64Code_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, noBareRelLabelProg_append,
    noBareRel_ds0, noBareRel_ds1, noBareRel_ds2, noBareRel_ds3, noBareRel_ds4, noBareRel_ds5,
    Bool.and_self]

noncomputable def coreVmX64Real : Realization byteSem coreVmUnit :=
  realizeLinked coreVmUnit coreVmX64Cert (by decide) coreVmX64Img
    coreVmExports
    (ImageOk.of_checkValidNat coreVmX64Img.valid) coreVmX64Img.hostOf coreVmX64Img.loaded
    coreVmX64_abiClean coreVmX64_noBareRelLabel

noncomputable def coreVmX64FuelInterp : SoundFuelInterp :=
  coreVmRealizedFuelInterp coreVmX64Real (by decide)

noncomputable def coreVmX64Interp : SoundInterp :=
  coreVmRealizedInterp coreVmX64Real (by decide)

theorem coreVmX64_sound {progBs inBs : List UInt8} {scrLen fuel workLen : Nat} {obs : NativeObs}
    (hscr64 : scrLen < u64Mod) (hfuel64 : fuel < u64Mod) (hwork64 : workLen < u64Mod)
    (hfit : progBs.length + inBs.length + 24 + workLen ≤ maxNativeArenaBytes)
    (hret : coreVmX64Real.image.Returns byteSem "lqb0_exec" (coreVmExecAbi workLen)
      #[progBs, inBs, encodeCoreVmCfg scrLen fuel workLen] obs) :
    obs.outs.size = 1 ∧
    CoreVmExecRel progBs inBs scrLen fuel workLen obs.rc obs.outs[0]! :=
  coreVm_realized_sound coreVmX64Real (by decide) hscr64 hfuel64 hwork64 hfit hret

theorem coreVmX64_ok_eq_evalFuelFree {progBs inBs : List UInt8}
    {scrLen fuel workLen : Nat} {obs : NativeObs}
    (hscr64 : scrLen < u64Mod) (hfuel64 : fuel < u64Mod) (hwork64 : workLen < u64Mod)
    (hfit : progBs.length + inBs.length + 24 + workLen ≤ maxNativeArenaBytes)
    (hret : coreVmX64Real.image.Returns byteSem "lqb0_exec" (coreVmExecAbi workLen)
      #[progBs, inBs, encodeCoreVmCfg scrLen fuel workLen] obs)
    (hok : obs.rc = lqb0StatusOk)
    (h : ∃ e, (runSafeLqb0 (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen (2 ^ e)).isOk) :
    decodeCoreVmOk inBs.length obs =
      some (evalFuelFree (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen h) :=
  coreVm_realized_ok_eq_evalFuelFree coreVmX64Real (by decide)
    hscr64 hfuel64 hwork64 hfit hret hok h

theorem coreVmX64_ok_reflect {progBs inBs : List UInt8}
    {scrLen fuel workLen : Nat} {obs : NativeObs}
    (hscr64 : scrLen < u64Mod) (hfuel64 : fuel < u64Mod) (hwork64 : workLen < u64Mod)
    (hfit : progBs.length + inBs.length + 24 + workLen ≤ maxNativeArenaBytes)
    (hret : coreVmX64Real.image.Returns byteSem "lqb0_exec" (coreVmExecAbi workLen)
      #[progBs, inBs, encodeCoreVmCfg scrLen fuel workLen] obs)
    (hok : obs.rc = lqb0StatusOk) :
    ∃ out,
      decodeCoreVmOk inBs.length obs = some out ∧
      CallSpec (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen (Eq out) :=
  coreVm_realized_ok_reflect coreVmX64Real (by decide) hscr64 hfuel64 hwork64 hfit hret hok

theorem coreVmX64_exists_returns {progBs inBs : List UInt8} {scrLen fuel workLen : Nat}
    (hwork64 : workLen < u64Mod)
    (hfit : progBs.length + inBs.length + 24 + workLen ≤ maxNativeArenaBytes) :
    ∃ obs,
      coreVmX64Real.image.Returns byteSem "lqb0_exec" (coreVmExecAbi workLen)
        #[progBs, inBs, encodeCoreVmCfg scrLen fuel workLen] obs ∧
      (coreVmExecProc workLen).Returns #[progBs, inBs, encodeCoreVmCfg scrLen fuel workLen] obs ∧
      coreVmExecPost workLen #[progBs, inBs, encodeCoreVmCfg scrLen fuel workLen] obs :=
  coreVm_realized_exists_returns coreVmX64Real (by decide) hwork64 hfit

theorem coreVmX64_consistent {workLen : Nat}
    (hwork64 : workLen < u64Mod) (hfit : 24 + workLen ≤ maxNativeArenaBytes) :
    ¬ QbeCallSpec coreVmUnit "lqb0_exec" (coreVmExecAbi workLen)
        (coreVmExecDom workLen) (fun _ _ => False) :=
  coreVm_realized_consistent coreVmX64Real (by decide) (progBs := []) (inBs := [])
    (scrLen := 0) (fuel := 0) hwork64 (by simpa using hfit)

theorem coreVmX64Interp_eq_evalFuelFree (prog inBuf scrLen : Nat)
    (hsafe : CallSafe prog inBuf scrLen) (hdom : CoreVmDom prog inBuf scrLen) :
    evalFuelFree prog inBuf scrLen ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe) =
      coreVmX64Interp.run prog inBuf scrLen hsafe hdom :=
  coreVmRealizedInterp_eq_evalFuelFree coreVmX64Real (by decide) prog inBuf scrLen hsafe hdom

private theorem hCopyXorSafe : CallSafe (encodeMod0 progCopyXor) sampleInBuf 8 :=
  (callSafe_iff_exists_pow2_ok _ _ _).mpr ⟨6, rfl⟩

private theorem hCopyXorDom : CoreVmDom (encodeMod0 progCopyXor) sampleInBuf 8 :=
  ⟨2 ^ 6, by decide, rfl⟩

theorem coreVmX64_copyXor_eq :
    coreVmX64Interp.run (encodeMod0 progCopyXor) sampleInBuf 8 hCopyXorSafe hCopyXorDom =
      (4, sampleOutBuf) := by
  rw [← coreVmX64Interp_eq_evalFuelFree _ _ _ hCopyXorSafe hCopyXorDom]
  exact evalFuelFree_eq_of_runSafe (e := 6) rfl _

/-! ## 2. Strict `<= std3` Kernel Axiom Audit -/

/-- Single-pass `<= std3` audit bundle covering all 14 x86-64 certificates, image proofs,
realizations, and behavioral theorems in one kernel closure scan. -/
private theorem coreVmX64_std3_bundle : True :=
  let _ := @coreVmX64Cert
  let _ := @coreVmX64Img.valid
  let _ := @coreVmX64Img.chain
  let _ := @coreVmX64Img.loaded
  let _ := @coreVmX64_abiClean
  let _ := @coreVmX64_noBareRelLabel
  let _ := @coreVmX64Real
  let _ := @coreVmX64FuelInterp
  let _ := @coreVmX64Interp
  let _ := @coreVmX64_sound
  let _ := @coreVmX64_ok_eq_evalFuelFree
  let _ := @coreVmX64_ok_reflect
  let _ := @coreVmX64_exists_returns
  let _ := @coreVmX64_consistent
  let _ := @coreVmX64Interp_eq_evalFuelFree
  let _ := @coreVmX64_copyXor_eq
  True.intro

set_option maxHeartbeats 4000000 in
#assert_std3 coreVmX64_std3_bundle

end LeanQbeTest.T.LkM1CoreVmX64Test
