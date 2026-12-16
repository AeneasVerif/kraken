/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Lean.Util.Path
import LeanQbeTest.T.Lk4fSingleFileX64Emit
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Lk4fSingleFileX64Emit
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 SingleFile `byteSemRoRel`, ELF64 & Live-Silicon Verification Suite (`Lk4fSingleFileX64Test`)

Strictly X64-isolated (`checkEnvNoArm`) leaf test (`0` `public import`, `<= std3`, `0` `sorry`,
`0` `maxHeartbeats`):
1. Runs compile-time arch-isolation guard (`checkEnvNoArm`).
2. Guards that `assembleX64RoCodeImage {} lkSfPublicSyms lkSfX64AllCode []` succeeds with
   `nxValid lkSfPublicSyms = true`, `img.rodataOff == img.text.size`, and `img.text.size > 0`.
3. Emits all 3 verified x86-64 ELF64 `.o` objects (`lk_sf_rt_core_env.o`, `lk_sf_tc_engine.o`,
   `lk_sf_add_decl_ind.o`), checks `readelf -h -S -s` (`Advanced Micro Devices X86-64`, `ET_REL`,
   NX `.note.GNU-stack`), links via `ld.lld -r` (`899` `T`, `0` `U` undefined symbols!), verifies
   all 20 `lkSfPublicSyms`, and on `x86_64` host links and runs `mkSfNativeX64SmokeC` on real
   x86-64 silicon (`LK4F_SF_X64_ELF64_LIVE_SILICON_OK`, ZERO `libleanshared.so`, ZERO C++17 shim,
   ZERO `.olean`).
4. Audits `<= std3` axioms via both `checkAllowedAxioms` and `#assert_std3` across ALL exported
   theorems!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileX64Test

open LeanQbe.T
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileRoSpec
open LeanQbeTest.T.Lk4fSingleFileX64RtCert
open LeanQbeTest.T.Lk4fSingleFileX64TcFlat
open LeanQbeTest.T.Lk4fSingleFileX64AdCert
open LeanQbeTest.T.Lk4fSingleFileX64Emit

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileX64Test"

#guard match assembleX64RoCodeImage {} lkSfRoExports lkSfX64AllCode [] with
  | .ok img =>
    img.nxValid lkSfRoExports && img.rodataOff == img.text.size && img.text.size > 0 &&
    checkSfCbOffsetsPos img &&
    lkSfAllFnAddrSyms.all fun s =>
      match img.entry? s with
      | some off => 0 < off && off < img.codeSize
      | none => false
  | .error _ => false

private def hasSubstr (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError
      s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def resolveLld : IO String := do
  if let some p ← IO.getEnv "LEAN_SYSROOT" then
    let c := System.FilePath.mk p / "bin" / "ld.lld"
    if ← c.pathExists then return c.toString
  try
    let sr ← Lean.findSysroot
    let c := sr / "bin" / "ld.lld"
    if ← c.pathExists then return c.toString
  catch _ => pure ()
  pure "ld.lld"

private def resolveCc : IO String := do
  match ← IO.getEnv "CC" with
  | some s => if !s.isEmpty then pure s else pure "cc"
  | none => pure "cc"

#eval show IO Unit from do
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/lk4f_sf_x64_elf64_{stamp}"
  IO.FS.createDirAll dir
  try
    let (sz1, sz2, sz3) ← emitX64SingleFileObjs dir
    if sz1 == 0 || sz2 == 0 || sz3 == 0 then
      throw (IO.userError s!"empty ELF64 output: {sz1}, {sz2}, {sz3}")
    for obj in ["lk_sf_rt_core_env.o", "lk_sf_tc_engine.o", "lk_sf_add_decl_ind.o"] do
      let p := (dir / obj).toString
      let hdr ← runCmdChecked "readelf" #["-h", "-S", p]
      if !hasSubstr hdr "REL (Relocatable file)" then
        throw (IO.userError s!"{obj}: missing ET_REL")
      if !hasSubstr hdr "Advanced Micro Devices X86-64" then
        throw (IO.userError s!"{obj}: wrong ELF e_machine (expected x86-64)")
      if !hasSubstr hdr ".note.GNU-stack" then
        throw (IO.userError s!"{obj}: missing NX .note.GNU-stack")
      let symOut ← runCmdChecked "readelf" #["-sW", p]
      if !hasSubstr symOut ".text" then
        throw (IO.userError s!"{obj}: missing .text section symbol")
    let lld ← resolveLld
    let combined := (dir / "lk_sf_combined.o").toString
    let _ ← runCmdChecked lld
      #[ "-r"
       , (dir / "lk_sf_rt_core_env.o").toString
       , (dir / "lk_sf_tc_engine.o").toString
       , (dir / "lk_sf_add_decl_ind.o").toString
       , "-o", combined ]
    let nmOut ← runCmdChecked "nm" #[combined]
    let lines := nmOut.splitOn "\n"
    let defCount := (lines.filter fun l => hasSubstr l " T ").length
    let undefLines := lines.filter fun l => hasSubstr l " U "
    if defCount != 899 then
      throw (IO.userError s!"expected 899 defined T syms, got {defCount}")
    if !undefLines.isEmpty then
      throw (IO.userError s!"unexpected undefined syms: {undefLines}")
    for sym in lkSfPublicSyms do
      if !lines.any (fun l => l.trimAscii.toString.endsWith s!" T {sym}") then
        throw (IO.userError s!"missing exported public symbol {sym}")
    let archOut ← runCmdChecked "uname" #["-m"]
    if archOut.trimAscii.toString == "x86_64" then
      let harnessC := dir / "lk_sf_smoke.c"
      IO.FS.writeFile harnessC mkSfNativeX64SmokeC
      let bin := dir / "lk_sf_smoke"
      let cc ← resolveCc
      let _ ← runCmdChecked cc
        #[ "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"
         , harnessC.toString
         , (dir / "lk_sf_rt_core_env.o").toString
         , (dir / "lk_sf_tc_engine.o").toString
         , (dir / "lk_sf_add_decl_ind.o").toString
         , "-o", bin.toString ]
      let dynOut ← runCmdChecked "readelf" #["-d", bin.toString]
      let neededLines := (dynOut.splitOn "\n").filter fun l => hasSubstr l "(NEEDED)"
      if neededLines.length != 1 || !hasSubstr neededLines[0]! "[libc.so.6]" then
        throw (IO.userError s!"unexpected x64 NEEDED libraries: {neededLines}")
      let runOut ← runCmdChecked bin.toString #[]
      if !runOut.trimAscii.toString.endsWith "LK4F_SF_X64_ELF64_LIVE_SILICON_OK" then
        throw (IO.userError s!"unexpected x64 live silicon output: {runOut}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

theorem lkSfX64Test_std3_bundle : True := by
  let _ := @lkSfRtX64MatMod_eq
  let _ := @lkSfAccX64MatMod_eq
  let _ := @lkSfAccX64PlainMatMod_eq
  let _ := @lkSfTcX64BudgetMod_fns_scc_eq
  let _ := @lkSfTcX64PlainBudgetMod_fns_scc_eq
  let _ := @lkSfIndX64MatMod_eq
  let _ := @lkSfAdX64MatMod_eq
  let _ := @lkSfSyncX64PlainMatMod_eq
  let _ := @lkSfModeVX64MatMod_eq
  let _ := @lkSfRtX64Cert_code_eq
  let _ := @lkSfAccX64Cert_code_eq
  let _ := @lkSfAccX64PlainCert_code_eq
  let _ := @lkSfAccX64PlainCert_code_eq_acc
  let _ := @lkSfTcX64SccCert_code_eq
  let _ := @lkSfTcX64PlainSccCert_code_eq
  let _ := @lkSfTcX64PlainSccCert_code_eq_tc
  let _ := @lkSfIndX64Cert_code_eq
  let _ := @lkSfAdX64Cert_code_eq
  let _ := @lkSfSyncX64PlainCert_code_eq
  let _ := @lkSfSyncX64PlainCert_sub
  let _ := @lkSfModeVX64Cert_code_eq
  let _ := @lkSfModeVX64Cert_sub
  let _ := @lkSfX64AllCode_eq
  let _ := @lkSfRtX64_len
  let _ := @lkSfAccX64_len
  let _ := @lkSfTcX64_len
  let _ := @lkSfTcX64Plain_len
  let _ := @lkSfIndX64_len
  let _ := @lkSfAdX64_len
  let _ := @lkSfSyncX64Plain_len
  let _ := @lkSfModeVX64_len
  let _ := @lkSfRtX64_bound_le
  let _ := @lkSfAccX64Plain_bound_le
  let _ := @lkSfTcX64Plain_bound_le
  let _ := @lkSfSyncX64Plain_bound_le
  let _ := @lkSfModeVX64_bound_le
  let _ := @lkSfAccX64_bound_le
  let _ := @lkSfTcX64_bound_le
  let _ := @lkSfIndX64_bound_le
  let _ := @lkSfAdX64_bound_le
  let _ := @lkSfCoreVmX64_bound_le_indMv
  let _ := @lkSfModeVX64_bound_le_ind1b
  let _ := @lkSfAccX64_ext_bounds_sound
  let _ := @lkSfTcX64Plain_ext_bounds_sound
  let _ := @lkSfSyncX64Plain_ext_bounds_sound
  let _ := @lkSfModeVX64_ext_bounds_sound
  let _ := @lkSfTcX64_ext_bounds_sound
  let _ := @lkSfIndX64_ext_bounds_sound
  let _ := @lkSfAdX64_ext_bounds_sound
  let _ := @lkSfIndX64_fnAddr_bounds_sound
  let _ := @lkSfAdX64_fnAddr_bounds_sound
  let _ := @lkSfRtX64_all_fnSpecGen
  let _ := @lkSfAccX64Plain_all_fnSpecGen
  let _ := @lkSfTcX64Plain_all_fnSpec
  let _ := @lkSfSyncX64Plain_all_fnSpecGen
  let _ := @lkSfModeVX64_all_fnSpecGen
  let _ := @lkSfAccX64_all_fnSpecGen
  let _ := @lkSfTcX64_all_fnSpec
  let _ := @lkSfIndX64_all_fnSpecGen
  let _ := @lkSfAdX64_all_fnSpecGen
  let _ := @lkSfRtX64_checkCompileGenResult
  let _ := @lkSfAccX64_checkCompileGenResult
  let _ := @lkSfAccX64Plain_checkCompileGenResult
  let _ := @lkSfIndX64_checkCompileGenResult
  let _ := @lkSfAdX64_checkCompileGenResult
  let _ := @lkSfSyncX64Plain_checkCompileGenResult
  let _ := @lkSfModeVX64_checkCompileGenResult
  let _ := @lkSfRtX64AllCode_noBareRel
  let _ := @lkSfAccX64AllCode_noBareRel
  let _ := @lkSfTcX64AllCode_noBareRel
  let _ := @lkSfIndX64AllCode_noBareRel
  let _ := @lkSfAdX64AllCode_noBareRel
  let _ := @lkSfX64AllCode_noBareRel
  let _ := @lkSf_csMv_of_singleton
  let _ := @lkSf_cs1b_of_bot
  let _ := @lkSf_cs1b_of_singleton
  let _ := @lkSf_cs3a_of_indCbs
  let _ := @lkSf_cs3b_of_adCbs
  let _ := @lkSf_codeSpecOk_plain
  let _ := @lkSf_codeSpecOk_modeV
  let _ := @lkSfX64_codeSpecOk_plain
  let _ := @lkSfX64_codeSpecOk_modeV
  let _ := @lkSfX64CompiledDag
  let _ := @lkSfPublicSyms_sub_roExports
  let _ := @lkSfAllFnAddrSyms_sub_roExports
  let _ := @lkSfRoExports_nodup
  let _ := @ro_codeAddr_ne_zero_of_checkSfCbOffsetsPos
  let _ := @lkSf5StageWpHyp_toWithAddrs
  let _ := @lkSf_realize5Stage_spec_of_entries
  let _ := @lkSfX64RealizationRoAt
  let _ := @lkSfX64RealizationRoAt_plain
  let _ := @lkSfX64RealizationRoAt_modeV
  let _ := @lkSfX64_spec_of_entries
  let _ := @lkSfX64_spec_of_entries_plain
  let _ := @lkSfX64_spec_of_entries_modeV
  let _ := @lkSfX64_byteSemRoRel_sound.{0}
  let _ := @lkSfObj1X64_elf_sound
  let _ := @lkSfObj2X64_elf_sound
  let _ := @lkSfObj3X64_elf_sound
  trivial

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``lkSfX64Test_std3_bundle
  , ``lkSfCoreVmX64_bound_le_indMv
  , ``lkSfModeVX64_bound_le_ind1b
  , ``lkSfIndX64_fnAddr_bounds_sound
  , ``lkSfAdX64_fnAddr_bounds_sound
  , ``lkSfPublicSyms_sub_roExports
  , ``lkSfAllFnAddrSyms_sub_roExports
  , ``lkSfRoExports_nodup
  , ``ro_codeAddr_ne_zero_of_checkSfCbOffsetsPos
  , ``lkSf5StageWpHyp_toWithAddrs
  , ``lkSf_realize5Stage_spec_of_entries
  , ``lkSf_csMv_of_singleton
  , ``lkSf_cs1b_of_bot
  , ``lkSf_cs1b_of_singleton
  , ``lkSf_cs3a_of_indCbs
  , ``lkSf_cs3b_of_adCbs
  , ``lkSf_codeSpecOk_plain
  , ``lkSf_codeSpecOk_modeV
  ]

#assert_std3 lkSfX64Test_std3_bundle

end LeanQbeTest.T.Lk4fSingleFileX64Test
