/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Lean.Util.Path
import LeanQbeTest.T.Lk4fSingleFileArm64Emit
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbeTest.T.Lk4fSingleFileArm64Emit
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Arm64 SingleFile Verified ELF64 `ET_REL` & `byteSemRoRel` Test Suite

Strictly Arm64-isolated (`checkEnvNoX64`) leaf test (`0` `public import`, `<= std3`, `0` `sorry`,
`0` `maxHeartbeats`):
1. Runs compile-time arch-isolation guard (`checkEnvNoX64`).
2. Verifies `Arm64.Native.assembleArm64RoCodeImage lkSfPublicSyms lkSfArm64AllCode []` succeeds
   with `nxValid lkSfPublicSyms = true`, `img.rodataOff == img.text.size`, and `img.text.size > 0`.
3. Emits all 3 verified AArch64 ELF64 `.o` objects (`lk_sf_rt_core_env.o`, `lk_sf_tc_engine.o`,
   `lk_sf_add_decl_ind.o`), verifies `readelf -h -S -s` (`AArch64`, `ET_REL`, NX
   `.note.GNU-stack`, `$x` mapping symbols), `ld.lld -r` combined relocatable link (`862` `T`, `0`
   `U` undefined symbols!), and all 20 `lkSfPublicSyms`.
4. Audits `<= std3` axioms (`checkAllowedAxioms` + `#assert_std3` bundle) across ALL exported
   `MatMod_eq`, `Cert_code_eq`, `len`, `bound_le`, `ext_bounds_sound`, `fnAddr_bounds_sound`,
   `all_fnSpecGen` / `all_fnSpec`, `checkCompileGenResult`, `noLit`, `lkSfArm64CompiledDag`,
   `lkSfArm64RealizationRoAt`, `lkSfArm64_byteSemRoRel_sound`, and `lkSfObj{1,2,3}Arm64_elf_sound`!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileArm64Test

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileRoSpec
open LeanQbeTest.T.Lk4fSingleFileArm64RtCert
open LeanQbeTest.T.Lk4fSingleFileArm64TcFlat
open LeanQbeTest.T.Lk4fSingleFileArm64AdCert
open LeanQbeTest.T.Lk4fSingleFileArm64Emit

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoX64 "Lk4fSingleFileArm64Test"

#guard lkSfPublicSyms.length == 20
#guard lkSfRoExports.length == 31
#guard lkSfAllFnAddrSyms.length == 13

#guard match Arm64.Native.assembleArm64RoCodeImage lkSfRoExports lkSfArm64AllCode [] with
  | .ok (img, _) =>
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

#eval show IO Unit from do
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/lk4f_sf_arm64_elf64_{stamp}"
  IO.FS.createDirAll dir
  try
    let (sz1, sz2, sz3) ← emitArm64SingleFileObjs dir
    if sz1 == 0 || sz2 == 0 || sz3 == 0 then
      throw (IO.userError s!"empty ELF64 output: {sz1}, {sz2}, {sz3}")
    for obj in ["lk_sf_rt_core_env.o", "lk_sf_tc_engine.o", "lk_sf_add_decl_ind.o"] do
      let p := (dir / obj).toString
      let hdr ← runCmdChecked "readelf" #["-h", "-S", p]
      if !hasSubstr hdr "REL (Relocatable file)" then
        throw (IO.userError s!"{obj}: missing ET_REL")
      if !hasSubstr hdr "AArch64" then
        throw (IO.userError s!"{obj}: wrong ELF e_machine (expected AArch64)")
      if !hasSubstr hdr ".note.GNU-stack" then
        throw (IO.userError s!"{obj}: missing NX .note.GNU-stack")
      let symOut ← runCmdChecked "readelf" #["-sW", p]
      if !hasSubstr symOut ".text" then
        throw (IO.userError s!"{obj}: missing .text section symbol")
      if !hasSubstr symOut "$x" then
        throw (IO.userError s!"{obj}: missing AArch64 $x mapping symbol")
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
    if defCount != 862 then
      throw (IO.userError s!"expected 862 defined T syms, got {defCount}")
    if !undefLines.isEmpty then
      throw (IO.userError s!"unexpected undefined syms: {undefLines}")
    for sym in lkSfPublicSyms do
      if !lines.any (fun l => l.trimAscii.toString.endsWith s!" T {sym}") then
        throw (IO.userError s!"missing exported SingleFile symbol {sym}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

theorem lkSfArm64_std3_bundle : True := by
  let _ := @lkSfRtArm64MatMod_eq
  let _ := @lkSfAccArm64MatMod_eq
  let _ := @lkSfAccArm64PlainMatMod_eq
  let _ := @lkSfTcArm64BudgetMod_fns_scc_eq
  let _ := @lkSfTcArm64PlainBudgetMod_fns_scc_eq
  let _ := @lkSfIndArm64MatMod_eq
  let _ := @lkSfAdArm64MatMod_eq
  let _ := @lkSfSyncArm64PlainMatMod_eq
  let _ := @lkSfModeVArm64MatMod_eq
  let _ := @lkSfRtArm64Cert_code_eq
  let _ := @lkSfAccArm64Cert_code_eq
  let _ := @lkSfAccArm64PlainCert_code_eq
  let _ := @lkSfAccArm64PlainCert_code_eq_acc
  let _ := @lkSfTcArm64SccCert_code_eq
  let _ := @lkSfTcArm64PlainSccCert_code_eq
  let _ := @lkSfTcArm64PlainSccCert_code_eq_tc
  let _ := @lkSfIndArm64Cert_code_eq
  let _ := @lkSfAdArm64Cert_code_eq
  let _ := @lkSfSyncArm64PlainCert_code_eq
  let _ := @lkSfSyncArm64PlainCert_sub
  let _ := @lkSfModeVArm64Cert_code_eq
  let _ := @lkSfModeVArm64Cert_sub
  let _ := @lkSfRtArm64_len
  let _ := @lkSfAccArm64_len
  let _ := @lkSfTcArm64_len
  let _ := @lkSfTcArm64Plain_len
  let _ := @lkSfIndArm64_len
  let _ := @lkSfAdArm64_len
  let _ := @lkSfSyncArm64Plain_len
  let _ := @lkSfModeVArm64_len
  let _ := @lkSfRtArm64_bound_le
  let _ := @lkSfAccArm64Plain_bound_le
  let _ := @lkSfTcArm64Plain_bound_le
  let _ := @lkSfSyncArm64Plain_bound_le
  let _ := @lkSfModeVArm64_bound_le
  let _ := @lkSfAccArm64_bound_le
  let _ := @lkSfTcArm64_bound_le
  let _ := @lkSfIndArm64_bound_le
  let _ := @lkSfAdArm64_bound_le
  let _ := @lkSfCoreVmArm64_bound_le_indMv
  let _ := @lkSfModeVArm64_bound_le_ind1b
  let _ := @lkSfAccArm64_ext_bounds_sound
  let _ := @lkSfTcArm64Plain_ext_bounds_sound
  let _ := @lkSfSyncArm64Plain_ext_bounds_sound
  let _ := @lkSfModeVArm64_ext_bounds_sound
  let _ := @lkSfTcArm64_ext_bounds_sound
  let _ := @lkSfIndArm64_ext_bounds_sound
  let _ := @lkSfAdArm64_ext_bounds_sound
  let _ := @lkSfIndArm64_fnAddr_bounds_sound
  let _ := @lkSfAdArm64_fnAddr_bounds_sound
  let _ := @lkSfRtArm64_all_fnSpecGen
  let _ := @lkSfAccArm64Plain_all_fnSpecGen
  let _ := @lkSfTcArm64Plain_all_fnSpec
  let _ := @lkSfSyncArm64Plain_all_fnSpecGen
  let _ := @lkSfModeVArm64_all_fnSpecGen
  let _ := @lkSfAccArm64_all_fnSpecGen
  let _ := @lkSfTcArm64_all_fnSpec
  let _ := @lkSfIndArm64_all_fnSpecGen
  let _ := @lkSfAdArm64_all_fnSpecGen
  let _ := @lkSfRtArm64_checkCompileGenResult
  let _ := @lkSfAccArm64_checkCompileGenResult
  let _ := @lkSfAccArm64Plain_checkCompileGenResult
  let _ := @lkSfIndArm64_checkCompileGenResult
  let _ := @lkSfAdArm64_checkCompileGenResult
  let _ := @lkSfSyncArm64Plain_checkCompileGenResult
  let _ := @lkSfModeVArm64_checkCompileGenResult
  let _ := @lkSfRtArm64AllCode_noLit
  let _ := @lkSfAccArm64AllCode_noLit
  let _ := @lkSfTcArm64AllCode_noLit
  let _ := @lkSfIndArm64AllCode_noLit
  let _ := @lkSfAdArm64AllCode_noLit
  let _ := @lkSfArm64AllCode_noLit
  let _ := @lkSfArm64AllCode_eq
  let _ := @lkSf_csMv_of_singleton
  let _ := @lkSf_cs1b_of_bot
  let _ := @lkSf_cs1b_of_singleton
  let _ := @lkSf_cs3a_of_indCbs
  let _ := @lkSf_cs3b_of_adCbs
  let _ := @lkSf_codeSpecOk_plain
  let _ := @lkSf_codeSpecOk_modeV
  let _ := @lkSfArm64_codeSpecOk_plain
  let _ := @lkSfArm64_codeSpecOk_modeV
  let _ := @lkSfArm64CompiledDag
  let _ := @lkSfPublicSyms_sub_roExports
  let _ := @lkSfAllFnAddrSyms_sub_roExports
  let _ := @lkSfRoExports_nodup
  let _ := @ro_codeAddr_ne_zero_of_checkSfCbOffsetsPos
  let _ := @lkSf5StageWpHyp_toWithAddrs
  let _ := @lkSf_realize5Stage_spec_of_entries
  let _ := @lkSfArm64RealizationRoAt
  let _ := @lkSfArm64RealizationRoAt_plain
  let _ := @lkSfArm64RealizationRoAt_modeV
  let _ := @lkSfArm64_spec_of_entries
  let _ := @lkSfArm64_spec_of_entries_plain
  let _ := @lkSfArm64_spec_of_entries_modeV
  let _ := @lkSfArm64_byteSemRoRel_sound.{0}
  let _ := @lkSfObj1Arm64_elf_sound
  let _ := @lkSfObj2Arm64_elf_sound
  let _ := @lkSfObj3Arm64_elf_sound
  trivial

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``lkSfArm64_std3_bundle
  , ``lkSfCoreVmArm64_bound_le_indMv
  , ``lkSfModeVArm64_bound_le_ind1b
  , ``lkSfIndArm64_fnAddr_bounds_sound
  , ``lkSfAdArm64_fnAddr_bounds_sound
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

#assert_std3 lkSfArm64_std3_bundle

end LeanQbeTest.T.Lk4fSingleFileArm64Test
