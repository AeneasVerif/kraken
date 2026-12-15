/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Lean.Util.Path
import LeanQbeTest.T.Lk3cFullKernelArm64Emit
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbeTest.T.Lk3cFullKernelArm64Emit
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Arm64 Full-Kernel Verified ELF64 `ET_REL` Verification Suite (`Lk3cFullKernelArm64Test`)

Strictly Arm64-isolated (`checkEnvNoX64`) leaf test (`0` `public import`, `<= std3`, `0` `sorry`,
`0` `maxHeartbeats`):
1. Runs compile-time arch-isolation guard (`checkEnvNoX64`).
2. Emits all 3 verified ELF64 `.o` objects directly from computable certified `Cert.code` streams
   (`0` `PrintC`, `0` host `cc`, `0` re-lowering!).
3. Verifies `readelf -h -S -s` (`AArch64`, `ET_REL`, NX `.note.GNU-stack`),
   `ld.lld -r` combined relocatable link (`777` `T`, `0` `U` undefined symbols!), and
   every public C ABI + shim helper symbol.
4. Audits `<= std3` axioms across ALL exported `MatMod_eq`, `Cert_code_eq`, cross-layer bound,
   `indBudget`, `FnSpecGen`, `FnSpec`, `checkCompileGenResult`, and `Obj{1,2,3}_elf_sound`
   theorems!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3cFullKernelArm64Test

open LeanQbe.T
open LeanQbe.T.Examples.LeanKernel.FullKernel
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64RtCert
open LeanQbeTest.T.Lk3cFullKernelArm64TcFlat
open LeanQbeTest.T.Lk3cFullKernelArm64AdCert
open LeanQbeTest.T.Lk3cFullKernelArm64Emit

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoX64 "Lk3cFullKernelArm64Test"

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
  let dir : System.FilePath := s!"/tmp/lk3c_arm64_elf64_{stamp}"
  IO.FS.createDirAll dir
  try
    let (sz1, sz2, sz3) ← emitArm64FullKernelObjs dir
    if sz1 == 0 || sz2 == 0 || sz3 == 0 then
      throw (IO.userError s!"empty ELF64 output: {sz1}, {sz2}, {sz3}")
    for obj in ["lk_rt_core_env.o", "lk_tc_engine.o", "lk_add_decl_ind.o"] do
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
    let combined := (dir / "lk_full_kernel_combined.o").toString
    let _ ← runCmdChecked lld
      #[ "-r"
       , (dir / "lk_rt_core_env.o").toString
       , (dir / "lk_tc_engine.o").toString
       , (dir / "lk_add_decl_ind.o").toString
       , "-o", combined ]
    let nmOut ← runCmdChecked "nm" #[combined]
    let lines := nmOut.splitOn "\n"
    let defCount := (lines.filter fun l => hasSubstr l " T ").length
    let undefLines := lines.filter fun l => hasSubstr l " U "
    if defCount != 777 then
      throw (IO.userError s!"expected 777 defined T syms, got {defCount}")
    if !undefLines.isEmpty then
      throw (IO.userError s!"unexpected undefined syms: {undefLines}")
    for sym in lkFullKernelPublicSyms ++ lkFkShimL1Seeds do
      if !hasSubstr nmOut s!" T {sym}" then
        throw (IO.userError s!"missing exported C ABI symbol {sym}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``lkFkRtArm64MatMod_eq
  , ``lkFkAccArm64MatMod_eq
  , ``lkFkTcArm64BudgetMod_fns_scc_eq
  , ``lkFkIndArm64MatMod_eq
  , ``lkFkAdArm64MatMod_eq
  , ``lkFkRtArm64Cert_code_eq
  , ``lkFkAccArm64Cert_code_eq
  , ``lkFkTcArm64SccCert_code_eq
  , ``lkFkIndArm64Cert_code_eq
  , ``lkFkAdArm64Cert_code_eq
  , ``lkFkRtArm64_len
  , ``lkFkAccArm64_len
  , ``lkFkTcArm64_len
  , ``lkFkIndArm64_len
  , ``lkFkAdArm64_len
  , ``lkFkRtArm64_bound_le
  , ``lkFkAccArm64_bound_le
  , ``lkFkTcArm64_bound_le
  , ``lkFkIndArm64_bound_le
  , ``lkFkAdArm64_bound_le
  , ``lkFkAccArm64_ext_bounds_sound
  , ``lkFkTcArm64_ext_bounds_sound
  , ``lkFkIndArm64_ext_bounds_sound
  , ``lkFkAdArm64_ext_bounds_sound
  , ``lkFkIndArm64_fnAddr_bounds_sound
  , ``lkFkAdArm64_fnAddr_bounds_sound
  , ``lkFkRtArm64_all_fnSpecGen
  , ``lkFkAccArm64_all_fnSpecGen
  , ``lkFkTcArm64_all_fnSpec
  , ``lkFkIndArm64_all_fnSpecGen
  , ``lkFkAdArm64_all_fnSpecGen
  , ``lkFkRtArm64_checkCompileGenResult
  , ``lkFkAccArm64_checkCompileGenResult
  , ``lkFkIndArm64_checkCompileGenResult
  , ``lkFkAdArm64_checkCompileGenResult
  , ``lkFkObj1Arm64_elf_sound
  , ``lkFkObj2Arm64_elf_sound
  , ``lkFkObj3Arm64_elf_sound
  ]

end LeanQbeTest.T.Lk3cFullKernelArm64Test
