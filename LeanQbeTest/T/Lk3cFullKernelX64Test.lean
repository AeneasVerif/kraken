/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Lean.Util.Path
import LeanQbeTest.T.Lk3cFullKernelX64Emit
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbeTest.T.Lk3cFullKernelX64Emit
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 Full-Kernel Verified ELF64 `ET_REL` Verification Suite (`Lk3cFullKernelX64Test`)

Strictly X64-isolated leaf test (`0` `public import`, `checkEnvNoArm`, `<= std3`, `0` `sorry`,
`0` `maxHeartbeats`):
1. Runs compile-time arch-isolation guard (`checkEnvNoArm`).
2. Emits all 3 verified ELF64 `.o` objects (`lk_rt_core_env.o`, `lk_tc_engine.o`,
   `lk_add_decl_ind.o`) directly from kernel-verified `DirectCertGen` / `LinkedCertSccTables`
   machine-code streams (`0` `PrintC`, `0` host `cc` for kernel code!).
3. Verifies `readelf -h -S -s` (`Advanced Micro Devices X86-64`, `ET_REL`, NX `.note.GNU-stack`),
   `nm` defined symbol counts (`438` + `97` + `148` = `683` `T` syms), and
   `ld.lld -r` combined relocatable link (`683` `T`, `0` `U` undefined symbols!).
4. Audits `<= std3` axioms across all exported host-linking & bound theorems!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3cFullKernelX64Test

open LeanQbe.T
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelX64Emit

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk3cFullKernelX64Test"

private def hasSubstr (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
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

private def lkFkX64SmokeC : String :=
  "#include <stdio.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"lk_full_kernel_abi.h\"\n\n" ++
  "static uint64_t g_slab[131072];\n" ++
  "int main(void) {\n" ++
  "  LkFkRuntimeBuf rt; LkFkEnvBuf env; LkFkTcStateBuf st;\n" ++
  "  memset(&rt, 0, sizeof(rt)); memset(&env, 0, sizeof(env)); memset(&st, 0, sizeof(st));\n" ++
  "  lk_fk_rt_init(&rt);\n" ++
  "  uint64_t sb = (uint64_t)(uintptr_t)g_slab;\n" ++
  "  if (lk_fk_rt_add_slab(&rt, sb, sizeof(g_slab)) == 0ULL) return 1;\n" ++
  "  lk_fk_env_init(&env, 0u);\n" ++
  "  if (lk_fk_tc_state_init(&st, &rt, &env) == 0u) return 2;\n" ++
  "  uint32_t err = 99u;\n" ++
  "  uint64_t l0 = lk_expr_mk_lit(&rt, lk_lit_mk_nat(&rt, lk_fk_nat_from_u64(&rt, 42ULL)));\n" ++
  "  if (l0 == 0ULL) return 3;\n" ++
  "  uint64_t w = lk_fk_whnf(&st, l0, NULL, &err);\n" ++
  "  if (w == 0ULL || err != 0u || lk_fk_expr_equal(&rt, l0, w) != 1u) return 4;\n" ++
  "  uint32_t deq = lk_fk_is_def_eq(&st, l0, w, NULL, &err);\n" ++
  "  if (deq != 1u || err != 0u) return 5;\n" ++
  "  uint64_t ty = lk_fk_check(&st, l0, 1ULL, 1u, NULL, &err);\n" ++
  "  if (ty == 0ULL || err != 0u) return 6;\n" ++
  "  lk_fk_dec(&rt, ty); lk_fk_dec(&rt, w); lk_fk_dec(&rt, l0);\n" ++
  "  lk_fk_tc_state_destroy(&st); lk_fk_env_destroy(&rt, &env);\n" ++
  "  if (lk_fk_rt_live_objs(&rt) != 0ULL) return 7;\n" ++
  "  lk_fk_rt_destroy(&rt);\n" ++
  "  printf(\"LK3C_X64_ELF64_SMOKE_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/lk3c_x64_elf64_{stamp}"
  IO.FS.createDirAll dir
  try
    let (sz1, sz2, sz3) ← emitX64FullKernelObjs dir
    if sz1 == 0 || sz2 == 0 || sz3 == 0 then
      throw (IO.userError s!"empty ELF64 output: {sz1}, {sz2}, {sz3}")
    for obj in ["lk_rt_core_env.o", "lk_tc_engine.o", "lk_add_decl_ind.o"] do
      let p := (dir / obj).toString
      let hdr ← runCmdChecked "readelf" #["-h", "-S", p]
      if !hasSubstr hdr "REL (Relocatable file)" then
        throw (IO.userError s!"{obj}: missing ET_REL")
      if !hasSubstr hdr "Advanced Micro Devices X86-64" then
        throw (IO.userError s!"{obj}: wrong ELF e_machine (expected Advanced Micro Devices X86-64)")
      if !hasSubstr hdr ".note.GNU-stack" then
        throw (IO.userError s!"{obj}: missing NX .note.GNU-stack")
      let symOut ← runCmdChecked "readelf" #["-sW", p]
      if !hasSubstr symOut ".text" then
        throw (IO.userError s!"{obj}: missing .text section symbol")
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
    if defCount != 683 then
      throw (IO.userError s!"expected 683 defined T syms, got {defCount}")
    if !undefLines.isEmpty then
      throw (IO.userError s!"unexpected undefined syms: {undefLines}")
    for sym in lkFullKernelPublicSyms do
      if !hasSubstr nmOut s!" T {sym}" then
        throw (IO.userError s!"missing exported C ABI symbol {sym}")
    -- Execute live native C smoke harness directly against the 3 LeanQbe-emitted x86-64 .o files!
    let archOut ← runCmdChecked "uname" #["-m"]
    if archOut.trimAscii.toString == "x86_64" then
      let harnessC := dir / "lk_fk_smoke.c"
      IO.FS.writeFile harnessC lkFkX64SmokeC
      let bin := dir / "lk_fk_smoke"
      let cc ← resolveCc
      let _ ← runCmdChecked cc
        #[ "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"
         , "-I", dir.toString
         , harnessC.toString
         , (dir / "lk_rt_core_env.o").toString
         , (dir / "lk_tc_engine.o").toString
         , (dir / "lk_add_decl_ind.o").toString
         , "-o", bin.toString ]
      let runOut ← runCmdChecked bin.toString #[]
      if !runOut.trimAscii.toString.endsWith "LK3C_X64_ELF64_SMOKE_OK" then
        throw (IO.userError s!"unexpected x64 smoke output: {runOut}")

  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``lkFkRtX64_len
  , ``lkFkRtX64_bound_le
  , ``lkFkTcX64_len
  , ``lkFkTcX64_bound_le
  , ``lkFkTcX64_all_fnSpec
  , ``lkFkAdX64_len
  , ``lkFkAdX64_bound_le
  ]

end LeanQbeTest.T.Lk3cFullKernelX64Test
