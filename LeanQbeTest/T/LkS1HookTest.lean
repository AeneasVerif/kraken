/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Flat
import LeanQbe.T.Module
import LeanQbe.T.PrintC
import LeanQbe.T.PrintCpp
import LeanQbe.T.FlatInterp
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Std.Alloc.Growable.Src.Header
import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
import LeanQbe.T.Examples.LeanKernel.Accel.Lqb0
import LeanQbe.T.Examples.LeanKernel.Accel.InterpSpec
import LeanQbe.T.Examples.LeanKernel.Accel.EvalFuelFree
import LeanQbe.T.Examples.LeanKernel.Accel.Det
import LeanQbe.T.Examples.LeanKernel.Accel.Cert
import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Cert
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.HookElab
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Cert
meta import Lean
meta import Lean.Elab.Command
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.PrintCpp
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.Std.Alloc.Growable.Src.Header
meta import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
meta import LeanQbe.T.Examples.LeanKernel.Accel.Lqb0
meta import LeanQbe.T.Examples.LeanKernel.Accel.InterpSpec
meta import LeanQbe.T.Examples.LeanKernel.Accel.EvalFuelFree
meta import LeanQbe.T.Examples.LeanKernel.Accel.Det
meta import LeanQbe.T.Examples.LeanKernel.Accel.Cert
meta import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Cert
meta import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
meta import LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
meta import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch
meta import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Cert

/-!
# `LK-S1` Read-Only Hook, `EnvPinned`, & Direct `LQB0` / `soundInterp_det` Suite (`LkS1HookTest`)

Arch-isolated (`0` X64 / Arm64 imports, `<= std3`, `0` hardcoded personal paths) verification:
1. **Architecture-isolation guard** (`0` `Kraken.X64`/`Kraken.AArch64`/`Amd64`/`Arm64` imports).
2. **Dynamic sysroot + live `<lean/lean.h>` v4.37.0 C11/C++17 ABI & `libleanshared` oracle**:
   resolves `LEAN_SYSROOT` / `Lean.findSysroot` and `CC`/`CXX` via `$PATH`; static-asserts all
   `lk_accel_hook.h` layouts against `<lean/lean.h>`, and executes the `PrintC`-compiled
   `lkHookDispatchMod` read-only functions directly on live `libleanshared` `lean_object*`s
   (including `m_rc == 0` persistent objects), asserting zero refcount mutation.
3. **Direct `LQB0` multi-function checker, `soundInterp_det`, & `0`-axiom `Eq.refl` witnesses**:
   constructs a 2-function 6-register linear-memory checker directly as a `FlatMod0` -> `encodeMod0`
   -> `runSafeLqb0` / `evalFuelFree` / `soundInterp_det` (`refInterp` vs any `SoundInterp`,
   specialized to `CoreVM.coreVmQbeInterp`), and checks 4-way differential agreement across
   `FlatInterp`, `FastInterp.RB64`, `runSafeLqb0`, and `CoreVM.runCoreVmQbeBA`.
4. **Closed stackalloc-free C0 test suite (`lkS1TestMod`)**:
   - `lk_ro_mpz_valid`, `lk_ro_nat_to_u64`, `lk_ro_expr_is_ground`, `lk_ro_recognize_trigger`,
     and `lk_c0_marshal_prod_nat_nat` roundtrip.
   - `EnvPinned` positive tests (`fuelAcc` as BOTH `thmInfo` AND pruned safe tag-0 ax-stub;
     `defn`/`induct`/`ctor`/`rec`; `ImportedTree` + `PHashMap`) AND 12 negative tamper-rejection
     tests (tampered `fuelAcc` type, unsafe axiom, shadowed `defn -> axiom`, tampered `defn`
     value/type/safety, tampered `induct`/`ctor`/`rec`, missing const, local `PHashMap` override
     tamper, unforced `ImportedTree.lazy` `Thunk`).
   - End-to-end `lk_hook_eval_ro` executing an LQB0 program matching `InterpSpec` byte-for-byte.
5. **4-way differential parity** on `lkS1TestMod`: `FlatInterp`, unfused & fused
   `FastInterp.RB64`, `PrintC` C99 (`-O2 -Wall -Wextra -Werror -fsanitize=address,undefined`),
   and `PrintCpp` C++20 compilation.
6. **`#assert_std3` axiom audit** on `Accel.Det` (`soundInterp_det`), `CoreVM`, `Hook.Cert`,
   and all exported `LkS1HookTest` theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.LkS1HookTest

open _root_.Std
open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert
open LeanQbe.T.Examples.LeanKernel.Accel.Hook
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Cert

/-! ## 1. Architecture-Isolation Guard (`0` X64 / Arm64 Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "LkS1HookTest leaked arch imports: {arch.toList}"

private def zeroMemRegion (base : BitVec 64) (len : Nat) : Mem 64 :=
  (List.replicate len (0 : UInt8)).At base

private def runFlatOn (m : LeanQbe.T.Module) (fn : Sym) (argTys retTys : List Ty)
    (args : Tup Val argTys) (m0 : Mem 64) (fuel : Nat := 4000000) :
    IO (Tup Val retTys × Mem 64) :=
  match interpModuleStack m fuel fn argTys retTys args m0 with
  | .ok res m' => pure (res, m')
  | .ub => throw (IO.userError s!"FlatInterp {fn}: ub")
  | .outOfFuel => throw (IO.userError s!"FlatInterp {fn}: outOfFuel")
  | .exit f _ _ => throw (IO.userError s!"FlatInterp {fn}: exit {f}")

private def assertEqIO {α : Type} [BEq α] [Repr α] (got exp : α) (msg : String) : IO Unit := do
  if got != exp then
    throw (IO.userError s!"{msg}: got {repr got}, expected {repr exp}")

private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def resolveTool (envVar fallback : String) : IO String := do
  match ← IO.getEnv envVar with
  | some v => if v.isEmpty then pure fallback else pure v
  | none => pure fallback

private meta def resolveLeanSysroot : IO System.FilePath := do
  match ← IO.getEnv "LEAN_SYSROOT" with
  | some s => if !s.isEmpty then return ⟨s⟩
  | none => pure ()
  Lean.findSysroot

/-! ## 2. Live `<lean/lean.h>` v4.37.0 C11/C++17 ABI & `libleanshared` Runtime Oracle -/

private def lkS1AbiOracleSrc : String :=
  "#include <stddef.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <stdio.h>\n" ++
  "#include <string.h>\n" ++
  "#include <lean/lean.h>\n\n" ++
  "typedef uint8_t u8;\n" ++
  "typedef uint16_t u16;\n" ++
  "typedef uint32_t u32;\n" ++
  "typedef uint64_t u64;\n" ++
  "typedef int32_t i32;\n" ++
  "#ifdef __cplusplus\n" ++
  "#define _Static_assert static_assert\n" ++
  "#define LK_SA(c, m) static_assert((c), m)\n" ++
  "extern \"C\" {\n" ++
  "void lean_initialize_runtime_module(void);\n" ++
  "#else\n" ++
  "#define LK_SA(c, m) _Static_assert((c), m)\n" ++
  "extern void lean_initialize_runtime_module(void);\n" ++
  "#endif\n" ++
  "uint32_t lk_ro_mpz_valid(uint64_t o);\n" ++
  "uint32_t lk_ro_nat_to_u64(uint64_t o, uint64_t *out);\n" ++
  "uint32_t lk_ro_expr_is_ground(uint64_t o);\n" ++
  "uint32_t lk_ro_string_eq(uint64_t a, uint64_t b);\n" ++
  "#ifdef __cplusplus\n" ++
  "}\n" ++
  "#endif\n\n" ++
  "#include \"c0_growable_alloc.h\"\n" ++
  "#include \"lk_accel_hook.h\"\n\n" ++
  "LK_SA(LK_H_MAX_CTOR_TAG == LeanMaxCtorTag, \"LK_H_MAX_CTOR_TAG\");\n" ++
  "LK_SA(LK_H_TAG_ARRAY == LeanArray, \"LK_H_TAG_ARRAY\");\n" ++
  "LK_SA(LK_H_TAG_STRING == LeanString, \"LK_H_TAG_STRING\");\n" ++
  "LK_SA(LK_H_TAG_MPZ == LeanMPZ, \"LK_H_TAG_MPZ\");\n" ++
  "LK_SA(LK_H_TAG_THUNK == LeanThunk, \"LK_H_TAG_THUNK\");\n" ++
  "LK_SA(LK_H_TAG_RESERVED == LeanReserved, \"LK_H_TAG_RESERVED\");\n" ++
  "LK_SA(sizeof(LkHookObj) == sizeof(lean_object), \"LkHookObj size\");\n" ++
  "LK_SA(offsetof(LkHookObj, m_rc) == offsetof(lean_object, m_rc), \"m_rc\");\n" ++
  "LK_SA(sizeof(LkHookArray) == sizeof(lean_array_object), \"LkHookArray\");\n" ++
  "LK_SA(sizeof(LkHookString) == sizeof(lean_string_object), \"LkHookString\");\n" ++
  "LK_SA(sizeof(LkHookThunk) == sizeof(lean_thunk_object), \"LkHookThunk\");\n\n" ++
  "int main(void) {\n" ++
  "  lean_initialize_runtime_module();\n" ++
  "  /* 0. Exact byte-for-byte bitfield layout parity: lean_object <-> LkHookObj */\n" ++
  "  lean_object lo_hdr;\n" ++
  "  memset(&lo_hdr, 0, sizeof(lo_hdr));\n" ++
  "  lo_hdr.m_rc = 0x11223344;\n" ++
  "  lo_hdr.m_cs_sz = 0x5566u;\n" ++
  "  lo_hdr.m_other = 0x77u;\n" ++
  "  lo_hdr.m_tag = 0x88u;\n" ++
  "  LkHookObj ho_hdr;\n" ++
  "  memcpy(&ho_hdr, &lo_hdr, sizeof(ho_hdr));\n" ++
  "  if (ho_hdr.m_rc != 0x11223344 || ho_hdr.m_cs_sz != 0x5566u ||\n" ++
  "      ho_hdr.m_other != 0x77u || ho_hdr.m_tag != 0x88u) return 99;\n" ++
  "  /* 1. Small scalar Nat + 1-limb big Nat (persistent m_rc == 0 & ST m_rc == 1) */\n" ++
  "  lean_object *n_small = lean_uint64_to_nat(LK_H_MAX_SMALL_NAT);\n" ++
  "  uint64_t val = 0ULL;\n" ++
  "  if (lk_ro_nat_to_u64((uint64_t)(uintptr_t)n_small, &val) != 1u ||\n" ++
  "      val != LK_H_MAX_SMALL_NAT) return 1;\n" ++
  "  lean_object *n_big = lean_uint64_to_nat(0x8000000000000000ULL);\n" ++
  "  int32_t rc_before = n_big->m_rc;\n" ++
  "  if (lk_ro_mpz_valid((uint64_t)(uintptr_t)n_big) != 1u) return 2;\n" ++
  "  if (lk_ro_nat_to_u64((uint64_t)(uintptr_t)n_big, &val) != 1u ||\n" ++
  "      val != 0x8000000000000000ULL) return 3;\n" ++
  "  if (n_big->m_rc != rc_before) return 4;\n" ++
  "  lean_mark_persistent(n_big);\n" ++
  "  if (n_big->m_rc != 0) return 5;\n" ++
  "  if (lk_ro_nat_to_u64((uint64_t)(uintptr_t)n_big, &val) != 1u ||\n" ++
  "      val != 0x8000000000000000ULL || n_big->m_rc != 0) return 6;\n" ++
  "  /* 2. Multi-limb live MPZ (2^128 + 1) */\n" ++
  "  lean_object *n_128 = lean_cstr_to_nat(\"340282366920938463463374607431768211457\");\n" ++
  "  int32_t rc128 = n_128->m_rc;\n" ++
  "  if (lk_ro_mpz_valid((uint64_t)(uintptr_t)n_128) != 1u) return 7;\n" ++
  "  if (lk_ro_nat_to_u64((uint64_t)(uintptr_t)n_128, &val) != 0u) return 8;\n" ++
  "  if (n_128->m_rc != rc128) return 9;\n" ++
  "  lean_dec(n_128);\n" ++
  "  /* 3. Persistent live Lean String equality (zero RC mutation) */\n" ++
  "  lean_object *s1 = lean_mk_string(\"evalFuelFree\");\n" ++
  "  lean_object *s2 = lean_mk_string(\"evalFuelFree\");\n" ++
  "  lean_object *s3 = lean_mk_string(\"runSafeLqb0\");\n" ++
  "  lean_mark_persistent(s1);\n" ++
  "  int32_t rcs2 = s2->m_rc;\n" ++
  "  if (lk_ro_string_eq((uint64_t)(uintptr_t)s1, (uint64_t)(uintptr_t)s2) != 1u) return 10;\n" ++
  "  if (lk_ro_string_eq((uint64_t)(uintptr_t)s1, (uint64_t)(uintptr_t)s3) != 0u) return 11;\n" ++
  "  if (s1->m_rc != 0 || s2->m_rc != rcs2) return 12;\n" ++
  "  lean_dec(s2);\n" ++
  "  lean_dec(s3);\n" ++
  "  /* 4. Live persistent Expr groundness check (Expr.lit tag=9, 1 obj + 8B data) */\n" ++
  "  lean_object *e_ground = lean_alloc_ctor(LK_H_EXPR_LIT, 1, 8);\n" ++
  "  lean_ctor_set(e_ground, 0, lean_box(0));\n" ++
  "  lean_ctor_set_uint64(e_ground, sizeof(void *) * 1, 0x000000123456789AULL);\n" ++
  "  lean_mark_persistent(e_ground);\n" ++
  "  if (lk_ro_expr_is_ground((uint64_t)(uintptr_t)e_ground) != 1u ||\n" ++
  "      e_ground->m_rc != 0) return 13;\n" ++
  "  lean_object *e_fvar = lean_alloc_ctor(LK_H_EXPR_FVAR, 1, 8);\n" ++
  "  lean_ctor_set(e_fvar, 0, lean_box(0));\n" ++
  "  lean_ctor_set_uint64(e_fvar, sizeof(void *) * 1, (1ULL << 40));\n" ++
  "  int32_t rcfv = e_fvar->m_rc;\n" ++
  "  if (lk_ro_expr_is_ground((uint64_t)(uintptr_t)e_fvar) != 0u ||\n" ++
  "      e_fvar->m_rc != rcfv) return 14;\n" ++
  "  lean_dec(e_fvar);\n" ++
  "  printf(\"LKS1_ABI_ORACLE_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show Lean.CoreM Unit from do
  let sysroot ← resolveLeanSysroot
  let incDir := (← IO.getEnv "LEAN_INCLUDE_DIR").getD (sysroot / "include").toString
  let libDir := (← IO.getEnv "LEAN_LIB_DIR").getD (sysroot / "lib" / "lean").toString
  let cc ← resolveTool "CC" "cc"
  let cxx ← resolveTool "CXX" "c++"
  let hdrs := getC0Headers (← Lean.getEnv)
  let some hGrow := hdrs.get? "c0_growable_alloc.h"
    | throwError "missing live c0_growable_alloc.h header"
  let some hHook := hdrs.get? "lk_accel_hook.h"
    | throwError "missing live lk_accel_hook.h header"
  let hookCSrc ← match PrintC.ppTModule lkHookDispatchMod with
    | .ok s => pure s | .error e => throwError "PrintC lkHookDispatchMod failed: {e}"
  let tmpBase := (← IO.getEnv "TMPDIR").getD "/tmp"
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"{tmpBase}/lks1_abi_oracle_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "c0_growable_alloc.h") hGrow
    IO.FS.writeFile (dir / "lk_accel_hook.h") hHook
    IO.FS.writeFile (dir / "lk_hook.c") hookCSrc
    IO.FS.writeFile (dir / "oracle.c") lkS1AbiOracleSrc
    IO.FS.writeFile (dir / "oracle.cpp") lkS1AbiOracleSrc
    let hookObj := dir / "lk_hook.o"
    let _ ← runCmdChecked cc
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , "-c", (dir / "lk_hook.c").toString, "-o", hookObj.toString ]
    let cBin := dir / "oracle_c11"
    let _ ← runCmdChecked cc
      #[ "-std=c11", "-O2", "-I", dir.toString, "-I", incDir
       , (dir / "oracle.c").toString, hookObj.toString
       , "-L", libDir, s!"-Wl,-rpath,{libDir}", "-lleanshared"
       , "-o", cBin.toString ]
    let outC ← runCmdChecked cBin.toString #[]
    if !outC.trimAscii.toString.endsWith "LKS1_ABI_ORACLE_OK" then
      throwError "unexpected C11 ABI oracle output: {outC}"
    let cppBin := dir / "oracle_cpp17"
    let _ ← runCmdChecked cxx
      #[ "-std=c++17", "-O2", "-I", dir.toString, "-I", incDir
       , (dir / "oracle.cpp").toString, hookObj.toString
       , "-L", libDir, s!"-Wl,-rpath,{libDir}", "-lleanshared"
       , "-o", cppBin.toString ]
    let outCpp ← runCmdChecked cppBin.toString #[]
    if !outCpp.trimAscii.toString.endsWith "LKS1_ABI_ORACLE_OK" then
      throwError "unexpected C++17 ABI oracle output: {outCpp}"
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 3. Direct `LQB0` Multi-Function Checker, `soundInterp_det`, & `Eq.refl` Witnesses -/

lk_hook_c0! lkS1DemoChecker "
u64 lks1_mix_byte(u64 x, u64 k) {
  return ((x ^ k) + 7ULL) & 255ULL;
}

u64 lks1_demo_check(u64 in_ptr, u64 in_len, u64 out_ptr, u64 out_len,
                    u64 scr_ptr, u64 scr_len) {
  if (in_len != 4ULL || out_len != 4ULL || scr_len < 4ULL) {
    return 99ULL;
  }
  u8 *inp = (u8 *)in_ptr;
  u8 *outp = (u8 *)out_ptr;
  u8 *scrp = (u8 *)scr_ptr;
  u64 i = 0ULL;
  u64 acc = 0ULL;
  while (i < 4ULL) {
    u64 b = (u64)inp[i];
    u64 m = lks1_mix_byte(b, 0x5AULL + i);
    scrp[i] = (u8)m;
    outp[i] = scrp[i];
    acc = acc + m;
    i = i + 1ULL;
  }
  return acc;
}
"

private def lkS1DemoMod : LeanQbe.T.Module :=
  { fns := lkS1DemoChecker_fns, externs := [], exits := [] }

private def lkS1DemoRB64 : FastInterp.RB64.Prog :=
  match FastInterp.QbeToRB64.compileModule lkS1DemoMod with
  | .ok p => p
  | .error _ => { code := #[], fns := #[], fnNames := #[], callTables := #[] }

/-- Direct 2-function 6-register `FlatMod0` matching `lkS1DemoChecker` (`fn 0`: `lks1_demo_check`
with bounds check, scratchpad write/readback, and output copy; `fn 1`: `lks1_mix_byte`). -/
private def lkS1DemoMod0 : FlatMod0 :=
  { outLen := 4
    maxDepth := 4
    fns :=
      [ { numArgs := 6
          numRegs := 15
          code :=
            [ mkConstLo 6 4
            , mkBin opCeq 7 1 6
            , mkJnz 7 4
            , mkJmp 28
            , mkBin opCeq 7 3 6
            , mkJnz 7 7
            , mkJmp 28
            , mkBin opCult 7 5 6
            , mkJnz 7 28
            , mkConstLo 7 0
            , mkConstLo 8 0
            , mkConstLo 14 1
            , mkBin opCult 9 7 6
            , mkJnz 9 15
            , mkRet 8
            , mkBin opAdd 10 0 7
            , mkLoad opLoad8 11 10
            , mkConstLo 12 0x5A
            , mkBin opAdd 12 12 7
            , mkCall 13 11 2 1
            , mkBin opAdd 10 4 7
            , mkStore opStore8 10 13
            , mkLoad opLoad8 13 10
            , mkBin opAdd 10 2 7
            , mkStore opStore8 10 13
            , mkBin opAdd 8 8 13
            , mkBin opAdd 7 7 14
            , mkJmp 12
            , mkConstLo 9 99
            , mkRet 9 ] }
      , { numArgs := 2
          numRegs := 5
          code :=
            [ mkBin opBxor 2 0 1
            , mkConstLo 3 7
            , mkBin opAdd 2 2 3
            , mkConstLo 4 255
            , mkBin opBand 2 2 4
            , mkRet 2 ] } ] }

private def lkS1DemoProgNat : Nat := encodeMod0 lkS1DemoMod0
private def lkS1DemoInBytes : List Nat := [0x10, 0x20, 0x30, 0x40]
private def lkS1DemoInBuf : Nat := encodeBytesNat lkS1DemoInBytes
private def lkS1DemoExpBytes : List Nat := [0x51, 0x82, 0x73, 0x24]
private def lkS1DemoExpOutBuf : Nat := encodeBytesNat lkS1DemoExpBytes
private def lkS1DemoExpRc : Nat := 0x51 + 0x82 + 0x73 + 0x24

private def initArenaMem (inBuf inLen outLen scrLen : Nat) : Mem 64 :=
  ((decodeBytesNatAux inBuf inLen).map UInt8.ofNat ++
    List.replicate (outLen + scrLen) (0 : UInt8)).At 0#64

private def abiArgs6 (inLen outLen scrLen : Nat) : List UInt64 :=
  [0, UInt64.ofNat inLen, UInt64.ofNat inLen, UInt64.ofNat outLen,
    UInt64.ofNat (inLen + outLen), UInt64.ofNat scrLen]

#guard lkS1DemoMod.checkAcyclic == true
#guard lkS1DemoMod.fns.all Fn.noStackAlloc == true
#guard (FastInterp.QbeToRB64.compileModule lkS1DemoMod).isOk == true
#guard decodeMod0 lkS1DemoProgNat == some lkS1DemoMod0
#guard runSafeLqb0 lkS1DemoProgNat lkS1DemoInBuf 16 (2 ^ 9) ==
  .ok (lkS1DemoExpRc, lkS1DemoExpOutBuf)

private theorem hDemoOk :
    ∃ e, (runSafeLqb0 lkS1DemoProgNat lkS1DemoInBuf 16 (2 ^ e)).isOk :=
  ⟨9, rfl⟩

private theorem hDemoSafe : CallSafe lkS1DemoProgNat lkS1DemoInBuf 16 :=
  (callSafe_iff_exists_pow2_ok lkS1DemoProgNat lkS1DemoInBuf 16).mpr hDemoOk

/-- `0`-axiom kernel `Eq.refl` roundtrip & execution witness for direct `LQB0`
multi-function checker `lkS1DemoMod0`. -/
theorem test_lqb0_demo_refl :
    decodeMod0 lkS1DemoProgNat = some lkS1DemoMod0 ∧
    runSafeLqb0 lkS1DemoProgNat lkS1DemoInBuf 16 (2 ^ 9) =
      .ok (lkS1DemoExpRc, lkS1DemoExpOutBuf) :=
  ⟨rfl, rfl⟩

/-- Concrete `evalFuelFree` agreement witness on direct `LQB0` `lkS1DemoMod0`. -/
theorem test_lqb0_demo_evalFuelFree_eq :
    evalFuelFree lkS1DemoProgNat lkS1DemoInBuf 16 hDemoOk =
      (lkS1DemoExpRc, lkS1DemoExpOutBuf) :=
  evalFuelFree_eq_of_runSafe (e := 9) rfl hDemoOk

/-- `soundInterp_det` witness: every `SoundInterp` (including `CoreVM` and native JIT backends)
agrees with `refInterp` and returns `(lkS1DemoExpRc, lkS1DemoExpOutBuf)` on `lkS1DemoMod0`
with zero lockstep cross-translator. -/
theorem test_lqb0_demo_soundInterp_det (I : SoundInterp)
    (hdom : I.Dom lkS1DemoProgNat lkS1DemoInBuf 16) :
    refInterp.run lkS1DemoProgNat lkS1DemoInBuf 16 hDemoSafe trivial =
      I.run lkS1DemoProgNat lkS1DemoInBuf 16 hDemoSafe hdom ∧
    I.run lkS1DemoProgNat lkS1DemoInBuf 16 hDemoSafe hdom =
      (lkS1DemoExpRc, lkS1DemoExpOutBuf) := by
  have hdet := soundInterp_det refInterp I lkS1DemoProgNat lkS1DemoInBuf 16
    hDemoSafe trivial hdom hDemoSafe.toSingleton
  have href : refInterp.run lkS1DemoProgNat lkS1DemoInBuf 16 hDemoSafe trivial =
      (lkS1DemoExpRc, lkS1DemoExpOutBuf) := by
    change evalFuelFree lkS1DemoProgNat lkS1DemoInBuf 16 _ = _
    rw [evalFuelFree_irrel _ _ _ _ hDemoOk]
    exact test_lqb0_demo_evalFuelFree_eq
  exact ⟨hdet, hdet.symm.trans href⟩

/-- Concrete `CoreVM.coreVmQbeInterp` specialization via `soundInterp_det`. -/
theorem test_lqb0_demo_coreVm_eq_refInterp
    (hdom : CoreVM.CoreVmDom lkS1DemoProgNat lkS1DemoInBuf 16) :
    CoreVM.coreVmQbeInterp.run lkS1DemoProgNat lkS1DemoInBuf 16 hDemoSafe hdom =
      (lkS1DemoExpRc, lkS1DemoExpOutBuf) :=
  (test_lqb0_demo_soundInterp_det CoreVM.coreVmQbeInterp hdom).2

-- Differential check: `FlatInterp` vs `RB64.run` vs `runSafeLqb0` vs `CoreVM.runCoreVmQbeBA`
#eval show IO Unit from do
  let m0 := initArenaMem lkS1DemoInBuf 4 4 16
  let ((rcFlat, ()), mFlat) ← runFlatOn lkS1DemoMod "lks1_demo_check"
    [i64, i64, i64, i64, i64, i64] [i64]
    (0#64, 4#64, 4#64, 4#64, 8#64, 16#64, ()) m0
  assertEqIO rcFlat.toNat lkS1DemoExpRc "FlatInterp lkS1DemoMod rc"
  for i in [0, 1, 2, 3] do
    let b := (mFlat.get? (BitVec.ofNat 64 (4 + i))).map UInt8.toNat
    assertEqIO b (lkS1DemoExpBytes[i]?) s!"FlatInterp lkS1DemoMod out[{i}]"
  let s0 := FastInterp.RB64.init lkS1DemoRB64 "lks1_demo_check" (abiArgs6 4 4 16) m0
  match FastInterp.RB64.run lkS1DemoRB64 10000 s0 with
  | .done [rcRb] mRb =>
    assertEqIO rcRb.toNat lkS1DemoExpRc "RB64 lkS1DemoMod rc"
    for i in [0, 1, 2, 3] do
      let b := (mRb.get? (BitVec.ofNat 64 (4 + i))).map UInt8.toNat
      assertEqIO b (lkS1DemoExpBytes[i]?) s!"RB64 lkS1DemoMod out[{i}]"
  | _ => throw (IO.userError "RB64 lkS1DemoMod did not finish cleanly")
  let progBs := LeanQbe.T.Native.decodeBytes lkS1DemoProgNat
  let inBs := lkS1DemoInBytes.map UInt8.ofNat
  let workLen := CoreVM.requiredWorkLen (4 + 4 + 16) 4
  match CoreVM.runCoreVmQbeBA progBs inBs 16 (2 ^ 9) workLen 2000000 with
  | .ok obs =>
    assertEqIO obs.rc CoreVM.lqb0StatusOk "CoreVM lkS1DemoMod0 status"
    assertEqIO (CoreVM.decodeCoreVmOk inBs.length obs)
      (some (lkS1DemoExpRc, lkS1DemoExpOutBuf)) "CoreVM lkS1DemoMod0 result"
  | _ => throw (IO.userError "CoreVM lkS1DemoMod0 did not finish cleanly")

-- Check quot-free / `0`-custom-axiom hygiene on the `Eq.refl` witnesses
#eval show Lean.CoreM Unit from do
  let allowed : List Lean.Name := [``propext, ``Classical.choice]
  for nm in [``test_lqb0_demo_refl, ``test_lqb0_demo_evalFuelFree_eq] do
    let axs ← Lean.collectAxioms nm
    let extra := axs.filter (fun a => !allowed.contains a)
    if !extra.isEmpty then
      throwError "Expected quot-free axioms ⊆ {allowed} for {nm}, got {axs.toList}"

/-! ## 4. Closed Stackalloc-Free C0 Hook & `EnvPinned` Test Suite (`lkS1TestMod`) -/

lk_hook_c0! lkS1DrvCodecTrig "
#include \"c0_growable_alloc.h\"
#include \"lk_accel_hook.h\"

extern void c0_mheap_init(C0MultiHeap *mh);
extern u64 c0_mheap_add_region(C0MultiHeap *mh, u64 base, u64 len);
extern u32 lk_ro_mpz_valid(u64 o);
extern u32 lk_ro_nat_to_u64(u64 o, u64 *out);
extern u32 lk_ro_expr_is_ground(u64 o);
extern u32 lk_ro_extract_nat_lit(u64 e, u64 *out_nat);
extern u32 lk_ro_recognize_trigger(u64 expr_o, u64 rsl_name, LkHookTrigger *out);
extern u32 lk_ro_sized_bytes_len(u64 o, u64 *out_len);
extern u32 lk_ro_sized_bytes_copy(u64 o, u8 *dst, u64 cap, u64 *out_len);
extern u64 lk_c0_marshal_prod_nat_nat(C0MultiHeap *mh, u64 rc, u8 *out_buf, u64 out_len);
extern u64 lk_c0_marshal_expr_nat_lit(C0MultiHeap *mh, u64 nat_obj);
extern u64 lk_ro_ctor_get(u64 o, u32 i);

/* Helper: bump-allocate 8-byte aligned raw memory from a caller test arena. */
u64 lks1_bump(u64 *cur, u64 end, u64 bytes) {
  u64 sz = (bytes + 7ULL) & (~7ULL);
  if (*cur + sz > end) {
    return 0ULL;
  }
  u64 p = *cur;
  *cur = p + sz;
  u64 i = 0ULL;
  while (i < sz) {
    *((u8 *)(p + i)) = (u8)0;
    i = i + 1ULL;
  }
  return p;
}

/* Helper: initialize persistent (m_rc == 0) LkHookObj header. */
void lks1_init_hdr(u64 p, u32 tag, u32 num_objs, u32 cs_sz, i32 rc) {
  LkHookObj *h = (LkHookObj *)p;
  h->m_rc = rc;
  h->m_cs_sz = (u16)cs_sz;
  h->m_other = (u8)num_objs;
  h->m_tag = (u8)tag;
}

/* Helper: build a persistent Lean String object from ASCII literal bytes (1..16 B). */
u64 lks1_mk_str(u64 *cur, u64 end, u64 w0, u64 w1, u64 len) {
  u64 p = lks1_bump(cur, end, 32ULL + len + 1ULL);
  lks1_init_hdr(p, LK_H_TAG_STRING, 0u, 0u, 0);
  LkHookString *s = (LkHookString *)p;
  s->m_size = len + 1ULL;
  s->m_capacity = len + 1ULL;
  s->m_length = len;
  u64 i = 0ULL;
  while (i < len) {
    u64 b = (i < 8ULL) ? ((w0 >> (i * 8ULL)) & 255ULL)
                       : ((w1 >> ((i - 8ULL) * 8ULL)) & 255ULL);
    s->m_data[i] = (u8)b;
    i = i + 1ULL;
  }
  s->m_data[len] = (u8)0;
  return p;
}

/* Helper: build a persistent 1-component Name.str anon s with hash h. */
u64 lks1_mk_name1(u64 *cur, u64 end, u64 str_o, u64 h) {
  u64 p = lks1_bump(cur, end, 32ULL);
  lks1_init_hdr(p, LK_H_NAME_STR, 2u, 32u, 0);
  *((u64 *)(p + 8ULL)) = LK_H_NAME_ANON;
  *((u64 *)(p + 16ULL)) = str_o;
  *((u64 *)(p + 24ULL)) = h;
  return p;
}

/* Helper: build persistent Expr.lit (Literal.natVal nat_o) with Expr.Data = data. */
u64 lks1_mk_nat_expr(u64 *cur, u64 end, u64 nat_o, u64 data) {
  u64 lit = lks1_bump(cur, end, 16ULL);
  lks1_init_hdr(lit, LK_H_LIT_NAT, 1u, 16u, 0);
  *((u64 *)(lit + 8ULL)) = nat_o;
  u64 ex = lks1_bump(cur, end, 24ULL);
  lks1_init_hdr(ex, LK_H_EXPR_LIT, 1u, 24u, 0);
  *((u64 *)(ex + 8ULL)) = lit;
  *((u64 *)(ex + 16ULL)) = data;
  return ex;
}

/* Helper: build persistent Expr.const nm [] with Expr.Data = data. */
u64 lks1_mk_const_expr(u64 *cur, u64 end, u64 nm_o, u64 data) {
  u64 ex = lks1_bump(cur, end, 32ULL);
  lks1_init_hdr(ex, LK_H_EXPR_CONST, 2u, 32u, 0);
  *((u64 *)(ex + 8ULL)) = nm_o;
  *((u64 *)(ex + 16ULL)) = LK_H_LIST_NIL;
  *((u64 *)(ex + 24ULL)) = data;
  return ex;
}

/* Helper: build persistent Expr.app fn arg with Expr.Data = data. */
u64 lks1_mk_app_expr(u64 *cur, u64 end, u64 fn_o, u64 arg_o, u64 data) {
  u64 ex = lks1_bump(cur, end, 32ULL);
  lks1_init_hdr(ex, LK_H_EXPR_APP, 2u, 32u, 0);
  *((u64 *)(ex + 8ULL)) = fn_o;
  *((u64 *)(ex + 16ULL)) = arg_o;
  *((u64 *)(ex + 24ULL)) = data;
  return ex;
}

/* Helper: build persistent LkHookMpz with limbs[0..nlimbs). */
u64 lks1_mk_mpz(u64 *cur, u64 end, u64 *limbs, i32 alloc_n, i32 size_n) {
  u64 p = lks1_bump(cur, end, 24ULL);
  lks1_init_hdr(p, LK_H_TAG_MPZ, 0u, 0u, 0);
  LkHookMpz *m = (LkHookMpz *)p;
  m->mp_alloc = alloc_n;
  m->mp_size = size_n;
  m->mp_d = limbs;
  return p;
}

u64 lks1_test_codec_and_trigger(u64 arena, u64 arena_len) {
  u64 cur = arena;
  u64 end = arena + arena_len;
  /* 1. lk_ro_mpz_valid positive & negative checks */
  u64 *limbs = (u64 *)lks1_bump(&cur, end, 32ULL);
  limbs[0] = 0x8000000000000000ULL;
  limbs[1] = 1ULL;
  u64 m_ok1 = lks1_mk_mpz(&cur, end, limbs, 2, 1);
  if (lk_ro_mpz_valid(m_ok1) != 1u) { return 101ULL; }
  u64 m_ok2 = lks1_mk_mpz(&cur, end, limbs, 2, 2);
  if (lk_ro_mpz_valid(m_ok2) != 1u) { return 102ULL; }
  u64 m_zero = lks1_mk_mpz(&cur, end, limbs, 2, 0);
  if (lk_ro_mpz_valid(m_zero) != 0u) { return 103ULL; }
  u64 m_neg = lks1_mk_mpz(&cur, end, limbs, 2, -1);
  if (lk_ro_mpz_valid(m_neg) != 0u) { return 104ULL; }
  u64 m_small_alloc = lks1_mk_mpz(&cur, end, limbs, 1, 2);
  if (lk_ro_mpz_valid(m_small_alloc) != 0u) { return 105ULL; }
  u64 m_null = lks1_mk_mpz(&cur, end, (u64 *)0, 2, 1);
  if (lk_ro_mpz_valid(m_null) != 0u) { return 106ULL; }
  u64 *limbs0 = (u64 *)lks1_bump(&cur, end, 16ULL);
  limbs0[0] = 5ULL;
  limbs0[1] = 0ULL;
  u64 m_top0 = lks1_mk_mpz(&cur, end, limbs0, 2, 2);
  if (lk_ro_mpz_valid(m_top0) != 0u) { return 107ULL; }
  if (lk_ro_mpz_valid(1ULL) != 0u) { return 108ULL; }
  /* 2. lk_ro_nat_to_u64 canonical scalar & big + non-canonical rejection */
  u64 *out_u = (u64 *)lks1_bump(&cur, end, 16ULL);
  if (lk_ro_nat_to_u64((42ULL << 1ULL) | 1ULL, out_u) != 1u || *out_u != 42ULL) { return 109ULL; }
  if (lk_ro_nat_to_u64(m_ok1, out_u) != 1u || *out_u != 0x8000000000000000ULL) { return 110ULL; }
  if (lk_ro_nat_to_u64(m_ok2, out_u) != 0u) { return 111ULL; }
  u64 m_noncanon = lks1_mk_mpz(&cur, end, limbs0, 1, 1);
  if (lk_ro_nat_to_u64(m_noncanon, out_u) != 0u) { return 112ULL; }
  /* 3. lk_ro_expr_is_ground: ground + all 5 non-ground bits */
  u64 e_ok = lks1_mk_nat_expr(&cur, end, 1ULL, 0x000000123456789AULL);
  if (lk_ro_expr_is_ground(e_ok) != 1u) { return 113ULL; }
  u32 bit_idx = 40u;
  while (bit_idx <= 44u) {
    u64 e_bad = lks1_mk_nat_expr(&cur, end, 1ULL, (1ULL << (u64)bit_idx));
    if (lk_ro_expr_is_ground(e_bad) != 0u) { return 114ULL; }
    bit_idx = bit_idx + 1u;
  }
  /* 4. lk_ro_recognize_trigger: Kernel_0-reducible runSafeLqb0 (4 nat args) */
  u64 s_rsl = lks1_mk_str(&cur, end, 0x6661536E7572ULL, 0ULL, 6ULL);
  u64 nm_rsl = lks1_mk_name1(&cur, end, s_rsl, 222ULL);
  u64 e_rsl = lks1_mk_const_expr(&cur, end, nm_rsl, 0ULL);
  u64 e_prog = lks1_mk_nat_expr(&cur, end, (17ULL << 1ULL) | 1ULL, 0ULL);
  u64 e_in = lks1_mk_nat_expr(&cur, end, (25ULL << 1ULL) | 1ULL, 0ULL);
  u64 e_scr = lks1_mk_nat_expr(&cur, end, (8ULL << 1ULL) | 1ULL, 0ULL);
  u64 e_fuel = lks1_mk_nat_expr(&cur, end, (64ULL << 1ULL) | 1ULL, 0ULL);
  u64 app1 = lks1_mk_app_expr(&cur, end, e_rsl, e_prog, 0ULL);
  u64 app2 = lks1_mk_app_expr(&cur, end, app1, e_in, 0ULL);
  u64 app3 = lks1_mk_app_expr(&cur, end, app2, e_scr, 0ULL);
  u64 app4 = lks1_mk_app_expr(&cur, end, app3, e_fuel, 0ULL);
  LkHookTrigger *tr = (LkHookTrigger *)lks1_bump(&cur, end, 48ULL);
  if (lk_ro_recognize_trigger(app4, nm_rsl, tr) != LK_HOOK_ERR_OK) { return 115ULL; }
  if (tr->kind != LK_TRIG_RUN_SAFE_LQB0 || tr->scr_len != 8ULL ||
      tr->fuel != 64ULL || tr->_reserved != 0ULL) {
    return 116ULL;
  }
  u64 app_ng = lks1_mk_app_expr(&cur, end, app3, e_fuel, (1ULL << 40ULL));
  if (lk_ro_recognize_trigger(app_ng, nm_rsl, tr) != LK_HOOK_ERR_NON_GROUND) {
    return 117ULL;
  }
  /* 5. lk_c0_marshal_prod_nat_nat & lk_c0_marshal_expr_nat_lit roundtrips on LK-3c MultiHeap */
  C0MultiHeap *mh = (C0MultiHeap *)lks1_bump(&cur, end, (u64)sizeof(C0MultiHeap));
  c0_mheap_init(mh);
  u64 hbase = lks1_bump(&cur, end, 16384ULL);
  if (c0_mheap_add_region(mh, hbase, 16384ULL) == 0ULL) { return 118ULL; }
  u8 *ob = (u8 *)lks1_bump(&cur, end, 16ULL);
  ob[0] = (u8)0x51; ob[1] = (u8)0x82; ob[2] = (u8)0x73; ob[3] = (u8)0x24;
  u64 prod = lk_c0_marshal_prod_nat_nat(mh, 0x16AULL, ob, 4ULL);
  if (prod == 0ULL) { return 119ULL; }
  if (lk_ro_nat_to_u64(lk_ro_ctor_get(prod, 0u), out_u) != 1u || *out_u != 0x16AULL) {
    return 120ULL;
  }
  u8 *rb = (u8 *)lks1_bump(&cur, end, 16ULL);
  u64 *rlen = (u64 *)lks1_bump(&cur, end, 8ULL);
  if (lk_ro_sized_bytes_copy(lk_ro_ctor_get(prod, 1u), rb, 16ULL, rlen) != 1u || *rlen != 4ULL) {
    return 121ULL;
  }
  if (rb[0] != (u8)0x51 || rb[1] != (u8)0x82 || rb[2] != (u8)0x73 || rb[3] != (u8)0x24) {
    return 122ULL;
  }
  u64 ex_lit = lk_c0_marshal_expr_nat_lit(mh, (42ULL << 1ULL) | 1ULL);
  if (ex_lit == 0ULL || lk_ro_expr_is_ground(ex_lit) != 1u) { return 123ULL; }
  if (lk_ro_extract_nat_lit(ex_lit, out_u) != 1u || *out_u != ((42ULL << 1ULL) | 1ULL)) {
    return 124ULL;
  }
  return 0ULL;
}
"

lk_hook_c0! lkS1DrvEnvEval "
#include \"c0_growable_alloc.h\"
#include \"lk_accel_hook.h\"

extern u64 lks1_bump(u64 *cur, u64 end, u64 bytes);
extern void lks1_init_hdr(u64 p, u32 tag, u32 num_objs, u32 cs_sz, i32 rc);
extern u64 lks1_mk_str(u64 *cur, u64 end, u64 w0, u64 w1, u64 len);
extern u64 lks1_mk_name1(u64 *cur, u64 end, u64 str_o, u64 h);
extern u64 lks1_mk_nat_expr(u64 *cur, u64 end, u64 nat_o, u64 data);
extern u64 lks1_mk_const_expr(u64 *cur, u64 end, u64 nm_o, u64 data);
extern u64 lks1_mk_app_expr(u64 *cur, u64 end, u64 fn_o, u64 arg_o, u64 data);
extern u64 lks1_mk_mpz(u64 *cur, u64 end, u64 *limbs, i32 alloc_n, i32 size_n);
extern u32 lk_ro_verify_env_pinned(u64 env, LkPinEntry *pins, u64 num_pins, LkHookWorklist *wl);
extern u32 lk_hook_eval_ro(
    u64 env, u64 expr_o, LkHookConfig *cfg, LkHookWorklist *wl,
    LkLqb0Scratch *sc, LkHookOut *out_st);

/* Helpers for building ConstantVal / ConstantInfo / Env structures (m_rc == 0 persistent). */
u64 lks1_mk_cval(u64 *cur, u64 end, u64 nm, u64 ty_ex) {
  u64 cv = lks1_bump(cur, end, 32ULL);
  lks1_init_hdr(cv, 0u, 3u, 32u, 0);
  *((u64 *)(cv + 8ULL)) = nm;
  *((u64 *)(cv + 16ULL)) = LK_H_LIST_NIL;
  *((u64 *)(cv + 24ULL)) = ty_ex;
  return cv;
}

u64 lks1_mk_axiom_ci(u64 *cur, u64 end, u64 cv, u32 is_unsafe) {
  u64 av = lks1_bump(cur, end, 24ULL);
  lks1_init_hdr(av, 0u, 1u, 24u, 0);
  *((u64 *)(av + 8ULL)) = cv;
  *((u8 *)(av + 8ULL + (u64)LK_AXIOM_IS_UNSAFE_OFF)) = (u8)is_unsafe;
  u64 ci = lks1_bump(cur, end, 16ULL);
  lks1_init_hdr(ci, LK_CINFO_AXIOM, 1u, 16u, 0);
  *((u64 *)(ci + 8ULL)) = av;
  return ci;
}

u64 lks1_mk_thm_ci(u64 *cur, u64 end, u64 cv, u64 val_ex) {
  u64 tv = lks1_bump(cur, end, 32ULL);
  lks1_init_hdr(tv, 0u, 3u, 32u, 0);
  *((u64 *)(tv + 8ULL)) = cv;
  *((u64 *)(tv + 16ULL)) = val_ex;
  *((u64 *)(tv + 24ULL)) = LK_H_LIST_NIL;
  u64 ci = lks1_bump(cur, end, 16ULL);
  lks1_init_hdr(ci, LK_CINFO_THM, 1u, 16u, 0);
  *((u64 *)(ci + 8ULL)) = tv;
  return ci;
}

u64 lks1_mk_defn_ci(u64 *cur, u64 end, u64 cv, u64 val_ex, u32 safety) {
  u64 dv = lks1_bump(cur, end, 48ULL);
  lks1_init_hdr(dv, 0u, 4u, 48u, 0);
  *((u64 *)(dv + 8ULL)) = cv;
  *((u64 *)(dv + 16ULL)) = val_ex;
  *((u64 *)(dv + 24ULL)) = 1ULL;
  *((u64 *)(dv + 32ULL)) = LK_H_LIST_NIL;
  *((u8 *)(dv + 8ULL + (u64)LK_DEFN_SAFETY_OFF)) = (u8)safety;
  u64 ci = lks1_bump(cur, end, 16ULL);
  lks1_init_hdr(ci, LK_CINFO_DEFN, 1u, 16u, 0);
  *((u64 *)(ci + 8ULL)) = dv;
  return ci;
}

u64 lks1_mk_induct_ci(u64 *cur, u64 end, u64 cv, u64 nparams, u32 is_unsafe) {
  u64 iv = lks1_bump(cur, end, 64ULL);
  lks1_init_hdr(iv, 0u, 6u, 64u, 0);
  *((u64 *)(iv + 8ULL)) = cv;
  *((u64 *)(iv + 16ULL)) = (nparams << 1ULL) | 1ULL;
  *((u64 *)(iv + 24ULL)) = 1ULL;
  *((u64 *)(iv + 32ULL)) = LK_H_LIST_NIL;
  *((u64 *)(iv + 40ULL)) = LK_H_LIST_NIL;
  *((u64 *)(iv + 48ULL)) = 1ULL;
  *((u8 *)(iv + 8ULL + (u64)LK_INDUCT_IS_REC_OFF)) = (u8)0;
  *((u8 *)(iv + 8ULL + (u64)LK_INDUCT_IS_UNSAFE_OFF)) = (u8)is_unsafe;
  *((u8 *)(iv + 8ULL + (u64)LK_INDUCT_IS_IMPRED_OFF)) = (u8)0;
  *((u8 *)(iv + 8ULL + (u64)LK_INDUCT_IS_K_OFF)) = (u8)0;
  *((u8 *)(iv + 8ULL + (u64)LK_INDUCT_HAS_PROJS_OFF)) = (u8)0;
  *((u8 *)(iv + 8ULL + (u64)LK_INDUCT_HAS_ETA_OFF)) = (u8)0;
  *((u8 *)(iv + 8ULL + (u64)LK_INDUCT_HAS_LARGE_OFF)) = (u8)1;
  u64 ci = lks1_bump(cur, end, 16ULL);
  lks1_init_hdr(ci, LK_CINFO_INDUCT, 1u, 16u, 0);
  *((u64 *)(ci + 8ULL)) = iv;
  return ci;
}

u64 lks1_mk_ctor_ci(u64 *cur, u64 end, u64 cv, u64 ind_nm, u64 cidx) {
  u64 rv = lks1_bump(cur, end, 56ULL);
  lks1_init_hdr(rv, 0u, 5u, 56u, 0);
  *((u64 *)(rv + 8ULL)) = cv;
  *((u64 *)(rv + 16ULL)) = ind_nm;
  *((u64 *)(rv + 24ULL)) = (cidx << 1ULL) | 1ULL;
  *((u64 *)(rv + 32ULL)) = 1ULL;
  *((u64 *)(rv + 40ULL)) = 1ULL;
  *((u8 *)(rv + 8ULL + (u64)LK_CTOR_IS_UNSAFE_OFF)) = (u8)0;
  u64 ci = lks1_bump(cur, end, 16ULL);
  lks1_init_hdr(ci, LK_CINFO_CTOR, 1u, 16u, 0);
  *((u64 *)(ci + 8ULL)) = rv;
  return ci;
}

u64 lks1_mk_rec_ci(u64 *cur, u64 end, u64 cv, u64 rule_nm, u64 rhs_ex, u32 k_flag) {
  u64 rule = lks1_bump(cur, end, 32ULL);
  lks1_init_hdr(rule, 0u, 3u, 32u, 0);
  *((u64 *)(rule + 8ULL)) = rule_nm;
  *((u64 *)(rule + 16ULL)) = 1ULL;
  *((u64 *)(rule + 24ULL)) = rhs_ex;
  u64 rlist = lks1_bump(cur, end, 24ULL);
  lks1_init_hdr(rlist, LK_H_LIST_CONS, 2u, 24u, 0);
  *((u64 *)(rlist + 8ULL)) = rule;
  *((u64 *)(rlist + 16ULL)) = LK_H_LIST_NIL;
  u64 rv = lks1_bump(cur, end, 72ULL);
  lks1_init_hdr(rv, 0u, 7u, 72u, 0);
  *((u64 *)(rv + 8ULL)) = cv;
  *((u64 *)(rv + 16ULL)) = LK_H_LIST_NIL;
  *((u64 *)(rv + 24ULL)) = 1ULL;
  *((u64 *)(rv + 32ULL)) = 1ULL;
  *((u64 *)(rv + 40ULL)) = 1ULL;
  *((u64 *)(rv + 48ULL)) = 1ULL;
  *((u64 *)(rv + 56ULL)) = rlist;
  *((u8 *)(rv + 8ULL + (u64)LK_REC_K_OFF)) = (u8)k_flag;
  *((u8 *)(rv + 8ULL + (u64)LK_REC_IS_UNSAFE_OFF)) = (u8)0;
  u64 ci = lks1_bump(cur, end, 16ULL);
  lks1_init_hdr(ci, LK_CINFO_REC, 1u, 16u, 0);
  *((u64 *)(ci + 8ULL)) = rv;
  return ci;
}

/* Helper: build 1-bucket PHashMap collision node + ImportedTree ConstTrie Env. */
u64 lks1_mk_env(u64 *cur, u64 end, u64 loc_k, u64 loc_v,
                u64 *imp_names, u64 *imp_vals, u64 n_imp, u32 lazy_unforced) {
  /* Local PHashMap: collision node holding (loc_k, loc_v) if loc_k != 0 */
  u64 ka = lks1_bump(cur, end, 32ULL);
  lks1_init_hdr(ka, LK_H_TAG_ARRAY, 0u, 0u, 0);
  LkHookArray *karr = (LkHookArray *)ka;
  karr->m_size = (loc_k != 0ULL) ? 1ULL : 0ULL;
  karr->m_capacity = 1ULL;
  karr->m_data[0] = loc_k;
  u64 va = lks1_bump(cur, end, 32ULL);
  lks1_init_hdr(va, LK_H_TAG_ARRAY, 0u, 0u, 0);
  LkHookArray *varr = (LkHookArray *)va;
  varr->m_size = (loc_k != 0ULL) ? 1ULL : 0ULL;
  varr->m_capacity = 1ULL;
  varr->m_data[0] = loc_v;
  u64 pnode = lks1_bump(cur, end, 24ULL);
  lks1_init_hdr(pnode, LK_H_PHM_NODE_COLLISION, 2u, 24u, 0);
  *((u64 *)(pnode + 8ULL)) = ka;
  *((u64 *)(pnode + 16ULL)) = va;
  /* ImportedTree: either lazy unforced thunk or mod(ConstTrie.inner [leaf(nm, ci), ...]) */
  u64 tree = 0ULL;
  if (lazy_unforced != 0u) {
    u64 th = lks1_bump(cur, end, 24ULL);
    lks1_init_hdr(th, LK_H_TAG_THUNK, 0u, 0u, 0);
    LkHookThunk *tp = (LkHookThunk *)th;
    tp->m_value = 0ULL;
    tp->m_closure = 1ULL;
    tree = lks1_bump(cur, end, 32ULL);
    lks1_init_hdr(tree, LK_H_ITREE_LAZY, 3u, 32u, 0);
    *((u64 *)(tree + 8ULL)) = LK_H_NAME_ANON;
    *((u64 *)(tree + 16ULL)) = LK_H_OPT_NONE;
    *((u64 *)(tree + 24ULL)) = th;
  } else {
    u64 ca = lks1_bump(cur, end, 24ULL + n_imp * 8ULL);
    lks1_init_hdr(ca, LK_H_TAG_ARRAY, 0u, 0u, 0);
    LkHookArray *carr = (LkHookArray *)ca;
    carr->m_size = n_imp;
    carr->m_capacity = n_imp;
    u64 i = 0ULL;
    while (i < n_imp) {
      u64 lf = lks1_bump(cur, end, 24ULL);
      lks1_init_hdr(lf, LK_H_CTRIE_LEAF, 2u, 24u, 0);
      *((u64 *)(lf + 8ULL)) = imp_names[i];
      *((u64 *)(lf + 16ULL)) = imp_vals[i];
      carr->m_data[i] = lf;
      i = i + 1ULL;
    }
    u64 tr_in = lks1_bump(cur, end, 24ULL);
    lks1_init_hdr(tr_in, LK_H_CTRIE_INNER, 2u, 24u, 0);
    *((u64 *)(tr_in + 8ULL)) = LK_H_NAME_ANON;
    *((u64 *)(tr_in + 16ULL)) = ca;
    tree = lks1_bump(cur, end, 24ULL);
    lks1_init_hdr(tree, LK_H_ITREE_MOD, 2u, 24u, 0);
    *((u64 *)(tree + 8ULL)) = LK_H_NAME_ANON;
    *((u64 *)(tree + 16ULL)) = tr_in;
  }
  u64 iconsts = lks1_bump(cur, end, 24ULL);
  lks1_init_hdr(iconsts, 0u, 2u, 24u, 0);
  *((u64 *)(iconsts + 8ULL)) = 1ULL;
  *((u64 *)(iconsts + 16ULL)) = tree;
  u64 cmap = lks1_bump(cur, end, 24ULL);
  lks1_init_hdr(cmap, 0u, 2u, 24u, 0);
  *((u64 *)(cmap + 8ULL)) = iconsts;
  *((u64 *)(cmap + 16ULL)) = pnode;
  u64 env = lks1_bump(cur, end, 16ULL);
  lks1_init_hdr(env, 0u, 1u, 16u, 0);
  *((u64 *)(env + 8ULL)) = cmap;
  return env;
}

u64 lks1_test_env_pinned(u64 arena, u64 arena_len) {
  u64 cur = arena;
  u64 end = arena + arena_len;
  LkHookWorklist *wl = (LkHookWorklist *)lks1_bump(&cur, end, 24ULL);
  wl->pairs = (u64 *)lks1_bump(&cur, end, 256ULL * 16ULL);
  wl->cap_pairs = 256ULL;
  wl->max_steps = 4096ULL;
  u64 s_acc = lks1_mk_str(&cur, end, 0x6363416C657566ULL, 0ULL, 7ULL);
  u64 nm_acc = lks1_mk_name1(&cur, end, s_acc, 1ULL);
  u64 nm_def = lks1_mk_name1(&cur, end, lks1_mk_str(&cur, end, 0x6E666564ULL, 0ULL, 4ULL), 2ULL);
  u64 nm_ind = lks1_mk_name1(&cur, end, lks1_mk_str(&cur, end, 0x646E69ULL, 0ULL, 3ULL), 3ULL);
  u64 nm_ctr = lks1_mk_name1(&cur, end, lks1_mk_str(&cur, end, 0x727463ULL, 0ULL, 3ULL), 4ULL);
  u64 nm_rec = lks1_mk_name1(&cur, end, lks1_mk_str(&cur, end, 0x636572ULL, 0ULL, 3ULL), 5ULL);
  u64 nm_mis = lks1_mk_name1(&cur, end, lks1_mk_str(&cur, end, 0x73696DULL, 0ULL, 3ULL), 6ULL);
  u64 ty0 = lks1_mk_nat_expr(&cur, end, (10ULL << 1ULL) | 1ULL, 0ULL);
  u64 ty_bad = lks1_mk_nat_expr(&cur, end, (11ULL << 1ULL) | 1ULL, 0ULL);
  u64 val0 = lks1_mk_nat_expr(&cur, end, (20ULL << 1ULL) | 1ULL, 0ULL);
  u64 val_bad = lks1_mk_nat_expr(&cur, end, (21ULL << 1ULL) | 1ULL, 0ULL);
  u64 cv_acc = lks1_mk_cval(&cur, end, nm_acc, ty0);
  u64 cv_def = lks1_mk_cval(&cur, end, nm_def, ty0);
  u64 cv_def_t = lks1_mk_cval(&cur, end, nm_def, ty_bad);
  u64 cv_ind = lks1_mk_cval(&cur, end, nm_ind, ty0);
  u64 cv_ctr = lks1_mk_cval(&cur, end, nm_ctr, ty0);
  u64 cv_rec = lks1_mk_cval(&cur, end, nm_rec, ty0);
  u64 acc_thm = lks1_mk_thm_ci(&cur, end, cv_acc, val0);
  u64 acc_stub = lks1_mk_axiom_ci(&cur, end, cv_acc, 0u);
  u64 acc_bad_ty = lks1_mk_axiom_ci(&cur, end, lks1_mk_cval(&cur, end, nm_acc, ty_bad), 0u);
  u64 acc_unsafe = lks1_mk_axiom_ci(&cur, end, cv_acc, 1u);
  u64 def_ok = lks1_mk_defn_ci(&cur, end, cv_def, val0, LK_DEF_SAFETY_SAFE);
  u64 def_stub = lks1_mk_axiom_ci(&cur, end, cv_def, 0u);
  u64 def_bad_v = lks1_mk_defn_ci(&cur, end, cv_def, val_bad, LK_DEF_SAFETY_SAFE);
  u64 def_bad_t = lks1_mk_defn_ci(&cur, end, cv_def_t, val0, LK_DEF_SAFETY_SAFE);
  u64 def_bad_h = lks1_mk_defn_ci(&cur, end, cv_def, val0, LK_DEF_SAFETY_SAFE);
  *((u64 *)(*((u64 *)(def_bad_h + 8ULL)) + 24ULL)) = 3ULL;
  u64 def_part = lks1_mk_defn_ci(&cur, end, cv_def, val0, LK_DEF_SAFETY_PARTIAL);
  u64 ind_ok = lks1_mk_induct_ci(&cur, end, cv_ind, 1ULL, 0u);
  u64 ind_bad = lks1_mk_induct_ci(&cur, end, cv_ind, 2ULL, 0u);
  u64 ctr_ok = lks1_mk_ctor_ci(&cur, end, cv_ctr, nm_ind, 0ULL);
  u64 ctr_bad = lks1_mk_ctor_ci(&cur, end, cv_ctr, nm_ind, 1ULL);
  u64 rec_ok = lks1_mk_rec_ci(&cur, end, cv_rec, nm_ctr, val0, 0u);
  u64 rec_bad = lks1_mk_rec_ci(&cur, end, cv_rec, nm_ctr, val_bad, 0u);
  u64 *inms = (u64 *)lks1_bump(&cur, end, 40ULL);
  u64 *ivals = (u64 *)lks1_bump(&cur, end, 40ULL);
  inms[0] = nm_acc; inms[1] = nm_def; inms[2] = nm_ind; inms[3] = nm_ctr; inms[4] = nm_rec;
  ivals[0] = acc_thm; ivals[1] = def_ok; ivals[2] = ind_ok; ivals[3] = ctr_ok; ivals[4] = rec_ok;
  LkPinEntry *pins = (LkPinEntry *)lks1_bump(&cur, end, 5ULL * 32ULL);
  pins[0].name_obj = nm_acc; pins[0].expected_cinfo = acc_thm;
  pins[0].pin_kind = LK_PIN_KIND_THM_OR_STUB;
  pins[1].name_obj = nm_def; pins[1].expected_cinfo = def_ok;
  pins[1].pin_kind = LK_PIN_KIND_DEFN;
  pins[2].name_obj = nm_ind; pins[2].expected_cinfo = ind_ok;
  pins[2].pin_kind = LK_PIN_KIND_INDUCT;
  pins[3].name_obj = nm_ctr; pins[3].expected_cinfo = ctr_ok;
  pins[3].pin_kind = LK_PIN_KIND_CTOR;
  pins[4].name_obj = nm_rec; pins[4].expected_cinfo = rec_ok;
  pins[4].pin_kind = LK_PIN_KIND_REC;
  /* Positive 1: full thmInfo + defn + induct + ctor + rec */
  u64 env_ok = lks1_mk_env(&cur, end, 0ULL, 0ULL, inms, ivals, 5ULL, 0u);
  if (lk_ro_verify_env_pinned(env_ok, pins, 5ULL, wl) != 1u) { return 201ULL; }
  /* Positive 2: fuelAcc pruned to safe tag-0 ax-stub under module system */
  ivals[0] = acc_stub;
  u64 env_stub = lks1_mk_env(&cur, end, 0ULL, 0ULL, inms, ivals, 5ULL, 0u);
  if (lk_ro_verify_env_pinned(env_stub, pins, 5ULL, wl) != 1u) { return 202ULL; }
  /* Negative 1..12: exhaustive tamper rejection */
  u64 e_neg = 0ULL;
  ivals[0] = acc_bad_ty;
  e_neg = lks1_mk_env(&cur, end, 0ULL, 0ULL, inms, ivals, 5ULL, 0u);
  if (lk_ro_verify_env_pinned(e_neg, pins, 5ULL, wl) != 0u) { return 203ULL; }
  ivals[0] = acc_unsafe;
  e_neg = lks1_mk_env(&cur, end, 0ULL, 0ULL, inms, ivals, 5ULL, 0u);
  if (lk_ro_verify_env_pinned(e_neg, pins, 5ULL, wl) != 0u) { return 204ULL; }
  ivals[0] = acc_stub; ivals[1] = def_stub;
  e_neg = lks1_mk_env(&cur, end, 0ULL, 0ULL, inms, ivals, 5ULL, 0u);
  if (lk_ro_verify_env_pinned(e_neg, pins, 5ULL, wl) != 0u) { return 205ULL; }
  ivals[1] = def_bad_v;
  e_neg = lks1_mk_env(&cur, end, 0ULL, 0ULL, inms, ivals, 5ULL, 0u);
  if (lk_ro_verify_env_pinned(e_neg, pins, 5ULL, wl) != 0u) { return 206ULL; }
  ivals[1] = def_bad_t;
  e_neg = lks1_mk_env(&cur, end, 0ULL, 0ULL, inms, ivals, 5ULL, 0u);
  if (lk_ro_verify_env_pinned(e_neg, pins, 5ULL, wl) != 0u) { return 207ULL; }
  ivals[1] = def_bad_h;
  e_neg = lks1_mk_env(&cur, end, 0ULL, 0ULL, inms, ivals, 5ULL, 0u);
  if (lk_ro_verify_env_pinned(e_neg, pins, 5ULL, wl) != 0u) { return 216ULL; }
  ivals[1] = def_part;
  e_neg = lks1_mk_env(&cur, end, 0ULL, 0ULL, inms, ivals, 5ULL, 0u);
  if (lk_ro_verify_env_pinned(e_neg, pins, 5ULL, wl) != 0u) { return 208ULL; }
  ivals[1] = def_ok; ivals[2] = ind_bad;
  e_neg = lks1_mk_env(&cur, end, 0ULL, 0ULL, inms, ivals, 5ULL, 0u);
  if (lk_ro_verify_env_pinned(e_neg, pins, 5ULL, wl) != 0u) { return 209ULL; }
  ivals[2] = ind_ok; ivals[3] = ctr_bad;
  e_neg = lks1_mk_env(&cur, end, 0ULL, 0ULL, inms, ivals, 5ULL, 0u);
  if (lk_ro_verify_env_pinned(e_neg, pins, 5ULL, wl) != 0u) { return 210ULL; }
  ivals[3] = ctr_ok; ivals[4] = rec_bad;
  e_neg = lks1_mk_env(&cur, end, 0ULL, 0ULL, inms, ivals, 5ULL, 0u);
  if (lk_ro_verify_env_pinned(e_neg, pins, 5ULL, wl) != 0u) { return 211ULL; }
  ivals[4] = rec_ok;
  /* Negative 10: missing constant */
  LkPinEntry *pin_mis = (LkPinEntry *)lks1_bump(&cur, end, 32ULL);
  pin_mis->name_obj = nm_mis;
  pin_mis->expected_cinfo = def_ok;
  pin_mis->pin_kind = LK_PIN_KIND_DEFN;
  if (lk_ro_verify_env_pinned(env_stub, pin_mis, 1ULL, wl) != 0u) { return 212ULL; }
  /* Negative 11: local PHashMap shadows valid imported defn with tampered defn */
  u64 env_shadow = lks1_mk_env(&cur, end, nm_def, def_bad_v, inms, ivals, 5ULL, 0u);
  if (lk_ro_verify_env_pinned(env_shadow, pins, 5ULL, wl) != 0u) { return 213ULL; }
  /* Negative 12: unforced ImportedTree.lazy Thunk fails closed */
  u64 env_lazy = lks1_mk_env(&cur, end, 0ULL, 0ULL, inms, ivals, 5ULL, 1u);
  if (lk_ro_verify_env_pinned(env_lazy, pins, 1ULL, wl) != 0u) { return 214ULL; }
  /* Verify persistent m_rc == 0 untouched on env_stub */
  if (((LkHookObj *)env_stub)->m_rc != 0 || ((LkHookObj *)acc_stub)->m_rc != 0) { return 215ULL; }
  return 0ULL;
}

/* End-to-end lk_hook_eval_ro test on a real 1-fn LQB0 program (loads in[0..3], XORs with 0x5A,
 * stores to out[0..3], returns 4) matching InterpSpec byte-for-byte. */
u64 lks1_test_hook_eval_e2e(u64 arena, u64 arena_len) {
  u64 cur = arena;
  u64 end = arena + arena_len;
  LkHookWorklist *wl = (LkHookWorklist *)lks1_bump(&cur, end, 24ULL);
  wl->pairs = (u64 *)lks1_bump(&cur, end, 128ULL * 16ULL);
  wl->cap_pairs = 128ULL;
  wl->max_steps = 4096ULL;
  /* Build LQB0 program words: outLen=4, maxDepth=1, 1 fn (numArgs=6, numRegs=9, codeLen=5):
   *   0: load32 r6, [r0]
   *   1: constLo r7, 0x5A5A5A5A
   *   2: bxor r8, r6, r7
   *   3: store32 [r2], r8
   *   4: ret r1 (= 4)
   * Followed by sentinel word 1ULL for SizedBytes encoding! */
  u64 *pw = (u64 *)lks1_bump(&cur, end, 9ULL * 8ULL);
  pw[0] = (u64)LK_LQB0_MAGIC | (1ULL << 32ULL);
  pw[1] = 4ULL | (1ULL << 32ULL);
  pw[2] = 6ULL | (9ULL << 8ULL) | (5ULL << 32ULL);
  pw[3] = 18ULL | (6ULL << 8ULL) | (0ULL << 16ULL);
  pw[4] = 0ULL | (7ULL << 8ULL) | (0x5A5A5A5AULL << 32ULL);
  pw[5] = 10ULL | (8ULL << 8ULL) | (6ULL << 16ULL) | (7ULL << 24ULL);
  pw[6] = 21ULL | (2ULL << 16ULL) | (8ULL << 24ULL);
  pw[7] = 26ULL | (1ULL << 16ULL);
  pw[8] = 1ULL;
  u64 prog_nat = lks1_mk_mpz(&cur, end, pw, 9, 9);
  /* SizedBytes input [0x11, 0x22, 0x33, 0x44] -> 0x0144332211 (fits in small scalar Nat!) */
  u64 in_nat = (0x0144332211ULL << 1ULL) | 1ULL;
  u64 scr_nat = (8ULL << 1ULL) | 1ULL;
  u64 s_rsl = lks1_mk_str(&cur, end, 0x6661536E7572ULL, 0ULL, 6ULL);
  u64 s_acc = lks1_mk_str(&cur, end, 0x6363416C657566ULL, 0ULL, 7ULL);
  u64 nm_rsl = lks1_mk_name1(&cur, end, s_rsl, 22ULL);
  u64 nm_acc = lks1_mk_name1(&cur, end, s_acc, 33ULL);
  u64 ty0 = lks1_mk_nat_expr(&cur, end, (1ULL << 1ULL) | 1ULL, 0ULL);
  u64 ty_bad = lks1_mk_nat_expr(&cur, end, (2ULL << 1ULL) | 1ULL, 0ULL);
  u64 acc_stub = lks1_mk_axiom_ci(&cur, end, lks1_mk_cval(&cur, end, nm_acc, ty0), 0u);
  u64 acc_bad = lks1_mk_axiom_ci(&cur, end, lks1_mk_cval(&cur, end, nm_acc, ty_bad), 0u);
  u64 *inms = (u64 *)lks1_bump(&cur, end, 16ULL);
  u64 *ivals = (u64 *)lks1_bump(&cur, end, 16ULL);
  inms[0] = nm_acc; ivals[0] = acc_stub;
  u64 env_ok = lks1_mk_env(&cur, end, 0ULL, 0ULL, inms, ivals, 1ULL, 0u);
  ivals[0] = acc_bad;
  u64 env_bad = lks1_mk_env(&cur, end, 0ULL, 0ULL, inms, ivals, 1ULL, 0u);
  LkPinEntry *pins = (LkPinEntry *)lks1_bump(&cur, end, 32ULL);
  pins[0].name_obj = nm_acc;
  pins[0].expected_cinfo = acc_stub;
  pins[0].pin_kind = LK_PIN_KIND_THM_OR_STUB;
  LkHookConfig *cfg = (LkHookConfig *)lks1_bump(&cur, end, 24ULL);
  cfg->run_safe_lqb0_name = nm_rsl;
  cfg->pins = pins;
  cfg->num_pins = 1ULL;
  u64 e0 = lks1_mk_const_expr(&cur, end, nm_rsl, 0ULL);
  u64 e1 = lks1_mk_app_expr(&cur, end, e0, lks1_mk_nat_expr(&cur, end, prog_nat, 0ULL), 0ULL);
  u64 e2 = lks1_mk_app_expr(&cur, end, e1, lks1_mk_nat_expr(&cur, end, in_nat, 0ULL), 0ULL);
  u64 e3 = lks1_mk_app_expr(&cur, end, e2, lks1_mk_nat_expr(&cur, end, scr_nat, 0ULL), 0ULL);
  u64 fuel_nat = (64ULL << 1ULL) | 1ULL;
  u64 e4 = lks1_mk_app_expr(&cur, end, e3, lks1_mk_nat_expr(&cur, end, fuel_nat, 0ULL), 0ULL);
  LkLqb0Scratch *sc = (LkLqb0Scratch *)lks1_bump(&cur, end, (u64)sizeof(LkLqb0Scratch));
  sc->prog_buf = (u8 *)lks1_bump(&cur, end, 512ULL);
  sc->prog_cap = 512ULL;
  sc->in_buf = (u8 *)lks1_bump(&cur, end, 256ULL);
  sc->in_cap = 256ULL;
  sc->work_buf = (u8 *)lks1_bump(&cur, end, 8192ULL);
  sc->work_cap = 8192ULL;
  LkHookOut *out_st = (LkHookOut *)lks1_bump(&cur, end, 32ULL);
  /* 1. Positive end-to-end eval via verified CoreVM.lqb0_exec */
  if (lk_hook_eval_ro(env_ok, e4, cfg, wl, sc, out_st) != 1u) { return 301ULL; }
  if (out_st->ok != 1u || out_st->err_code != LK_HOOK_ERR_OK ||
      out_st->rc != 4ULL || out_st->out_len != 4ULL) { return 302ULL; }
  u8 *out_slice = sc->work_buf + sc->out_off;
  if (out_slice[0] != (u8)(0x11 ^ 0x5A) || out_slice[1] != (u8)(0x22 ^ 0x5A) ||
      out_slice[2] != (u8)(0x33 ^ 0x5A) || out_slice[3] != (u8)(0x44 ^ 0x5A)) { return 303ULL; }
  /* 2. Negative: tampered EnvPinned rejected */
  if (lk_hook_eval_ro(env_bad, e4, cfg, wl, sc, out_st) != 0u ||
      out_st->err_code != LK_HOOK_ERR_ENV_UNPINNED) { return 304ULL; }
  /* 3. Negative: non-ground expression rejected */
  u64 e4_ng = lks1_mk_app_expr(&cur, end, e3, e0, (1ULL << 41ULL));
  if (lk_hook_eval_ro(env_ok, e4_ng, cfg, wl, sc, out_st) != 0u ||
      out_st->err_code != LK_HOOK_ERR_NON_GROUND) { return 305ULL; }
  /* 4. Negative: legacy LQB0 magic (0x3042514C) rejected under LQBA (0x4142514C) */
  pw[0] = 0x3042514CULL | (1ULL << 32ULL);
  if (lk_hook_eval_ro(env_ok, e4, cfg, wl, sc, out_st) != 0u ||
      out_st->err_code != LK_HOOK_ERR_BAD_PROG) { return 306ULL; }
  return 0ULL;
}
"

private def lkS1TestMod : LeanQbe.T.Module :=
  { fns := lkHookFullMod.fns ++ lkS1DrvCodecTrig_fns ++ lkS1DrvEnvEval_fns
    externs := []
    exits := [] }

#guard lkS1TestMod.checkAcyclic == true
#guard (PrintC.ppTModule lkS1TestMod).isOk
#guard (PrintC.ppTHeader lkS1TestMod).isOk
#guard (PrintCpp.ppTModule lkS1TestMod).isOk

/-! ## 5. 4-Way Differential Parity (`FlatInterp`, Unfused/Fused `RB64`, `PrintC`, `PrintCpp`) -/

private def lkS1EntryNames : List Sym :=
  [ "lks1_test_codec_and_trigger"
  , "lks1_test_env_pinned"
  , "lks1_test_hook_eval_e2e" ]

-- 5.1 `FlatInterp`
#eval show IO Unit from do
  let m0 := zeroMemRegion 4096#64 65536
  for fn in lkS1EntryNames do
    let ((rc, ()), _) ← runFlatOn lkS1TestMod fn [i64, i64] [i64] (4096#64, 65536#64, ()) m0
    assertEqIO rc 0#64 s!"FlatInterp {fn}"

-- 5.2 Unfused & Fused `FastInterp.RB64` (`compileModuleRoOpt` with 16KB stack region)
private def runLkS1FastSuite (fused : Bool) : IO Unit := do
  let prog ← match FastInterp.RB64.compileModuleRoOpt lkS1TestMod 0 0x24000 fused fused true with
    | .ok p => pure p
    | .error _ => throw (IO.userError s!"FastInterp RB64 compile failed (fused={fused})")
  let m0 := (zeroMemRegion 4096#64 65536).union (zeroMemRegion 0x20000#64 16384)
  for fn in lkS1EntryNames do
    match FastInterp.AVM.run prog 4000000 (FastInterp.AVM.init prog fn [4096, 65536] m0) with
    | .done [r] _ => assertEqIO r 0 s!"FastInterp(fused={fused}) {fn}"
    | .done _ _ => throw (IO.userError s!"FastInterp(fused={fused}) {fn}: bad arity")
    | .outOfFuel => throw (IO.userError s!"FastInterp(fused={fused}) {fn}: outOfFuel")
    | .trap => throw (IO.userError s!"FastInterp(fused={fused}) {fn}: trap")

#eval runLkS1FastSuite false
#eval runLkS1FastSuite true

-- 5.3 `PrintC` C99 (`-O2 -Wall -Wextra -Werror -fsanitize=address,undefined`) & `PrintCpp` C++20
private def lkS1C99Driver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"lks1_test.h\"\n\n" ++
  "#define CHECK(call) do { \\\n" ++
  "  uint64_t r = (call); \\\n" ++
  "  if (r != 0ULL) { \\\n" ++
  "    fprintf(stderr, \"FAIL %s -> %llu\\n\", #call, (unsigned long long)r); return 1; \\\n" ++
  "  } \\\n" ++
  "} while (0)\n\n" ++
  "static uint64_t arena_words[16384];\n\n" ++
  "int main(void) {\n" ++
  "  uint64_t base = (uint64_t)(uintptr_t)arena_words;\n" ++
  "  uint64_t len = (uint64_t)sizeof(arena_words);\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(lks1_test_codec_and_trigger(base, len));\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(lks1_test_env_pinned(base, len));\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(lks1_test_hook_eval_e2e(base, len));\n" ++
  "  printf(\"LKS1_C99_ASAN_UBSAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let cc ← resolveTool "CC" "cc"
  let cxx ← resolveTool "CXX" "c++"
  let cSrc ← match PrintC.ppTModule lkS1TestMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let hSrc ← match PrintC.ppTHeader lkS1TestMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let cppSrc ← match PrintCpp.ppTModule lkS1TestMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let tmpBase := (← IO.getEnv "TMPDIR").getD "/tmp"
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"{tmpBase}/lks1_c99_cpp_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "lks1_test.h") hSrc
    IO.FS.writeFile (dir / "lks1_test.c") cSrc
    IO.FS.writeFile (dir / "driver.c") lkS1C99Driver
    IO.FS.writeFile (dir / "lks1_test.cpp") cppSrc
    let bin := dir / "lks1_c99_asan"
    let _ ← runCmdChecked cc
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "lks1_test.c").toString, (dir / "driver.c").toString
       , "-o", bin.toString ]
    let out ← runCmdChecked bin.toString #[]
    if !out.trimAscii.toString.endsWith "LKS1_C99_ASAN_UBSAN_OK" then
      throw (IO.userError s!"unexpected C99 ASan/UBSan output: {out}")
    let cppObj := dir / "lks1_test_cpp.o"
    let _ ← runCmdChecked cxx
      #[ "-std=c++20", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , "-c", (dir / "lks1_test.cpp").toString, "-o", cppObj.toString ]
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 6. `<= std3` Axiom Hygiene Audit Gate -/

#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.soundOutcome_det
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.soundInterp_det
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.soundFuelInterp_det
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.refInterp_eq_soundInterp
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.coreVmQbeInterp_eq_evalFuelFree
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.coreVmRealizedInterp_eq_evalFuelFree
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.Hook.Cert.lkHookDispatchMod_moduleOk
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.Hook.Cert.lkHookUnit
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.Hook.Cert.lkHookEvalRo_sound
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.Hook.Cert.lkHookEvalRo_implies_callSpec
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.Hook.Cert.lkHook_lqb0Exec_callSpec
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.Hook.Cert.lkHook_lqb0_realized_sound
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.Hook.Cert.lkHook_lqb0_realized_ok_eq_evalFuelFree
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.Hook.Cert.lkHook_linkedCertScc_eval_ro_sound
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.Hook.Cert.nv_lk_ro_persistent_expr_ground
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.Hook.Cert.nv_lk_ro_mpz_rejects_negative_size
#assert_std3 LeanQbeTest.T.LkS1HookTest.test_lqb0_demo_refl
#assert_std3 LeanQbeTest.T.LkS1HookTest.test_lqb0_demo_evalFuelFree_eq
#assert_std3 LeanQbeTest.T.LkS1HookTest.test_lqb0_demo_soundInterp_det
#assert_std3 LeanQbeTest.T.LkS1HookTest.test_lqb0_demo_coreVm_eq_refInterp

end LeanQbeTest.T.LkS1HookTest
