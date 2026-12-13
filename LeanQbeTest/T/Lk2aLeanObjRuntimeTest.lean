/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Flat
import LeanQbe.T.Module
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.PrintC
import LeanQbe.T.PrintCpp
import LeanQbe.T.FlatInterp
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Std.Alloc.Growable.Src.Header
import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
import LeanQbe.T.LeanLCNF.LcnfC0BigNum
import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
import LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
import LeanQbe.T.Examples.LeanKernel.Runtime.Buffer
import LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
import LeanQbe.T.Examples.LeanKernel.Runtime.ContainersCpp
meta import Lean
meta import Lean.Elab.Command
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.PrintCpp
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.Std.Alloc.Growable.Src.Header
meta import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
meta import LeanQbe.T.LeanLCNF.LcnfC0BigNum
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
meta import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
meta import LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
meta import LeanQbe.T.Examples.LeanKernel.Runtime.Buffer
meta import LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
meta import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
meta import LeanQbe.T.Examples.LeanKernel.Runtime.ContainersCpp

/-!
# `LK-2a` `LeanObj` Runtime & Containers Verification Suite

Comprehensive arch-isolated verification for `Examples/LeanKernel/Runtime/`:
1. **Architecture-isolation guard** (`0` X64 / Arm64 imports).
2. **Live `gcc -std=c11` & `g++ -std=c++17` ABI & Runtime Oracle** directly `#include`-ing live
   `c0_growable_alloc.h` + `lk_lean_obj.h` from `getC0Headers` against dynamically resolved
   `<lean/lean.h>` + `libleanshared` (`LEAN_INCLUDE_DIR`/`LEAN_LIB_DIR` or `Lean.findSysroot`,
   `0` hardcoded corp paths): static-asserts every `LK_*` constant and `LkObj`..`LkPromise` layout,
   and executes live `memcmp`, 5-band RC transitions (incl. active MT `-1 <-> -2`), and `LkMpz`
   `lean_uint64_to_nat` / `lean_cstr_to_nat` (`2^128 + 1` 3-limb) parity checks.
3. **Closed stackalloc-free C0 test driver (`lk2aTestMod`)**: all 5 RC bands incl. active MT
   `[0xA0000001, 0xFFFFFFFF]` & active MT free, `LK_TAG_TASK` child drop, `m_cs_sz == 0` on big
   types, `del_stack` growth + `lk_rt_reserve_del_stack` + unconditional OOM sticky-freeze
   (`LK_RC_STUCK_ST`) & recovery, all
   object accessors, allocation-free aliasing-safe `lk_nat_beq`/`lk_nat_ble` (even at 0 free
   `BiPool` words), `lk_alloc_mpz_limbs` trimming/demotion, `2^64-1`/`2^64`/div-by-0/sat,
   persistent `rb_map` snapshots & sharing, `LkHashMap` (`NULL` `out_val`, `get_or`, in-place
   update, `lk_obj_hmap_erase`), `LkPtrPairSet`, and `LkReplaceCache16`.
4. **4-way differential parity** on `lk2aTestMod`: `FlatInterp`, unfused & fused
   `FastInterp.RB64`, `PrintC` C99 (`gcc -std=c99 -O2 -Wall -Wextra -Werror
   -fsanitize=address,undefined`), plus `PrintCpp` emission check.
5. **C++0 `ObjectRef` (incl. `lk_scoped_objref_outlive`) & `Buffer` (`lk_buf8_*` + templates)
   execution suite (`lk2aCppMod`)** under `FlatInterp` and `PrintC` ASan/UBSan.
6. **`#assert_std3` axiom audit** on runtime acyclicity and well-formedness theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk2aLeanObjRuntimeTest

open _root_.Std
open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
open LeanQbe.T.Examples.LeanKernel.Runtime.Buffer
open LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.ContainersCpp

/-! ## 1. Architecture-Isolation Guard (`0` X64 / Arm64 Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Lk2aLeanObjRuntimeTest leaked arch imports: {arch.toList}"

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

/-! ## 2. Live `gcc -std=c11` & `g++ -std=c++17` ABI + `libleanshared` Oracle (`P0-1`, `P1-6`) -/

private def abiOracleSrc : String :=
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
  "#define LK_AO(t) alignof(t)\n" ++
  "extern \"C\" void lean_initialize_runtime_module(void);\n" ++
  "#else\n" ++
  "#define LK_SA(c, m) _Static_assert((c), m)\n" ++
  "#define LK_AO(t) _Alignof(t)\n" ++
  "extern void lean_initialize_runtime_module(void);\n" ++
  "#endif\n\n" ++
  "#include \"c0_growable_alloc.h\"\n" ++
  "#include \"lk_lean_obj.h\"\n\n" ++
  "LK_SA(LK_MAX_CTOR_TAG == LeanMaxCtorTag, \"LK_MAX_CTOR_TAG\");\n" ++
  "LK_SA(LK_TAG_PROMISE == LeanPromise, \"LK_TAG_PROMISE\");\n" ++
  "LK_SA(LK_TAG_CLOSURE == LeanClosure, \"LK_TAG_CLOSURE\");\n" ++
  "LK_SA(LK_TAG_ARRAY == LeanArray, \"LK_TAG_ARRAY\");\n" ++
  "LK_SA(LK_TAG_STRUCT_ARRAY == LeanStructArray, \"LK_TAG_STRUCT_ARRAY\");\n" ++
  "LK_SA(LK_TAG_SCALAR_ARRAY == LeanScalarArray, \"LK_TAG_SCALAR_ARRAY\");\n" ++
  "LK_SA(LK_TAG_STRING == LeanString, \"LK_TAG_STRING\");\n" ++
  "LK_SA(LK_TAG_MPZ == LeanMPZ, \"LK_TAG_MPZ\");\n" ++
  "LK_SA(LK_TAG_THUNK == LeanThunk, \"LK_TAG_THUNK\");\n" ++
  "LK_SA(LK_TAG_TASK == LeanTask, \"LK_TAG_TASK\");\n" ++
  "LK_SA(LK_TAG_REF == LeanRef, \"LK_TAG_REF\");\n" ++
  "LK_SA(LK_TAG_EXTERNAL == LeanExternal, \"LK_TAG_EXTERNAL\");\n" ++
  "LK_SA(LK_TAG_RESERVED == LeanReserved, \"LK_TAG_RESERVED\");\n" ++
  "LK_SA(LK_OBJECT_SIZE_DELTA == LEAN_OBJECT_SIZE_DELTA, \"LK_OBJECT_SIZE_DELTA\");\n" ++
  "LK_SA(LK_MAX_SMALL_OBJECT_SIZE == LEAN_MAX_SMALL_OBJECT_SIZE, \"MAX_SMALL_OBJ\");\n" ++
  "LK_SA(LK_MAX_CTOR_NUM_OBJS == LEAN_MAX_CTOR_NUM_OBJS, \"LK_MAX_CTOR_NUM_OBJS\");\n" ++
  "LK_SA(LK_MAX_CTOR_SCALARS_SIZE == LEAN_MAX_CTOR_SCALARS_SIZE, \"MAX_CTOR_SCALARS\");\n" ++
  "LK_SA(LK_LINEAR_MARK_MASK == LEAN_LINEAR_MARK_MASK, \"LK_LINEAR_MARK_MASK\");\n" ++
  "LK_SA(LK_MAX_SMALL_NAT == LEAN_MAX_SMALL_NAT, \"LK_MAX_SMALL_NAT\");\n" ++
  "LK_SA(LK_RC_INC_MAX == LEAN_RC_INC_MAX, \"LK_RC_INC_MAX\");\n" ++
  "LK_SA(LK_RC_STUCK_ST == (uint32_t)LEAN_RC_STUCK_ST, \"LK_RC_STUCK_ST\");\n" ++
  "LK_SA(LK_RC_STICKY == (uint32_t)LEAN_RC_STICKY, \"LK_RC_STICKY\");\n" ++
  "LK_SA(LK_RC_STICKY_DROP == (uint32_t)LEAN_RC_STICKY_DROP, \"LK_RC_STICKY_DROP\");\n\n" ++
  "LK_SA(sizeof(LkObj) == sizeof(lean_object) && sizeof(LkObj) == 8, \"LkObj sz\");\n" ++
  "LK_SA(LK_AO(LkObj) == LK_AO(lean_object), \"LkObj align\");\n" ++
  "LK_SA(offsetof(LkObj, m_rc) == offsetof(lean_object, m_rc), \"LkObj.m_rc\");\n" ++
  "LK_SA(offsetof(LkObj, m_cs_sz) == 4 && offsetof(LkObj, m_other) == 6 && " ++
  "offsetof(LkObj, m_tag) == 7, \"LkObj fields\");\n" ++
  "LK_SA(sizeof(LkCtor) == sizeof(lean_ctor_object) && sizeof(LkCtor) == 8, \"LkCtor sz\");\n" ++
  "LK_SA(LK_AO(LkCtor) == LK_AO(lean_ctor_object), \"LkCtor align\");\n" ++
  "LK_SA(offsetof(LkCtor, m_objs) == offsetof(lean_ctor_object, m_objs), \"LkCtor.m_objs\");\n" ++
  "LK_SA(sizeof(LkClosure) == sizeof(lean_closure_object) && sizeof(LkClosure) == 24, " ++
  "\"LkCls\");\n" ++
  "LK_SA(LK_AO(LkClosure) == LK_AO(lean_closure_object), \"LkClosure align\");\n" ++
  "LK_SA(offsetof(LkClosure, m_fun) == offsetof(lean_closure_object, m_fun), \"Cls.m_fun\");\n" ++
  "LK_SA(offsetof(LkClosure, m_arity) == offsetof(lean_closure_object, m_arity), \"Cls.ar\");\n" ++
  "LK_SA(offsetof(LkClosure, m_num_fixed) == offsetof(lean_closure_object, m_num_fixed), " ++
  "\"nf\");\n" ++
  "LK_SA(offsetof(LkClosure, _pad) == 20, \"LkClosure._pad\");\n" ++
  "LK_SA(offsetof(LkClosure, m_objs) == offsetof(lean_closure_object, m_objs), " ++
  "\"Cls.objs\");\n" ++
  "LK_SA(sizeof(LkArray) == sizeof(lean_array_object) && sizeof(LkArray) == 24, \"LkArr sz\");\n" ++
  "LK_SA(LK_AO(LkArray) == LK_AO(lean_array_object), \"LkArray align\");\n" ++
  "LK_SA(offsetof(LkArray, m_size) == offsetof(lean_array_object, m_size), \"Arr.sz\");\n" ++
  "LK_SA(offsetof(LkArray, m_capacity) == offsetof(lean_array_object, m_capacity), \"Arr.c\");\n" ++
  "LK_SA(offsetof(LkArray, m_data) == offsetof(lean_array_object, m_data), \"Arr.data\");\n" ++
  "LK_SA(sizeof(LkSArray) == sizeof(lean_sarray_object) && sizeof(LkSArray) == 24, " ++
  "\"LkSA sz\");\n" ++
  "LK_SA(LK_AO(LkSArray) == LK_AO(lean_sarray_object), \"LkSArray align\");\n" ++
  "LK_SA(offsetof(LkSArray, m_size) == offsetof(lean_sarray_object, m_size), \"SA.sz\");\n" ++
  "LK_SA(offsetof(LkSArray, m_capacity) == offsetof(lean_sarray_object, m_capacity), " ++
  "\"SA.cap\");\n" ++
  "LK_SA(offsetof(LkSArray, m_data) == offsetof(lean_sarray_object, m_data), \"SA.data\");\n" ++
  "LK_SA(sizeof(LkString) == sizeof(lean_string_object) && sizeof(LkString) == 32, \"LkStr\");\n" ++
  "LK_SA(LK_AO(LkString) == LK_AO(lean_string_object), \"LkString align\");\n" ++
  "LK_SA(offsetof(LkString, m_size) == offsetof(lean_string_object, m_size), \"Str.sz\");\n" ++
  "LK_SA(offsetof(LkString, m_capacity) == offsetof(lean_string_object, m_capacity), " ++
  "\"Str.c\");\n" ++
  "LK_SA(offsetof(LkString, m_length) == offsetof(lean_string_object, m_length), \"Str.len\");\n" ++
  "LK_SA(offsetof(LkString, m_data) == offsetof(lean_string_object, m_data), \"Str.data\");\n" ++
  "LK_SA(sizeof(LkMpz) == 24 && LK_AO(LkMpz) == LK_AO(void *), \"LkMpz sz/align\");\n" ++
  "LK_SA(offsetof(LkMpz, m_header) == 0 && offsetof(LkMpz, mp_alloc) == 8 && " ++
  "offsetof(LkMpz, mp_size) == 12 && offsetof(LkMpz, mp_d) == 16, \"LkMpz fields\");\n" ++
  "LK_SA(sizeof(LkThunk) == sizeof(lean_thunk_object) && sizeof(LkThunk) == 24, \"LkThunk\");\n" ++
  "LK_SA(LK_AO(LkThunk) == LK_AO(lean_thunk_object), \"LkThunk align\");\n" ++
  "LK_SA(offsetof(LkThunk, m_value) == offsetof(lean_thunk_object, m_value), \"Thk.val\");\n" ++
  "LK_SA(offsetof(LkThunk, m_closure) == offsetof(lean_thunk_object, m_closure), \"Thk.cls\");\n" ++
  "LK_SA(sizeof(LkTask) == sizeof(lean_task_object) && sizeof(LkTask) == 24, \"LkTask\");\n" ++
  "LK_SA(LK_AO(LkTask) == LK_AO(lean_task_object), \"LkTask align\");\n" ++
  "LK_SA(offsetof(LkTask, m_value) == offsetof(lean_task_object, m_value), \"Tsk.val\");\n" ++
  "LK_SA(offsetof(LkTask, m_imp) == offsetof(lean_task_object, m_imp), \"Tsk.imp\");\n" ++
  "LK_SA(sizeof(LkRef) == sizeof(lean_ref_object) && sizeof(LkRef) == 16, \"LkRef\");\n" ++
  "LK_SA(LK_AO(LkRef) == LK_AO(lean_ref_object), \"LkRef align\");\n" ++
  "LK_SA(offsetof(LkRef, m_value) == offsetof(lean_ref_object, m_value), \"Ref.val\");\n" ++
  "LK_SA(sizeof(LkExternal) == sizeof(lean_external_object) && sizeof(LkExternal) == 24, " ++
  "\"Ext\");\n" ++
  "LK_SA(LK_AO(LkExternal) == LK_AO(lean_external_object), \"LkExternal align\");\n" ++
  "LK_SA(offsetof(LkExternal, m_class) == offsetof(lean_external_object, m_class), \"Ext.c\");\n" ++
  "LK_SA(offsetof(LkExternal, m_data) == offsetof(lean_external_object, m_data), \"Ext.d\");\n" ++
  "LK_SA(sizeof(LkPromise) == sizeof(lean_promise_object) && sizeof(LkPromise) == 16, " ++
  "\"Prom\");\n" ++
  "LK_SA(LK_AO(LkPromise) == LK_AO(lean_promise_object), \"LkPromise align\");\n" ++
  "LK_SA(offsetof(LkPromise, m_result) == offsetof(lean_promise_object, m_result), " ++
  "\"Prom.r\");\n\n" ++
  "int main(void) {\n" ++
  "  lean_initialize_runtime_module();\n" ++
  "  lean_object lo; memset(&lo, 0, sizeof(lo));\n" ++
  "  lean_set_st_header(&lo, 5u, 2u);\n" ++
  "  LkObj lk = { 1, 0u, 2u, 5u };\n" ++
  "  if (memcmp(&lo, &lk, 8) != 0) return 1;\n" ++
  "  lean_object lp; memset(&lp, 0xFF, sizeof(lp));\n" ++
  "  lean_set_non_heap_header(&lp, 24u, 7u, 3u);\n" ++
  "  LkObj lkp = { 0, 24u, 3u, 7u };\n" ++
  "  if (memcmp(&lp, &lkp, 8) != 0) return 2;\n" ++
  "  if (!lean_is_persistent(&lp) || lean_is_st(&lp) || lean_is_mt(&lp)) return 3;\n" ++
  "  if (!lean_is_st(&lo) || !lean_is_exclusive(&lo) || lean_is_shared(&lo)) return 4;\n" ++
  "  lo.m_rc = 2;\n" ++
  "  if (!lean_is_st(&lo) || lean_is_exclusive(&lo) || !lean_is_shared(&lo)) return 5;\n" ++
  "  lo.m_rc = (int32_t)LK_RC_STUCK_ST;\n" ++
  "  if (!lean_is_mt(&lo) || lean_is_persistent(&lo) || lean_is_exclusive(&lo)) return 6;\n" ++
  "  lo.m_rc = -1;\n" ++
  "  if (!lean_is_mt(&lo) || lean_is_persistent(&lo) || lean_is_exclusive(&lo)) return 7;\n" ++
  "  lean_inc_ref_n(&lo, 1);\n" ++
  "  if ((uint32_t)lo.m_rc != 0xFFFFFFFEu) return 8;\n" ++
  "  lean_dec_ref(&lo);\n" ++
  "  if ((uint32_t)lo.m_rc != 0xFFFFFFFFu) return 9;\n" ++
  "  lean_object *nmax = lean_uint64_to_nat(LK_MAX_SMALL_NAT);\n" ++
  "  if (!lean_is_scalar(nmax) || lean_unbox(nmax) != LK_MAX_SMALL_NAT) return 10;\n" ++
  "  lean_object *n63 = lean_uint64_to_nat(0x8000000000000000ULL);\n" ++
  "  if (lean_is_scalar(n63) || lean_obj_tag(n63) != LK_TAG_MPZ) return 11;\n" ++
  "  LkMpz *m63 = (LkMpz *)n63;\n" ++
  "  if (m63->mp_size != 1 || m63->mp_d[0] != 0x8000000000000000ULL) return 12;\n" ++
  "  lean_dec(n63);\n" ++
  "  lean_object *n128 = lean_cstr_to_nat(\"340282366920938463463374607431768211457\");\n" ++
  "  if (lean_is_scalar(n128) || lean_obj_tag(n128) != LK_TAG_MPZ) return 13;\n" ++
  "  LkMpz *m128 = (LkMpz *)n128;\n" ++
  "  if (m128->mp_size != 3 || m128->mp_d[0] != 1ULL || m128->mp_d[1] != 0ULL ||\n" ++
  "      m128->mp_d[2] != 1ULL) return 14;\n" ++
  "  lean_dec(n128);\n" ++
  "  printf(\"LK2A_ABI_ORACLE_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show Lean.CoreM Unit from do
  let sysroot ← Lean.findSysroot
  let incDir := (← IO.getEnv "LEAN_INCLUDE_DIR").getD (sysroot / "include").toString
  let libDir := (← IO.getEnv "LEAN_LIB_DIR").getD (sysroot / "lib" / "lean").toString
  let hdrs := getC0Headers (← Lean.getEnv)
  let some hGrow := hdrs.get? "c0_growable_alloc.h"
    | throwError "missing live c0_growable_alloc.h header"
  let some hObj := hdrs.get? "lk_lean_obj.h"
    | throwError "missing live lk_lean_obj.h header"
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/lk2a_abi_oracle_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "c0_growable_alloc.h") hGrow
    IO.FS.writeFile (dir / "lk_lean_obj.h") hObj
    let cPath := dir / "oracle.c"
    let cppPath := dir / "oracle.cpp"
    let cBin := dir / "oracle_c11"
    let cppBin := dir / "oracle_cpp17"
    IO.FS.writeFile cPath abiOracleSrc
    IO.FS.writeFile cppPath abiOracleSrc
    let _ ← runCmdChecked "/usr/bin/gcc"
      #[ "-std=c11", "-O2", "-I", dir.toString, "-I", incDir
       , cPath.toString, "-L", libDir, s!"-Wl,-rpath,{libDir}", "-lleanshared"
       , "-o", cBin.toString ]
    let outC ← runCmdChecked cBin.toString #[]
    if !outC.trimAscii.toString.endsWith "LK2A_ABI_ORACLE_OK" then
      throwError "unexpected C11 ABI oracle output: {outC}"
    let _ ← runCmdChecked "/usr/bin/g++"
      #[ "-std=c++17", "-O2", "-I", dir.toString, "-I", incDir
       , cppPath.toString, "-L", libDir, s!"-Wl,-rpath,{libDir}", "-lleanshared"
       , "-o", cppBin.toString ]
    let outCpp ← runCmdChecked cppBin.toString #[]
    if !outCpp.trimAscii.toString.endsWith "LK2A_ABI_ORACLE_OK" then
      throwError "unexpected C++17 ABI oracle output: {outCpp}"
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 3. Closed Stackalloc-Free C0 Test Driver Module (`lk2aTestMod`) -/

c0_decl! (wf := true) lk2aDrvObjMpz "
#include \"c0_growable_alloc.h\"
#include \"lk_lean_obj.h\"

extern void lk_rt_init(LkRuntime *rt);
extern u64 lk_rt_add_region(LkRuntime *rt, u64 base, u64 len);
extern u64 lk_rt_reserve_del_stack(LkRuntime *rt, u64 min_cap);
extern void lk_rt_destroy(LkRuntime *rt);
extern u64 lk_box(u64 n);
extern u64 lk_unbox(u64 o);
extern u32 lk_is_scalar(u64 o);
extern u32 lk_obj_tag(u64 o);
extern u32 lk_is_persistent(u64 o);
extern u32 lk_is_exclusive(u64 o);
extern u32 lk_is_exclusive_obj(u64 o);
extern u32 lk_is_shared(u64 o);
extern u32 lk_is_mt_or_sticky(u64 o);
extern void lk_set_non_heap_header(u64 o, u32 sz, u32 tag, u32 other);
extern void lk_inc_n(u64 o, u64 n);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_alloc_ctor(LkRuntime *rt, u32 tag, u32 num_objs, u32 scalar_sz);
extern void lk_ctor_set_tag(u64 o, u32 new_tag);
extern u64 lk_ctor_get(u64 o, u32 i);
extern void lk_ctor_set(u64 o, u32 i, u64 v);
extern void lk_ctor_release(LkRuntime *rt, u64 o, u32 i);
extern u32 lk_ctor_get_uint8(u64 o, u32 off);
extern void lk_ctor_set_uint8(u64 o, u32 off, u32 v);
extern u32 lk_ctor_get_uint16(u64 o, u32 off);
extern void lk_ctor_set_uint16(u64 o, u32 off, u32 v);
extern u32 lk_ctor_get_uint32(u64 o, u32 off);
extern void lk_ctor_set_uint32(u64 o, u32 off, u32 v);
extern u64 lk_ctor_get_uint64(u64 o, u32 off);
extern void lk_ctor_set_uint64(u64 o, u32 off, u64 v);
extern u64 lk_expr_data(u64 o);
extern u64 lk_alloc_closure(LkRuntime *rt, u64 fun, u32 arity, u32 num_fixed);
extern u64 lk_closure_get(u64 o, u32 i);
extern void lk_closure_set(u64 o, u32 i, u64 v);
extern u64 lk_alloc_array(LkRuntime *rt, u64 sz, u64 cap);
extern u64 lk_array_size(u64 o);
extern u64 lk_array_capacity(u64 o);
extern u64 lk_array_get(u64 o, u64 i);
extern void lk_array_set(u64 o, u64 i, u64 v);
extern void lk_array_mark_linear(u64 o);
extern u32 lk_array_is_marked_linear(u64 o);
extern u64 lk_alloc_sarray(LkRuntime *rt, u32 elem_sz, u64 sz, u64 cap);
extern u32 lk_sarray_elem_size(u64 o);
extern u64 lk_sarray_size(u64 o);
extern u64 lk_sarray_capacity(u64 o);
extern void lk_sarray_mark_linear(u64 o);
extern u32 lk_sarray_is_marked_linear(u64 o);
extern u64 lk_mk_string_from_bytes(LkRuntime *rt, u8 *src, u64 byte_len);
extern u64 lk_string_size(u64 o);
extern u64 lk_string_capacity(u64 o);
extern u64 lk_string_len(u64 o);
extern u32 lk_string_byte_at(u64 o, u64 i);
extern u64 lk_alloc_thunk(LkRuntime *rt, u64 val, u64 cls);
extern u64 lk_alloc_task(LkRuntime *rt, u64 val, u64 imp);
extern u64 lk_alloc_ref(LkRuntime *rt, u64 val);
extern u64 lk_alloc_external(LkRuntime *rt, u64 cls, u64 data);
extern u64 lk_alloc_promise(LkRuntime *rt, u64 res);
extern u64 lk_alloc_mpz_u64(LkRuntime *rt, u64 val);
extern u64 lk_alloc_mpz_limbs(LkRuntime *rt, u64 *src, u64 nlimbs);
extern u64 lk_nat_from_u64(LkRuntime *rt, u64 n);
extern u64 lk_nat_to_u64_sat(u64 o);
extern u64 lk_nat_to_u64_mod(u64 a);
extern u64 lk_nat_size_in_bytes(u64 a);
extern u64 lk_nat_beq(void *pool, u64 a, u64 b);
extern u64 lk_nat_ble(void *pool, u64 a, u64 b);
extern u64 lk_nat_lt(void *pool, u64 a, u64 b);
extern u64 lk_nat_succ(LkRuntime *rt, void *pool, u64 a);
extern u64 lk_nat_add(LkRuntime *rt, void *pool, u64 a, u64 b);
extern u64 lk_nat_sub(LkRuntime *rt, void *pool, u64 a, u64 b);
extern u64 lk_nat_mul(LkRuntime *rt, void *pool, u64 a, u64 b);
extern u64 lk_nat_div(LkRuntime *rt, void *pool, u64 a, u64 b);
extern u64 lk_nat_mod(LkRuntime *rt, void *pool, u64 a, u64 b);
extern u64 lk_nat_gcd(LkRuntime *rt, void *pool, u64 a, u64 b);
extern u64 lk_nat_pow(LkRuntime *rt, void *pool, u64 a, u64 b);
extern u64 lk_nat_land(LkRuntime *rt, void *pool, u64 a, u64 b);
extern u64 lk_nat_lor(LkRuntime *rt, void *pool, u64 a, u64 b);
extern u64 lk_nat_lxor(LkRuntime *rt, void *pool, u64 a, u64 b);
extern u64 lk_nat_shl(LkRuntime *rt, void *pool, u64 a, u64 b);
extern u64 lk_nat_shr(LkRuntime *rt, void *pool, u64 a, u64 b);

u64 lk2a_test_objects_and_rc(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  lk_rt_init(rt);
  u64 rt_len = (arena_len > 49152ULL) ? (49152ULL - 2048ULL) : (arena_len - 2048ULL);
  if (lk_rt_add_region(rt, arena + 2048ULL, rt_len) == 0ULL) {
    return 1ULL;
  }
  u64 sc = lk_box(42ULL);
  if (sc != 85ULL || lk_unbox(sc) != 42ULL || lk_is_scalar(sc) != 1u ||
      lk_obj_tag(sc) != 42u || lk_is_exclusive(sc) != 0u ||
      lk_is_exclusive_obj(sc) != 1u) {
    return 2ULL;
  }
  u64 pobj = arena + 1664ULL;
  lk_set_non_heap_header(pobj, 0u, 7u, 0u);
  if ((((*(u64 *)pobj) >> 32ULL) & 0xFFFFULL) != 1ULL || lk_is_persistent(pobj) != 1u) {
    return 301ULL;
  }
  lk_set_non_heap_header(pobj, 65536u, 7u, 0u);
  if ((((*(u64 *)pobj) >> 32ULL) & 0xFFFFULL) != 65535ULL || lk_is_persistent(pobj) != 1u) {
    return 302ULL;
  }
  lk_set_non_heap_header(pobj, 8u, 7u, 0u);
  if (lk_is_persistent(pobj) != 1u || lk_obj_tag(pobj) != 7u) {
    return 3ULL;
  }
  lk_inc_n(pobj, 5ULL);
  if (lk_dec(rt, pobj) != 0u || ((*(u64 *)pobj) & 0xFFFFFFFFULL) != 0ULL ||
      rt->live_objs != 0ULL) {
    return 4ULL;
  }
  if (lk_alloc_ctor(rt, 244u, 0u, 0u) != 0ULL ||
      lk_alloc_ctor(rt, 0u, 256u, 0u) != 0ULL ||
      lk_alloc_ctor(rt, 0u, 0u, 1024u) != 0ULL) {
    return 5ULL;
  }
  u64 dirty = lk_alloc_ctor(rt, 1u, 0u, 24u);
  if (dirty == 0ULL) {
    return 6ULL;
  }
  *(u64 *)(dirty + 24ULL) = 0xFFFFFFFFFFFFFFFFULL;
  (void)lk_dec(rt, dirty);
  u64 c = lk_alloc_ctor(rt, 5u, 2u, 3u);
  if (c == 0ULL) {
    return 7ULL;
  }
  if ((((*(u64 *)c) >> 32ULL) & 0xFFFFULL) != 32ULL) {
    return 8ULL;
  }
  u64 bidx = 27ULL;
  while (bidx < 32ULL) {
    if (*(u8 *)(c + bidx) != (u8)0u) {
      return 9ULL;
    }
    bidx = bidx + 1ULL;
  }
  (void)lk_dec(rt, c);
  u64 c2 = lk_alloc_ctor(rt, 12u, 1u, 16u);
  u64 ch = lk_alloc_ctor(rt, 2u, 0u, 0u);
  if (c2 == 0ULL || ch == 0ULL) {
    return 10ULL;
  }
  lk_ctor_set(c2, 0u, ch);
  lk_ctor_set_tag(c2, 13u);
  if (lk_ctor_get(c2, 0u) != ch || lk_obj_tag(c2) != 13u) {
    return 11ULL;
  }
  lk_ctor_set_uint64(c2, 8u, 0x1122334455667788ULL);
  lk_ctor_set_uint32(c2, 16u, 0xAABBCCDDu);
  lk_ctor_set_uint16(c2, 20u, 0xCAFEu);
  lk_ctor_set_uint8(c2, 22u, 0x5Au);
  if (lk_expr_data(c2) != 0x1122334455667788ULL ||
      lk_ctor_get_uint64(c2, 8u) != 0x1122334455667788ULL ||
      lk_ctor_get_uint32(c2, 16u) != 0xAABBCCDDu ||
      lk_ctor_get_uint16(c2, 20u) != 0xCAFEu ||
      lk_ctor_get_uint8(c2, 22u) != 0x5Au) {
    return 12ULL;
  }
  lk_ctor_release(rt, c2, 0u);
  if (lk_ctor_get(c2, 0u) != 1ULL || rt->live_objs != 1ULL) {
    return 13ULL;
  }
  (void)lk_dec(rt, c2);
  u64 cls = lk_alloc_closure(rt, 0x1234ULL, 3u, 1u);
  u64 cch = lk_alloc_ctor(rt, 3u, 0u, 0u);
  if (cls == 0ULL || cch == 0ULL || ((LkClosure *)cls)->_pad != 0u ||
      ((LkObj *)cls)->m_cs_sz != 0u) {
    return 14ULL;
  }
  lk_closure_set(cls, 0u, cch);
  if (lk_closure_get(cls, 0u) != cch) {
    return 140ULL;
  }
  (void)lk_dec(rt, cls);
  u64 arr = lk_alloc_array(rt, 2ULL, 4ULL);
  u64 ach = lk_alloc_ctor(rt, 4u, 0u, 0u);
  if (arr == 0ULL || ach == 0ULL || ((LkObj *)arr)->m_cs_sz != 0u ||
      lk_array_size(arr) != 2ULL || lk_array_capacity(arr) != 4ULL) {
    return 15ULL;
  }
  lk_array_mark_linear(arr);
  if (lk_array_is_marked_linear(arr) != 1u) {
    return 16ULL;
  }
  lk_array_set(arr, 0ULL, ach);
  if (lk_array_get(arr, 0ULL) != ach) {
    return 160ULL;
  }
  (void)lk_dec(rt, arr);
  u64 sa = lk_alloc_sarray(rt, 4u, 3ULL, 4ULL);
  if (sa == 0ULL || ((LkObj *)sa)->m_cs_sz != 0u ||
      lk_sarray_size(sa) != 3ULL || lk_sarray_capacity(sa) != 4ULL) {
    return 17ULL;
  }
  lk_sarray_mark_linear(sa);
  if (lk_sarray_is_marked_linear(sa) != 1u || lk_sarray_elem_size(sa) != 4u) {
    return 18ULL;
  }
  (void)lk_dec(rt, sa);
  u8 *ubuf = (u8 *)(arena + 1680ULL);
  ubuf[0] = (u8)104u;
  ubuf[1] = (u8)105u;
  ubuf[2] = (u8)0xC3u;
  ubuf[3] = (u8)0xA9u;
  ubuf[4] = (u8)0xE2u;
  ubuf[5] = (u8)0x82u;
  ubuf[6] = (u8)0xACu;
  u64 str = lk_mk_string_from_bytes(rt, ubuf, 7ULL);
  if (str == 0ULL || ((LkObj *)str)->m_cs_sz != 0u || lk_string_size(str) != 8ULL ||
      lk_string_capacity(str) != 8ULL || lk_string_len(str) != 4ULL ||
      lk_string_byte_at(str, 7ULL) != 0u || lk_string_byte_at(str, 0ULL) != 104u) {
    return 19ULL;
  }
  (void)lk_dec(rt, str);
  u64 thk = lk_alloc_thunk(rt, lk_alloc_ctor(rt, 1u, 0u, 0u), lk_box(0ULL));
  u64 rf = lk_alloc_ref(rt, lk_alloc_ctor(rt, 1u, 0u, 0u));
  u64 pr = lk_alloc_promise(rt, lk_alloc_ctor(rt, 1u, 0u, 0u));
  u64 ex = lk_alloc_external(rt, 0x100ULL, 0x200ULL);
  u64 tk_val = lk_alloc_ctor(rt, 1u, 0u, 0u);
  u64 tk = lk_alloc_task(rt, tk_val, 0ULL);
  if (thk == 0ULL || rf == 0ULL || pr == 0ULL || ex == 0ULL || tk == 0ULL || tk_val == 0ULL ||
      lk_obj_tag(thk) != LK_TAG_THUNK || lk_obj_tag(rf) != LK_TAG_REF ||
      lk_obj_tag(pr) != LK_TAG_PROMISE || lk_obj_tag(ex) != LK_TAG_EXTERNAL ||
      lk_obj_tag(tk) != LK_TAG_TASK) {
    return 20ULL;
  }
  (void)lk_dec(rt, thk);
  (void)lk_dec(rt, rf);
  (void)lk_dec(rt, pr);
  (void)lk_dec(rt, ex);
  if (lk_dec(rt, tk) != 1u || rt->live_objs != 0ULL) {
    return 200ULL;
  }
  u64 leaf = lk_alloc_ctor(rt, 0u, 0u, 0u);
  u64 diam = lk_alloc_ctor(rt, 2u, 2u, 0u);
  u64 mp = lk_alloc_mpz_u64(rt, 0x9000000000000001ULL);
  u64 cl2 = lk_alloc_closure(rt, 0x5678ULL, 2u, 1u);
  u64 nest = lk_alloc_array(rt, 2ULL, 2ULL);
  if (leaf == 0ULL || diam == 0ULL || mp == 0ULL || cl2 == 0ULL || nest == 0ULL) {
    return 21ULL;
  }
  lk_inc(leaf);
  lk_ctor_set(diam, 0u, leaf);
  lk_ctor_set(diam, 1u, leaf);
  lk_closure_set(cl2, 0u, diam);
  lk_array_set(nest, 0ULL, mp);
  lk_array_set(nest, 1ULL, cl2);
  u64 head = nest;
  u64 i = 0ULL;
  while (i < 120ULL) {
    u64 nd = lk_alloc_ctor(rt, 1u, 1u, 0u);
    if (nd == 0ULL) {
      return 22ULL;
    }
    lk_ctor_set(nd, 0u, head);
    head = nd;
    i = i + 1ULL;
  }
  (void)lk_dec(rt, head);
  if (rt->live_objs != 0ULL || rt->live_mpz_limbs != 0ULL || rt->oom_drops != 0ULL) {
    return 23ULL;
  }
  u64 st = lk_alloc_ctor(rt, 1u, 0u, 0u);
  if (st == 0ULL) {
    return 24ULL;
  }
  lk_inc_n(st, 0x7FFFFFFEULL);
  if (((*(u64 *)st) & 0xFFFFFFFFULL) != 0x7FFFFFFFULL) {
    return 25ULL;
  }
  lk_inc(st);
  if (((*(u64 *)st) & 0xFFFFFFFFULL) != (u64)LK_RC_STUCK_ST ||
      lk_is_mt_or_sticky(st) != 1u || lk_is_persistent(st) != 0u) {
    return 26ULL;
  }
  lk_inc(st);
  if (lk_dec(rt, st) != 0u || ((*(u64 *)st) & 0xFFFFFFFFULL) != (u64)LK_RC_STUCK_ST) {
    return 27ULL;
  }
  /* P0-2: Active MT RC band [0xA0000001, 0xFFFFFFFF] + sticky-drop 0xA0000000 */
  u64 mt = lk_alloc_ctor(rt, 1u, 0u, 0u);
  if (mt == 0ULL) {
    return 28ULL;
  }
  ((LkObj *)mt)->m_rc = -1;
  if (lk_is_mt_or_sticky(mt) != 1u || lk_is_persistent(mt) != 0u ||
      lk_is_exclusive(mt) != 0u || lk_is_shared(mt) != 0u) {
    return 29ULL;
  }
  lk_inc(mt);
  if (((*(u64 *)mt) & 0xFFFFFFFFULL) != 0xFFFFFFFEULL) {
    return 30ULL;
  }
  lk_inc_n(mt, 4ULL);
  if (((*(u64 *)mt) & 0xFFFFFFFFULL) != 0xFFFFFFFAULL) {
    return 31ULL;
  }
  if (lk_dec(rt, mt) != 0u || ((*(u64 *)mt) & 0xFFFFFFFFULL) != 0xFFFFFFFBULL) {
    return 32ULL;
  }
  lk_inc_n(mt, 0x70000000ULL);
  if (((*(u64 *)mt) & 0xFFFFFFFFULL) != (u64)LK_RC_STICKY) {
    return 33ULL;
  }
  lk_inc(mt);
  if (lk_dec(rt, mt) != 0u || ((*(u64 *)mt) & 0xFFFFFFFFULL) != (u64)LK_RC_STICKY) {
    return 34ULL;
  }
  u64 mt_drop = lk_alloc_ctor(rt, 1u, 0u, 0u);
  if (mt_drop == 0ULL) {
    return 35ULL;
  }
  ((LkObj *)mt_drop)->m_rc = (i32)LK_RC_STICKY_DROP;
  if (lk_dec(rt, mt_drop) != 0u ||
      ((*(u64 *)mt_drop) & 0xFFFFFFFFULL) != (u64)LK_RC_STICKY_DROP) {
    return 36ULL;
  }
  lk_inc(mt_drop);
  if (((*(u64 *)mt_drop) & 0xFFFFFFFFULL) != 0x9FFFFFFFULL) {
    return 37ULL;
  }
  u64 mt_free = lk_alloc_ctor(rt, 1u, 1u, 0u);
  u64 mt_ch = lk_alloc_ctor(rt, 2u, 0u, 0u);
  if (mt_free == 0ULL || mt_ch == 0ULL) {
    return 38ULL;
  }
  lk_ctor_set(mt_free, 0u, mt_ch);
  u64 live_before_mt = rt->live_objs;
  ((LkObj *)mt_free)->m_rc = -1;
  if (lk_dec(rt, mt_free) != 1u || rt->live_objs + 2ULL != live_before_mt) {
    return 39ULL;
  }
  /* P1-1: Wide fanout forcing del_stack growth (del_cap >= 32) + reserve */
  u64 fan = lk_alloc_ctor(rt, 2u, 24u, 0u);
  if (fan == 0ULL) {
    return 40ULL;
  }
  u32 fi = 0u;
  while (fi < 24u) {
    u64 fch = lk_alloc_ctor(rt, 0u, 0u, 0u);
    if (fch == 0ULL) {
      return 41ULL;
    }
    lk_ctor_set(fan, fi, fch);
    fi = fi + 1u;
  }
  if (lk_dec(rt, fan) != 1u || rt->del_cap < 32ULL) {
    return 42ULL;
  }
  if (lk_rt_reserve_del_stack(rt, 48ULL) != 1u || rt->del_cap < 48ULL) {
    return 43ULL;
  }
  /* P1-1 / W2-P1-4: Unconditional del_stack OOM sticky-freeze (returns 1u, del_len == 0,
     child frozen to LK_RC_STUCK_ST, oom_drops == 1) + recovery */
  LkRuntime *rt2 = (LkRuntime *)(arena + 49152ULL);
  lk_rt_init(rt2);
  if (lk_rt_add_region(rt2, arena + 53248ULL, 12288ULL) == 0ULL) {
    return 44ULL;
  }
  u64 fpar = lk_alloc_ctor(rt2, 1u, 1u, 0u);
  u64 fleaf = lk_alloc_ctor(rt2, 0u, 0u, 0u);
  if (fpar == 0ULL || fleaf == 0ULL) {
    return 44ULL;
  }
  lk_ctor_set(fpar, 0u, fleaf);
  /* Exhaust remaining pages with 128B ctors so del_stack realloc(128B) hits OOM */
  u64 fill128 = 1ULL;
  while (1) {
    u64 blk = lk_alloc_ctor(rt2, 1u, 1u, 112u);
    if (blk == 0ULL) {
      break;
    }
    lk_ctor_set(blk, 0u, fill128);
    fill128 = blk;
  }
  u64 live_pre_oom = rt2->live_objs;
  if (lk_dec(rt2, fpar) != 1u || rt2->oom_drops != 1ULL || rt2->del_len != 0ULL ||
      rt2->live_objs + 1ULL != live_pre_oom ||
      ((*(u64 *)fleaf) & 0xFFFFFFFFULL) != (u64)LK_RC_STUCK_ST) {
    return 44ULL;
  }
  lk_inc(fleaf);
  if (lk_dec(rt2, fleaf) != 0u ||
      ((*(u64 *)fleaf) & 0xFFFFFFFFULL) != (u64)LK_RC_STUCK_ST ||
      rt2->live_objs + 1ULL != live_pre_oom) {
    return 45ULL;
  }
  /* Free one 128B filler slot to reclaim space for del_stack, then verify normal drop recovery */
  if (fill128 == 1ULL) {
    return 45ULL;
  }
  u64 fill_next = lk_ctor_get(fill128, 0u);
  lk_ctor_set(fill128, 0u, 1ULL);
  if (lk_dec(rt2, fill128) != 1u || lk_rt_reserve_del_stack(rt2, 16ULL) != 1u ||
      rt2->del_cap < 16ULL) {
    return 45ULL;
  }
  if (lk_dec(rt2, fill_next) != 1u || rt2->live_objs != 1ULL) {
    return 46ULL;
  }
  u64 rp = lk_alloc_ctor(rt2, 1u, 1u, 0u);
  u64 rc = lk_alloc_ctor(rt2, 0u, 0u, 0u);
  if (rp == 0ULL || rc == 0ULL) {
    return 46ULL;
  }
  lk_ctor_set(rp, 0u, rc);
  if (lk_dec(rt2, rp) != 1u || rt2->live_objs != 1ULL || rt2->del_len != 0ULL) {
    return 47ULL;
  }
  lk_rt_destroy(rt2);
  lk_rt_destroy(rt);
  return 0ULL;
}

u64 lk2a_test_mpz_bridge(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  void *pool = (void *)0;
  void *dpool = (void *)(arena + 1600ULL);
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 18432ULL, arena_len - 18432ULL) == 0ULL) {
    return 102ULL;
  }
  u64 n0 = lk_nat_from_u64(rt, 0ULL);
  u64 n1 = lk_nat_from_u64(rt, 1ULL);
  u64 n62m = lk_nat_from_u64(rt, 0x3FFFFFFFFFFFFFFFULL);
  u64 n62 = lk_nat_from_u64(rt, 0x4000000000000000ULL);
  u64 nmax = lk_nat_from_u64(rt, LK_MAX_SMALL_NAT);
  if (n0 != 1ULL || n1 != 3ULL ||
      n62m != ((0x3FFFFFFFFFFFFFFFULL << 1ULL) | 1ULL) ||
      n62 != ((0x4000000000000000ULL << 1ULL) | 1ULL) ||
      nmax != 0xFFFFFFFFFFFFFFFFULL || rt->live_objs != 0ULL) {
    return 103ULL;
  }
  u64 n63 = lk_nat_from_u64(rt, 0x8000000000000000ULL);
  if (n63 == 0ULL || lk_is_scalar(n63) != 0u || lk_obj_tag(n63) != LK_TAG_MPZ ||
      ((LkMpz *)n63)->mp_size != 1 || ((LkMpz *)n63)->mp_d[0ULL] != 0x8000000000000000ULL ||
      rt->live_objs != 1ULL || rt->live_mpz_limbs != 1ULL) {
    return 104ULL;
  }
  /* Promotion across 2^63 - 1 -> 2^63 & 2^64 - 2 and demotion back to tagged scalar */
  u64 p1 = lk_nat_add(rt, pool, nmax, n1);
  u64 p2max = lk_nat_add(rt, dpool, nmax, nmax);
  u64 s1 = lk_nat_succ(rt, pool, nmax);
  u64 d1 = lk_nat_sub(rt, pool, n63, n1);
  if (p1 == 0ULL || p2max == 0ULL || s1 == 0ULL ||
      lk_is_scalar(p1) != 0u || lk_is_scalar(p2max) != 0u || lk_is_scalar(s1) != 0u ||
      ((LkMpz *)p2max)->mp_size != 1 ||
      ((LkMpz *)p2max)->mp_d[0ULL] != 0xFFFFFFFFFFFFFFFEULL ||
      lk_nat_beq(pool, p1, n63) != 1ULL || lk_nat_beq(pool, s1, n63) != 1ULL ||
      d1 != lk_box(LK_MAX_SMALL_NAT)) {
    return 105ULL;
  }
  (void)lk_dec(rt, p2max);
  if (lk_nat_beq(pool, n62, n62) != 1ULL || lk_nat_beq(pool, n62, nmax) != 0ULL ||
      lk_nat_ble(pool, n62, nmax) != 1ULL || lk_nat_ble(pool, nmax, n62) != 0ULL ||
      lk_nat_beq(pool, nmax, n63) != 0ULL || lk_nat_ble(pool, nmax, n63) != 1ULL ||
      lk_nat_beq(pool, n63, nmax) != 0ULL || lk_nat_ble(pool, n63, nmax) != 0ULL ||
      lk_nat_ble(pool, n63, p1) != 1ULL) {
    return 106ULL;
  }
  /* Multi-limb mul, 4-limb / 2-limb Knuth D div/mod, and multi-limb gcd */
  u64 a = lk_nat_from_u64(rt, 0x8000000000000011ULL);
  u64 b = lk_nat_from_u64(rt, 0x800000000000001DULL);
  u64 p = lk_nat_mul(rt, pool, a, b);
  u64 p3 = lk_nat_mul(rt, pool, p, a);
  u64 q = lk_nat_div(rt, pool, p, a);
  u64 r = lk_nat_mod(rt, pool, p, a);
  u64 g = lk_nat_gcd(rt, pool, p, a);
  if (a == 0ULL || b == 0ULL || p == 0ULL || p3 == 0ULL || q == 0ULL || g == 0ULL ||
      ((LkMpz *)p3)->mp_size != 3 || lk_nat_beq(pool, q, b) != 1ULL ||
      r != 1ULL || lk_nat_beq(pool, g, a) != 1ULL) {
    return 107ULL;
  }
  u64 p4 = lk_nat_mul(rt, pool, p3, b);
  u64 p4r = lk_nat_add(rt, pool, p4, lk_box(12345ULL));
  u64 q4 = lk_nat_div(rt, pool, p4r, p);
  u64 r4 = lk_nat_mod(rt, pool, p4r, p);
  u64 chk_mul = lk_nat_mul(rt, pool, q4, p);
  u64 chk_sum = lk_nat_add(rt, pool, chk_mul, r4);
  u64 ga15 = lk_nat_mul(rt, pool, p, lk_box(15ULL));
  u64 ga21 = lk_nat_mul(rt, pool, p, lk_box(21ULL));
  u64 ga3 = lk_nat_mul(rt, pool, p, lk_box(3ULL));
  u64 gg = lk_nat_gcd(rt, pool, ga15, ga21);
  if (p4 == 0ULL || p4r == 0ULL || q4 == 0ULL || chk_mul == 0ULL || chk_sum == 0ULL ||
      ga15 == 0ULL || ga21 == 0ULL || ga3 == 0ULL || gg == 0ULL ||
      ((LkMpz *)p4r)->mp_size != 4 || lk_nat_beq(pool, chk_sum, p4r) != 1ULL ||
      r4 != lk_box(12345ULL) || lk_nat_ble(pool, p, r4) != 0ULL ||
      lk_nat_beq(pool, gg, ga3) != 1ULL) {
    return 1071ULL;
  }
  (void)lk_dec(rt, p4);
  (void)lk_dec(rt, p4r);
  (void)lk_dec(rt, q4);
  (void)lk_dec(rt, chk_mul);
  (void)lk_dec(rt, chk_sum);
  (void)lk_dec(rt, ga15);
  (void)lk_dec(rt, ga21);
  (void)lk_dec(rt, ga3);
  (void)lk_dec(rt, gg);
  /* Multi-limb pow, shl/shr word+bit boundaries, and mixed-width bitwise ops */
  u64 pow100 = lk_nat_pow(rt, pool, lk_box(2ULL), lk_box(100ULL));
  u64 pow165 = lk_nat_pow(rt, pool, lk_box(0x200000000ULL), lk_box(5ULL));
  u64 shl100 = lk_nat_shl(rt, pool, lk_box(1ULL), lk_box(100ULL));
  u64 shl165 = lk_nat_shl(rt, pool, lk_box(1ULL), lk_box(165ULL));
  u64 shl64 = lk_nat_shl(rt, pool, a, lk_box(64ULL));
  u64 shr64 = lk_nat_shr(rt, pool, shl64, lk_box(64ULL));
  u64 shr63 = lk_nat_shr(rt, pool, pow100, lk_box(37ULL));
  u64 shr_dem = lk_nat_shr(rt, pool, pow100, lk_box(38ULL));
  u64 shr_huge = lk_nat_shr(rt, pool, pow165, n63);
  u64 ba = lk_nat_land(rt, pool, a, b);
  u64 bo = lk_nat_lor(rt, pool, a, b);
  u64 bx = lk_nat_lxor(rt, pool, a, b);
  u64 mlor = lk_nat_lor(rt, pool, pow165, lk_box(7ULL));
  u64 mland = lk_nat_land(rt, pool, mlor, lk_box(15ULL));
  if (pow100 == 0ULL || pow165 == 0ULL || shl100 == 0ULL || shl165 == 0ULL ||
      shl64 == 0ULL || shr64 == 0ULL || shr63 == 0ULL || ba == 0ULL || bo == 0ULL ||
      mlor == 0ULL || lk_nat_beq(pool, pow100, shl100) != 1ULL ||
      lk_nat_beq(pool, pow165, shl165) != 1ULL ||
      lk_nat_beq(pool, shr64, a) != 1ULL ||
      lk_nat_beq(pool, shr63, n63) != 1ULL ||
      shr_dem != lk_box(0x4000000000000000ULL) || shr_huge != lk_box(0ULL) ||
      lk_nat_beq(pool, ba, a) != 1ULL || lk_nat_beq(pool, bo, b) != 1ULL ||
      bx != lk_box(12ULL) || mland != lk_box(7ULL) ||
      lk_nat_pow(rt, pool, lk_box(0ULL), lk_box(0ULL)) != lk_box(1ULL) ||
      lk_nat_pow(rt, pool, lk_box(0ULL), n63) != lk_box(0ULL) ||
      lk_nat_pow(rt, pool, lk_box(1ULL), n63) != lk_box(1ULL) ||
      lk_nat_pow(rt, pool, lk_box(2ULL), lk_box(0x100000000ULL)) != 0ULL ||
      lk_nat_shl(rt, pool, lk_box(0ULL), n63) != lk_box(0ULL) ||
      lk_nat_shl(rt, pool, lk_box(0ULL), lk_box(0x100000000ULL)) != lk_box(0ULL) ||
      lk_nat_shl(rt, pool, lk_box(1ULL), lk_box(0x100000000ULL)) != 0ULL ||
      lk_nat_size_in_bytes(n0) != 8ULL || lk_nat_size_in_bytes(nmax) != 8ULL ||
      lk_nat_size_in_bytes(n63) != 8ULL || lk_nat_size_in_bytes(p3) != 24ULL ||
      lk_nat_lt(pool, n0, n1) != 1ULL || lk_nat_lt(pool, n1, n1) != 0ULL ||
      lk_nat_lt(pool, nmax, n63) != 1ULL || lk_nat_lt(pool, n63, nmax) != 0ULL ||
      lk_nat_lt(pool, n63, p3) != 1ULL || lk_nat_lt(pool, p3, n63) != 0ULL ||
      lk_nat_to_u64_mod(nmax) != LK_MAX_SMALL_NAT ||
      lk_nat_to_u64_mod(n63) != 0x8000000000000000ULL ||
      lk_nat_to_u64_mod(mlor) != 7ULL ||
      lk_nat_to_u64_sat(nmax) != LK_MAX_SMALL_NAT ||
      lk_nat_to_u64_sat(pow100) != 0xFFFFFFFFFFFFFFFFULL) {
    return 108ULL;
  }
  (void)lk_dec(rt, pow165);
  (void)lk_dec(rt, shl165);
  (void)lk_dec(rt, shl64);
  (void)lk_dec(rt, shr64);
  (void)lk_dec(rt, mlor);
  /* Multi-limb carry (2^128 - 1) + 1 -> 2^128 & borrow demotion 2^64 - (2^63 + 1) -> 2^63 - 1 */
  u64 m64 = lk_nat_from_u64(rt, 0xFFFFFFFFFFFFFFFFULL);
  u64 carry64 = lk_nat_succ(rt, pool, m64);
  u64 n63p1 = lk_nat_from_u64(rt, 0x8000000000000001ULL);
  u64 dem2 = lk_nat_sub(rt, pool, carry64, n63p1);
  u64 two128 = lk_nat_shl(rt, pool, lk_box(1ULL), lk_box(128ULL));
  u64 m128 = lk_nat_sub(rt, pool, two128, lk_box(1ULL));
  u64 carry128 = lk_nat_succ(rt, pool, m128);
  if (m64 == 0ULL || carry64 == 0ULL || n63p1 == 0ULL || two128 == 0ULL ||
      m128 == 0ULL || carry128 == 0ULL || dem2 != lk_box(LK_MAX_SMALL_NAT) ||
      ((LkMpz *)carry64)->mp_size != 2 || ((LkMpz *)carry64)->mp_d[0ULL] != 0ULL ||
      ((LkMpz *)carry64)->mp_d[1ULL] != 1ULL ||
      ((LkMpz *)m128)->mp_size != 2 ||
      ((LkMpz *)m128)->mp_d[0ULL] != 0xFFFFFFFFFFFFFFFFULL ||
      ((LkMpz *)m128)->mp_d[1ULL] != 0xFFFFFFFFFFFFFFFFULL ||
      ((LkMpz *)carry128)->mp_size != 3 ||
      lk_nat_beq(pool, carry128, two128) != 1ULL) {
    return 110ULL;
  }
  (void)lk_dec(rt, n63p1);
  (void)lk_dec(rt, two128);
  (void)lk_dec(rt, m128);
  (void)lk_dec(rt, carry128);
  /* Full aliasing op(rt, NULL, p3, p3) on 3-limb LkMpz */
  u64 al_add = lk_nat_add(rt, pool, p3, p3);
  u64 al_shl1 = lk_nat_shl(rt, pool, p3, lk_box(1ULL));
  u64 al_sub = lk_nat_sub(rt, pool, p3, p3);
  u64 al_mul = lk_nat_mul(rt, pool, p3, p3);
  u64 al_sq = lk_nat_pow(rt, pool, p3, lk_box(2ULL));
  u64 al_div = lk_nat_div(rt, pool, p3, p3);
  u64 al_mod = lk_nat_mod(rt, pool, p3, p3);
  u64 al_gcd = lk_nat_gcd(rt, pool, p3, p3);
  u64 al_and = lk_nat_land(rt, pool, p3, p3);
  u64 al_or = lk_nat_lor(rt, pool, p3, p3);
  u64 al_xor = lk_nat_lxor(rt, pool, p3, p3);
  if (al_add == 0ULL || al_shl1 == 0ULL || al_mul == 0ULL || al_sq == 0ULL ||
      al_gcd == 0ULL || al_and == 0ULL || al_or == 0ULL ||
      lk_nat_beq(pool, p3, p3) != 1ULL || lk_nat_ble(pool, p3, p3) != 1ULL ||
      lk_nat_beq(pool, al_add, al_shl1) != 1ULL || al_sub != lk_box(0ULL) ||
      lk_nat_beq(pool, al_mul, al_sq) != 1ULL ||
      al_div != lk_box(1ULL) || al_mod != lk_box(0ULL) ||
      lk_nat_beq(pool, al_gcd, p3) != 1ULL ||
      lk_nat_beq(pool, al_and, p3) != 1ULL ||
      lk_nat_beq(pool, al_or, p3) != 1ULL || al_xor != lk_box(0ULL)) {
    return 111ULL;
  }
  (void)lk_dec(rt, al_add);
  (void)lk_dec(rt, al_shl1);
  (void)lk_dec(rt, al_mul);
  (void)lk_dec(rt, al_sq);
  (void)lk_dec(rt, al_gcd);
  (void)lk_dec(rt, al_and);
  (void)lk_dec(rt, al_or);
  u64 aa = lk_nat_add(rt, pool, a, a);
  u64 a2 = lk_nat_mul(rt, pool, a, lk_box(2ULL));
  u64 dz = lk_nat_div(rt, pool, a, lk_box(0ULL));
  u64 mz = lk_nat_mod(rt, pool, a, lk_box(0ULL));
  if (aa == 0ULL || a2 == 0ULL || mz == 0ULL ||
      lk_nat_beq(pool, aa, a2) != 1ULL ||
      dz != lk_box(0ULL) || lk_nat_beq(pool, mz, a) != 1ULL) {
    return 112ULL;
  }
  /* lk_alloc_mpz_limbs canonical trimming & scalar demotion */
  u64 *raw_limbs = (u64 *)(arena + 1800ULL);
  raw_limbs[0ULL] = 77ULL;
  raw_limbs[1ULL] = 0ULL;
  raw_limbs[2ULL] = 0ULL;
  u64 dem = lk_alloc_mpz_limbs(rt, raw_limbs, 3ULL);
  raw_limbs[0ULL] = 0x8000000000000005ULL;
  raw_limbs[1ULL] = 0ULL;
  u64 trim1 = lk_alloc_mpz_limbs(rt, raw_limbs, 2ULL);
  if (dem != lk_box(77ULL) || trim1 == 0ULL || lk_is_scalar(trim1) != 0u ||
      ((LkMpz *)trim1)->mp_size != 1 || ((LkMpz *)trim1)->mp_d[0ULL] != 0x8000000000000005ULL) {
    return 113ULL;
  }
  /* OOM zero-leak cleanup on 0-region & tight-region runtimes */
  LkRuntime *rt_oom = (LkRuntime *)(arena + 2048ULL);
  lk_rt_init(rt_oom);
  if (lk_nat_succ(rt_oom, pool, lk_box(5ULL)) != lk_box(6ULL) ||
      lk_nat_sub(rt_oom, pool, p3, p3) != lk_box(0ULL) ||
      lk_nat_succ(rt_oom, pool, nmax) != 0ULL ||
      lk_nat_add(rt_oom, pool, p3, p3) != 0ULL ||
      lk_nat_sub(rt_oom, pool, p3, lk_box(1ULL)) != 0ULL ||
      lk_nat_mul(rt_oom, pool, p3, p3) != 0ULL ||
      lk_nat_div(rt_oom, pool, p3, a) != 0ULL ||
      lk_nat_gcd(rt_oom, pool, p3, p) != 0ULL ||
      lk_nat_pow(rt_oom, pool, a, lk_box(5ULL)) != 0ULL ||
      lk_nat_shl(rt_oom, pool, p3, lk_box(7ULL)) != 0ULL ||
      lk_nat_lor(rt_oom, pool, p3, a) != 0ULL ||
      rt_oom->live_objs != 0ULL || rt_oom->live_mpz_limbs != 0ULL) {
    return 114ULL;
  }
  /* Tight region: carve 16B slab first, exhaust 32B & 16B slabs, then free ONE 16B slot */
  if (lk_rt_add_region(rt_oom, arena + 4096ULL, 12288ULL) == 0ULL ||
      lk_rt_reserve_del_stack(rt_oom, 512ULL) != 1u) {
    return 115ULL;
  }
  u64 fill16 = lk_alloc_ctor(rt_oom, 1u, 1u, 0u);
  if (fill16 == 0ULL) {
    return 1151ULL;
  }
  lk_ctor_set(fill16, 0u, 1ULL);
  u64 fill32 = 1ULL;
  while (1) {
    u64 blk = lk_alloc_ctor(rt_oom, 1u, 1u, 16u);
    if (blk == 0ULL) {
      break;
    }
    lk_ctor_set(blk, 0u, fill32);
    fill32 = blk;
  }
  while (1) {
    u64 blk = lk_alloc_ctor(rt_oom, 1u, 1u, 0u);
    if (blk == 0ULL) {
      break;
    }
    lk_ctor_set(blk, 0u, fill16);
    fill16 = blk;
  }
  /* Pop 1 16B block: 8B limb malloc succeeds, 24B header/multi-limb malloc OOMs & frees 8B slot! */
  u64 next16 = lk_ctor_get(fill16, 0u);
  lk_ctor_set(fill16, 0u, 1ULL);
  (void)lk_dec(rt_oom, fill16);
  fill16 = next16;
  u64 live_pre = rt_oom->live_objs;
  if (lk_nat_from_u64(rt_oom, 0x8000000000000000ULL) != 0ULL ||
      lk_nat_succ(rt_oom, pool, nmax) != 0ULL ||
      lk_nat_gcd(rt_oom, pool, p3, p) != 0ULL ||
      lk_nat_div(rt_oom, pool, p3, a) != 0ULL ||
      lk_nat_pow(rt_oom, pool, a, lk_box(5ULL)) != 0ULL ||
      rt_oom->live_objs != live_pre || rt_oom->live_mpz_limbs != 0ULL) {
    return 116ULL;
  }
  u64 probe16 = lk_alloc_ctor(rt_oom, 1u, 1u, 0u);
  if (probe16 == 0ULL) {
    return 1161ULL;
  }
  (void)lk_dec(rt_oom, probe16);
  (void)lk_dec(rt_oom, fill16);
  (void)lk_dec(rt_oom, fill32);
  if (rt_oom->live_objs != 0ULL || rt_oom->live_mpz_limbs != 0ULL) {
    return 117ULL;
  }
  lk_rt_destroy(rt_oom);
  (void)lk_dec(rt, aa);
  (void)lk_dec(rt, a2);
  (void)lk_dec(rt, m64);
  (void)lk_dec(rt, carry64);
  (void)lk_dec(rt, mz);
  (void)lk_dec(rt, trim1);
  (void)lk_dec(rt, n63);
  (void)lk_dec(rt, p1);
  (void)lk_dec(rt, s1);
  (void)lk_dec(rt, a);
  (void)lk_dec(rt, b);
  (void)lk_dec(rt, p);
  (void)lk_dec(rt, p3);
  (void)lk_dec(rt, q);
  (void)lk_dec(rt, g);
  (void)lk_dec(rt, pow100);
  (void)lk_dec(rt, shl100);
  (void)lk_dec(rt, shr63);
  (void)lk_dec(rt, ba);
  (void)lk_dec(rt, bo);
  if (rt->live_objs != 0ULL || rt->live_mpz_limbs != 0ULL) {
    return 109ULL;
  }
  lk_rt_destroy(rt);
  return 0ULL;
}
"

c0_decl! (wf := true) lk2aDrvContainers "
#include \"c0_growable_alloc.h\"
#include \"lk_lean_obj.h\"
#include \"lk_rb_map.h\"
#include \"lk_hash_map.h\"

extern void lk_rt_init(LkRuntime *rt);
extern u64 lk_rt_add_region(LkRuntime *rt, u64 base, u64 len);
extern void lk_rt_destroy(LkRuntime *rt);
extern u32 lk_is_shared(u64 o);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_alloc_ctor(LkRuntime *rt, u32 tag, u32 num_objs, u32 scalar_sz);
extern u64 lk_ctor_get(u64 o, u32 i);
extern u64 lk_ctor_get_uint64(u64 o, u32 off);
extern void lk_ctor_set_uint64(u64 o, u32 off, u64 v);
extern u64 lk_rb_empty(void);
extern u32 lk_rb_find(u64 t, u64 key, u64 *out_val);
extern u32 lk_rb_contains(u64 t, u64 key);
extern u64 lk_rb_insert(LkRuntime *rt, u64 root, u64 key, u64 val);
extern u64 lk_rb_insert_owned(LkRuntime *rt, u64 root, u64 key, u64 val);
extern u64 lk_rb_erase(LkRuntime *rt, u64 root, u64 key);
extern u32 lk_rb_check_inv(LkRuntime *rt, u64 root);
extern void lk_hmap_init(LkHashMap *m);
extern void lk_hmap_destroy(C0MultiHeap *mh, LkHashMap *m);
extern u32 lk_hmap_find(LkHashMap *m, u64 key, u64 *out_val);
extern u64 lk_hmap_get_or(LkHashMap *m, u64 key, u64 dflt);
extern u64 lk_hmap_insert(C0MultiHeap *mh, LkHashMap *m, u64 key, u64 val);
extern u32 lk_hmap_erase(LkHashMap *m, u64 key);
extern u64 lk_obj_hmap_insert(LkRuntime *rt, LkHashMap *m, u64 key, u64 val);
extern u32 lk_obj_hmap_erase(LkRuntime *rt, LkHashMap *m, u64 key);
extern void lk_obj_hmap_destroy(LkRuntime *rt, LkHashMap *m);
extern void lk_pset_init(LkPtrPairSet *s);
extern void lk_pset_destroy(C0MultiHeap *mh, LkPtrPairSet *s);
extern void lk_pset_clear(LkPtrPairSet *s);
extern u32 lk_pset_contains(LkPtrPairSet *s, u64 a, u64 b);
extern u32 lk_pset_insert(C0MultiHeap *mh, LkPtrPairSet *s, u64 a, u64 b);
extern void lk_obj_pset_init(LkObjPtrPairSet *s);
extern void lk_obj_pset_clear(LkRuntime *rt, LkObjPtrPairSet *s);
extern void lk_obj_pset_destroy(LkRuntime *rt, LkObjPtrPairSet *s);
extern u32 lk_obj_pset_contains_sym(LkObjPtrPairSet *s, u64 a, u64 b);
extern u32 lk_obj_pset_insert_sym(LkRuntime *rt, LkObjPtrPairSet *s, u64 a, u64 b);
extern void lk_rcache16_init(LkReplaceCache16 *c);
extern u64 lk_rcache16_lookup(LkReplaceCache16 *c, u64 key);
extern void lk_rcache16_insert(LkRuntime *rt, LkReplaceCache16 *c, u64 key, u64 val);
extern void lk_rcache16_clear(LkRuntime *rt, LkReplaceCache16 *c);

u64 lk2a_test_rb_map(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  u64 *out_v = (u64 *)(arena + 1600ULL);
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 2048ULL, arena_len - 2048ULL) == 0ULL) {
    return 201ULL;
  }
  u64 t = lk_rb_empty();
  u64 t10 = lk_rb_empty();
  u64 t20 = lk_rb_empty();
  u64 i = 0ULL;
  while (i < 40ULL) {
    u64 k = ((i * 17ULL) + 5ULL) % 40ULL;
    u64 v = lk_alloc_ctor(rt, 3u, 0u, 8u);
    if (v == 0ULL) {
      return 202ULL;
    }
    lk_ctor_set_uint64(v, 0u, k * 100ULL + 7ULL);
    u64 nt = lk_rb_insert(rt, t, k, v);
    (void)lk_dec(rt, v);
    if (nt == 0ULL) {
      return 203ULL;
    }
    (void)lk_dec(rt, t);
    t = nt;
    if (i == 9ULL) {
      t10 = t;
      lk_inc(t10);
    }
    if (i == 19ULL) {
      t20 = t;
      lk_inc(t20);
    }
    i = i + 1ULL;
  }
  u64 t40 = t;
  u64 vnew = lk_alloc_ctor(rt, 4u, 0u, 8u);
  if (vnew == 0ULL) {
    return 204ULL;
  }
  lk_ctor_set_uint64(vnew, 0u, 99999ULL);
  u64 t40u = lk_rb_insert(rt, t40, 5ULL, vnew);
  (void)lk_dec(rt, vnew);
  if (t40u == 0ULL) {
    return 205ULL;
  }
  if (lk_rb_check_inv(rt, t10) != 1u || lk_rb_check_inv(rt, t20) != 1u ||
      lk_rb_check_inv(rt, t40) != 1u || lk_rb_check_inv(rt, t40u) != 1u) {
    return 206ULL;
  }
  i = 0ULL;
  while (i < 40ULL) {
    u64 k = ((i * 17ULL) + 5ULL) % 40ULL;
    if (i < 10ULL) {
      if (lk_rb_find(t10, k, out_v) != 1u ||
          lk_ctor_get_uint64(*out_v, 0u) != k * 100ULL + 7ULL) {
        return 207ULL;
      }
    } else if (lk_rb_contains(t10, k) != 0u) {
      return 208ULL;
    }
    i = i + 1ULL;
  }
  if (lk_rb_find(t40, 5ULL, out_v) != 1u || lk_ctor_get_uint64(*out_v, 0u) != 507ULL) {
    return 209ULL;
  }
  if (lk_rb_find(t40u, 5ULL, out_v) != 1u || lk_ctor_get_uint64(*out_v, 0u) != 99999ULL) {
    return 210ULL;
  }
  u64 sh_l = lk_ctor_get(t40u, 0u);
  u64 sh_r = lk_ctor_get(t40u, 1u);
  if (lk_is_shared(sh_l) == 0u && lk_is_shared(sh_r) == 0u) {
    return 211ULL;
  }
  (void)lk_dec(rt, t10);
  (void)lk_dec(rt, t20);
  (void)lk_dec(rt, t40);
  (void)lk_dec(rt, t40u);
  if (rt->live_objs != 0ULL) {
    return 212ULL;
  }
  /* FBIP lk_rb_insert_owned + persistent lk_rb_erase verification */
  u64 fb = lk_rb_empty();
  i = 0ULL;
  while (i < 32ULL) {
    u64 k = ((i * 11ULL) + 3ULL) % 32ULL;
    u64 v = lk_alloc_ctor(rt, 5u, 0u, 8u);
    if (v == 0ULL) {
      return 213ULL;
    }
    lk_ctor_set_uint64(v, 0u, k * 10ULL + 1ULL);
    fb = lk_rb_insert_owned(rt, fb, k, v);
    (void)lk_dec(rt, v);
    if (fb == 0ULL || lk_rb_check_inv(rt, fb) != 1u) {
      return 214ULL;
    }
    i = i + 1ULL;
  }
  /* Exclusive update reuses root in-place (zero allocations, exact same pointer!) */
  u64 fb_before = fb;
  u64 vupd = lk_alloc_ctor(rt, 5u, 0u, 8u);
  if (vupd == 0ULL) {
    return 215ULL;
  }
  lk_ctor_set_uint64(vupd, 0u, 77777ULL);
  fb = lk_rb_insert_owned(rt, fb, 7ULL, vupd);
  (void)lk_dec(rt, vupd);
  if (fb != fb_before || lk_rb_find(fb, 7ULL, out_v) != 1u ||
      lk_ctor_get_uint64(*out_v, 0u) != 77777ULL) {
    return 216ULL;
  }
  /* Snapshot fb before erasing all 32 keys in scrambled order */
  u64 fb_snap = fb;
  lk_inc(fb_snap);
  u64 cur_er = fb;
  i = 0ULL;
  while (i < 32ULL) {
    u64 ek = ((i * 19ULL) + 7ULL) % 32ULL;
    u64 nxt_er = lk_rb_erase(rt, cur_er, ek);
    if (nxt_er == 0ULL || lk_rb_check_inv(rt, nxt_er) != 1u ||
        lk_rb_contains(nxt_er, ek) != 0u) {
      return 217ULL;
    }
    (void)lk_dec(rt, cur_er);
    cur_er = nxt_er;
    i = i + 1ULL;
  }
  if (cur_er != LK_RB_EMPTY || lk_rb_contains(fb_snap, 7ULL) != 1u) {
    return 218ULL;
  }
  (void)lk_dec(rt, fb_snap);
  if (rt->live_objs != 0ULL) {
    return 219ULL;
  }
  lk_rt_destroy(rt);
  return 0ULL;
}

u64 lk2a_test_hash_containers(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  LkHashMap *hm = (LkHashMap *)(arena + 1600ULL);
  LkPtrPairSet *ps = (LkPtrPairSet *)(arena + 1632ULL);
  LkReplaceCache16 *rc = (LkReplaceCache16 *)(arena + 1664ULL);
  u64 *out_v = (u64 *)(arena + 1920ULL);
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 4096ULL, arena_len - 4096ULL) == 0ULL) {
    return 301ULL;
  }
  lk_hmap_init(hm);
  u64 i = 0ULL;
  while (i < 50ULL) {
    if (lk_hmap_insert(&rt->mh, hm, i + 1ULL, (i + 1ULL) * 13ULL) == 0ULL) {
      return 302ULL;
    }
    i = i + 1ULL;
  }
  if (hm->len != 50ULL || hm->cap < 64ULL) {
    return 303ULL;
  }
  if (lk_hmap_insert(&rt->mh, hm, 10ULL, 7777ULL) == 0ULL ||
      lk_hmap_find(hm, 10ULL, out_v) != 1u || *out_v != 7777ULL) {
    return 304ULL;
  }
  i = 0ULL;
  while (i < 20ULL) {
    if (lk_hmap_erase(hm, i * 2ULL + 1ULL) != 1u) {
      return 305ULL;
    }
    i = i + 1ULL;
  }
  if (hm->len != 30ULL || hm->tombstones != 20ULL) {
    return 306ULL;
  }
  i = 0ULL;
  while (i < 20ULL) {
    if (lk_hmap_insert(&rt->mh, hm, i * 2ULL + 1ULL, 900ULL + i) == 0ULL) {
      return 307ULL;
    }
    i = i + 1ULL;
  }
  if (lk_hmap_find(hm, 1ULL, out_v) != 1u || *out_v != 900ULL ||
      lk_hmap_find(hm, 1ULL, (u64 *)0) != 1u ||
      lk_hmap_find(hm, 9999ULL, (u64 *)0) != 0u ||
      lk_hmap_get_or(hm, 1ULL, 55ULL) != 900ULL ||
      lk_hmap_get_or(hm, 9999ULL, 55ULL) != 55ULL) {
    return 308ULL;
  }
  /* P2-6: Update-in-place on existing key without spurious rehash */
  u64 cap_before = hm->cap;
  if (lk_hmap_insert(&rt->mh, hm, 1ULL, 901ULL) == 0ULL ||
      hm->cap != cap_before || lk_hmap_get_or(hm, 1ULL, 0ULL) != 901ULL) {
    return 3081ULL;
  }
  lk_hmap_destroy(&rt->mh, hm);
  lk_hmap_init(hm);
  i = 0ULL;
  while (i < 12ULL) {
    u64 obj = lk_alloc_ctor(rt, 1u, 0u, 8u);
    if (obj == 0ULL) {
      return 309ULL;
    }
    lk_ctor_set_uint64(obj, 0u, i * 5ULL);
    if (lk_obj_hmap_insert(rt, hm, i + 1ULL, obj) == 0ULL) {
      return 310ULL;
    }
    (void)lk_dec(rt, obj);
    i = i + 1ULL;
  }
  u64 ov = lk_alloc_ctor(rt, 2u, 0u, 8u);
  if (ov == 0ULL || lk_obj_hmap_insert(rt, hm, 3ULL, ov) == 0ULL) {
    return 311ULL;
  }
  (void)lk_dec(rt, ov);
  /* P2-6: lk_obj_hmap_erase drops owned value (live_objs decrements by 1) */
  if (lk_obj_hmap_erase(rt, hm, 3ULL) != 1u || rt->live_objs != 11ULL ||
      lk_obj_hmap_erase(rt, hm, 3ULL) != 0u) {
    return 3111ULL;
  }
  lk_obj_hmap_destroy(rt, hm);
  if (rt->live_objs != 0ULL) {
    return 312ULL;
  }
  lk_pset_init(ps);
  i = 0ULL;
  while (i < 32ULL) {
    if (lk_pset_insert(&rt->mh, ps, i + 100ULL, i + 200ULL) != 1u) {
      return 313ULL;
    }
    i = i + 1ULL;
  }
  if (lk_pset_insert(&rt->mh, ps, 105ULL, 205ULL) != 0u ||
      lk_pset_contains(ps, 105ULL, 205ULL) != 1u ||
      lk_pset_contains(ps, 105ULL, 999ULL) != 0u) {
    return 314ULL;
  }
  lk_pset_clear(ps);
  if (ps->len != 0ULL || lk_pset_contains(ps, 105ULL, 205ULL) != 0u ||
      lk_pset_insert(&rt->mh, ps, 105ULL, 205ULL) != 1u) {
    return 315ULL;
  }
  lk_pset_destroy(&rt->mh, ps);
  /* Inline-16 + RC-owned symmetric LkObjPtrPairSet (0 heap allocs for <= 8 pairs, spill at 9th) */
  LkObjPtrPairSet *ops = (LkObjPtrPairSet *)(arena + 2048ULL);
  lk_obj_pset_init(ops);
  if ((u64)ops->entries != ((u64)ops) + 24ULL || ops->cap != 16ULL || ops->len != 0ULL) {
    return 3152ULL;
  }
  i = 0ULL;
  while (i < 8ULL) {
    u64 oa = lk_alloc_ctor(rt, 1u, 0u, 8u);
    u64 ob = lk_alloc_ctor(rt, 2u, 0u, 8u);
    if (oa == 0ULL || ob == 0ULL) {
      return 3153ULL;
    }
    if (lk_obj_pset_insert_sym(rt, ops, ob, oa) != 1u ||
        lk_obj_pset_insert_sym(rt, ops, oa, ob) != 0u ||
        lk_obj_pset_contains_sym(ops, oa, ob) != 1u ||
        lk_obj_pset_contains_sym(ops, ob, oa) != 1u) {
      return 3154ULL;
    }
    (void)lk_dec(rt, oa);
    (void)lk_dec(rt, ob);
    i = i + 1ULL;
  }
  if ((u64)ops->entries != ((u64)ops) + 24ULL || ops->cap != 16ULL ||
      ops->len != 8ULL || rt->live_objs != 16ULL) {
    return 3155ULL;
  }
  /* 9th pair triggers 50% load-factor spill to heap (cap 32) */
  u64 o9a = lk_alloc_ctor(rt, 1u, 0u, 8u);
  u64 o9b = lk_alloc_ctor(rt, 2u, 0u, 8u);
  if (o9a == 0ULL || o9b == 0ULL || lk_obj_pset_insert_sym(rt, ops, o9a, o9b) != 1u) {
    return 3156ULL;
  }
  (void)lk_dec(rt, o9a);
  (void)lk_dec(rt, o9b);
  if ((u64)ops->entries == ((u64)ops) + 24ULL || ops->cap != 32ULL ||
      ops->len != 9ULL || rt->live_objs != 18ULL) {
    return 3157ULL;
  }
  lk_obj_pset_clear(rt, ops);
  if (ops->len != 0ULL || ops->cap != 32ULL || rt->live_objs != 0ULL) {
    return 3158ULL;
  }
  lk_obj_pset_destroy(rt, ops);
  if (ops->cap != 0ULL || rt->live_objs != 0ULL) {
    return 3159ULL;
  }
  lk_rcache16_init(rc);
  i = 0ULL;
  while (i < 24ULL) {
    u64 v = lk_alloc_ctor(rt, 3u, 0u, 8u);
    if (v == 0ULL) {
      return 316ULL;
    }
    lk_ctor_set_uint64(v, 0u, i + 1000ULL);
    lk_rcache16_insert(rt, rc, i + 1ULL, v);
    (void)lk_dec(rt, v);
    i = i + 1ULL;
  }
  u64 hit = lk_rcache16_lookup(rc, 24ULL);
  if (hit == 0ULL || lk_ctor_get_uint64(hit, 0u) != 1023ULL ||
      lk_rcache16_lookup(rc, 999ULL) != 0ULL) {
    return 317ULL;
  }
  lk_rcache16_clear(rt, rc);
  if (rt->live_objs != 0ULL) {
    return 318ULL;
  }
  lk_rt_destroy(rt);
  return 0ULL;
}
"

private def lk2aTestMod : LeanQbe.T.Module :=
  { fns := lkMpzBridgeMod.fns ++
      lkRbMap_fns ++ lkHashMap_fns ++ lk2aDrvObjMpz_fns ++ lk2aDrvContainers_fns
    externs := []
    exits := [] }

#guard lk2aTestMod.checkAcyclic == true
#guard lk2aTestMod.fns.all Fn.noStackAlloc == true
#guard (PrintC.ppTModule lk2aTestMod).isOk
#guard (PrintC.ppTHeader lk2aTestMod).isOk
#guard (PrintCpp.ppTModule lk2aTestMod).isOk

/-! ## 4. 4-Way Differential Parity on `lk2aTestMod` -/

private def lk2aTestEntryNames : List Sym :=
  [ "lk2a_test_objects_and_rc"
  , "lk2a_test_mpz_bridge"
  , "lk2a_test_rb_map"
  , "lk2a_test_hash_containers" ]

-- 4.1 `FlatInterp` parity
#eval show IO Unit from do
  let m0 := zeroMemRegion 4096#64 65536
  for fn in lk2aTestEntryNames do
    let ((rc, ()), _) ← runFlatOn lk2aTestMod fn [i64, i64] [i64] (4096#64, 65536#64, ()) m0
    assertEqIO rc 0#64 s!"FlatInterp {fn}"

-- 4.2 Unfused & Fused `FastInterp.RB64` parity
private def runLk2aFastSuite (fused : Bool) : IO Unit := do
  let prog ← match FastInterp.RB64.compileModuleOpt lk2aTestMod fused fused true with
    | .ok p => pure p
    | .error _ => throw (IO.userError s!"FastInterp RB64 compile failed (fused={fused})")
  let m0 := zeroMemRegion 4096#64 65536
  for fn in lk2aTestEntryNames do
    match FastInterp.AVM.run prog 4000000 (FastInterp.AVM.init prog fn [4096, 65536] m0) with
    | .done [r] _ => assertEqIO r 0 s!"FastInterp(fused={fused}) {fn}"
    | .done _ _ => throw (IO.userError s!"FastInterp(fused={fused}) {fn}: bad arity")
    | .outOfFuel => throw (IO.userError s!"FastInterp(fused={fused}) {fn}: outOfFuel")
    | .trap => throw (IO.userError s!"FastInterp(fused={fused}) {fn}: trap")

#eval runLk2aFastSuite false
#eval runLk2aFastSuite true

-- 4.3 `PrintC` C99 + `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`
private def lk2aC0AsanDriver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"lk2a_test.h\"\n\n" ++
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
  "  CHECK(lk2a_test_objects_and_rc(base, len));\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(lk2a_test_mpz_bridge(base, len));\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(lk2a_test_rb_map(base, len));\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(lk2a_test_hash_containers(base, len));\n" ++
  "  printf(\"LK2A_C0_ASAN_UBSAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let cSrc ← match PrintC.ppTModule lk2aTestMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let hSrc ← match PrintC.ppTHeader lk2aTestMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/lk2a_c0_asan_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "lk2a_test.h") hSrc
    IO.FS.writeFile (dir / "lk2a_test.c") cSrc
    IO.FS.writeFile (dir / "driver.c") lk2aC0AsanDriver
    let bin := dir / "lk2a_c0_asan"
    let _ ← runCmdChecked "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "lk2a_test.c").toString, (dir / "driver.c").toString
       , "-o", bin.toString ]
    let out ← runCmdChecked bin.toString #[]
    if !out.trimAscii.toString.endsWith "LK2A_C0_ASAN_UBSAN_OK" then
      throw (IO.userError s!"unexpected C0 ASan/UBSan output: {out}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 5. C++0 `ObjectRef` & `Buffer` Execution Suite (`lk2aCppMod`) -/

c0_decl! (wf := true) lk2aCppDrv "
#include \"c0_growable_alloc.h\"
#include \"lk_lean_obj.h\"

extern void lk_rt_init(LkRuntime *rt);
extern u64 lk_rt_add_region(LkRuntime *rt, u64 base, u64 len);
extern void lk_rt_destroy(LkRuntime *rt);
extern void lk_set_non_heap_header(u64 o, u32 sz, u32 tag, u32 other);
extern u64 lk_alloc_ctor(LkRuntime *rt, u32 tag, u32 num_objs, u32 scalar_sz);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_objref_copy_roundtrip(u64 o);
extern u64 lk_objref_nrvo_make(u64 o);
extern u64 lk_scoped_objref_outlive(LkRuntime *rt, u64 o);
extern u64 lk_objref_exit_paths(LkRuntime *rt, u64 o, u32 mode);
extern u64 lk_objref_full_lifecycle(LkRuntime *rt, u64 persist_obj);
extern u64 lk_objref_wrappers_test(LkRuntime *rt, u64 str_obj, u64 arr_obj);
extern u64 lk_alloc_array(LkRuntime *rt, u64 sz, u64 cap);
extern void lk_array_set(u64 o, u64 i, u64 v);
extern u64 lk_mk_string_from_bytes(LkRuntime *rt, u8 *src, u64 byte_len);
extern u64 lk_cpp_rb_map_test(LkRuntime *rt);
extern void lk_buf8_init(u64 b);
extern u64 lk_buf8_push(C0MultiHeap *mh, u64 b, u64 val);
extern u64 lk_buf8_get(u64 b, u64 idx);
extern u64 lk_buf8_pop(u64 b);
extern void lk_buf8_destroy(C0MultiHeap *mh, u64 b);
extern u64 lk_cpp_buffer_u64_test(C0MultiHeap *mh, u64 count);
extern u64 lk_cpp_buffer_u32_test(C0MultiHeap *mh, u64 count);
extern u64 lk_cpp_obj_buffer_raii_test(LkRuntime *rt, u64 count);

u64 lk2a_test_cpp_runtime(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 2048ULL, arena_len - 2048ULL) == 0ULL) {
    return 401ULL;
  }
  u64 pobj = arena + 1664ULL;
  lk_set_non_heap_header(pobj, 8u, 7u, 0u);
  if (lk_objref_full_lifecycle(rt, pobj) != 0ULL || rt->live_objs != 0ULL) {
    return 402ULL;
  }
  u64 o = lk_alloc_ctor(rt, 5u, 0u, 0u);
  if (o == 0ULL) {
    return 403ULL;
  }
  if (lk_objref_copy_roundtrip(o) != o || ((*(u64 *)o) & 0xFFFFFFFFULL) != 1ULL) {
    return 404ULL;
  }
  u64 nr = lk_objref_nrvo_make(o);
  if (nr != o || ((*(u64 *)o) & 0xFFFFFFFFULL) != 2ULL) {
    return 405ULL;
  }
  (void)lk_dec(rt, nr);
  (void)lk_dec(rt, o);
  if (rt->live_objs != 0ULL) {
    return 406ULL;
  }
  u64 e0 = lk_alloc_ctor(rt, 1u, 0u, 0u);
  if (lk_objref_exit_paths(rt, e0, 0u) != e0 || rt->live_objs != 0ULL) {
    return 407ULL;
  }
  u64 e1 = lk_alloc_ctor(rt, 1u, 0u, 0u);
  if (lk_objref_exit_paths(rt, e1, 1u) != 2ULL || rt->live_objs != 0ULL) {
    return 408ULL;
  }
  u64 e2 = lk_alloc_ctor(rt, 1u, 0u, 0u);
  if (lk_objref_exit_paths(rt, e2, 2u) != 2ULL || rt->live_objs != 0ULL) {
    return 409ULL;
  }
  u64 e3 = lk_alloc_ctor(rt, 1u, 0u, 0u);
  if (lk_objref_exit_paths(rt, e3, 3u) != e3 || rt->live_objs != 0ULL) {
    return 410ULL;
  }
  /* P1-7: scoped_obj_ref rc=1 outlives inner owner and frees on outer exit */
  u64 eo = lk_alloc_ctor(rt, 1u, 0u, 0u);
  if (eo == 0ULL || lk_scoped_objref_outlive(rt, eo) != eo || rt->live_objs != 0ULL) {
    return 4101ULL;
  }
  /* P1-10: flat LkU64Buf inline + heap spill/grow + pop + destroy */
  u64 b8 = arena + 1728ULL;
  lk_buf8_init(b8);
  u64 bi = 0ULL;
  while (bi < 20ULL) {
    if (lk_buf8_push(&rt->mh, b8, bi * 3ULL + 1ULL) != 1ULL) {
      return 4102ULL;
    }
    bi = bi + 1ULL;
  }
  if (lk_buf8_get(b8, 0ULL) != 1ULL || lk_buf8_get(b8, 19ULL) != 58ULL ||
      lk_buf8_pop(b8) != 58ULL || lk_buf8_pop(b8) != 55ULL) {
    return 4103ULL;
  }
  lk_buf8_destroy(&rt->mh, b8);
  if (lk_cpp_buffer_u64_test(&rt->mh, 3ULL) != 30ULL ||
      lk_cpp_buffer_u64_test(&rt->mh, 12ULL) != 282ULL) {
    return 411ULL;
  }
  if (lk_cpp_buffer_u32_test(&rt->mh, 3ULL) != 18ULL ||
      lk_cpp_buffer_u32_test(&rt->mh, 10ULL) != 235ULL) {
    return 412ULL;
  }
  if (lk_cpp_obj_buffer_raii_test(rt, 3ULL) != 1ULL ||
      lk_cpp_obj_buffer_raii_test(rt, 10ULL) != 1ULL ||
      rt->live_objs != 0ULL) {
    return 413ULL;
  }
  /* Upstream wrapper & rt_ref P1 fix checks + generic C++0 rb_map */
  u8 *sbuf = (u8 *)(arena + 1856ULL);
  sbuf[0ULL] = (u8)104u;
  sbuf[1ULL] = (u8)105u;
  u64 str_o = lk_mk_string_from_bytes(rt, sbuf, 2ULL);
  u64 arr_o = lk_alloc_array(rt, 1ULL, 2ULL);
  if (str_o == 0ULL || arr_o == 0ULL) {
    return 414ULL;
  }
  lk_array_set(arr_o, 0ULL, 9ULL);
  if (lk_objref_wrappers_test(rt, str_o, arr_o) != 0ULL) {
    return 415ULL;
  }
  (void)lk_dec(rt, str_o);
  (void)lk_dec(rt, arr_o);
  if (rt->live_objs != 0ULL || lk_cpp_rb_map_test(rt) != 0ULL || rt->live_objs != 0ULL) {
    return 416ULL;
  }
  lk_rt_destroy(rt);
  return 0ULL;
}
"

private def lk2aCppMod : LeanQbe.T.Module :=
  { fns := lkLeanObjMod.fns ++ lkObjRef_fns ++ lkBuffer_fns ++ lkRbMap_fns ++
      lkContainersCpp_fns ++ lk2aCppDrv_fns
    externs := []
    exits := [] }

#guard lk2aCppMod.checkAcyclic == true
#guard (PrintC.ppTModule lk2aCppMod).isOk
#guard (PrintC.ppTHeader lk2aCppMod).isOk

-- 5.1 `FlatInterp` on `lk2aCppMod`
#eval show IO Unit from do
  let m0 := zeroMemRegion 4096#64 65536
  let ((rc, ()), _) ← runFlatOn lk2aCppMod "lk2a_test_cpp_runtime"
    [i64, i64] [i64] (4096#64, 65536#64, ()) m0
  assertEqIO rc 0#64 "FlatInterp lk2a_test_cpp_runtime"

-- 5.2 `PrintC` C99 + ASan/UBSan on `lk2aCppMod`
private def lk2aCppAsanDriver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"lk2a_cpp.h\"\n\n" ++
  "static uint64_t arena_words[16384];\n\n" ++
  "int main(void) {\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  uint64_t r = lk2a_test_cpp_runtime((uint64_t)(uintptr_t)arena_words,\n" ++
  "                                     (uint64_t)sizeof(arena_words));\n" ++
  "  if (r != 0ULL) {\n" ++
  "    fprintf(stderr, \"FAIL lk2a_test_cpp_runtime -> %llu\\n\", (unsigned long long)r);\n" ++
  "    return 1;\n" ++
  "  }\n" ++
  "  printf(\"LK2A_CPP_ASAN_UBSAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let cSrc ← match PrintC.ppTModule lk2aCppMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let hSrc ← match PrintC.ppTHeader lk2aCppMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/lk2a_cpp_asan_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "lk2a_cpp.h") hSrc
    IO.FS.writeFile (dir / "lk2a_cpp.c") cSrc
    IO.FS.writeFile (dir / "driver.c") lk2aCppAsanDriver
    let bin := dir / "lk2a_cpp_asan"
    let _ ← runCmdChecked "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "lk2a_cpp.c").toString, (dir / "driver.c").toString
       , "-o", bin.toString ]
    let out ← runCmdChecked bin.toString #[]
    if !out.trimAscii.toString.endsWith "LK2A_CPP_ASAN_UBSAN_OK" then
      throw (IO.userError s!"unexpected C++0 ASan/UBSan output: {out}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 6. `<= std3` Axiom Audit Gate -/

#assert_std3 lkLeanObjMod_checkAcyclic
#assert_std3 lkLeanObjMod_wf
#assert_std3 lkMpzBridgeMod_checkAcyclic
#assert_std3 lkObjRefMod_checkAcyclic
#assert_std3 lkBufferMod_checkAcyclic
#assert_std3 lkRbMapMod_checkAcyclic
#assert_std3 lkHashMapMod_checkAcyclic
#assert_std3 lkContainersCppMod_checkAcyclic

end LeanQbeTest.T.Lk2aLeanObjRuntimeTest
