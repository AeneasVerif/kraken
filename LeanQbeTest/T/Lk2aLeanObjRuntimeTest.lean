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
import LeanQbe.T.Std.BigNum.Src.BigInt
import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
import LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
import LeanQbe.T.Examples.LeanKernel.Runtime.Buffer
import LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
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
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
meta import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
meta import LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
meta import LeanQbe.T.Examples.LeanKernel.Runtime.Buffer
meta import LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
meta import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap

/-!
# `LK-2a` `LeanObj` Runtime & Containers Verification Suite

Comprehensive arch-isolated verification for `Examples/LeanKernel/Runtime/`:
1. **Architecture-isolation guard** (`0` X64 / Arm64 imports).
2. **Live `gcc -std=c11` & `g++ -std=c++17` `_Static_assert` ABI Oracle** against upstream
   `lean.h` (`v4.37.0-nightly-2026-11-08`): constants, `sizeof`, `alignof`, and `offsetof`
   for every `Lk*` layout (`LkObj`..`LkPromise`).
3. **Closed stackalloc-free C0 test driver (`lk2aTestMod`)**: objects/RC/sticky-overflow/
   iterative `del_stack`, `LkMpz` <-> `LeanNat` (`BiPool`) bridge across the `2^63 - 1`
   threshold and 192-bit multi-limb ops, persistent `rb_map` snapshots & sharing, and
   `LkHashMap` / `LkPtrPairSet` / `LkReplaceCache16`.
4. **4-way differential parity** on `lk2aTestMod`: `FlatInterp`, unfused & fused
   `FastInterp.RB64`, `PrintC` C99 (`gcc -std=c99 -O2 -Wall -Wextra -Werror
   -fsanitize=address,undefined`), plus `PrintCpp` emission check.
5. **C++0 `ObjectRef` & `Buffer` execution suite (`lk2aCppMod`)** under `FlatInterp` and
   `PrintC` ASan/UBSan.
6. **`#assert_std3` axiom audit** on runtime acyclicity and well-formedness theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk2aLeanObjRuntimeTest

open _root_.Std
open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.BigNum.LeanNat.Src
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
open LeanQbe.T.Examples.LeanKernel.Runtime.Buffer
open LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap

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

/-! ## 2. Live `gcc -std=c11` & `g++ -std=c++17` `_Static_assert` ABI Oracle vs `lean.h` -/

private def leanIncDir : String :=
  "/usr/local/google/home/andreser/.elan/toolchains/" ++
  "leanprover--lean4-nightly---nightly-2026-11-08/include"

private def abiOracleSrc : String :=
  "#include <stddef.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <lean/lean.h>\n\n" ++
  "#ifdef __cplusplus\n" ++
  "#define LK_SA(c, m) static_assert((c), m)\n" ++
  "#define LK_AO(t) alignof(t)\n" ++
  "#else\n" ++
  "#define LK_SA(c, m) _Static_assert((c), m)\n" ++
  "#define LK_AO(t) _Alignof(t)\n" ++
  "#endif\n\n" ++
  "typedef struct { int32_t m_rc; uint16_t m_cs_sz; uint8_t m_other; uint8_t m_tag; } LkObj;\n" ++
  "typedef struct { LkObj m_header; uint64_t m_objs[]; } LkCtor;\n" ++
  "typedef struct {\n" ++
  "  LkObj m_header; uint64_t m_fun; uint16_t m_arity; uint16_t m_num_fixed;\n" ++
  "  uint32_t _pad; uint64_t m_objs[];\n" ++
  "} LkClosure;\n" ++
  "typedef struct {\n" ++
  "  LkObj m_header; uint64_t m_size; uint64_t m_capacity; uint64_t m_data[];\n" ++
  "} LkArray;\n" ++
  "typedef struct {\n" ++
  "  LkObj m_header; uint64_t m_size; uint64_t m_capacity; uint8_t m_data[];\n" ++
  "} LkSArray;\n" ++
  "typedef struct {\n" ++
  "  LkObj m_header; uint64_t m_size; uint64_t m_capacity;\n" ++
  "  uint64_t m_length; uint8_t m_data[];\n" ++
  "} LkString;\n" ++
  "typedef struct {\n" ++
  "  LkObj m_header; int32_t mp_alloc; int32_t mp_size; uint64_t *mp_d;\n" ++
  "} LkMpz;\n" ++
  "typedef struct { LkObj m_header; uint64_t m_value; uint64_t m_closure; } LkThunk;\n" ++
  "typedef struct { LkObj m_header; uint64_t m_value; uint64_t m_imp; } LkTask;\n" ++
  "typedef struct { LkObj m_header; uint64_t m_value; } LkRef;\n" ++
  "typedef struct { LkObj m_header; uint64_t m_class; uint64_t m_data; } LkExternal;\n" ++
  "typedef struct { LkObj m_header; uint64_t m_result; } LkPromise;\n\n" ++
  "LK_SA(LeanMaxCtorTag == 243, \"LeanMaxCtorTag\");\n" ++
  "LK_SA(LeanPromise == 244, \"LeanPromise\");\n" ++
  "LK_SA(LeanClosure == 245, \"LeanClosure\");\n" ++
  "LK_SA(LeanArray == 246, \"LeanArray\");\n" ++
  "LK_SA(LeanStructArray == 247, \"LeanStructArray\");\n" ++
  "LK_SA(LeanScalarArray == 248, \"LeanScalarArray\");\n" ++
  "LK_SA(LeanString == 249, \"LeanString\");\n" ++
  "LK_SA(LeanMPZ == 250, \"LeanMPZ\");\n" ++
  "LK_SA(LeanThunk == 251, \"LeanThunk\");\n" ++
  "LK_SA(LeanTask == 252, \"LeanTask\");\n" ++
  "LK_SA(LeanRef == 253, \"LeanRef\");\n" ++
  "LK_SA(LeanExternal == 254, \"LeanExternal\");\n" ++
  "LK_SA(LeanReserved == 255, \"LeanReserved\");\n" ++
  "LK_SA(LEAN_OBJECT_SIZE_DELTA == 8, \"LEAN_OBJECT_SIZE_DELTA\");\n" ++
  "LK_SA(LEAN_MAX_SMALL_OBJECT_SIZE == 4096, \"LEAN_MAX_SMALL_OBJECT_SIZE\");\n" ++
  "LK_SA(LEAN_MAX_CTOR_NUM_OBJS == 255, \"LEAN_MAX_CTOR_NUM_OBJS\");\n" ++
  "LK_SA(LEAN_MAX_CTOR_SCALARS_SIZE == 1023, \"LEAN_MAX_CTOR_SCALARS_SIZE\");\n" ++
  "LK_SA(LEAN_LINEAR_MARK_MASK == 0x80u, \"LEAN_LINEAR_MARK_MASK\");\n" ++
  "LK_SA(LEAN_MAX_SMALL_NAT == 0x7FFFFFFFFFFFFFFFULL, \"LEAN_MAX_SMALL_NAT\");\n" ++
  "LK_SA(LEAN_RC_INC_MAX == 0x10000ULL, \"LEAN_RC_INC_MAX\");\n" ++
  "LK_SA((uint32_t)LEAN_RC_STUCK_ST == 0x80010000u, \"LEAN_RC_STUCK_ST\");\n" ++
  "LK_SA((uint32_t)LEAN_RC_STICKY == 0x90000000u, \"LEAN_RC_STICKY\");\n" ++
  "LK_SA((uint32_t)LEAN_RC_STICKY_DROP == 0xA0000000u, \"LEAN_RC_STICKY_DROP\");\n\n" ++
  "LK_SA(sizeof(LkObj) == sizeof(lean_object) && sizeof(LkObj) == 8, \"LkObj sz\");\n" ++
  "LK_SA(LK_AO(LkObj) == LK_AO(lean_object), \"LkObj align\");\n" ++
  "LK_SA(offsetof(LkObj, m_rc) == offsetof(lean_object, m_rc), \"LkObj.m_rc\");\n" ++
  "LK_SA(offsetof(LkObj, m_cs_sz) == 4 && offsetof(LkObj, m_other) == 6 && " ++
  "offsetof(LkObj, m_tag) == 7, \"LkObj fields\");\n\n" ++
  "LK_SA(sizeof(LkCtor) == sizeof(lean_ctor_object) && sizeof(LkCtor) == 8, \"LkCtor sz\");\n" ++
  "LK_SA(LK_AO(LkCtor) == LK_AO(lean_ctor_object), \"LkCtor align\");\n" ++
  "LK_SA(offsetof(LkCtor, m_objs) == offsetof(lean_ctor_object, m_objs), \"LkCtor.m_objs\");\n\n" ++
  "LK_SA(sizeof(LkClosure) == sizeof(lean_closure_object) && sizeof(LkClosure) == 24, " ++
  "\"LkCls\");\n" ++
  "LK_SA(LK_AO(LkClosure) == LK_AO(lean_closure_object), \"LkClosure align\");\n" ++
  "LK_SA(offsetof(LkClosure, m_fun) == offsetof(lean_closure_object, m_fun), \"Cls.m_fun\");\n" ++
  "LK_SA(offsetof(LkClosure, m_arity) == offsetof(lean_closure_object, m_arity), \"Cls.ar\");\n" ++
  "LK_SA(offsetof(LkClosure, m_num_fixed) == offsetof(lean_closure_object, m_num_fixed), " ++
  "\"nf\");\n" ++
  "LK_SA(offsetof(LkClosure, _pad) == 20, \"LkClosure._pad\");\n" ++
  "LK_SA(offsetof(LkClosure, m_objs) == offsetof(lean_closure_object, m_objs), " ++
  "\"Cls.objs\");\n\n" ++
  "LK_SA(sizeof(LkArray) == sizeof(lean_array_object) && sizeof(LkArray) == 24, \"LkArr sz\");\n" ++
  "LK_SA(LK_AO(LkArray) == LK_AO(lean_array_object), \"LkArray align\");\n" ++
  "LK_SA(offsetof(LkArray, m_size) == offsetof(lean_array_object, m_size), \"Arr.sz\");\n" ++
  "LK_SA(offsetof(LkArray, m_capacity) == offsetof(lean_array_object, m_capacity), " ++
  "\"Arr.cap\");\n" ++
  "LK_SA(offsetof(LkArray, m_data) == offsetof(lean_array_object, m_data), \"Arr.data\");\n\n" ++
  "LK_SA(sizeof(LkSArray) == sizeof(lean_sarray_object) && sizeof(LkSArray) == 24, " ++
  "\"LkSA sz\");\n" ++
  "LK_SA(LK_AO(LkSArray) == LK_AO(lean_sarray_object), \"LkSArray align\");\n" ++
  "LK_SA(offsetof(LkSArray, m_size) == offsetof(lean_sarray_object, m_size), \"SA.sz\");\n" ++
  "LK_SA(offsetof(LkSArray, m_capacity) == offsetof(lean_sarray_object, m_capacity), " ++
  "\"SA.cap\");\n" ++
  "LK_SA(offsetof(LkSArray, m_data) == offsetof(lean_sarray_object, m_data), \"SA.data\");\n\n" ++
  "LK_SA(sizeof(LkString) == sizeof(lean_string_object) && sizeof(LkString) == 32, \"LkStr\");\n" ++
  "LK_SA(LK_AO(LkString) == LK_AO(lean_string_object), \"LkString align\");\n" ++
  "LK_SA(offsetof(LkString, m_size) == offsetof(lean_string_object, m_size), \"Str.sz\");\n" ++
  "LK_SA(offsetof(LkString, m_capacity) == offsetof(lean_string_object, m_capacity), " ++
  "\"Str.c\");\n" ++
  "LK_SA(offsetof(LkString, m_length) == offsetof(lean_string_object, m_length), \"Str.len\");\n" ++
  "LK_SA(offsetof(LkString, m_data) == offsetof(lean_string_object, m_data), \"Str.data\");\n\n" ++
  "LK_SA(sizeof(LkMpz) == 24 && LK_AO(LkMpz) == LK_AO(void *), \"LkMpz sz/align\");\n" ++
  "LK_SA(offsetof(LkMpz, m_header) == 0 && offsetof(LkMpz, mp_alloc) == 8 && " ++
  "offsetof(LkMpz, mp_size) == 12 && offsetof(LkMpz, mp_d) == 16, \"LkMpz fields\");\n\n" ++
  "LK_SA(sizeof(LkThunk) == sizeof(lean_thunk_object) && sizeof(LkThunk) == 24, \"LkThunk\");\n" ++
  "LK_SA(LK_AO(LkThunk) == LK_AO(lean_thunk_object), \"LkThunk align\");\n" ++
  "LK_SA(offsetof(LkThunk, m_value) == offsetof(lean_thunk_object, m_value), \"Thk.val\");\n" ++
  "LK_SA(offsetof(LkThunk, m_closure) == offsetof(lean_thunk_object, m_closure), " ++
  "\"Thk.cls\");\n\n" ++
  "LK_SA(sizeof(LkTask) == sizeof(lean_task_object) && sizeof(LkTask) == 24, \"LkTask\");\n" ++
  "LK_SA(LK_AO(LkTask) == LK_AO(lean_task_object), \"LkTask align\");\n" ++
  "LK_SA(offsetof(LkTask, m_value) == offsetof(lean_task_object, m_value), \"Tsk.val\");\n" ++
  "LK_SA(offsetof(LkTask, m_imp) == offsetof(lean_task_object, m_imp), \"Tsk.imp\");\n\n" ++
  "LK_SA(sizeof(LkRef) == sizeof(lean_ref_object) && sizeof(LkRef) == 16, \"LkRef\");\n" ++
  "LK_SA(LK_AO(LkRef) == LK_AO(lean_ref_object), \"LkRef align\");\n" ++
  "LK_SA(offsetof(LkRef, m_value) == offsetof(lean_ref_object, m_value), \"Ref.val\");\n\n" ++
  "LK_SA(sizeof(LkExternal) == sizeof(lean_external_object) && sizeof(LkExternal) == 24, " ++
  "\"Ext\");\n" ++
  "LK_SA(LK_AO(LkExternal) == LK_AO(lean_external_object), \"LkExternal align\");\n" ++
  "LK_SA(offsetof(LkExternal, m_class) == offsetof(lean_external_object, m_class), \"Ext.c\");\n" ++
  "LK_SA(offsetof(LkExternal, m_data) == offsetof(lean_external_object, m_data), \"Ext.d\");\n\n" ++
  "LK_SA(sizeof(LkPromise) == sizeof(lean_promise_object) && sizeof(LkPromise) == 16, " ++
  "\"Prom\");\n" ++
  "LK_SA(LK_AO(LkPromise) == LK_AO(lean_promise_object), \"LkPromise align\");\n" ++
  "LK_SA(offsetof(LkPromise, m_result) == offsetof(lean_promise_object, m_result), \"Prom.r\");\n"

#eval show IO Unit from do
  let stamp ← IO.monoNanosNow
  let cPath : System.FilePath := s!"/tmp/lk2a_abi_oracle_{stamp}.c"
  let cppPath : System.FilePath := s!"/tmp/lk2a_abi_oracle_{stamp}.cpp"
  try
    IO.FS.writeFile cPath abiOracleSrc
    IO.FS.writeFile cppPath abiOracleSrc
    let _ ← runCmdChecked "/usr/bin/gcc"
      #["-std=c11", "-I", leanIncDir, "-fsyntax-only", cPath.toString]
    let _ ← runCmdChecked "/usr/bin/g++"
      #["-std=c++17", "-I", leanIncDir, "-fsyntax-only", cppPath.toString]
  finally
    try IO.FS.removeFile cPath catch _ => pure ()
    try IO.FS.removeFile cppPath catch _ => pure ()

/-! ## 3. Closed Stackalloc-Free C0 Test Driver Module (`lk2aTestMod`) -/

c0_decl! (wf := true) lk2aDrvObjMpz "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"

extern void lk_rt_init(LkRuntime *rt);
extern u64 lk_rt_add_region(LkRuntime *rt, u64 base, u64 len);
extern void lk_rt_destroy(LkRuntime *rt);
extern u64 lk_box(u64 n);
extern u64 lk_unbox(u64 o);
extern u32 lk_is_scalar(u64 o);
extern u32 lk_obj_tag(u64 o);
extern u32 lk_is_persistent(u64 o);
extern u32 lk_is_exclusive(u64 o);
extern u32 lk_is_exclusive_obj(u64 o);
extern u32 lk_is_mt_or_sticky(u64 o);
extern void lk_set_non_heap_header(u64 o, u32 sz, u32 tag, u32 other);
extern void lk_inc_n(u64 o, u64 n);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_alloc_ctor(LkRuntime *rt, u32 tag, u32 num_objs, u32 scalar_sz);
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
extern void lk_closure_set(u64 o, u32 i, u64 v);
extern u64 lk_alloc_array(LkRuntime *rt, u64 sz, u64 cap);
extern void lk_array_set(u64 o, u64 i, u64 v);
extern void lk_array_mark_linear(u64 o);
extern u32 lk_array_is_marked_linear(u64 o);
extern u64 lk_alloc_sarray(LkRuntime *rt, u32 elem_sz, u64 sz, u64 cap);
extern u32 lk_sarray_elem_size(u64 o);
extern void lk_sarray_mark_linear(u64 o);
extern u32 lk_sarray_is_marked_linear(u64 o);
extern u64 lk_mk_string_from_bytes(LkRuntime *rt, u8 *src, u64 byte_len);
extern u64 lk_string_size(u64 o);
extern u64 lk_string_len(u64 o);
extern u32 lk_string_byte_at(u64 o, u64 i);
extern u64 lk_alloc_thunk(LkRuntime *rt, u64 val, u64 cls);
extern u64 lk_alloc_task(LkRuntime *rt, u64 val, u64 imp);
extern u64 lk_alloc_ref(LkRuntime *rt, u64 val);
extern u64 lk_alloc_external(LkRuntime *rt, u64 cls, u64 data);
extern u64 lk_alloc_promise(LkRuntime *rt, u64 res);
extern u64 lk_alloc_mpz_u64(LkRuntime *rt, u64 val);
extern u64 lk_nat_from_u64(LkRuntime *rt, u64 n);
extern u64 lk_nat_to_u64_sat(u64 o);
extern u64 lk_nat_beq(BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_ble(BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_succ(LkRuntime *rt, BiPool *pool, u64 a);
extern u64 lk_nat_add(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_sub(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_mul(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_div(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_mod(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_gcd(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_pow(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_land(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_lor(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_lxor(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_shl(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_shr(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 bi_pool_init(BiPool *pool, u64 *buf, u64 total_words, u64 scratch_words);

u64 lk2a_test_objects_and_rc(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 2048ULL, arena_len - 2048ULL) == 0ULL) {
    return 1ULL;
  }
  u64 sc = lk_box(42ULL);
  if (sc != 85ULL || lk_unbox(sc) != 42ULL || lk_is_scalar(sc) != 1u ||
      lk_obj_tag(sc) != 42u || lk_is_exclusive(sc) != 0u ||
      lk_is_exclusive_obj(sc) != 1u) {
    return 2ULL;
  }
  u64 pobj = arena + 1664ULL;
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
  if (lk_ctor_get(c2, 0u) != ch) {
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
  if (cls == 0ULL || cch == 0ULL || ((LkClosure *)cls)->_pad != 0u) {
    return 14ULL;
  }
  lk_closure_set(cls, 0u, cch);
  (void)lk_dec(rt, cls);
  u64 arr = lk_alloc_array(rt, 2ULL, 4ULL);
  u64 ach = lk_alloc_ctor(rt, 4u, 0u, 0u);
  if (arr == 0ULL || ach == 0ULL) {
    return 15ULL;
  }
  lk_array_mark_linear(arr);
  if (lk_array_is_marked_linear(arr) != 1u) {
    return 16ULL;
  }
  lk_array_set(arr, 0ULL, ach);
  (void)lk_dec(rt, arr);
  u64 sa = lk_alloc_sarray(rt, 4u, 3ULL, 4ULL);
  if (sa == 0ULL) {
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
  if (str == 0ULL || lk_string_size(str) != 8ULL || lk_string_len(str) != 4ULL ||
      lk_string_byte_at(str, 7ULL) != 0u || lk_string_byte_at(str, 0ULL) != 104u) {
    return 19ULL;
  }
  (void)lk_dec(rt, str);
  u64 thk = lk_alloc_thunk(rt, lk_alloc_ctor(rt, 1u, 0u, 0u), lk_box(0ULL));
  u64 rf = lk_alloc_ref(rt, lk_alloc_ctor(rt, 1u, 0u, 0u));
  u64 pr = lk_alloc_promise(rt, lk_alloc_ctor(rt, 1u, 0u, 0u));
  u64 ex = lk_alloc_external(rt, 0x100ULL, 0x200ULL);
  u64 tk = lk_alloc_task(rt, lk_box(1ULL), 0ULL);
  if (thk == 0ULL || rf == 0ULL || pr == 0ULL || ex == 0ULL || tk == 0ULL ||
      lk_obj_tag(thk) != LK_TAG_THUNK || lk_obj_tag(rf) != LK_TAG_REF ||
      lk_obj_tag(pr) != LK_TAG_PROMISE || lk_obj_tag(ex) != LK_TAG_EXTERNAL ||
      lk_obj_tag(tk) != LK_TAG_TASK) {
    return 20ULL;
  }
  (void)lk_dec(rt, thk);
  (void)lk_dec(rt, rf);
  (void)lk_dec(rt, pr);
  (void)lk_dec(rt, ex);
  (void)lk_dec(rt, tk);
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
  lk_rt_destroy(rt);
  return 0ULL;
}

u64 lk2a_test_mpz_bridge(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  BiPool *pool = (BiPool *)(arena + 1600ULL);
  lk_rt_init(rt);
  if (bi_pool_init(pool, (u64 *)(arena + 2048ULL), 2048ULL, 512ULL) == 0ULL) {
    return 101ULL;
  }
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
      ((LkMpz *)n63)->mp_size != 1 || ((LkMpz *)n63)->mp_d[0] != 0x8000000000000000ULL ||
      rt->live_objs != 1ULL || rt->live_mpz_limbs != 1ULL) {
    return 104ULL;
  }
  u64 p1 = lk_nat_add(rt, pool, nmax, n1);
  u64 s1 = lk_nat_succ(rt, pool, nmax);
  u64 d1 = lk_nat_sub(rt, pool, n63, n1);
  if (p1 == 0ULL || s1 == 0ULL || lk_is_scalar(p1) != 0u || lk_is_scalar(s1) != 0u ||
      lk_nat_beq(pool, p1, n63) != 1ULL || lk_nat_beq(pool, s1, n63) != 1ULL ||
      d1 != lk_box(LK_MAX_SMALL_NAT)) {
    return 105ULL;
  }
  if (lk_nat_beq(pool, n62, n62) != 1ULL || lk_nat_beq(pool, n62, nmax) != 0ULL ||
      lk_nat_ble(pool, n62, nmax) != 1ULL || lk_nat_ble(pool, nmax, n62) != 0ULL ||
      lk_nat_beq(pool, nmax, n63) != 0ULL || lk_nat_ble(pool, nmax, n63) != 1ULL ||
      lk_nat_beq(pool, n63, nmax) != 0ULL || lk_nat_ble(pool, n63, nmax) != 0ULL ||
      lk_nat_ble(pool, n63, p1) != 1ULL) {
    return 106ULL;
  }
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
  u64 pow100 = lk_nat_pow(rt, pool, lk_box(2ULL), lk_box(100ULL));
  u64 shl100 = lk_nat_shl(rt, pool, lk_box(1ULL), lk_box(100ULL));
  u64 shr63 = lk_nat_shr(rt, pool, pow100, lk_box(37ULL));
  u64 ba = lk_nat_land(rt, pool, a, b);
  u64 bo = lk_nat_lor(rt, pool, a, b);
  u64 bx = lk_nat_lxor(rt, pool, a, b);
  if (pow100 == 0ULL || shl100 == 0ULL || shr63 == 0ULL || ba == 0ULL || bo == 0ULL ||
      lk_nat_beq(pool, pow100, shl100) != 1ULL ||
      lk_nat_beq(pool, shr63, n63) != 1ULL ||
      lk_nat_beq(pool, ba, a) != 1ULL || lk_nat_beq(pool, bo, b) != 1ULL ||
      bx != lk_box(12ULL) || lk_nat_to_u64_sat(nmax) != LK_MAX_SMALL_NAT) {
    return 108ULL;
  }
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
extern u32 lk_rb_check_inv(LkRuntime *rt, u64 root);
extern void lk_hmap_init(LkHashMap *m);
extern void lk_hmap_destroy(C0MultiHeap *mh, LkHashMap *m);
extern u32 lk_hmap_find(LkHashMap *m, u64 key, u64 *out_val);
extern u64 lk_hmap_insert(C0MultiHeap *mh, LkHashMap *m, u64 key, u64 val);
extern u32 lk_hmap_erase(LkHashMap *m, u64 key);
extern u64 lk_obj_hmap_insert(LkRuntime *rt, LkHashMap *m, u64 key, u64 val);
extern void lk_obj_hmap_destroy(LkRuntime *rt, LkHashMap *m);
extern void lk_pset_init(LkPtrPairSet *s);
extern void lk_pset_destroy(C0MultiHeap *mh, LkPtrPairSet *s);
extern void lk_pset_clear(LkPtrPairSet *s);
extern u32 lk_pset_contains(LkPtrPairSet *s, u64 a, u64 b);
extern u32 lk_pset_insert(C0MultiHeap *mh, LkPtrPairSet *s, u64 a, u64 b);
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
  if (lk_rt_add_region(rt, arena + 2048ULL, arena_len - 2048ULL) == 0ULL) {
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
  if (lk_hmap_find(hm, 1ULL, out_v) != 1u || *out_v != 900ULL) {
    return 308ULL;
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
  { fns := c0MultiHeapMod.fns ++ leanNatMod.fns ++ lkObj_fns ++ lkMpz_fns ++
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
extern u64 lk_objref_exit_paths(LkRuntime *rt, u64 o, u32 mode);
extern u64 lk_objref_full_lifecycle(LkRuntime *rt, u64 persist_obj);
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
  lk_rt_destroy(rt);
  return 0ULL;
}
"

private def lk2aCppMod : LeanQbe.T.Module :=
  { fns := lkLeanObjMod.fns ++ lkObjRef_fns ++ lkBuffer_fns ++ lk2aCppDrv_fns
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

end LeanQbeTest.T.Lk2aLeanObjRuntimeTest
