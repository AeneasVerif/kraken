/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Lean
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
import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
import LeanQbe.T.Examples.LeanKernel.Core.Name
import LeanQbe.T.Examples.LeanKernel.Core.Level
import LeanQbe.T.Examples.LeanKernel.Core.Expr
import LeanQbe.T.Examples.LeanKernel.Core.ExprEq
import LeanQbe.T.Examples.LeanKernel.Core.Replace
import LeanQbe.T.Examples.LeanKernel.Core.Instantiate
import LeanQbe.T.Examples.LeanKernel.Core.Abstract
import LeanQbe.T.Examples.LeanKernel.Core.Spec
import LeanQbe.T.Examples.LeanKernel.Core.Cert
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
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
meta import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
meta import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
meta import LeanQbe.T.Examples.LeanKernel.Core.Name
meta import LeanQbe.T.Examples.LeanKernel.Core.Level
meta import LeanQbe.T.Examples.LeanKernel.Core.Expr
meta import LeanQbe.T.Examples.LeanKernel.Core.ExprEq
meta import LeanQbe.T.Examples.LeanKernel.Core.Replace
meta import LeanQbe.T.Examples.LeanKernel.Core.Instantiate
meta import LeanQbe.T.Examples.LeanKernel.Core.Abstract
meta import LeanQbe.T.Examples.LeanKernel.Core.Spec
meta import LeanQbe.T.Examples.LeanKernel.Core.Cert

/-!
# `LK-2b` Core Kernel Verification Suite (`Name`, `Level`, `Expr`, `ExprEq`, `Replace`/`Inst`/`Abs`)

Comprehensive arch-isolated verification for `Examples/LeanKernel/Core/` (`<= std3`, `0` X64/Arm64):
1. **Architecture-isolation guard** (`0` X64 / Arm64 / Kraken.X64 / Kraken.AArch64 imports).
2. **Live `gcc -std=c11` & `g++ -std=c++17` `_Static_assert` ABI Oracle** against upstream
   `lean.h` (`v4.37.0-nightly-2026-11-08`) + **live `libleanshared.so` runtime differential oracle**
   verifying exact bit-for-bit `Name.hash`, `Level.Data`, and all `12` `Expr` constructor tags,
   `m_other`, `m_cs_sz`, `Expr.Data` @ scalar `+0`, `BinderInfo` @ `+8`, `letE.nondep` @ `+8`.
3. **Live Lean `4.37.0` Pure Oracle** comparing `Core.Spec` (`LkName`, `LkLevel`, `LkExpr`) directly
   against `Lean.Name`, `Lean.Level`, and `Lean.Expr` (hashes, flags, depth, looseBVarRange,
   `normalize`, `geq`, `isEquiv`, `eqv`/`equal`, `instantiate`/`instantiateRev`, `abstract`,
   `lift`/`lower`, `instantiateLevelParams`).
4. **Closed stackalloc-free C0 test suite (`lk2bTestMod`, 5 drivers, `rt->live_objs == 0`):**
   - `lk2b_test_name`, `lk2b_test_level`, `lk2b_test_expr_all12`,
   - `lk2b_test_expr_eq_dag` (depth-18 shared DAG via `PtrPairSet`),
   - `lk2b_test_replace_inst_abs` (short-circuits, 16-slot inline + spill `replace_cache`,
     persistent `m_rc == 0` subtrees, `instantiate` vs `instantiate_rev`, `abstract` roundtrip).
5. **4-way differential parity** on `lk2bTestMod`: `FlatInterp`, unfused & fused `FastInterp.RB64`,
   `PrintC` C99 (`gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`), plus
   `PrintCpp` emission check and C++0 `lkCoreCppWrap` (`lk_cpp_core_upcast_check`) execution.
6. **`#assert_std3` axiom audit** on all `Core` acyclicity, WF, and `Core.Cert` theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk2bCoreTest

open _root_.Std
open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.BigNum.LeanNat.Src
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.ExprEq
open LeanQbe.T.Examples.LeanKernel.Core.Replace
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Cert

/-! ## 1. Architecture-Isolation Guard (`0` X64 / Arm64 Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Lk2bCoreTest leaked arch imports: {arch.toList}"

private def zeroMemRegion (base : BitVec 64) (len : Nat) : Mem 64 :=
  (List.replicate len (0 : UInt8)).At base

private def runFlatOn (m : LeanQbe.T.Module) (fn : Sym) (argTys retTys : List Ty)
    (args : Tup Val argTys) (m0 : Mem 64) (fuel : Nat := 8000000) :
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

/-! ## 2. Live `gcc`/`g++` `_Static_assert` ABI Oracle & Live `libleanshared.so` Oracle -/

private def resolveLeanSysroot : IO System.FilePath := do
  if let some p ← IO.getEnv "LEAN_SYSROOT" then
    if !p.isEmpty then return ⟨p⟩
  try
    return ← Lean.findSysroot
  catch _ =>
    let out ← runCmdChecked "lean" #["--print-prefix"]
    return ⟨out.trimAscii.toString⟩

private def resolveCc : IO String := do
  match ← IO.getEnv "CC" with
  | some s => if !s.isEmpty then pure s else pure "gcc"
  | none => pure "gcc"

private def resolveCxx : IO String := do
  match ← IO.getEnv "CXX" with
  | some s => if !s.isEmpty then pure s else pure "g++"
  | none => pure "g++"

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
  "  uint64_t key; uint32_t offset; uint32_t _pad; uint64_t val;\n" ++
  "} LkRepEntry;\n" ++
  "typedef struct {\n" ++
  "  LkRepEntry inline_entries[16]; LkRepEntry *entries; uint64_t mask; uint64_t len;\n" ++
  "} LkReplaceCache;\n\n" ++
  "LK_SA(sizeof(LkObj) == sizeof(lean_object) && sizeof(LkObj) == 8, \"LkObj sz\");\n" ++
  "LK_SA(LK_AO(LkObj) == LK_AO(lean_object), \"LkObj align\");\n" ++
  "LK_SA(sizeof(LkCtor) == sizeof(lean_ctor_object) && sizeof(LkCtor) == 8, \"LkCtor sz\");\n" ++
  "LK_SA(offsetof(LkCtor, m_objs) == offsetof(lean_ctor_object, m_objs), \"LkCtor.objs\");\n" ++
  "LK_SA(sizeof(LkRepEntry) == 24 && offsetof(LkRepEntry, key) == 0 && " ++
  "offsetof(LkRepEntry, offset) == 8 && offsetof(LkRepEntry, _pad) == 12 && " ++
  "offsetof(LkRepEntry, val) == 16, \"LkRepEntry layout\");\n" ++
  "LK_SA(sizeof(LkReplaceCache) == 408 && offsetof(LkReplaceCache, inline_entries) == 0 && " ++
  "offsetof(LkReplaceCache, entries) == 384 && offsetof(LkReplaceCache, mask) == 392 && " ++
  "offsetof(LkReplaceCache, len) == 400, \"LkReplaceCache layout\");\n" ++
  "LK_SA(LEAN_MAX_SMALL_NAT == 0x7FFFFFFFFFFFFFFFULL, \"LEAN_MAX_SMALL_NAT\");\n"

#eval show IO Unit from do
  let sysroot ← resolveLeanSysroot
  let leanIncDir := (sysroot / "include").toString
  let cc ← resolveCc
  let cxx ← resolveCxx
  let stamp ← IO.monoNanosNow
  let cPath : System.FilePath := s!"/tmp/lk2b_abi_oracle_{stamp}.c"
  let cppPath : System.FilePath := s!"/tmp/lk2b_abi_oracle_{stamp}.cpp"
  try
    IO.FS.writeFile cPath abiOracleSrc
    IO.FS.writeFile cppPath abiOracleSrc
    let _ ← runCmdChecked cc
      #["-std=c11", "-I", leanIncDir, "-fsyntax-only", cPath.toString]
    let _ ← runCmdChecked cxx
      #["-std=c++17", "-I", leanIncDir, "-fsyntax-only", cppPath.toString]
  finally
    try IO.FS.removeFile cPath catch _ => pure ()
    try IO.FS.removeFile cppPath catch _ => pure ()

/-! ## 3. Live Lean `4.37.0` Pure Oracle vs `Core.Spec` (`Name`, `Level`, `Expr`) -/

#eval show IO Unit from do
  -- Name hashes (all 3 ctors incl. big Nat > 2^64)
  let n0 := Lean.Name.anonymous
  let n1 := Lean.Name.str n0 "Nat"
  let n2 := Lean.Name.num n1 42
  let n3 := Lean.Name.num n1 (2 ^ 70 + 7)
  let lkN0 := LkName.anonymous
  let lkN1 := LkName.str lkN0 "Nat".toUTF8.toList
  let lkN2 := LkName.num lkN1 42
  let lkN3 := LkName.num lkN1 (2 ^ 70 + 7)
  assertEqIO lkN0.hash.toNat.toUInt64 n0.hash "Spec Name.anon hash"
  assertEqIO lkN1.hash.toNat.toUInt64 n1.hash "Spec Name.str hash"
  assertEqIO lkN2.hash.toNat.toUInt64 n2.hash "Spec Name.num small hash"
  assertEqIO lkN3.hash.toNat.toUInt64 n3.hash "Spec Name.num big hash"
  assertEqIO (lkN1.quickLt lkN2) (Lean.Name.quickLt n1 n2) "Spec Name.quickLt"
  assertEqIO (lkN1.cmp lkN2) (Lean.Name.cmp n1 n2) "Spec Name.cmp"

  -- All 6 Level constructors
  let l0 := Lean.Level.zero
  let l1 := Lean.Level.succ l0
  let lp := Lean.Level.param n1
  let lm := Lean.Level.mvar ⟨n1⟩
  let lmx := Lean.Level.max l1 lp
  let limx := Lean.Level.imax lp lm
  let lkL0 := LkLevel.zero
  let lkL1 := LkLevel.succ lkL0
  let lkLp := LkLevel.param lkN1
  let lkLm := LkLevel.mvar lkN1
  let lkLmx := LkLevel.max lkL1 lkLp
  let lkLimx := LkLevel.imax lkLp lkLm
  for (lbl, lkl, l) in
      [("zero", lkL0, l0), ("succ", lkL1, l1), ("param", lkLp, lp),
       ("mvar", lkLm, lm), ("max", lkLmx, lmx), ("imax", lkLimx, limx)] do
    assertEqIO (lkLvlDataHash lkl.data).toNat.toUInt64 l.hash s!"Level.{lbl}.hash"
    assertEqIO (lkLvlDataDepth lkl.data) l.depth s!"Level.{lbl}.depth"
    assertEqIO (lkLvlDataHasMVar lkl.data) l.hasMVar s!"Level.{lbl}.hasMVar"
    assertEqIO (lkLvlDataHasParam lkl.data) l.hasParam s!"Level.{lbl}.hasParam"

  -- All 12 Expr constructors + both Literal ctors + both letE nondep values
  let eb := Lean.Expr.bvar 3
  let ef := Lean.Expr.fvar ⟨n1⟩
  let em := Lean.Expr.mvar ⟨n1⟩
  let es := Lean.Expr.sort l1
  let ec := Lean.Expr.const n1 [l1, lp]
  let ea := Lean.Expr.app ec eb
  let elam := Lean.Expr.lam n1 es ea .implicit
  let efor := Lean.Expr.forallE n1 es ea .instImplicit
  let eletT := Lean.Expr.letE n1 es eb ea true
  let eletF := Lean.Expr.letE n1 es eb ea false
  let elitN := Lean.Expr.lit (.natVal 42)
  let elitS := Lean.Expr.lit (.strVal "hello")
  let emd := Lean.Expr.mdata {} eb
  let eprj := Lean.Expr.proj n1 2 eb

  let lkEb := LkExpr.bvar 3
  let lkEf := LkExpr.fvar lkN1
  let lkEm := LkExpr.mvar lkN1
  let lkEs := LkExpr.sort lkL1
  let lkEc := LkExpr.const lkN1 [lkL1, lkLp]
  let lkEa := LkExpr.app lkEc lkEb
  let lkElam := LkExpr.lam lkN1 lkEs lkEa .implicit
  let lkEfor := LkExpr.forallE lkN1 lkEs lkEa .instImplicit
  let lkEletT := LkExpr.letE lkN1 lkEs lkEb lkEa true
  let lkEletF := LkExpr.letE lkN1 lkEs lkEb lkEa false
  let lkElitN := LkExpr.lit (.natVal 42)
  let lkElitS := LkExpr.lit (.strVal "hello".toUTF8.toList)
  let lkEmd := LkExpr.mdata [] lkEb
  let lkEprj := LkExpr.proj lkN1 2 lkEb

  for (lbl, lke, e) in
      [("bvar", lkEb, eb), ("fvar", lkEf, ef), ("mvar", lkEm, em),
       ("sort", lkEs, es), ("const", lkEc, ec), ("app", lkEa, ea),
       ("lam", lkElam, elam), ("forallE", lkEfor, efor),
       ("letE_nd1", lkEletT, eletT), ("letE_nd0", lkEletF, eletF),
       ("lit_nat", lkElitN, elitN), ("lit_str", lkElitS, elitS),
       ("mdata", lkEmd, emd), ("proj", lkEprj, eprj)] do
    assertEqIO (lkDataHash lke.data).toNat.toUInt32 e.data.hash s!"Expr.{lbl}.hash"
    assertEqIO (lkDataApproxDepth lke.data) e.data.approxDepth.toNat s!"Expr.{lbl}.depth"
    assertEqIO (lkDataLooseBVarRange lke.data) e.data.looseBVarRange.toNat s!"Expr.{lbl}.bvr"
    assertEqIO (lkDataHasFVar lke.data) e.data.hasFVar s!"Expr.{lbl}.hasFVar"
    assertEqIO (lkDataHasExprMVar lke.data) e.data.hasExprMVar s!"Expr.{lbl}.hasExprMVar"
    assertEqIO (lkDataHasLevelMVar lke.data) e.data.hasLevelMVar s!"Expr.{lbl}.hasLevelMVar"
    assertEqIO (lkDataHasLevelParam lke.data) e.data.hasLevelParam s!"Expr.{lbl}.hasLevelParam"

  -- P1-1 clamping oracle: depth clamped at 2^24-1, looseBVarRange clamped at 2^20-1
  assertEqIO (lkLvlDataDepth (lkLevelMkData 0#64 (0x1000000 + 5) false false)) 0xFFFFFF
    "Spec Level depth clamp"
  assertEqIO (lkDataLooseBVarRange (lkExprMkDataFlags 0#32 (0x100000 + 7) 0 0#32)) 0xFFFFF
    "Spec Expr bvr clamp"

  -- P0-3 DataValue.ofSyntax structural equality (modulo SourceInfo) vs Lean.Expr.eqv/equal
  let synA1 : Lean.Syntax := .atom .none "foo"
  let synA2 : Lean.Syntax := .atom (.synthetic ⟨0⟩ ⟨3⟩ false) "foo"
  let synBar : Lean.Syntax := .atom .none "bar"
  let mdA1 := Lean.Expr.mdata (Lean.KVMap.empty.insert n1 (.ofSyntax synA1)) eb
  let mdA2 := Lean.Expr.mdata (Lean.KVMap.empty.insert n1 (.ofSyntax synA2)) eb
  let mdBar := Lean.Expr.mdata (Lean.KVMap.empty.insert n1 (.ofSyntax synBar)) eb
  let lkSynA1 : LkSyntax := .atom .none "foo".toUTF8.toList
  let lkSynA2 : LkSyntax := .atom (.synthetic 0 3 false) "foo".toUTF8.toList
  let lkSynBar : LkSyntax := .atom .none "bar".toUTF8.toList
  let lkMdA1 := LkExpr.mdata [(lkN1, .ofSyntax lkSynA1)] lkEb
  let lkMdA2 := LkExpr.mdata [(lkN1, .ofSyntax lkSynA2)] lkEb
  let lkMdBar := LkExpr.mdata [(lkN1, .ofSyntax lkSynBar)] lkEb
  assertEqIO (lkMdA1.eqWith false lkMdA2) (Lean.Expr.eqv mdA1 mdA2) "Spec Syntax eqv diff Info"
  assertEqIO (lkMdA1.eqWith true lkMdA2) (Lean.Expr.equal mdA1 mdA2) "Spec Syntax equal diff Info"
  assertEqIO (lkMdA1.eqWith false lkMdBar) (Lean.Expr.eqv mdA1 mdBar) "Spec Syntax eqv diff atom"
  assertEqIO (lkMdA1.eqWith true lkMdBar) (Lean.Expr.equal mdA1 mdBar) "Spec Syntax equal diff atom"

  -- P1-4 succ (imax u (succ v)) normalization in upstream Lean 4.37.0
  let lu := Lean.Level.param (.str .anonymous "u")
  let lv := Lean.Level.param (.str .anonymous "v")
  let lSuccIMax := Lean.Level.succ (Lean.Level.imax lu (Lean.Level.succ lv))
  let lSuccMax := Lean.Level.succ (Lean.Level.max lu (Lean.Level.succ lv))
  let lPushed := Lean.Level.max (Lean.Level.succ lu) (Lean.Level.succ (Lean.Level.succ lv))
  assertEqIO lSuccIMax.normalize lSuccMax "Lean 4.37.0 normalize(succ(imax u (succ v)))"
  assertEqIO (Lean.Level.isEquiv lSuccIMax lPushed) false "Lean 4.37.0 isEquiv(succ imax, pushed)"

/-! ## 4. Closed Stackalloc-Free C0 Test Suite (`lk2bTestMod`, 5 Drivers, `0` Leaks) -/

c0_decl! (wf := true) lk2bDrvNameLevel "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"

extern u64 bi_pool_init(BiPool *pool, u64 *buf, u64 total_words, u64 scratch_words);
extern void lk_rt_init(LkRuntime *rt);
extern u64 lk_rt_add_region(LkRuntime *rt, u64 base, u64 len);
extern void lk_rt_destroy(LkRuntime *rt);
extern u64 lk_box(u64 n);
extern void lk_set_non_heap_header(u64 o, u32 sz, u32 tag, u32 other);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_ctor_get(u64 o, u32 i);
extern void lk_ctor_set(u64 o, u32 i, u64 v);
extern void lk_ctor_set_uint64(u64 o, u32 off, u64 v);
extern u64 lk_mk_string_from_bytes(LkRuntime *rt, u8 *src, u64 byte_len);
extern u64 lk_nat_from_u64(LkRuntime *rt, u64 n);
extern u64 lk_nat_add(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_shl(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_name_anon(void);
extern u64 lk_name_hash(u64 n);
extern u64 lk_name_mk_str(LkRuntime *rt, u64 pre, u64 s);
extern u64 lk_name_mk_num(LkRuntime *rt, u64 pre, u64 num);
extern u32 lk_name_eq(BiPool *pool, u64 a, u64 b);
extern u32 lk_name_quick_lt(BiPool *pool, u64 a, u64 b);
extern u32 lk_name_cmp(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_list_nil(void);
extern u64 lk_list_cons(LkRuntime *rt, u64 hd, u64 tl);
extern u64 lk_level_zero(void);
extern u64 lk_level_data(u64 u);
extern u64 lk_level_hash(u64 u);
extern u64 lk_level_depth(u64 u);
extern u32 lk_level_has_mvar(u64 u);
extern u32 lk_level_has_param(u64 u);
extern u64 lk_level_mk_succ(LkRuntime *rt, u64 u);
extern u64 lk_level_mk_max_raw(LkRuntime *rt, u64 u, u64 v);
extern u64 lk_level_mk_imax_raw(LkRuntime *rt, u64 u, u64 v);
extern u64 lk_level_mk_param(LkRuntime *rt, u64 name);
extern u64 lk_level_mk_mvar(LkRuntime *rt, u64 name);
extern u64 lk_level_mk_max(LkRuntime *rt, BiPool *pool, u64 u, u64 v);
extern u64 lk_level_mk_imax(LkRuntime *rt, BiPool *pool, u64 u, u64 v);
extern u64 lk_level_normalize(LkRuntime *rt, BiPool *pool, u64 u);
extern u32 lk_level_is_geq(LkRuntime *rt, BiPool *pool, u64 u, u64 v);
extern u32 lk_level_is_equivalent(LkRuntime *rt, BiPool *pool, u64 u, u64 v);
extern u64 lk_level_instantiate(LkRuntime *rt, BiPool *pool, u64 u, u64 ps, u64 vs);

u64 lk2b_test_name(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  BiPool *pool = (BiPool *)(arena + 1664ULL);
  u64 *pbuf = (u64 *)(arena + 1728ULL);
  u8 *sbuf = (u8 *)(arena + 1632ULL);
  lk_rt_init(rt);
  if (bi_pool_init(pool, pbuf, 384ULL, 128ULL) != 1ULL) {
    return 1ULL;
  }
  if (lk_rt_add_region(rt, arena + 6144ULL, arena_len - 6144ULL) == 0ULL) {
    return 2ULL;
  }
  sbuf[0ULL] = (u8)78u;
  sbuf[1ULL] = (u8)97u;
  sbuf[2ULL] = (u8)116u;
  u64 n0 = lk_name_anon();
  if (n0 != 1ULL || lk_name_hash(n0) != 1723ULL) {
    return 3ULL;
  }
  u64 sNat = lk_mk_string_from_bytes(rt, sbuf, 3ULL);
  u64 n1 = lk_name_mk_str(rt, n0, sNat);
  if (n1 == 0ULL || lk_name_hash(n1) != 11442535297760353691ULL) {
    return 4ULL;
  }
  lk_inc(n1);
  u64 n2 = lk_name_mk_num(rt, n1, lk_box(42ULL));
  if (n2 == 0ULL || lk_name_hash(n2) != 10030751066072955138ULL) {
    return 5ULL;
  }
  u64 one = lk_nat_from_u64(rt, 1ULL);
  u64 sh70 = lk_nat_from_u64(rt, 70ULL);
  u64 p70 = lk_nat_shl(rt, pool, one, sh70);
  u64 seven = lk_nat_from_u64(rt, 7ULL);
  u64 bigN = lk_nat_add(rt, pool, p70, seven);
  (void)lk_dec(rt, p70);
  lk_inc(n1);
  u64 n3 = lk_name_mk_num(rt, n1, bigN);
  if (n3 == 0ULL || lk_name_hash(n3) != 13378428681915432665ULL) {
    return 6ULL;
  }
  u64 sNat2 = lk_mk_string_from_bytes(rt, sbuf, 3ULL);
  u64 n1b = lk_name_mk_str(rt, n0, sNat2);
  if (lk_name_eq(pool, n1, n1b) != 1u || lk_name_eq(pool, n1, n2) != 0u ||
      lk_name_eq(pool, n2, n3) != 0u) {
    return 7ULL;
  }
  if (lk_name_cmp(rt, pool, n0, n1) != 0u || lk_name_cmp(rt, pool, n1, n1b) != 1u ||
      lk_name_cmp(rt, pool, n2, n3) != 0u || lk_name_cmp(rt, pool, n3, n2) != 2u) {
    return 8ULL;
  }
  if (lk_name_quick_lt(pool, n2, n1) != 1u || lk_name_quick_lt(pool, n1, n2) != 0u) {
    return 9ULL;
  }
  u64 pName = arena + 4864ULL;
  lk_set_non_heap_header(pName, 32u, LK_NAME_TAG_NUM, 2u);
  lk_ctor_set(pName, 0u, n0);
  lk_ctor_set(pName, 1u, lk_box(42ULL));
  lk_ctor_set_uint64(pName, 16u, lk_name_hash(n2));
  lk_inc(pName);
  if (lk_dec(rt, pName) != 0u) {
    return 10ULL;
  }
  (void)lk_dec(rt, n1b);
  (void)lk_dec(rt, n3);
  (void)lk_dec(rt, n2);
  (void)lk_dec(rt, n1);
  if (rt->live_objs != 0ULL) {
    return 11ULL;
  }
  lk_rt_destroy(rt);
  return 0ULL;
}

u64 lk2b_test_level(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  BiPool *pool = (BiPool *)(arena + 1664ULL);
  u64 *pbuf = (u64 *)(arena + 1728ULL);
  u8 *sbuf = (u8 *)(arena + 1632ULL);
  lk_rt_init(rt);
  if (bi_pool_init(pool, pbuf, 384ULL, 128ULL) != 1ULL) {
    return 101ULL;
  }
  if (lk_rt_add_region(rt, arena + 6144ULL, arena_len - 6144ULL) == 0ULL) {
    return 102ULL;
  }
  sbuf[0ULL] = (u8)78u;
  sbuf[1ULL] = (u8)97u;
  sbuf[2ULL] = (u8)116u;
  u64 sNat = lk_mk_string_from_bytes(rt, sbuf, 3ULL);
  u64 nNat = lk_name_mk_str(rt, lk_name_anon(), sNat);
  u64 l0 = lk_level_zero();
  u64 l1 = lk_level_mk_succ(rt, l0);
  lk_inc(nNat);
  u64 lp = lk_level_mk_param(rt, nNat);
  lk_inc(nNat);
  u64 lm = lk_level_mk_mvar(rt, nNat);
  lk_inc(l1);
  lk_inc(lp);
  u64 lmx = lk_level_mk_max_raw(rt, l1, lp);
  lk_inc(lp);
  lk_inc(lm);
  u64 limx = lk_level_mk_imax_raw(rt, lp, lm);
  if (lk_level_data(l0) != 2221ULL ||
      lk_level_data(l1) != 1101033050548ULL ||
      lk_level_data(lp) != 11124982611ULL ||
      lk_level_data(lm) != 4891470192ULL ||
      lk_level_data(lmx) != 2209009596502ULL ||
      lk_level_data(limx) != 1113488354136ULL) {
    return 103ULL;
  }
  if (lk_level_depth(lmx) != 2ULL || lk_level_has_param(lmx) != 1u ||
      lk_level_has_mvar(lmx) != 0u || lk_level_has_mvar(limx) != 1u) {
    return 104ULL;
  }
  u64 im0 = lk_level_mk_imax(rt, pool, lp, l0);
  if (im0 != l0) {
    return 105ULL;
  }
  u64 im1 = lk_level_mk_imax(rt, pool, lp, l1);
  u64 mx1 = lk_level_mk_max(rt, pool, l1, lp);
  if (lk_level_is_equivalent(rt, pool, im1, mx1) != 1u ||
      lk_level_is_geq(rt, pool, mx1, lp) != 1u ||
      lk_level_is_geq(rt, pool, mx1, l1) != 1u ||
      lk_level_is_geq(rt, pool, l1, mx1) != 0u) {
    return 106ULL;
  }
  u64 nrm = lk_level_normalize(rt, pool, im1);
  if (lk_level_is_equivalent(rt, pool, nrm, mx1) != 1u) {
    return 107ULL;
  }
  lk_inc(nNat);
  u64 ps = lk_list_cons(rt, nNat, lk_list_nil());
  lk_inc(l1);
  u64 l2 = lk_level_mk_succ(rt, l1);
  lk_inc(l2);
  u64 vs = lk_list_cons(rt, l2, lk_list_nil());
  u64 inst0 = lk_level_instantiate(rt, pool, l1, ps, vs);
  if (inst0 != l1) {
    return 108ULL;
  }
  u64 inst1 = lk_level_instantiate(rt, pool, mx1, ps, vs);
  if (lk_level_is_equivalent(rt, pool, inst1, l2) != 1u) {
    return 109ULL;
  }
  (void)lk_dec(rt, inst1);
  (void)lk_dec(rt, inst0);
  (void)lk_dec(rt, vs);
  (void)lk_dec(rt, l2);
  (void)lk_dec(rt, ps);
  (void)lk_dec(rt, nrm);
  (void)lk_dec(rt, mx1);
  (void)lk_dec(rt, im1);
  (void)lk_dec(rt, limx);
  (void)lk_dec(rt, lmx);
  (void)lk_dec(rt, lm);
  (void)lk_dec(rt, lp);
  (void)lk_dec(rt, l1);
  (void)lk_dec(rt, nNat);
  if (rt->live_objs != 0ULL) {
    return 110ULL;
  }
  lk_rt_destroy(rt);
  return 0ULL;
}
"

c0_decl! (wf := true) lk2bDrvExpr "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"
#include \"lk_replace.h\"

extern u64 bi_pool_init(BiPool *pool, u64 *buf, u64 total_words, u64 scratch_words);
extern void lk_rt_init(LkRuntime *rt);
extern u64 lk_rt_add_region(LkRuntime *rt, u64 base, u64 len);
extern void lk_rt_destroy(LkRuntime *rt);
extern u64 lk_box(u64 n);
extern u32 lk_obj_tag(u64 o);
extern void lk_set_non_heap_header(u64 o, u32 sz, u32 tag, u32 other);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern void lk_ctor_set(u64 o, u32 i, u64 v);
extern void lk_ctor_set_uint64(u64 o, u32 off, u64 v);
extern u64 lk_expr_data(u64 o);
extern u64 lk_mk_string_from_bytes(LkRuntime *rt, u8 *src, u64 byte_len);
extern u64 lk_alloc_mpz_u64(LkRuntime *rt, u64 val);
extern u64 lk_nat_from_u64(LkRuntime *rt, u64 n);
extern u64 lk_nat_shl(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_name_anon(void);
extern u64 lk_name_mk_str(LkRuntime *rt, u64 pre, u64 s);
extern u64 lk_name_mk_num(LkRuntime *rt, u64 pre, u64 num);
extern u64 lk_list_nil(void);
extern u64 lk_list_cons(LkRuntime *rt, u64 hd, u64 tl);
extern u64 lk_level_zero(void);
extern u64 lk_level_mk_succ(LkRuntime *rt, u64 u);
extern u64 lk_level_mk_param(LkRuntime *rt, u64 name);
extern u32 lk_expr_approx_depth(u64 e);
extern u32 lk_expr_has_fvar(u64 e);
extern u32 lk_expr_has_expr_mvar(u64 e);
extern u32 lk_expr_has_level_param(u64 e);
extern u64 lk_expr_loose_bvar_range(u64 e);
extern u32 lk_expr_has_loose_bvars(u64 e);
extern u32 lk_expr_binder_info(u64 e);
extern u32 lk_expr_let_nondep(u64 e);
extern u64 lk_lit_mk_nat(LkRuntime *rt, u64 n);
extern u64 lk_lit_mk_str(LkRuntime *rt, u64 s);
extern u64 lk_expr_mk_bvar(LkRuntime *rt, u64 idx);
extern u64 lk_expr_mk_fvar(LkRuntime *rt, u64 id);
extern u64 lk_expr_mk_mvar(LkRuntime *rt, u64 id);
extern u64 lk_expr_mk_sort(LkRuntime *rt, u64 u);
extern u64 lk_expr_mk_const(LkRuntime *rt, u64 name, u64 us);
extern u64 lk_expr_mk_app(LkRuntime *rt, u64 fn, u64 arg);
extern u64 lk_expr_mk_lam(LkRuntime *rt, u64 name, u64 ty, u64 body, u32 bi);
extern u64 lk_expr_mk_forall(LkRuntime *rt, u64 name, u64 ty, u64 body, u32 bi);
extern u64 lk_expr_mk_let(LkRuntime *rt, u64 name, u64 ty, u64 val, u64 body, u32 nondep);
extern u64 lk_expr_mk_lit(LkRuntime *rt, u64 lit);
extern u64 lk_expr_mk_mdata(LkRuntime *rt, u64 md, u64 e);
extern u64 lk_expr_mk_proj(LkRuntime *rt, u64 sname, u64 idx, u64 e);
extern u32 lk_expr_eqv(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u32 lk_expr_equal(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_expr_lift_loose_bvars(LkRuntime *rt, u64 e, u64 s, u64 d);
extern u64 lk_expr_lower_loose_bvars(LkRuntime *rt, u64 e, u64 s, u64 d);
extern u64 lk_expr_instantiate1(LkRuntime *rt, u64 e, u64 v);
extern u64 lk_expr_instantiate(LkRuntime *rt, u64 e, u64 n, u64 *subst);
extern u64 lk_expr_instantiate_rev(LkRuntime *rt, u64 e, u64 n, u64 *subst);
extern u64 lk_expr_instantiate_lparams(LkRuntime *rt, BiPool *pool, u64 e, u64 ps, u64 vs);
extern u64 lk_expr_abstract(LkRuntime *rt, BiPool *pool, u64 e, u64 n, u64 *subst);
extern u64 lk_expr_abstract1(LkRuntime *rt, BiPool *pool, u64 e, u64 fv);

u64 lk2b_test_expr_all12(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  BiPool *pool = (BiPool *)(arena + 1664ULL);
  u64 *pbuf = (u64 *)(arena + 1728ULL);
  u8 *sbuf = (u8 *)(arena + 1632ULL);
  lk_rt_init(rt);
  if (bi_pool_init(pool, pbuf, 384ULL, 128ULL) != 1ULL) {
    return 201ULL;
  }
  if (lk_rt_add_region(rt, arena + 6144ULL, arena_len - 6144ULL) == 0ULL) {
    return 202ULL;
  }
  sbuf[0ULL] = (u8)78u;
  sbuf[1ULL] = (u8)97u;
  sbuf[2ULL] = (u8)116u;
  u64 sNat = lk_mk_string_from_bytes(rt, sbuf, 3ULL);
  u64 nNat = lk_name_mk_str(rt, lk_name_anon(), sNat);
  u64 l1 = lk_level_mk_succ(rt, lk_level_zero());
  lk_inc(nNat);
  u64 lp = lk_level_mk_param(rt, nNat);
  lk_inc(l1);
  lk_inc(lp);
  u64 us = lk_list_cons(rt, l1, lk_list_cons(rt, lp, lk_list_nil()));

  u64 eb = lk_expr_mk_bvar(rt, lk_box(3ULL));
  lk_inc(nNat);
  u64 ef = lk_expr_mk_fvar(rt, nNat);
  lk_inc(nNat);
  u64 em = lk_expr_mk_mvar(rt, nNat);
  lk_inc(l1);
  u64 es = lk_expr_mk_sort(rt, l1);
  lk_inc(nNat);
  u64 ec = lk_expr_mk_const(rt, nNat, us);
  lk_inc(ec);
  lk_inc(eb);
  u64 ea = lk_expr_mk_app(rt, ec, eb);
  lk_inc(nNat);
  lk_inc(es);
  lk_inc(ea);
  u64 elam = lk_expr_mk_lam(rt, nNat, es, ea, LK_BI_IMPLICIT);
  lk_inc(nNat);
  lk_inc(es);
  lk_inc(ea);
  u64 efor = lk_expr_mk_forall(rt, nNat, es, ea, LK_BI_INST_IMPLICIT);
  lk_inc(nNat);
  lk_inc(es);
  lk_inc(eb);
  lk_inc(ea);
  u64 eletT = lk_expr_mk_let(rt, nNat, es, eb, ea, 1u);
  lk_inc(nNat);
  lk_inc(es);
  lk_inc(eb);
  lk_inc(ea);
  u64 eletF = lk_expr_mk_let(rt, nNat, es, eb, ea, 0u);
  u64 elitN = lk_expr_mk_lit(rt, lk_lit_mk_nat(rt, lk_box(42ULL)));
  sbuf[0ULL] = (u8)104u;
  sbuf[1ULL] = (u8)101u;
  sbuf[2ULL] = (u8)108u;
  sbuf[3ULL] = (u8)108u;
  sbuf[4ULL] = (u8)111u;
  u64 elitS = lk_expr_mk_lit(rt, lk_lit_mk_str(rt, lk_mk_string_from_bytes(rt, sbuf, 5ULL)));
  lk_inc(eb);
  u64 emd = lk_expr_mk_mdata(rt, lk_list_nil(), eb);
  lk_inc(nNat);
  lk_inc(eb);
  u64 eprj = lk_expr_mk_proj(rt, nNat, lk_box(2ULL), eb);

  if (lk_obj_tag(eb) != 0u || lk_obj_tag(ef) != 1u || lk_obj_tag(em) != 2u ||
      lk_obj_tag(es) != 3u || lk_obj_tag(ec) != 4u || lk_obj_tag(ea) != 5u ||
      lk_obj_tag(elam) != 6u || lk_obj_tag(efor) != 7u || lk_obj_tag(eletT) != 8u ||
      lk_obj_tag(elitN) != 9u || lk_obj_tag(emd) != 10u || lk_obj_tag(eprj) != 11u) {
    return 203ULL;
  }
  if (lk_expr_data(eb) != 70369649708846ULL ||
      lk_expr_data(ef) != 1101970144000ULL ||
      lk_expr_data(em) != 2201665636172ULL ||
      lk_expr_data(es) != 3931117990ULL ||
      lk_expr_data(ec) != 8799172515314ULL ||
      lk_expr_data(ea) != 79171506025253ULL ||
      lk_expr_data(elam) != 61584763277585ULL ||
      lk_expr_data(efor) != 61583555318033ULL ||
      lk_expr_data(eletT) != 79174524365095ULL ||
      lk_expr_data(eletF) != 79174524352295ULL ||
      lk_expr_data(elitN) != 3764645514ULL ||
      lk_expr_data(elitS) != 1570600290ULL ||
      lk_expr_data(emd) != 70375747829968ULL ||
      lk_expr_data(eprj) != 70377124532814ULL) {
    return 204ULL;
  }
  if (lk_expr_binder_info(elam) != LK_BI_IMPLICIT ||
      lk_expr_binder_info(efor) != LK_BI_INST_IMPLICIT ||
      lk_expr_binder_info(ea) != 0u ||
      lk_expr_let_nondep(eletT) != 1u || lk_expr_let_nondep(eletF) != 0u ||
      lk_expr_loose_bvar_range(elam) != 3ULL ||
      lk_expr_approx_depth(elam) != 2u ||
      lk_expr_has_level_param(elam) != 1u ||
      lk_expr_has_fvar(ef) != 1u || lk_expr_has_expr_mvar(em) != 1u) {
    return 205ULL;
  }
  u64 bigN = lk_nat_shl(rt, pool, lk_nat_from_u64(rt, 1ULL), lk_nat_from_u64(rt, 80ULL));
  u64 elitBig = lk_expr_mk_lit(rt, lk_lit_mk_nat(rt, bigN));
  if (elitBig == 0ULL || lk_obj_tag(elitBig) != 9u) {
    return 206ULL;
  }
  (void)lk_dec(rt, elitBig);
  (void)lk_dec(rt, eprj);
  (void)lk_dec(rt, emd);
  (void)lk_dec(rt, elitS);
  (void)lk_dec(rt, elitN);
  (void)lk_dec(rt, eletF);
  (void)lk_dec(rt, eletT);
  (void)lk_dec(rt, efor);
  (void)lk_dec(rt, elam);
  (void)lk_dec(rt, ea);
  (void)lk_dec(rt, ec);
  (void)lk_dec(rt, es);
  (void)lk_dec(rt, em);
  (void)lk_dec(rt, ef);
  (void)lk_dec(rt, eb);
  (void)lk_dec(rt, lp);
  (void)lk_dec(rt, l1);
  (void)lk_dec(rt, nNat);
  if (rt->live_objs != 0ULL) {
    return 207ULL;
  }
  lk_rt_destroy(rt);
  return 0ULL;
}

u64 lk2b_test_expr_eq_dag(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  BiPool *pool = (BiPool *)(arena + 1664ULL);
  u64 *pbuf = (u64 *)(arena + 1728ULL);
  lk_rt_init(rt);
  if (bi_pool_init(pool, pbuf, 384ULL, 128ULL) != 1ULL) {
    return 301ULL;
  }
  if (lk_rt_add_region(rt, arena + 6144ULL, arena_len - 6144ULL) == 0ULL) {
    return 302ULL;
  }
  u64 nA = lk_name_mk_num(rt, lk_name_anon(), lk_box(1ULL));
  u64 nB = lk_name_mk_num(rt, lk_name_anon(), lk_box(2ULL));
  u64 ty = lk_expr_mk_sort(rt, lk_level_zero());
  u64 b0 = lk_expr_mk_bvar(rt, lk_box(0ULL));
  lk_inc(nA);
  lk_inc(ty);
  lk_inc(b0);
  u64 lam1 = lk_expr_mk_lam(rt, nA, ty, b0, LK_BI_DEFAULT);
  lk_inc(nB);
  lk_inc(ty);
  lk_inc(b0);
  u64 lam2 = lk_expr_mk_lam(rt, nB, ty, b0, LK_BI_IMPLICIT);
  if (lk_expr_eqv(rt, pool, lam1, lam2) != 1u ||
      lk_expr_equal(rt, pool, lam1, lam2) != 0u ||
      lk_expr_equal(rt, pool, lam1, lam1) != 1u) {
    return 303ULL;
  }
  u64 dA = lk_expr_mk_bvar(rt, lk_box(0ULL));
  u64 dB = lk_expr_mk_bvar(rt, lk_box(0ULL));
  u64 depth = 0ULL;
  while (depth < 18ULL) {
    lk_inc(dA);
    dA = lk_expr_mk_app(rt, dA, dA);
    lk_inc(dB);
    dB = lk_expr_mk_app(rt, dB, dB);
    depth = depth + 1ULL;
  }
  if (lk_expr_eqv(rt, pool, dA, dB) != 1u || lk_expr_equal(rt, pool, dA, dB) != 1u) {
    return 304ULL;
  }
  (void)lk_dec(rt, dB);
  (void)lk_dec(rt, dA);
  (void)lk_dec(rt, lam2);
  (void)lk_dec(rt, lam1);
  (void)lk_dec(rt, b0);
  (void)lk_dec(rt, ty);
  (void)lk_dec(rt, nB);
  (void)lk_dec(rt, nA);
  if (rt->live_objs != 0ULL) {
    return 305ULL;
  }
  lk_rt_destroy(rt);
  return 0ULL;
}

u64 lk2b_test_replace_inst_abs(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  BiPool *pool = (BiPool *)(arena + 1664ULL);
  u64 *pbuf = (u64 *)(arena + 1728ULL);
  u64 *sarr = (u64 *)(arena + 4928ULL);
  lk_rt_init(rt);
  if (bi_pool_init(pool, pbuf, 384ULL, 128ULL) != 1ULL) {
    return 401ULL;
  }
  if (lk_rt_add_region(rt, arena + 6144ULL, arena_len - 6144ULL) == 0ULL) {
    return 402ULL;
  }
  u64 nX = lk_name_mk_num(rt, lk_name_anon(), lk_box(10ULL));
  u64 nY = lk_name_mk_num(rt, lk_name_anon(), lk_box(20ULL));
  lk_inc(nX);
  u64 fx = lk_expr_mk_fvar(rt, nX);
  lk_inc(nY);
  u64 fy = lk_expr_mk_fvar(rt, nY);
  u64 b0 = lk_expr_mk_bvar(rt, lk_box(0ULL));
  u64 b1 = lk_expr_mk_bvar(rt, lk_box(1ULL));
  lk_inc(b1);
  lk_inc(b0);
  u64 app10 = lk_expr_mk_app(rt, b1, b0);
  sarr[0ULL] = fx;
  sarr[1ULL] = fy;
  u64 instFwd = lk_expr_instantiate(rt, app10, 2ULL, sarr);
  u64 instRev = lk_expr_instantiate_rev(rt, app10, 2ULL, sarr);
  lk_inc(fy);
  lk_inc(fx);
  u64 expFwd = lk_expr_mk_app(rt, fy, fx);
  lk_inc(fx);
  lk_inc(fy);
  u64 expRev = lk_expr_mk_app(rt, fx, fy);
  if (lk_expr_equal(rt, pool, instFwd, expFwd) != 1u ||
      lk_expr_equal(rt, pool, instRev, expRev) != 1u) {
    return 403ULL;
  }
  u64 absBack = lk_expr_abstract(rt, pool, instRev, 2ULL, sarr);
  if (lk_expr_equal(rt, pool, absBack, app10) != 1u) {
    return 404ULL;
  }
  u64 lifted = lk_expr_lift_loose_bvars(rt, app10, 0ULL, 3ULL);
  u64 lowered = lk_expr_lower_loose_bvars(rt, lifted, 3ULL, 3ULL);
  if (lk_expr_loose_bvar_range(lifted) != 5ULL ||
      lk_expr_equal(rt, pool, lowered, app10) != 1u) {
    return 405ULL;
  }
  u64 closed = lk_expr_mk_sort(rt, lk_level_zero());
  u64 scLift = lk_expr_lift_loose_bvars(rt, closed, 0ULL, 5ULL);
  u64 scInst = lk_expr_instantiate1(rt, closed, fx);
  u64 scAbs = lk_expr_abstract1(rt, pool, closed, fx);
  if (scLift != closed || scInst != closed || scAbs != closed) {
    return 406ULL;
  }
  (void)lk_dec(rt, scAbs);
  (void)lk_dec(rt, scInst);
  (void)lk_dec(rt, scLift);
  u64 dag = lk_expr_mk_bvar(rt, lk_box(0ULL));
  u64 k = 0ULL;
  while (k < 20ULL) {
    lk_inc(dag);
    dag = lk_expr_mk_app(rt, dag, dag);
    k = k + 1ULL;
  }
  u64 dagInst = lk_expr_instantiate1(rt, dag, fx);
  u64 dagAbs = lk_expr_abstract1(rt, pool, dagInst, fx);
  if (lk_expr_has_loose_bvars(dagInst) != 0u ||
      lk_expr_equal(rt, pool, dagAbs, dag) != 1u) {
    return 407ULL;
  }
  lk_inc(nX);
  u64 lp = lk_level_mk_param(rt, nX);
  u64 sParam = lk_expr_mk_sort(rt, lp);
  lk_inc(nX);
  u64 ps = lk_list_cons(rt, nX, lk_list_nil());
  u64 l1 = lk_level_mk_succ(rt, lk_level_zero());
  lk_inc(l1);
  u64 vs = lk_list_cons(rt, l1, lk_list_nil());
  u64 scLp = lk_expr_instantiate_lparams(rt, pool, closed, ps, vs);
  u64 instLp = lk_expr_instantiate_lparams(rt, pool, sParam, ps, vs);
  lk_inc(l1);
  u64 expS1 = lk_expr_mk_sort(rt, l1);
  if (scLp != closed || lk_expr_equal(rt, pool, instLp, expS1) != 1u) {
    return 408ULL;
  }
  u64 pClosed = arena + 5024ULL;
  lk_set_non_heap_header(pClosed, 24u, LK_EXPR_SORT, 1u);
  lk_ctor_set(pClosed, 0u, lk_level_zero());
  lk_ctor_set_uint64(pClosed, 8u, lk_expr_data(closed));
  u64 pInst = lk_expr_instantiate1(rt, pClosed, fx);
  if (pInst != pClosed || lk_dec(rt, pInst) != 0u) {
    return 409ULL;
  }
  (void)lk_dec(rt, expS1);
  (void)lk_dec(rt, instLp);
  (void)lk_dec(rt, scLp);
  (void)lk_dec(rt, vs);
  (void)lk_dec(rt, l1);
  (void)lk_dec(rt, ps);
  (void)lk_dec(rt, sParam);
  (void)lk_dec(rt, dagAbs);
  (void)lk_dec(rt, dagInst);
  (void)lk_dec(rt, dag);
  (void)lk_dec(rt, closed);
  (void)lk_dec(rt, lowered);
  (void)lk_dec(rt, lifted);
  (void)lk_dec(rt, absBack);
  (void)lk_dec(rt, expRev);
  (void)lk_dec(rt, expFwd);
  (void)lk_dec(rt, instRev);
  (void)lk_dec(rt, instFwd);
  (void)lk_dec(rt, app10);
  (void)lk_dec(rt, b1);
  (void)lk_dec(rt, b0);
  (void)lk_dec(rt, fy);
  (void)lk_dec(rt, fx);
  (void)lk_dec(rt, nY);
  (void)lk_dec(rt, nX);
  if (rt->live_objs != 0ULL) {
    return 410ULL;
  }
  lk_rt_destroy(rt);
  return 0ULL;
}
"

c0_decl! (wf := true) lk2bDrvR100 "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"
#include \"lk_expr_eq.h\"
#include \"lk_replace.h\"

extern u64 bi_pool_init(BiPool *pool, u64 *buf, u64 total_words, u64 scratch_words);
extern void lk_rt_init(LkRuntime *rt);
extern u64 lk_rt_add_region(LkRuntime *rt, u64 base, u64 len);
extern void lk_rt_destroy(LkRuntime *rt);
extern u64 lk_box(u64 n);
extern void lk_set_non_heap_header(u64 o, u32 sz, u32 tag, u32 other);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_alloc_ctor(LkRuntime *rt, u32 tag, u32 num_objs, u32 scalar_sz);
extern void lk_ctor_set(u64 o, u32 i, u64 v);
extern void lk_ctor_set_uint8(u64 o, u32 off, u32 v);
extern void lk_ctor_set_uint64(u64 o, u32 off, u64 v);
extern u64 lk_alloc_array(LkRuntime *rt, u64 sz, u64 cap);
extern void lk_array_set(u64 o, u64 i, u64 v);
extern u64 lk_expr_data(u64 o);
extern u64 lk_mk_string_from_bytes(LkRuntime *rt, u8 *src, u64 byte_len);
extern u64 lk_alloc_mpz_u64(LkRuntime *rt, u64 val);
extern u64 lk_name_anon(void);
extern u64 lk_name_mk_str(LkRuntime *rt, u64 pre, u64 s);
extern u64 lk_name_mk_num(LkRuntime *rt, u64 pre, u64 num);
extern u32 lk_name_cmp(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_list_nil(void);
extern u64 lk_list_cons(LkRuntime *rt, u64 hd, u64 tl);
extern u64 lk_level_mk_data(u64 h, u64 depth, u32 has_mvar, u32 has_param);
extern u64 lk_level_zero(void);
extern u64 lk_level_mk_succ(LkRuntime *rt, u64 u);
extern u64 lk_level_mk_max_raw(LkRuntime *rt, u64 u, u64 v);
extern u64 lk_level_mk_imax_raw(LkRuntime *rt, u64 u, u64 v);
extern u64 lk_level_mk_param(LkRuntime *rt, u64 name);
extern u32 lk_level_is_never_zero(LkRuntime *rt, u64 u);
extern u32 lk_level_is_always_zero(LkRuntime *rt, u64 u);
extern u32 lk_level_eq(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_level_normalize(LkRuntime *rt, BiPool *pool, u64 u);
extern u32 lk_level_is_equivalent(LkRuntime *rt, BiPool *pool, u64 u, u64 v);
extern u64 lk_level_instantiate(LkRuntime *rt, BiPool *pool, u64 u, u64 ps, u64 vs);
extern u64 lk_expr_mk_data(u32 h, u64 bvr, u32 approx_depth, u32 flags);
extern u64 lk_expr_mk_bvar(LkRuntime *rt, u64 idx);
extern u64 lk_expr_mk_fvar(LkRuntime *rt, u64 id);
extern u64 lk_expr_mk_sort(LkRuntime *rt, u64 u);
extern u64 lk_expr_mk_app(LkRuntime *rt, u64 fn, u64 arg);
extern u64 lk_expr_mk_lam(LkRuntime *rt, u64 name, u64 ty, u64 body, u32 bi);
extern u64 lk_expr_mk_mdata(LkRuntime *rt, u64 md, u64 e);
extern u32 lk_int_eq(u64 a, u64 b);
extern u32 lk_syntax_eq(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u32 lk_expr_eqv(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u32 lk_expr_equal(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u32 lk_is_likely_unshared(u64 e);
extern u64 lk_expr_lift_loose_bvars(LkRuntime *rt, u64 e, u64 s, u64 d);
extern u64 lk_expr_instantiate(LkRuntime *rt, u64 e, u64 n, u64 *subst);
extern u64 lk_expr_abstract1(LkRuntime *rt, BiPool *pool, u64 e, u64 fv);

u64 lk2b_mk_kv_mdata_syn(LkRuntime *rt, u64 key, u64 syn, u64 body) {
  u64 dv = lk_alloc_ctor(rt, LK_DV_SYNTAX, 1u, 0u);
  lk_ctor_set(dv, 0u, syn);
  u64 pr = lk_alloc_ctor(rt, 0u, 2u, 0u);
  lk_inc(key);
  lk_ctor_set(pr, 0u, key);
  lk_ctor_set(pr, 1u, dv);
  u64 md = lk_list_cons(rt, pr, lk_list_nil());
  lk_inc(body);
  return lk_expr_mk_mdata(rt, md, body);
}

u64 lk2b_test_r100_syntax_oom(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  u8 *sbuf = (u8 *)(arena + 1632ULL);
  BiPool *pool = (BiPool *)(arena + 1664ULL);
  u64 *pbuf = (u64 *)(arena + 1728ULL);
  LkRuntime *rt_oom = (LkRuntime *)(arena + 4800ULL);
  lk_rt_init(rt);
  lk_rt_init(rt_oom);
  if (bi_pool_init(pool, pbuf, 384ULL, 128ULL) != 1ULL) {
    return 601ULL;
  }
  if (lk_rt_add_region(rt, arena + 8192ULL, arena_len - 8192ULL) == 0ULL) {
    return 602ULL;
  }
  sbuf[0ULL] = (u8)102u;
  sbuf[1ULL] = (u8)111u;
  sbuf[2ULL] = (u8)111u;
  u64 sFoo1 = lk_mk_string_from_bytes(rt, sbuf, 3ULL);
  u64 sFoo2 = lk_mk_string_from_bytes(rt, sbuf, 3ULL);
  u64 sFoo3 = lk_mk_string_from_bytes(rt, sbuf, 3ULL);
  sbuf[0ULL] = (u8)98u;
  sbuf[1ULL] = (u8)97u;
  sbuf[2ULL] = (u8)114u;
  u64 sBar = lk_mk_string_from_bytes(rt, sbuf, 3ULL);
  sbuf[0ULL] = (u8)120u;
  sbuf[1ULL] = (u8)120u;
  sbuf[2ULL] = (u8)102u;
  sbuf[3ULL] = (u8)111u;
  sbuf[4ULL] = (u8)111u;
  sbuf[5ULL] = (u8)121u;
  sbuf[6ULL] = (u8)121u;
  u64 sWrap = lk_mk_string_from_bytes(rt, sbuf, 7ULL);

  u64 nK = lk_name_mk_num(rt, lk_name_anon(), lk_box(9ULL));
  u64 b0 = lk_expr_mk_bvar(rt, lk_box(0ULL));
  u64 b5 = lk_expr_mk_bvar(rt, lk_box(5ULL));
  u64 infoNone = lk_box(2ULL);
  u64 infoSyn = lk_alloc_ctor(rt, 1u, 2u, 1u);
  lk_ctor_set(infoSyn, 0u, lk_box(0ULL));
  lk_ctor_set(infoSyn, 1u, lk_box(3ULL));
  lk_ctor_set_uint8(infoSyn, 16u, 0u);

  u64 at1 = lk_alloc_ctor(rt, LK_SYNTAX_ATOM, 2u, 0u);
  lk_ctor_set(at1, 0u, infoNone);
  lk_ctor_set(at1, 1u, sFoo1);
  u64 at2 = lk_alloc_ctor(rt, LK_SYNTAX_ATOM, 2u, 0u);
  lk_ctor_set(at2, 0u, infoNone);
  lk_ctor_set(at2, 1u, sFoo2);
  u64 at3 = lk_alloc_ctor(rt, LK_SYNTAX_ATOM, 2u, 0u);
  lk_inc(infoSyn);
  lk_ctor_set(at3, 0u, infoSyn);
  lk_ctor_set(at3, 1u, sFoo3);
  u64 atBar = lk_alloc_ctor(rt, LK_SYNTAX_ATOM, 2u, 0u);
  lk_ctor_set(atBar, 0u, infoNone);
  lk_ctor_set(atBar, 1u, sBar);

  lk_inc(at1);
  lk_inc(at2);
  lk_inc(at3);
  lk_inc(atBar);
  u64 md1 = lk2b_mk_kv_mdata_syn(rt, nK, at1, b0);
  u64 md2 = lk2b_mk_kv_mdata_syn(rt, nK, at2, b0);
  u64 md3 = lk2b_mk_kv_mdata_syn(rt, nK, at3, b0);
  u64 mdBar = lk2b_mk_kv_mdata_syn(rt, nK, atBar, b0);
  if (lk_expr_eqv(rt, pool, md1, md2) != 1u || lk_expr_equal(rt, pool, md1, md2) != 1u ||
      lk_expr_eqv(rt, pool, md1, md3) != 1u || lk_expr_equal(rt, pool, md1, md3) != 1u ||
      lk_expr_eqv(rt, pool, md1, mdBar) != 0u || lk_expr_equal(rt, pool, md1, mdBar) != 0u) {
    return 603ULL;
  }

  u64 ss1 = lk_alloc_ctor(rt, 0u, 3u, 0u);
  lk_ctor_set(ss1, 0u, sWrap);
  lk_ctor_set(ss1, 1u, lk_box(2ULL));
  lk_ctor_set(ss1, 2u, lk_box(5ULL));
  u64 ss2 = lk_alloc_ctor(rt, 0u, 3u, 0u);
  lk_inc(sFoo1);
  lk_ctor_set(ss2, 0u, sFoo1);
  lk_ctor_set(ss2, 1u, lk_box(0ULL));
  lk_ctor_set(ss2, 2u, lk_box(3ULL));
  u64 id1 = lk_alloc_ctor(rt, LK_SYNTAX_IDENT, 4u, 0u);
  lk_ctor_set(id1, 0u, infoNone);
  lk_ctor_set(id1, 1u, ss1);
  lk_inc(nK);
  lk_ctor_set(id1, 2u, nK);
  lk_ctor_set(id1, 3u, lk_list_nil());
  u64 id2 = lk_alloc_ctor(rt, LK_SYNTAX_IDENT, 4u, 0u);
  lk_inc(infoSyn);
  lk_ctor_set(id2, 0u, infoSyn);
  lk_ctor_set(id2, 1u, ss2);
  lk_inc(nK);
  lk_ctor_set(id2, 2u, nK);
  lk_ctor_set(id2, 3u, lk_list_nil());
  u64 arr1 = lk_alloc_array(rt, 2ULL, 2ULL);
  lk_inc(at1);
  lk_array_set(arr1, 0ULL, at1);
  lk_array_set(arr1, 1ULL, id1);
  u64 arr2 = lk_alloc_array(rt, 2ULL, 2ULL);
  lk_inc(at2);
  lk_array_set(arr2, 0ULL, at2);
  lk_array_set(arr2, 1ULL, id2);
  u64 nd1 = lk_alloc_ctor(rt, LK_SYNTAX_NODE, 3u, 0u);
  lk_ctor_set(nd1, 0u, infoNone);
  lk_inc(nK);
  lk_ctor_set(nd1, 1u, nK);
  lk_ctor_set(nd1, 2u, arr1);
  u64 nd2 = lk_alloc_ctor(rt, LK_SYNTAX_NODE, 3u, 0u);
  lk_ctor_set(nd2, 0u, infoSyn);
  lk_inc(nK);
  lk_ctor_set(nd2, 1u, nK);
  lk_ctor_set(nd2, 2u, arr2);
  if (lk_syntax_eq(rt, pool, nd1, nd2) != 1u ||
      lk_syntax_eq(rt, pool, lk_box(0ULL), lk_box(0ULL)) != 1u ||
      lk_syntax_eq(rt, pool, nd1, atBar) != 0u) {
    return 604ULL;
  }

  u64 iNeg1 = lk_alloc_mpz_u64(rt, 0x9000000000000000ULL);
  ((LkMpz *)iNeg1)->mp_size = -1;
  u64 iNeg2 = lk_alloc_mpz_u64(rt, 0x9000000000000000ULL);
  ((LkMpz *)iNeg2)->mp_size = -1;
  u64 iPos = lk_alloc_mpz_u64(rt, 0x9000000000000000ULL);
  if (lk_int_eq(iNeg1, iNeg2) != 1u || lk_int_eq(iNeg1, iPos) != 0u ||
      lk_int_eq(lk_box(4ULL), lk_box(4ULL)) != 1u ||
      lk_int_eq(lk_box(4ULL), lk_box(5ULL)) != 0u) {
    return 605ULL;
  }

  lk_inc(nK);
  u64 nDeep1 = lk_name_mk_num(rt, nK, lk_box(1ULL));
  lk_inc(nK);
  u64 nDeep2 = lk_name_mk_num(rt, nK, lk_box(2ULL));
  u64 l0 = lk_level_zero();
  u64 l1 = lk_level_mk_succ(rt, l0);
  lk_inc(nK);
  u64 lp = lk_level_mk_param(rt, nK);
  lk_inc(l1);
  lk_inc(lp);
  u64 lmx1 = lk_level_mk_max_raw(rt, l1, lp);
  lk_inc(l1);
  lk_inc(lp);
  u64 lmx2 = lk_level_mk_max_raw(rt, l1, lp);
  lk_inc(b0);
  lk_inc(b5);
  u64 app1 = lk_expr_mk_app(rt, b0, b5);
  lk_inc(b0);
  lk_inc(b5);
  u64 app2 = lk_expr_mk_app(rt, b0, b5);

  if (lk_name_cmp(rt_oom, pool, lk_name_anon(), nK) != 0u ||
      lk_name_cmp(rt_oom, pool, nK, nK) != 1u ||
      lk_level_is_never_zero(rt_oom, l1) != 1u ||
      lk_level_is_always_zero(rt_oom, l0) != 1u ||
      lk_level_eq(rt_oom, pool, l1, l1) != 1u ||
      lk_expr_eqv(rt_oom, pool, b0, b0) != 1u ||
      lk_expr_eqv(rt_oom, pool, b0, b5) != 0u) {
    return 606ULL;
  }
  if (lk_name_cmp(rt_oom, pool, nDeep1, nDeep2) != LK_ORD_OOM ||
      lk_level_is_never_zero(rt_oom, lmx1) != LK_RES_OOM ||
      lk_level_eq(rt_oom, pool, lmx1, lmx2) != LK_RES_OOM ||
      lk_expr_eqv(rt_oom, pool, app1, app2) != LK_RES_OOM ||
      lk_level_normalize(rt_oom, pool, lmx1) != 0ULL) {
    return 607ULL;
  }

  (void)lk_dec(rt, app2);
  (void)lk_dec(rt, app1);
  (void)lk_dec(rt, lmx2);
  (void)lk_dec(rt, lmx1);
  (void)lk_dec(rt, lp);
  (void)lk_dec(rt, l1);
  (void)lk_dec(rt, nDeep2);
  (void)lk_dec(rt, nDeep1);
  (void)lk_dec(rt, iPos);
  (void)lk_dec(rt, iNeg2);
  (void)lk_dec(rt, iNeg1);
  (void)lk_dec(rt, nd2);
  (void)lk_dec(rt, nd1);
  (void)lk_dec(rt, mdBar);
  (void)lk_dec(rt, md3);
  (void)lk_dec(rt, md2);
  (void)lk_dec(rt, md1);
  (void)lk_dec(rt, atBar);
  (void)lk_dec(rt, at3);
  (void)lk_dec(rt, at2);
  (void)lk_dec(rt, at1);
  (void)lk_dec(rt, b5);
  (void)lk_dec(rt, b0);
  (void)lk_dec(rt, nK);
  if (rt->live_objs != 0ULL) {
    return 608ULL;
  }
  lk_rt_destroy(rt_oom);
  lk_rt_destroy(rt);
  return 0ULL;
}

u64 lk2b_test_r100_bvar_level_cache(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  u8 *sbuf = (u8 *)(arena + 1632ULL);
  BiPool *pool = (BiPool *)(arena + 1664ULL);
  u64 *pbuf = (u64 *)(arena + 1728ULL);
  u64 *sarr = (u64 *)(arena + 6432ULL);
  lk_rt_init(rt);
  if (bi_pool_init(pool, pbuf, 384ULL, 128ULL) != 1ULL) {
    return 611ULL;
  }
  if (lk_rt_add_region(rt, arena + 8192ULL, arena_len - 8192ULL) == 0ULL) {
    return 612ULL;
  }
  u64 ldClamp = lk_level_mk_data(0x1234ULL, 0x1000005ULL, 0u, 0u);
  u64 edClamp = lk_expr_mk_data(0x1234u, 0x100007ULL, 0u, 0u);
  if ((ldClamp >> 40ULL) != 0xFFFFFFULL || ((edClamp >> 44ULL) & 0xFFFFFULL) != 0xFFFFFULL) {
    return 613ULL;
  }

  u64 b0 = lk_expr_mk_bvar(rt, lk_box(0ULL));
  u64 b1 = lk_expr_mk_bvar(rt, lk_box(1ULL));
  u64 b5 = lk_expr_mk_bvar(rt, lk_box(5ULL));
  u64 bMax = lk_expr_mk_bvar(rt, lk_box(0xFFFFEULL));
  if (bMax == 0ULL || lk_expr_mk_bvar(rt, lk_box(0xFFFFFULL)) != 0ULL ||
      lk_expr_lift_loose_bvars(rt, b0, 0ULL, 0x8000000000000000ULL) != 0ULL ||
      lk_expr_lift_loose_bvars(rt, b5, 0ULL, 0xFFFFFFFFFFFFFFFCULL) != 0ULL ||
      lk_expr_lift_loose_bvars(rt, b0, 0ULL, 0xFFFFFULL) != 0ULL) {
    return 614ULL;
  }
  u64 s0 = lk_expr_mk_sort(rt, lk_level_zero());
  lk_inc(s0);
  lk_inc(b1);
  u64 lamB1 = lk_expr_mk_lam(rt, lk_name_anon(), s0, b1, LK_BI_DEFAULT);
  sarr[0ULL] = bMax;
  if (lk_expr_instantiate(rt, lamB1, 1ULL, sarr) != 0ULL) {
    return 615ULL;
  }

  sbuf[0ULL] = (u8)117u;
  u64 nU = lk_name_mk_str(rt, lk_name_anon(), lk_mk_string_from_bytes(rt, sbuf, 1ULL));
  sbuf[0ULL] = (u8)118u;
  u64 nV = lk_name_mk_str(rt, lk_name_anon(), lk_mk_string_from_bytes(rt, sbuf, 1ULL));
  sbuf[0ULL] = (u8)119u;
  u64 nW = lk_name_mk_str(rt, lk_name_anon(), lk_mk_string_from_bytes(rt, sbuf, 1ULL));
  lk_inc(nU);
  u64 lu = lk_level_mk_param(rt, nU);
  lk_inc(nV);
  u64 lv = lk_level_mk_param(rt, nV);
  lk_inc(lv);
  u64 lsv = lk_level_mk_succ(rt, lv);
  lk_inc(lu);
  lk_inc(lsv);
  u64 imUV = lk_level_mk_imax_raw(rt, lu, lsv);
  u64 siUV = lk_level_mk_succ(rt, imUV);
  lk_inc(lu);
  lk_inc(lsv);
  u64 mxUV = lk_level_mk_max_raw(rt, lu, lsv);
  u64 smUV = lk_level_mk_succ(rt, mxUV);
  lk_inc(lu);
  u64 lsu = lk_level_mk_succ(rt, lu);
  lk_inc(lsv);
  u64 lssv = lk_level_mk_succ(rt, lsv);
  u64 pushed = lk_level_mk_max_raw(rt, lsu, lssv);
  u64 normSi = lk_level_normalize(rt, pool, siUV);
  if (normSi == 0ULL || lk_level_eq(rt, pool, normSi, smUV) != 1u ||
      lk_level_is_equivalent(rt, pool, siUV, pushed) != 0u) {
    return 616ULL;
  }
  lk_inc(nW);
  u64 psW = lk_list_cons(rt, nW, lk_list_nil());
  u64 vsW = lk_list_cons(rt, lk_level_zero(), lk_list_nil());
  u64 instUnch = lk_level_instantiate(rt, pool, mxUV, psW, vsW);
  if (instUnch != mxUV) {
    return 617ULL;
  }

  lk_inc(nU);
  u64 fvU = lk_expr_mk_fvar(rt, nU);
  lk_inc(nV);
  u64 fvV = lk_expr_mk_fvar(rt, nV);
  lk_inc(nW);
  u64 fvW = lk_expr_mk_fvar(rt, nW);
  lk_inc(fvU);
  lk_inc(fvV);
  u64 exclApp = lk_expr_mk_app(rt, fvU, fvV);
  if (lk_is_likely_unshared(exclApp) != 1u) {
    return 618ULL;
  }
  u64 absUnch = lk_expr_abstract1(rt, pool, exclApp, fvW);
  if (absUnch != exclApp || ((*(u64 *)exclApp) & 0xFFFFFFFFULL) != 2ULL) {
    return 619ULL;
  }

  u64 pApp = arena + 6528ULL;
  lk_set_non_heap_header(pApp, 32u, LK_EXPR_APP, 2u);
  lk_ctor_set(pApp, 0u, fvU);
  lk_ctor_set(pApp, 1u, fvV);
  lk_ctor_set_uint64(pApp, 16u, lk_expr_data(exclApp));
  u64 pAbs = lk_expr_abstract1(rt, pool, pApp, fvU);
  lk_inc(b0);
  lk_inc(fvV);
  u64 expPAbs = lk_expr_mk_app(rt, b0, fvV);
  if (lk_expr_eqv(rt, pool, pApp, exclApp) != 1u ||
      lk_expr_equal(rt, pool, pAbs, expPAbs) != 1u ||
      lk_dec(rt, pApp) != 0u) {
    return 620ULL;
  }

  (void)lk_dec(rt, expPAbs);
  (void)lk_dec(rt, pAbs);
  (void)lk_dec(rt, absUnch);
  (void)lk_dec(rt, exclApp);
  (void)lk_dec(rt, fvW);
  (void)lk_dec(rt, fvV);
  (void)lk_dec(rt, fvU);
  (void)lk_dec(rt, instUnch);
  (void)lk_dec(rt, vsW);
  (void)lk_dec(rt, psW);
  (void)lk_dec(rt, normSi);
  (void)lk_dec(rt, pushed);
  (void)lk_dec(rt, smUV);
  (void)lk_dec(rt, siUV);
  (void)lk_dec(rt, lsv);
  (void)lk_dec(rt, lv);
  (void)lk_dec(rt, lu);
  (void)lk_dec(rt, nW);
  (void)lk_dec(rt, nV);
  (void)lk_dec(rt, nU);
  (void)lk_dec(rt, lamB1);
  (void)lk_dec(rt, s0);
  (void)lk_dec(rt, bMax);
  (void)lk_dec(rt, b5);
  (void)lk_dec(rt, b1);
  (void)lk_dec(rt, b0);
  if (rt->live_objs != 0ULL) {
    return 621ULL;
  }
  lk_rt_destroy(rt);
  return 0ULL;
}
"

private def lk2bTestMod : LeanQbe.T.Module :=
  { fns := lkCoreFullMod.fns ++ lk2bDrvNameLevel_fns ++ lk2bDrvExpr_fns ++ lk2bDrvR100_fns
    externs := []
    exits := [] }

#guard lk2bTestMod.checkAcyclic == true
#guard lk2bTestMod.fns.all Fn.noStackAlloc == true
#guard (PrintC.ppTModule lk2bTestMod).isOk
#guard (PrintC.ppTHeader lk2bTestMod).isOk
#guard (PrintCpp.ppTModule lk2bTestMod).isOk

-- P1-5 structural guard: in all 4 traversals, `lk_is_likely_unshared` is NEVER called between
-- `lk_expr_update_*` and `lk_rep_cache_insert` (snapshotted BEFORE `lk_inc` in `update_*`).
#eval show IO Unit from do
  for fn in [lk_expr_shift_loose_bvars_core, lk_expr_instantiate_core,
             lk_expr_instantiate_lparams, lk_expr_abstract] do
    let cSrc ← match PrintC.ppTModule { fns := [fn], externs := [], exits := [] } with
      | .ok s => pure s | .error e => throw (IO.userError e)
    let mut afterUpdate : Bool := false
    let mut updCount : Nat := 0
    let hasSub (s p : String) : Bool := (s.splitOn p).length > 1
    for line in cSrc.splitOn "\n" do
      if hasSub line "lk_expr_update_" then
        afterUpdate := true
        updCount := updCount + 1
      else if hasSub line "lk_rep_cache_insert(" then
        afterUpdate := false
      else if hasSub line "lk_is_likely_unshared(" && afterUpdate then
        throw (IO.userError s!"P1-5 regression: {fn.name} calls unshared check after update")
    if updCount == 0 then
      throw (IO.userError s!"P1-5 guard found 0 lk_expr_update_* calls in {fn.name}")

/-! ## 5. 4-Way Differential Parity on `lk2bTestMod` + Live `libleanshared.so` Oracle -/

private def lk2bTestEntryNames : List Sym :=
  [ "lk2b_test_name"
  , "lk2b_test_level"
  , "lk2b_test_expr_all12"
  , "lk2b_test_expr_eq_dag"
  , "lk2b_test_replace_inst_abs"
  , "lk2b_test_r100_syntax_oom"
  , "lk2b_test_r100_bvar_level_cache" ]

-- 5.1 `FlatInterp` parity
#eval show IO Unit from do
  let m0 := zeroMemRegion 4096#64 131072
  for fn in lk2bTestEntryNames do
    let ((rc, ()), _) ← runFlatOn lk2bTestMod fn [i64, i64] [i64] (4096#64, 131072#64, ()) m0
    assertEqIO rc 0#64 s!"FlatInterp {fn}"

-- 5.2 Unfused & Fused `FastInterp.RB64` parity
private def runLk2bFastSuite (fused : Bool) : IO Unit := do
  let prog ← match FastInterp.RB64.compileModuleOpt lk2bTestMod fused fused true with
    | .ok p => pure p
    | .error _ => throw (IO.userError s!"FastInterp RB64 compile failed (fused={fused})")
  let m0 := zeroMemRegion 4096#64 131072
  for fn in lk2bTestEntryNames do
    match FastInterp.AVM.run prog 8000000 (FastInterp.AVM.init prog fn [4096, 131072] m0) with
    | .done [r] _ => assertEqIO r 0 s!"FastInterp(fused={fused}) {fn}"
    | .done _ _ => throw (IO.userError s!"FastInterp(fused={fused}) {fn}: bad arity")
    | .outOfFuel => throw (IO.userError s!"FastInterp(fused={fused}) {fn}: outOfFuel")
    | .trap => throw (IO.userError s!"FastInterp(fused={fused}) {fn}: trap")

#eval runLk2bFastSuite false
#eval runLk2bFastSuite true

-- 5.3 `PrintC` C99 + `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`
private def lk2bC0AsanDriver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <stdlib.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"lk2b_test.h\"\n\n" ++
  "#define CHECK(call) do { \\\n" ++
  "  uint64_t r = (call); \\\n" ++
  "  if (r != 0ULL) { \\\n" ++
  "    fprintf(stderr, \"FAIL %s -> %llu\\n\", #call, (unsigned long long)r); return 1; \\\n" ++
  "  } \\\n" ++
  "} while (0)\n\n" ++
  "static uint64_t arena_words[32768];\n\n" ++
  "static uint64_t check_abstract_bvar_overflow(uint64_t base, uint64_t len) {\n" ++
  "  uint64_t rt = base;\n" ++
  "  uint64_t pool = base + 1664ULL;\n" ++
  "  uint64_t pbuf = base + 1728ULL;\n" ++
  "  lk_rt_init(rt);\n" ++
  "  if (bi_pool_init(pool, pbuf, 384ULL, 128ULL) != 1ULL) return 701ULL;\n" ++
  "  if (lk_rt_add_region(rt, base + 8192ULL, len - 8192ULL) == 0ULL) return 702ULL;\n" ++
  "  uint64_t nX = lk_name_mk_num(rt, lk_name_anon(), lk_box(1ULL));\n" ++
  "  uint64_t nY = lk_name_mk_num(rt, lk_name_anon(), lk_box(2ULL));\n" ++
  "  uint64_t fvX = lk_expr_mk_fvar(rt, nX);\n" ++
  "  uint64_t fvY = lk_expr_mk_fvar(rt, nY);\n" ++
  "  size_t big_n = (size_t)0x100001ULL;\n" ++
  "  uint64_t *subst = (uint64_t *)malloc(big_n * sizeof(uint64_t));\n" ++
  "  if (!subst) return 703ULL;\n" ++
  "  subst[0] = fvX;\n" ++
  "  for (size_t i = 1; i < big_n; i++) subst[i] = fvY;\n" ++
  "  uint64_t res = lk_expr_abstract(rt, pool, fvX, (uint64_t)big_n,\n" ++
  "                                  (uint64_t)(uintptr_t)subst);\n" ++
  "  free(subst);\n" ++
  "  (void)lk_dec(rt, fvY);\n" ++
  "  (void)lk_dec(rt, fvX);\n" ++
  "  lk_rt_destroy(rt);\n" ++
  "  return (res == 0ULL) ? 0ULL : 704ULL;\n" ++
  "}\n\n" ++
  "int main(void) {\n" ++
  "  uint64_t base = (uint64_t)(uintptr_t)arena_words;\n" ++
  "  uint64_t len = (uint64_t)sizeof(arena_words);\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(lk2b_test_name(base, len));\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(lk2b_test_level(base, len));\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(lk2b_test_expr_all12(base, len));\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(lk2b_test_expr_eq_dag(base, len));\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(lk2b_test_replace_inst_abs(base, len));\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(lk2b_test_r100_syntax_oom(base, len));\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(lk2b_test_r100_bvar_level_cache(base, len));\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(check_abstract_bvar_overflow(base, len));\n" ++
  "  printf(\"LK2B_C0_ASAN_UBSAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

-- 5.4 Live `libleanshared.so` (`v4.37.0-nightly-2026-11-08`) C ABI Differential Oracle
private def lk2bLiveLeanOracleDriver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <string.h>\n" ++
  "#include <lean/lean.h>\n" ++
  "#include \"lk2b_test.h\"\n\n" ++
  "extern void lean_initialize(void);\n" ++
  "extern uint64_t lean_level_mk_data(uint64_t h, lean_object *depth, uint8_t hm, uint8_t hp);\n" ++
  "extern uint64_t lean_expr_mk_data(uint32_t h, lean_object *bvr, uint32_t ad,\n" ++
  "                                  uint8_t fv, uint8_t em, uint8_t lm, uint8_t lp);\n" ++
  "extern uint64_t lean_expr_mk_app_data(uint64_t f_data, uint64_t a_data);\n" ++
  "extern lean_object *lean_name_mk_string(lean_object *pre, lean_object *s);\n" ++
  "extern lean_object *lean_level_mk_succ(lean_object *u);\n" ++
  "extern lean_object *lean_level_mk_max(lean_object *u, lean_object *v);\n" ++
  "extern lean_object *lean_level_mk_imax(lean_object *u, lean_object *v);\n" ++
  "extern lean_object *lean_level_mk_param(lean_object *n);\n" ++
  "extern lean_object *l_Lean_Level_normalize(lean_object *u);\n" ++
  "extern uint8_t l_Lean_Level_isEquiv(lean_object *u, lean_object *v);\n" ++
  "extern lean_object *lean_expr_mk_bvar(lean_object *idx);\n" ++
  "extern lean_object *lean_expr_mk_mdata(lean_object *md, lean_object *e);\n" ++
  "extern uint8_t lean_data_value_beq(lean_object *a, lean_object *b);\n" ++
  "extern uint8_t lean_expr_eqv(b_lean_obj_arg a, b_lean_obj_arg b);\n" ++
  "extern uint8_t lean_expr_equal(b_lean_obj_arg a, b_lean_obj_arg b);\n\n" ++
  "static uint64_t live_arena[32768];\n\n" ++
  "static lean_object *mk_lean_syn_atom(lean_object *info, const char *s) {\n" ++
  "  lean_object *a = lean_alloc_ctor(2, 2, 0);\n" ++
  "  lean_ctor_set(a, 0, info);\n" ++
  "  lean_ctor_set(a, 1, lean_mk_string(s));\n" ++
  "  return a;\n" ++
  "}\n\n" ++
  "static lean_object *mk_lean_dv_syn(lean_object *syn) {\n" ++
  "  lean_object *dv = lean_alloc_ctor(5, 1, 0);\n" ++
  "  lean_ctor_set(dv, 0, syn);\n" ++
  "  return dv;\n" ++
  "}\n\n" ++
  "static lean_object *mk_lean_mdata1(lean_object *key, lean_object *dv, lean_object *body) {\n" ++
  "  lean_object *pr = lean_alloc_ctor(0, 2, 0);\n" ++
  "  lean_ctor_set(pr, 0, key);\n" ++
  "  lean_ctor_set(pr, 1, dv);\n" ++
  "  lean_object *ls = lean_alloc_ctor(1, 2, 0);\n" ++
  "  lean_ctor_set(ls, 0, pr);\n" ++
  "  lean_ctor_set(ls, 1, lean_box(0));\n" ++
  "  return lean_expr_mk_mdata(ls, body);\n" ++
  "}\n\n" ++
  "int main(void) {\n" ++
  "  lean_initialize();\n" ++
  "  lean_io_mark_end_initialization();\n" ++
  "  uint64_t l_exp = lean_level_mk_data(0x123456789ABCDEF0ULL, lean_box(42), 1, 1);\n" ++
  "  uint64_t l_got = lk_level_mk_data(0x123456789ABCDEF0ULL, 42ULL, 1u, 1u);\n" ++
  "  if (l_exp != l_got) { fprintf(stderr, \"DIFF level_mk_data\\n\"); return 1; }\n" ++
  "  uint64_t d1_exp = lean_expr_mk_data(0xCAFEBABEu, lean_box(7), 3u, 1, 0, 1, 0);\n" ++
  "  uint64_t d1_got = lk_expr_mk_data(0xCAFEBABEu, 7ULL, 3u, 5u);\n" ++
  "  if (d1_exp != d1_got) { fprintf(stderr, \"DIFF expr_mk_data 1\\n\"); return 2; }\n" ++
  "  uint64_t d2_exp = lean_expr_mk_data(0xDEADBEEFu, lean_box(19), 255u, 0, 1, 0, 1);\n" ++
  "  uint64_t d2_got = lk_expr_mk_data(0xDEADBEEFu, 19ULL, 300u, 10u);\n" ++
  "  if (d2_exp != d2_got) { fprintf(stderr, \"DIFF expr_mk_data 2\\n\"); return 3; }\n" ++
  "  uint64_t da_exp = lean_expr_mk_app_data(d1_exp, d2_exp);\n" ++
  "  uint64_t da_got = lk_expr_mk_app_data(d1_got, d2_got);\n" ++
  "  if (da_exp != da_got) { fprintf(stderr, \"DIFF expr_mk_app_data\\n\"); return 4; }\n" ++
  "  memset(live_arena, 0, sizeof(live_arena));\n" ++
  "  uint64_t base = (uint64_t)(uintptr_t)live_arena;\n" ++
  "  uint64_t rt = base;\n" ++
  "  uint64_t pool = base + 1664ULL;\n" ++
  "  uint64_t pbuf = base + 1728ULL;\n" ++
  "  lk_rt_init(rt);\n" ++
  "  if (bi_pool_init(pool, pbuf, 384ULL, 128ULL) != 1ULL) return 5;\n" ++
  "  if (lk_rt_add_region(rt, base + 8192ULL, sizeof(live_arena) - 8192ULL) == 0ULL) return 6;\n" ++
  "  lean_object *info_syn = lean_alloc_ctor(1, 2, 1);\n" ++
  "  lean_ctor_set(info_syn, 0, lean_box(0));\n" ++
  "  lean_ctor_set(info_syn, 1, lean_box(3));\n" ++
  "  lean_ctor_set_uint8(info_syn, 16, 0);\n" ++
  "  lean_object *dv1 = mk_lean_dv_syn(mk_lean_syn_atom(lean_box(2), \"foo\"));\n" ++
  "  lean_object *dv2 = mk_lean_dv_syn(mk_lean_syn_atom(lean_box(2), \"foo\"));\n" ++
  "  lean_object *dv3 = mk_lean_dv_syn(mk_lean_syn_atom(info_syn, \"foo\"));\n" ++
  "  lean_object *dv4 = mk_lean_dv_syn(mk_lean_syn_atom(lean_box(2), \"bar\"));\n" ++
  "  lean_mark_persistent(dv1); lean_mark_persistent(dv2);\n" ++
  "  lean_mark_persistent(dv3); lean_mark_persistent(dv4);\n" ++
  "  uint64_t udv1 = (uint64_t)(uintptr_t)dv1, udv2 = (uint64_t)(uintptr_t)dv2;\n" ++
  "  uint64_t udv3 = (uint64_t)(uintptr_t)dv3, udv4 = (uint64_t)(uintptr_t)dv4;\n" ++
  "  if (lean_data_value_beq(dv1, dv2) != 1 ||\n" ++
  "      lk_data_value_eq(rt, pool, udv1, udv2) != 1u ||\n" ++
  "      lean_data_value_beq(dv1, dv3) != 1 ||\n" ++
  "      lk_data_value_eq(rt, pool, udv1, udv3) != 1u ||\n" ++
  "      lean_data_value_beq(dv1, dv4) != 0 ||\n" ++
  "      lk_data_value_eq(rt, pool, udv1, udv4) != 0u) {\n" ++
  "    fprintf(stderr, \"DIFF DataValue.ofSyntax\\n\"); return 7;\n" ++
  "  }\n" ++
  "  lean_object *k = lean_name_mk_string(lean_box(0), lean_mk_string(\"k\"));\n" ++
  "  lean_object *b0 = lean_expr_mk_bvar(lean_box(0));\n" ++
  "  lean_mark_persistent(k); lean_mark_persistent(b0);\n" ++
  "  lean_object *e1 = mk_lean_mdata1(k, dv1, b0);\n" ++
  "  lean_object *e2 = mk_lean_mdata1(k, dv2, b0);\n" ++
  "  lean_object *e3 = mk_lean_mdata1(k, dv3, b0);\n" ++
  "  lean_object *e4 = mk_lean_mdata1(k, dv4, b0);\n" ++
  "  lean_mark_persistent(e1); lean_mark_persistent(e2);\n" ++
  "  lean_mark_persistent(e3); lean_mark_persistent(e4);\n" ++
  "  if (lean_expr_eqv(e1, e2) != 1 || lean_expr_equal(e1, e2) != 1 ||\n" ++
  "      lk_expr_eqv(rt, pool, (uint64_t)(uintptr_t)e1, (uint64_t)(uintptr_t)e2) != 1u ||\n" ++
  "      lk_expr_equal(rt, pool, (uint64_t)(uintptr_t)e1, (uint64_t)(uintptr_t)e2) != 1u ||\n" ++
  "      lean_expr_eqv(e1, e3) != 1 ||\n" ++
  "      lk_expr_eqv(rt, pool, (uint64_t)(uintptr_t)e1, (uint64_t)(uintptr_t)e3) != 1u ||\n" ++
  "      lean_expr_eqv(e1, e4) != 0 ||\n" ++
  "      lk_expr_eqv(rt, pool, (uint64_t)(uintptr_t)e1, (uint64_t)(uintptr_t)e4) != 0u) {\n" ++
  "    fprintf(stderr, \"DIFF Expr.mdata ofSyntax\\n\"); return 8;\n" ++
  "  }\n" ++
  "  lean_object *nu = lean_name_mk_string(lean_box(0), lean_mk_string(\"u\"));\n" ++
  "  lean_object *nv = lean_name_mk_string(lean_box(0), lean_mk_string(\"v\"));\n" ++
  "  lean_object *lu = lean_level_mk_param(nu);\n" ++
  "  lean_object *lv = lean_level_mk_param(nv);\n" ++
  "  lean_mark_persistent(lu); lean_mark_persistent(lv);\n" ++
  "  lean_object *lsv = lean_level_mk_succ(lv);\n" ++
  "  lean_mark_persistent(lsv);\n" ++
  "  lean_object *si = lean_level_mk_succ(lean_level_mk_imax(lu, lsv));\n" ++
  "  lean_object *pushed = lean_level_mk_max(lean_level_mk_succ(lu), lean_level_mk_succ(lsv));\n" ++
  "  lean_mark_persistent(si); lean_mark_persistent(pushed);\n" ++
  "  lean_object *lean_norm = l_Lean_Level_normalize(si);\n" ++
  "  lean_mark_persistent(lean_norm);\n" ++
  "  uint64_t lk_norm = lk_level_normalize(rt, pool, (uint64_t)(uintptr_t)si);\n" ++
  "  if (lk_norm == 0ULL ||\n" ++
  "      lk_level_eq(rt, pool, lk_norm, (uint64_t)(uintptr_t)lean_norm) != 1u ||\n" ++
  "      l_Lean_Level_isEquiv(si, pushed) != 0 ||\n" ++
  "      lk_level_is_equivalent(rt, pool, (uint64_t)(uintptr_t)si,\n" ++
  "                             (uint64_t)(uintptr_t)pushed) != 0u) {\n" ++
  "    fprintf(stderr, \"DIFF Level.normalize succ(imax)\\n\"); return 9;\n" ++
  "  }\n" ++
  "  (void)lk_dec(rt, lk_norm);\n" ++
  "  lk_rt_destroy(rt);\n" ++
  "  printf(\"LK2B_LIVE_LIBLEANSHARED_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let sysroot ← resolveLeanSysroot
  let leanIncDir := (sysroot / "include").toString
  let leanLibDir := (sysroot / "lib" / "lean").toString
  let cc ← resolveCc
  let cSrc ← match PrintC.ppTModule lk2bTestMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let hSrc ← match PrintC.ppTHeader lk2bTestMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/lk2b_c0_asan_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "lk2b_test.h") hSrc
    IO.FS.writeFile (dir / "lk2b_test.c") cSrc
    IO.FS.writeFile (dir / "driver.c") lk2bC0AsanDriver
    IO.FS.writeFile (dir / "live_oracle.c") lk2bLiveLeanOracleDriver
    let bin := dir / "lk2b_c0_asan"
    let _ ← runCmdChecked cc
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "lk2b_test.c").toString, (dir / "driver.c").toString
       , "-o", bin.toString ]
    let out ← runCmdChecked bin.toString #[]
    if !out.trimAscii.toString.endsWith "LK2B_C0_ASAN_UBSAN_OK" then
      throw (IO.userError s!"unexpected C0 ASan/UBSan output: {out}")
    let liveBin := dir / "lk2b_live_oracle"
    let _ ← runCmdChecked cc
      #[ "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime", "-I", leanIncDir
       , (dir / "lk2b_test.c").toString, (dir / "live_oracle.c").toString
       , "-L", leanLibDir, s!"-Wl,-rpath,{leanLibDir}", "-lleanshared"
       , "-o", liveBin.toString ]
    let liveOut ← runCmdChecked liveBin.toString #[]
    if !liveOut.trimAscii.toString.endsWith "LK2B_LIVE_LIBLEANSHARED_OK" then
      throw (IO.userError s!"unexpected live libleanshared output: {liveOut}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 6. C++0 `lkCoreCppWrap` Transparent `.regHandle` Inheritance Suite -/

c0_decl! (wf := true) lk2bCppDrv "
#include \"c0_growable_alloc.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"

extern void lk_rt_init(LkRuntime *rt);
extern u64 lk_rt_add_region(LkRuntime *rt, u64 base, u64 len);
extern void lk_rt_destroy(LkRuntime *rt);
extern u64 lk_box(u64 n);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_name_anon(void);
extern u64 lk_name_mk_num(LkRuntime *rt, u64 pre, u64 num);
extern u64 lk_level_zero(void);
extern u64 lk_level_mk_succ(LkRuntime *rt, u64 u);
extern u64 lk_expr_mk_bvar(LkRuntime *rt, u64 idx);
extern u64 lk_cpp_core_upcast_check(u64 raw_e, u64 raw_l, u64 raw_n);

u64 lk2b_test_cpp_core_wrap(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 2048ULL, arena_len - 2048ULL) == 0ULL) {
    return 501ULL;
  }
  u64 e = lk_expr_mk_bvar(rt, lk_box(3ULL));
  u64 l = lk_level_mk_succ(rt, lk_level_zero());
  u64 n = lk_name_mk_num(rt, lk_name_anon(), lk_box(7ULL));
  u64 r = lk_cpp_core_upcast_check(e, l, n);
  if (r == 0ULL || ((*(u64 *)e) & 0xFFFFFFFFULL) != 1ULL ||
      ((*(u64 *)l) & 0xFFFFFFFFULL) != 1ULL ||
      ((*(u64 *)n) & 0xFFFFFFFFULL) != 1ULL) {
    return 502ULL;
  }
  (void)lk_dec(rt, n);
  (void)lk_dec(rt, l);
  (void)lk_dec(rt, e);
  if (rt->live_objs != 0ULL) {
    return 503ULL;
  }
  lk_rt_destroy(rt);
  return 0ULL;
}
"

private def lk2bCppMod : LeanQbe.T.Module :=
  { fns := lkExprMod.fns ++ lkCoreCppWrap_fns ++ lk2bCppDrv_fns
    externs := []
    exits := [] }

#guard lk2bCppMod.checkAcyclic == true
#guard (PrintC.ppTModule lk2bCppMod).isOk
#guard (PrintC.ppTHeader lk2bCppMod).isOk

#eval show IO Unit from do
  let m0 := zeroMemRegion 4096#64 65536
  let ((rc, ()), _) ← runFlatOn lk2bCppMod "lk2b_test_cpp_core_wrap"
    [i64, i64] [i64] (4096#64, 65536#64, ()) m0
  assertEqIO rc 0#64 "FlatInterp lk2b_test_cpp_core_wrap"

/-! ## 7. `<= std3` Axiom Audit Gate -/

#assert_std3 lkNameMod_checkAcyclic
#assert_std3 lkLevelMod_checkAcyclic
#assert_std3 lkExprMod_checkAcyclic
#assert_std3 lkExprEqMod_checkAcyclic
#assert_std3 lkReplaceMod_checkAcyclic
#assert_std3 lkInstantiateMod_checkAcyclic
#assert_std3 lkCoreFullMod_checkAcyclic
#assert_std3 lkCoreCertMod_moduleOk
#assert_std3 lk_name_mk_str_sound
#assert_std3 lk_int_eq_sound
#assert_std3 lk_substring_raw_eq_sound
#assert_std3 lk_expr_mk_let_sound
#assert_std3 lk_expr_mk_lit_sound
#assert_std3 lk_expr_update_app_sound
#assert_std3 lk_expr_update_let_sound
#assert_std3 lk_rep_cache_lookup_twoZone_cert
#assert_std3 nv_lk_expr_and_level_data
#assert_std3 nv_lk_expr_accessors_and_rep_cache

end LeanQbeTest.T.Lk2bCoreTest
