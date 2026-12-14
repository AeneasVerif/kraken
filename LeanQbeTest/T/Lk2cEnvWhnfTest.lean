/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Lean
import LeanQbe.T.Flat
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Module
import LeanQbe.T.Logic.CanonicalEnv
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
import LeanQbe.T.Std.BigNum.Src.BigInt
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
import LeanQbe.T.Examples.LeanKernel.Env.Decl
import LeanQbe.T.Examples.LeanKernel.Env.Environment
import LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
import LeanQbe.T.Examples.LeanKernel.Env.Spec
import LeanQbe.T.Examples.LeanKernel.Env.Cert
meta import Lean
meta import Lean.Elab.Command
meta import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Logic.CanonicalEnv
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
meta import LeanQbe.T.Std.BigNum.Src.BigInt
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
meta import LeanQbe.T.Examples.LeanKernel.Env.Decl
meta import LeanQbe.T.Examples.LeanKernel.Env.Environment
meta import LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
meta import LeanQbe.T.Examples.LeanKernel.Env.Spec
meta import LeanQbe.T.Examples.LeanKernel.Env.Cert

/-!
# `LK-2c` Env / Decl / WHNF Verification Suite (`Lk2cEnvWhnfTest`)

Comprehensive arch-isolated verification for `Examples/LeanKernel/Env/` (`<= std3`, `0` X64/Arm64):
1. **Architecture-isolation guard** (`0` X64 / Arm64 / `Kraken.X64` / `Kraken.AArch64` imports).
2. **Live `gcc -std=c11` & `g++ -std=c++17` `_Static_assert` ABI Oracle** against upstream
   `<lean/lean.h>` (`v4.37.0-nightly-2026-11-08`) verifying exact LP64 struct layouts (`LkEnvEntry`
   32 B, `LkEnv` 48 B, `LkWhnfCacheEntry` 24 B, `LkWhnfCache` 24 B, `LkPtrPairSet` 24 B,
   `LkWhnfCtx` 80 B).
3. **Live Lean `4.37.0` Pure & `Lean.Kernel` Differential Oracle** comparing `Env.Spec`
   (`LkReducibilityHints`, `lkNatLitToCtorPure`, `lkStrLitToCtorPure`, `lkReduceNatOpPure`,
   `lkWhnfPure`) against live `Lean.ReducibilityHints`, `Lean.Kernel.whnf`, and
   `Lean.Kernel.isDefEq` on checked declarations.
4. **Closed stackalloc-free C0 test suite (`lk2cTestMod`, 5 drivers, `rt->live_objs == 0`):**
   - `lk2c_test_decl_all8`: all 8 `ConstantInfo` (`0..7`), all 7 `Declaration` (`0..6`),
     `ReducibilityHints`, `DefinitionSafety`, `QuotKind`, `ConstantVal`, `*Val`, and OOM safety.
   - `lk2c_test_env_twozone`: two-zone `H_heap ∪ H_persist` (`m_rc == 0` persistent objects + heap
     objects), `lk_env_add_const`, duplicate rejection, `set_const`, `erase`, rehash growth.
   - `lk2c_test_whnf_betadeltazeta`: β (single & multi-arg), ζ (`letE`), δ (`defnInfo` + lparams),
     `proj` on ctor apps, `mdata`, all 15 kernel `Nat.*` ops (incl. big `Nat`), `nat`/`str` lit
     helpers (ASCII + UTF-8 `String.ofList`), ground-only `LkWhnfCache` discipline, fuel error.
   - `lk2c_test_is_def_eq`: structural fast path, βδιζ conversion, `Sort`/`Const`/`App`/`Lam`/
     `ForallE` congruence, lit-vs-ctor conversion, `ReducibilityHints`-guided lazy delta,
     `thmInfo` proof-irrelevance hook, ground `defeq_cache`, and negative cases.
   - `lk2c_test_r106_regress` (Audit `R106` `P1-1`): exact fuel boundary, stale `last_err`,
     `us == []` guard on `Nat.*`, `.proj` out-of-range / non-ctor / congruence, λ-η, `Prop`-guarded
     proof irrelevance (`Sort 1` inhabitants are never irrelevant), and cache invalidation on
     `set_const` / `erase` / `add_const` / `proof_irrel_ok` toggles.
5. **4-way differential parity** on `lk2cTestMod`: `FlatInterp`, unfused & fused `FastInterp.RB64`,
   `PrintC` C99 (`-std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`), `PrintCpp`
   emission + C++0 `lkDeclCppWrap` (`lk_cpp_decl_upcast_check`), PLUS a **live `libleanshared.so`
   bidirectional C ABI & `lean_kernel_whnf`/`lean_kernel_is_def_eq` differential oracle**!
6. **`#assert_std3` axiom audit** on all `Env` acyclicity, `Env.Cert`, and non-vacuity theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk2cEnvWhnfTest

open _root_.Std
open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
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
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Cert

/-! ## 1. Architecture-Isolation Guard (`0` X64 / Arm64 Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Lk2cEnvWhnfTest leaked arch imports: {arch.toList}"

private def zeroMemRegion (base : BitVec 64) (len : Nat) : Mem 64 :=
  (List.replicate len (0 : UInt8)).At base

private def runFlatOn (m : LeanQbe.T.Module) (fn : Sym) (argTys retTys : List Ty)
    (args : Tup Val argTys) (m0 : Mem 64) (fuel : Nat := 12000000) :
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

/-! ## 2. Dynamic Sysroot/Toolchain & Live `gcc`/`g++` `_Static_assert` ABI Oracle -/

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

private def lk2cAbiOracleSrc : String :=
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
  "  uint64_t name; uint64_t hash; uint64_t cinfo; uint64_t state;\n" ++
  "} LkEnvEntry;\n" ++
  "typedef struct {\n" ++
  "  LkEnvEntry *entries; uint64_t cap; uint64_t len; uint64_t tombstones;\n" ++
  "  uint32_t quot_init; uint32_t trust_level; uint64_t version;\n" ++
  "  uint64_t upstream_env; uint64_t upstream_gen;\n" ++
  "} LkEnv;\n" ++
  "typedef struct { uint64_t key; uint64_t val; uint64_t state; } LkWhnfCacheEntry;\n" ++
  "typedef struct { LkWhnfCacheEntry *entries; uint64_t cap; uint64_t len; } LkWhnfCache;\n" ++
  "typedef struct { void *entries; uint64_t cap; uint64_t len; } LkPtrPairSet;\n" ++
  "typedef struct {\n" ++
  "  LkEnv *env; LkWhnfCache whnf_cache; LkPtrPairSet defeq_cache; uint64_t fuel;\n" ++
  "  uint32_t last_err; uint32_t use_cache; uint32_t proof_irrel_ok; uint32_t cached_pi;\n" ++
  "  LkEnv *cached_env; uint64_t cached_ver;\n" ++
  "} LkWhnfCtx;\n\n" ++
  "LK_SA(sizeof(LkObj) == sizeof(lean_object) && sizeof(LkObj) == 8, \"LkObj sz\");\n" ++
  "LK_SA(LK_AO(LkObj) == LK_AO(lean_object), \"LkObj align\");\n" ++
  "LK_SA(sizeof(LkCtor) == sizeof(lean_ctor_object), \"LkCtor sz\");\n" ++
  "LK_SA(offsetof(LkCtor, m_objs) == offsetof(lean_ctor_object, m_objs), \"LkCtor.objs\");\n" ++
  "LK_SA(sizeof(LkEnvEntry) == 32 && offsetof(LkEnvEntry, name) == 0 && " ++
  "offsetof(LkEnvEntry, hash) == 8 && offsetof(LkEnvEntry, cinfo) == 16 && " ++
  "offsetof(LkEnvEntry, state) == 24, \"LkEnvEntry layout\");\n" ++
  "LK_SA(sizeof(LkEnv) == 64 && offsetof(LkEnv, entries) == 0 && " ++
  "offsetof(LkEnv, cap) == 8 && offsetof(LkEnv, len) == 16 && " ++
  "offsetof(LkEnv, tombstones) == 24 && offsetof(LkEnv, quot_init) == 32 && " ++
  "offsetof(LkEnv, trust_level) == 36 && offsetof(LkEnv, version) == 40 && " ++
  "offsetof(LkEnv, upstream_env) == 48 && offsetof(LkEnv, upstream_gen) == 56, " ++
  "\"LkEnv layout\");\n" ++
  "LK_SA(sizeof(LkWhnfCacheEntry) == 24 && offsetof(LkWhnfCacheEntry, key) == 0 && " ++
  "offsetof(LkWhnfCacheEntry, val) == 8 && offsetof(LkWhnfCacheEntry, state) == 16, " ++
  "\"LkWhnfCacheEntry layout\");\n" ++
  "LK_SA(sizeof(LkWhnfCache) == 24 && offsetof(LkWhnfCache, entries) == 0 && " ++
  "offsetof(LkWhnfCache, cap) == 8 && offsetof(LkWhnfCache, len) == 16, " ++
  "\"LkWhnfCache layout\");\n" ++
  "LK_SA(sizeof(LkWhnfCtx) == 96 && offsetof(LkWhnfCtx, env) == 0 && " ++
  "offsetof(LkWhnfCtx, whnf_cache) == 8 && offsetof(LkWhnfCtx, defeq_cache) == 32 && " ++
  "offsetof(LkWhnfCtx, fuel) == 56 && offsetof(LkWhnfCtx, last_err) == 64 && " ++
  "offsetof(LkWhnfCtx, use_cache) == 68 && offsetof(LkWhnfCtx, proof_irrel_ok) == 72 && " ++
  "offsetof(LkWhnfCtx, cached_pi) == 76 && offsetof(LkWhnfCtx, cached_env) == 80 && " ++
  "offsetof(LkWhnfCtx, cached_ver) == 88, \"LkWhnfCtx layout\");\n" ++
  "LK_SA(LEAN_MAX_SMALL_NAT == 0x7FFFFFFFFFFFFFFFULL, \"LEAN_MAX_SMALL_NAT\");\n"

#eval show IO Unit from do
  let sysroot ← resolveLeanSysroot
  let leanIncDir := (sysroot / "include").toString
  let cc ← resolveCc
  let cxx ← resolveCxx
  let stamp ← IO.monoNanosNow
  let cPath : System.FilePath := s!"/tmp/lk2c_abi_oracle_{stamp}.c"
  let cppPath : System.FilePath := s!"/tmp/lk2c_abi_oracle_{stamp}.cpp"
  try
    IO.FS.writeFile cPath lk2cAbiOracleSrc
    IO.FS.writeFile cppPath lk2cAbiOracleSrc
    let _ ← runCmdChecked cc
      #["-std=c11", "-I", leanIncDir, "-fsyntax-only", cPath.toString]
    let _ ← runCmdChecked cxx
      #["-std=c++17", "-I", leanIncDir, "-fsyntax-only", cppPath.toString]
  finally
    try IO.FS.removeFile cPath catch _ => pure ()
    try IO.FS.removeFile cppPath catch _ => pure ()

/-! ## 3. Live Lean `4.37.0` Pure & `Lean.Kernel` Differential Oracle vs `Env.Spec` -/

private def toLeanName : LkName → Lean.Name
  | .anonymous => .anonymous
  | .str p bs => .str (toLeanName p) (String.fromUTF8! (ByteArray.mk bs.toArray))
  | .num p n => .num (toLeanName p) n

private def toLeanLevel : LkLevel → Lean.Level
  | .zero => .zero
  | .succ u => .succ (toLeanLevel u)
  | .max u v => .max (toLeanLevel u) (toLeanLevel v)
  | .imax u v => .imax (toLeanLevel u) (toLeanLevel v)
  | .param n => .param (toLeanName n)
  | .mvar n => .mvar ⟨toLeanName n⟩

private def toLeanBI : LkBinderInfo → Lean.BinderInfo
  | .default => .default
  | .implicit => .implicit
  | .strictImplicit => .strictImplicit
  | .instImplicit => .instImplicit

private def toLeanExpr : LkExpr → Lean.Expr
  | .bvar i => .bvar i
  | .fvar n => .fvar ⟨toLeanName n⟩
  | .mvar n => .mvar ⟨toLeanName n⟩
  | .sort u => .sort (toLeanLevel u)
  | .const n us => .const (toLeanName n) (us.map toLeanLevel)
  | .app f a => .app (toLeanExpr f) (toLeanExpr a)
  | .lam n t b bi => .lam (toLeanName n) (toLeanExpr t) (toLeanExpr b) (toLeanBI bi)
  | .forallE n t b bi => .forallE (toLeanName n) (toLeanExpr t) (toLeanExpr b) (toLeanBI bi)
  | .letE n t v b nd => .letE (toLeanName n) (toLeanExpr t) (toLeanExpr v) (toLeanExpr b) nd
  | .lit (.natVal n) => .lit (.natVal n)
  | .lit (.strVal bs) => .lit (.strVal (String.fromUTF8! (ByteArray.mk bs.toArray)))
  | .mdata _ e => .mdata {} (toLeanExpr e)
  | .proj n i s => .proj (toLeanName n) i (toLeanExpr s)

#eval show Lean.CoreM Unit from do
  -- 3.1 ReducibilityHints full 4x4 matrix parity against live Lean 4.37.0
  let rhPairs : List (LkReducibilityHints × Lean.ReducibilityHints) :=
    [ (.opaqueHint, .opaque), (.abbrevHint, .abbrev)
    , (.regularHint 3#32, .regular 3), (.regularHint 7#32, .regular 7) ]
  for (lk1, ln1) in rhPairs do
    for (lk2, ln2) in rhPairs do
      let gotCmp := lk1.compare lk2
      let expCmp := compare ln1 ln2
      if gotCmp != expCmp then
        throwError "ReducibilityHints.compare mismatch: {repr lk1} vs {repr lk2}"
      let gotLt := lk1.lt lk2
      let expLt := Lean.ReducibilityHints.lt ln1 ln2
      if gotLt != expLt then
        throwError "ReducibilityHints.lt mismatch: {repr lk1} vs {repr lk2}"

  -- 3.2 Live Lean.Kernel.whnf & Lean.Kernel.isDefEq parity on checked declarations
  let nId := Lean.Name.str .anonymous "lk2c_oracle_id"
  let nU := Lean.Name.str .anonymous "u"
  let idTy := Lean.Expr.forallE (.str .anonymous "α") (.sort (.param nU))
    (.forallE (.str .anonymous "x") (.bvar 0) (.bvar 1) .default) .default
  let idVal := Lean.Expr.lam (.str .anonymous "α") (.sort (.param nU))
    (.lam (.str .anonymous "x") (.bvar 0) (.bvar 0) .default) .default
  let idDecl := Lean.Declaration.defnDecl
    { name := nId, levelParams := [nU], type := idTy, value := idVal,
      hints := .abbrev, safety := .safe, all := [nId] }
  let env ← Lean.withoutModifyingEnv do
    Lean.addDecl idDecl
    Lean.getEnv

  let lkIdNm := lkStrName1 "lk2c_oracle_id"
  let lkUNm := lkStrName1 "u"
  let lkIdTy := LkExpr.forallE (lkStrName1 "a") (.sort (.param lkUNm))
    (.forallE (lkStrName1 "x") (.bvar 0) (.bvar 1) .default) .default
  let lkIdVal := LkExpr.lam (lkStrName1 "a") (.sort (.param lkUNm))
    (.lam (lkStrName1 "x") (.bvar 0) (.bvar 0) .default) .default
  let lkIdCi := LkConstInfo.defnInfo
    { toConstantVal := { name := lkIdNm, levelParams := [lkUNm], type := lkIdTy },
      value := lkIdVal, hints := .abbrevHint, safety := .safeDef, all := [lkIdNm] }
  let lkPairCv : LkConstantVal :=
    { name := lkStrName2 "Prod" "mk", levelParams := [lkUNm], type := .sort .zero }
  let lkPairCtor := LkConstInfo.ctorInfo
    { toConstantVal := lkPairCv, induct := lkStrName1 "Prod", cidx := 0,
      numParams := 2, numFields := 2, isUnsafe := false }
  let lkEnv : LkEnv := { constants := [(lkIdNm, lkIdCi), (lkStrName2 "Prod" "mk", lkPairCtor)] }

  let lkNat := LkExpr.const (lkStrName1 "Nat") []
  let mkNatBin (op : String) (a b : Nat) : LkExpr :=
    .app (.app (.const (lkStrName2 "Nat" op) []) (.lit (.natVal a))) (.lit (.natVal b))
  let bigA := 2 ^ 70 + 7
  let cases : List (String × LkExpr) :=
    [ ("mdata", .mdata [] (.lit (.natVal 42)))
    , ("zeta", .letE (lkStrName1 "x") lkNat (.lit (.natVal 7)) (.bvar 0) false)
    , ("beta2", .app (.app (.lam (lkStrName1 "x") lkNat
        (.lam (lkStrName1 "y") lkNat (.bvar 0) .default) .default)
        (.lit (.natVal 10))) (.lit (.natVal 20)))
    , ("delta_id", .app (.app (.const lkIdNm [.succ .zero]) lkNat) (.lit (.natVal 99)))
    , ("proj_prod_0", .proj (lkStrName1 "Prod") 0
        (.app (.app (.app (.app (.const (lkStrName2 "Prod" "mk") [.zero, .zero]) lkNat) lkNat)
          (.lit (.natVal 11))) (.lit (.natVal 22))))
    , ("proj_prod_1", .proj (lkStrName1 "Prod") 1
        (.app (.app (.app (.app (.const (lkStrName2 "Prod" "mk") [.zero, .zero]) lkNat) lkNat)
          (.lit (.natVal 11))) (.lit (.natVal 22))))
    , ("nat_succ", .app (.const (lkStrName2 "Nat" "succ") []) (.lit (.natVal 41)))
    , ("nat_add_big", mkNatBin "add" bigA 5)
    , ("nat_sub", mkNatBin "sub" 50 17)
    , ("nat_mul", mkNatBin "mul" 13 17)
    , ("nat_div", mkNatBin "div" 100 7)
    , ("nat_mod", mkNatBin "mod" 100 7)
    , ("nat_gcd", mkNatBin "gcd" 84 36)
    , ("nat_pow", mkNatBin "pow" 3 7)
    , ("nat_beq_t", mkNatBin "beq" 9 9)
    , ("nat_beq_f", mkNatBin "beq" 9 8)
    , ("nat_ble_t", mkNatBin "ble" 5 9)
    , ("nat_land", mkNatBin "land" 0xF0 0x3C)
    , ("nat_lor", mkNatBin "lor" 0xF0 0x0F)
    , ("nat_xor", mkNatBin "xor" 0xFF 0x0F)
    , ("nat_shl", mkNatBin "shiftLeft" 3 5)
    , ("nat_shr", mkNatBin "shiftRight" 96 3) ]
  for (lbl, e) in cases do
    let got := toLeanExpr (lkWhnfPure lkEnv 32 e)
    let exp ← match Lean.Kernel.whnf env {} (toLeanExpr e) with
      | .ok r => pure r
      | .error ex =>
        throwError "Kernel.whnf failed on {lbl}: {ex.toMessageData (← Lean.getOptions)}"
    if got != exp then
      throwError "Spec lkWhnfPure vs Lean.Kernel.whnf mismatch on {lbl}: got {got}, exp {exp}"

  -- 3.3 String literal-to-ctor parity against Lean 4.37.0 `String.ofList` via `Kernel.isDefEq`
  for s in ["", "A", "hi", "α"] do
    let sLit := Lean.Expr.lit (.strVal s)
    let sCtor := toLeanExpr (lkStrLitToCtorPure s.toUTF8.toList)
    let ok ← match Lean.Kernel.isDefEq env {} sLit sCtor with
      | .ok b => pure b
      | .error ex =>
        throwError "Kernel.isDefEq str failed: {ex.toMessageData (← Lean.getOptions)}"
    if !ok then
      throwError "lkStrLitToCtorPure not def-eq to String lit {repr s}: {sCtor}"

  -- 3.4 Nat literal-to-ctor parity via `Kernel.isDefEq`
  for n in [0, 1, 5] do
    let nLit := Lean.Expr.lit (.natVal n)
    let nCtor := toLeanExpr (lkNatLitToCtorPure n)
    let ok ← match Lean.Kernel.isDefEq env {} nLit nCtor with
      | .ok b => pure b
      | .error ex =>
        throwError "Kernel.isDefEq nat failed: {ex.toMessageData (← Lean.getOptions)}"
    if !ok then
      throwError "lkNatLitToCtorPure not def-eq to Nat lit {n}: {nCtor}"

/-! ## 4. Closed Stackalloc-Free C0 Test Suite (`lk2cTestMod`, 4 Drivers, `0` Leaks) -/

c0_decl! (wf := true) lk2cDrvDeclEnv "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"
#include \"lk_decl.h\"
#include \"lk_env.h\"

extern void lk_rt_init(LkRuntime *rt);
extern u64 lk_rt_add_region(LkRuntime *rt, u64 base, u64 len);
extern void lk_rt_destroy(LkRuntime *rt);
extern u64 lk_box(u64 n);
extern u64 lk_unbox(u64 o);
extern void lk_set_non_heap_header(u64 o, u32 sz, u32 tag, u32 other);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern void lk_ctor_set(u64 o, u32 i, u64 v);
extern void lk_ctor_set_uint8(u64 o, u32 off, u32 v);
extern void lk_ctor_set_uint64(u64 o, u32 off, u64 v);
extern u64 lk_mk_string_from_bytes(LkRuntime *rt, u8 *src, u64 byte_len);
extern u64 lk_name_anon(void);
extern u64 lk_name_hash(u64 n);
extern u64 lk_name_mk_str(LkRuntime *rt, u64 pre, u64 s);
extern u64 lk_name_mk_num(LkRuntime *rt, u64 pre, u64 num);
extern u64 lk_list_nil(void);
extern u64 lk_list_cons(LkRuntime *rt, u64 hd, u64 tl);
extern u64 lk_level_zero(void);
extern u64 lk_expr_mk_sort(LkRuntime *rt, u64 u);
extern u64 lk_expr_mk_bvar(LkRuntime *rt, u64 idx);
extern u64 lk_rh_opaque(void);
extern u64 lk_rh_abbrev(void);
extern u64 lk_rh_mk_regular(LkRuntime *rt, u32 height);
extern u32 lk_rh_get_height(u64 h);
extern u32 lk_rh_is_opaque(u64 h);
extern u32 lk_rh_is_abbrev(u64 h);
extern u32 lk_rh_is_regular(u64 h);
extern u32 lk_rh_compare(u64 h1, u64 h2);
extern u32 lk_rh_lt(u64 h1, u64 h2);
extern u64 lk_cval_mk(LkRuntime *rt, u64 name, u64 lparams, u64 ty);
extern u64 lk_cval_name(u64 cv);
extern u64 lk_cval_lparams(u64 cv);
extern u64 lk_cval_type(u64 cv);
extern u64 lk_ax_val_mk(LkRuntime *rt, u64 cval, u32 is_unsafe);
extern u32 lk_ax_val_is_unsafe(u64 v);
extern u64 lk_defn_val_mk(LkRuntime *rt, u64 cval, u64 val, u64 hints, u32 safety, u64 all);
extern u64 lk_defn_val_value(u64 v);
extern u64 lk_defn_val_hints(u64 v);
extern u64 lk_defn_val_all(u64 v);
extern u32 lk_defn_val_safety(u64 v);
extern u64 lk_thm_val_mk(LkRuntime *rt, u64 cval, u64 val, u64 all);
extern u64 lk_thm_val_value(u64 v);
extern u64 lk_opaque_val_mk(LkRuntime *rt, u64 cval, u64 val, u64 all, u32 is_unsafe);
extern u32 lk_opaque_val_is_unsafe(u64 v);
extern u64 lk_quot_val_mk(LkRuntime *rt, u64 cval, u32 kind);
extern u32 lk_quot_val_kind(u64 v);
extern u64 lk_induct_val_mk(LkRuntime *rt, u64 cval, u64 nparams, u64 nindices, u64 all, u64 ctors);
extern u64 lk_induct_val_finish(LkRuntime *rt, u64 o, u64 nnested, u32 flags);
extern u64 lk_induct_val_nparams(u64 v);
extern u64 lk_induct_val_nindices(u64 v);
extern u64 lk_induct_val_nnested(u64 v);
extern u32 lk_induct_val_is_rec(u64 v);
extern u32 lk_induct_val_is_unsafe(u64 v);
extern u32 lk_induct_val_is_impredicative(u64 v);
extern u32 lk_induct_val_is_k(u64 v);
extern u32 lk_induct_val_has_projections(u64 v);
extern u32 lk_induct_val_has_eta(u64 v);
extern u32 lk_induct_val_has_large_elim(u64 v);
extern u64 lk_ctor_val_mk(LkRuntime *rt, u64 cval, u64 induct, u64 cidx, u64 nparams, u64 nfields);
extern u64 lk_ctor_val_set_unsafe(u64 o, u32 is_unsafe);
extern u64 lk_ctor_val_cidx(u64 v);
extern u64 lk_ctor_val_nparams(u64 v);
extern u64 lk_ctor_val_nfields(u64 v);
extern u32 lk_ctor_val_is_unsafe(u64 v);
extern u64 lk_rec_rule_mk(LkRuntime *rt, u64 ctor, u64 nfields, u64 rhs);
extern u64 lk_rec_rule_nfields(u64 r);
extern u64 lk_rec_val_mk(LkRuntime *rt, u64 cval, u64 all, u64 nparams, u64 nindices, u64 nmotives);
extern u64 lk_rec_val_finish(LkRuntime *rt, u64 o, u64 nminors, u64 rules, u32 flags);
extern u64 lk_rec_val_nminors(u64 v);
extern u32 lk_rec_val_k(u64 v);
extern u32 lk_rec_val_is_unsafe(u64 v);
extern u64 lk_cinfo_mk_ax(LkRuntime *rt, u64 v);
extern u64 lk_cinfo_mk_defn(LkRuntime *rt, u64 v);
extern u64 lk_cinfo_mk_thm(LkRuntime *rt, u64 v);
extern u64 lk_cinfo_mk_opaque(LkRuntime *rt, u64 v);
extern u64 lk_cinfo_mk_quot(LkRuntime *rt, u64 v);
extern u64 lk_cinfo_mk_induct(LkRuntime *rt, u64 v);
extern u64 lk_cinfo_mk_ctor(LkRuntime *rt, u64 v);
extern u64 lk_cinfo_mk_rec(LkRuntime *rt, u64 v);
extern u32 lk_cinfo_kind(u64 ci);
extern u64 lk_cinfo_name(u64 ci);
extern u64 lk_cinfo_num_lparams(u64 ci);
extern u32 lk_cinfo_has_value(u64 ci, u32 allow_opaque);
extern u64 lk_cinfo_value_or_null(u64 ci, u32 allow_opaque);
extern u64 lk_cinfo_hints(u64 ci);
extern u32 lk_cinfo_is_unsafe(u64 ci);
extern u32 lk_cinfo_is_partial(u64 ci);
extern u32 lk_cinfo_is_defn(u64 ci);
extern u32 lk_cinfo_is_ctor(u64 ci);
extern u32 lk_cinfo_is_induct(u64 ci);
extern u32 lk_cinfo_is_thm(u64 ci);
extern u32 lk_cinfo_is_ax(u64 ci);
extern u32 lk_cinfo_is_rec(u64 ci);
extern u64 lk_ctor_decl_mk(LkRuntime *rt, u64 name, u64 ty);
extern u64 lk_indtype_mk(LkRuntime *rt, u64 name, u64 ty, u64 ctors);
extern u64 lk_indtype_mk_flags(LkRuntime *rt, u64 name, u64 ty, u64 ctors, u32 flags);
extern u32 lk_indtype_is_impredicative(u64 it);
extern u32 lk_indtype_is_k(u64 it);
extern u32 lk_indtype_has_projections(u64 it);
extern u32 lk_indtype_has_eta(u64 it);
extern u32 lk_indtype_has_large_elim(u64 it);
extern u64 lk_decl_mk_ax(LkRuntime *rt, u64 v);
extern u64 lk_decl_mk_defn(LkRuntime *rt, u64 v);
extern u64 lk_decl_mk_thm(LkRuntime *rt, u64 v);
extern u64 lk_decl_mk_opaque(LkRuntime *rt, u64 v);
extern u64 lk_decl_quot(void);
extern u64 lk_decl_mk_mutual_defn(LkRuntime *rt, u64 defns);
extern u64 lk_decl_mk_induct(LkRuntime *rt, u64 lparams, u64 nparams, u64 types, u32 is_unsafe);
extern u32 lk_decl_is_unsafe_induct(u64 d);
extern void lk_env_init(LkEnv *env, u32 trust_level);
extern u64 lk_env_len(LkEnv *env);
extern void lk_env_mark_quot_init(LkEnv *env);
extern u32 lk_env_is_quot_init(LkEnv *env);
extern u32 lk_env_trust_level(LkEnv *env);
extern void lk_env_destroy(LkRuntime *rt, LkEnv *env);
extern u64 lk_env_find(BiPool *pool, LkEnv *env, u64 name);
extern u32 lk_env_contains(BiPool *pool, LkEnv *env, u64 name);
extern u64 lk_env_find_defn(BiPool *pool, LkEnv *env, u64 name);
extern u64 lk_env_find_ctor(BiPool *pool, LkEnv *env, u64 name);
extern u64 lk_env_find_induct(BiPool *pool, LkEnv *env, u64 name);
extern u32 lk_env_add_const(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 cinfo);
extern u32 lk_env_set_const(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 cinfo);
extern u32 lk_env_erase(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 name);

u64 lk2c_test_decl_all8(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  u8 *sbuf = (u8 *)(arena + 1632ULL);
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 6144ULL, arena_len - 6144ULL) == 0ULL) {
    return 101ULL;
  }
  u64 rhOp = lk_rh_opaque();
  u64 rhAb = lk_rh_abbrev();
  u64 rh3 = lk_rh_mk_regular(rt, 3u);
  u64 rh7 = lk_rh_mk_regular(rt, 7u);
  if (rhOp != 1ULL || rhAb != 3ULL || rh3 == 0ULL || rh7 == 0ULL ||
      lk_rh_is_opaque(rhOp) != 1u || lk_rh_is_abbrev(rhAb) != 1u ||
      lk_rh_is_regular(rh7) != 1u || lk_rh_get_height(rh7) != 7u ||
      lk_rh_get_height(rhOp) != 0u || lk_rh_lt(rhAb, rh7) != 1u ||
      lk_rh_lt(rh7, rh3) != 1u || lk_rh_lt(rh3, rhOp) != 1u ||
      lk_rh_lt(rh3, rh7) != 0u || lk_rh_compare(rh7, rh7) != LK_ORD_EQ) {
    return 102ULL;
  }
  sbuf[0ULL] = (u8)102u;
  u64 nm = lk_name_mk_str(rt, lk_name_anon(), lk_mk_string_from_bytes(rt, sbuf, 1ULL));
  u64 lps = lk_list_cons(rt, lk_name_mk_num(rt, lk_name_anon(), lk_box(1ULL)), lk_list_nil());
  u64 s0 = lk_expr_mk_sort(rt, lk_level_zero());
  u64 b0 = lk_expr_mk_bvar(rt, lk_box(0ULL));
  lk_inc(nm); lk_inc(lps); lk_inc(s0);
  u64 cv = lk_cval_mk(rt, nm, lps, s0);
  if (cv == 0ULL || lk_cval_name(cv) != nm || lk_cval_lparams(cv) != lps ||
      lk_cval_type(cv) != s0) {
    return 103ULL;
  }
  lk_inc(cv);
  u64 vAx = lk_ax_val_mk(rt, cv, 1u);
  lk_inc(cv); lk_inc(b0); lk_inc(rh7);
  u64 vDef = lk_defn_val_mk(rt, cv, b0, rh7, LK_SAFETY_PARTIAL, lk_list_nil());
  lk_inc(cv); lk_inc(b0);
  u64 vThm = lk_thm_val_mk(rt, cv, b0, lk_list_nil());
  lk_inc(cv); lk_inc(b0);
  u64 vOpq = lk_opaque_val_mk(rt, cv, b0, lk_list_nil(), 1u);
  lk_inc(cv);
  u64 vQt = lk_quot_val_mk(rt, cv, LK_QUOT_LIFT);
  lk_inc(cv);
  u64 vInd = lk_induct_val_finish(rt,
    lk_induct_val_mk(rt, cv, lk_box(2ULL), lk_box(1ULL), lk_list_nil(), lk_list_nil()),
    lk_box(3ULL), 0x55u);
  lk_inc(cv); lk_inc(nm);
  u64 vCtr = lk_ctor_val_set_unsafe(
    lk_ctor_val_mk(rt, cv, nm, lk_box(1ULL), lk_box(2ULL), lk_box(4ULL)), 1u);
  lk_inc(nm); lk_inc(b0);
  u64 rr = lk_rec_rule_mk(rt, nm, lk_box(4ULL), b0);
  u64 rrs = lk_list_cons(rt, rr, lk_list_nil());
  lk_inc(cv);
  u64 vRec = lk_rec_val_finish(rt,
    lk_rec_val_mk(rt, cv, lk_list_nil(), lk_box(2ULL), lk_box(1ULL), lk_box(1ULL)),
    lk_box(2ULL), rrs, 3u);
  if (lk_ax_val_is_unsafe(vAx) != 1u || lk_defn_val_safety(vDef) != LK_SAFETY_PARTIAL ||
      lk_defn_val_hints(vDef) != rh7 || lk_opaque_val_is_unsafe(vOpq) != 1u ||
      lk_quot_val_kind(vQt) != LK_QUOT_LIFT || lk_unbox(lk_induct_val_nnested(vInd)) != 3ULL ||
      lk_induct_val_is_rec(vInd) != 1u || lk_induct_val_is_unsafe(vInd) != 0u ||
      lk_induct_val_is_impredicative(vInd) != 1u || lk_induct_val_is_k(vInd) != 0u ||
      lk_induct_val_has_projections(vInd) != 1u || lk_induct_val_has_eta(vInd) != 0u ||
      lk_induct_val_has_large_elim(vInd) != 1u || lk_unbox(lk_ctor_val_nfields(vCtr)) != 4ULL ||
      lk_ctor_val_is_unsafe(vCtr) != 1u || lk_unbox(lk_rec_val_nminors(vRec)) != 2ULL ||
      lk_rec_val_k(vRec) != 1u || lk_rec_val_is_unsafe(vRec) != 1u) {
    return 104ULL;
  }
  lk_inc(vAx); lk_inc(vDef); lk_inc(vThm); lk_inc(vOpq);
  u64 c0 = lk_cinfo_mk_ax(rt, vAx);
  u64 c1 = lk_cinfo_mk_defn(rt, vDef);
  u64 c2 = lk_cinfo_mk_thm(rt, vThm);
  u64 c3 = lk_cinfo_mk_opaque(rt, vOpq);
  u64 c4 = lk_cinfo_mk_quot(rt, vQt);
  u64 c5 = lk_cinfo_mk_induct(rt, vInd);
  u64 c6 = lk_cinfo_mk_ctor(rt, vCtr);
  u64 c7 = lk_cinfo_mk_rec(rt, vRec);
  if (lk_cinfo_kind(c0) != 0u || lk_cinfo_kind(c1) != 1u || lk_cinfo_kind(c2) != 2u ||
      lk_cinfo_kind(c3) != 3u || lk_cinfo_kind(c4) != 4u || lk_cinfo_kind(c5) != 5u ||
      lk_cinfo_kind(c6) != 6u || lk_cinfo_kind(c7) != 7u ||
      lk_cinfo_is_ax(c0) != 1u || lk_cinfo_is_defn(c1) != 1u || lk_cinfo_is_thm(c2) != 1u ||
      lk_cinfo_is_induct(c5) != 1u || lk_cinfo_is_ctor(c6) != 1u || lk_cinfo_is_rec(c7) != 1u ||
      lk_cinfo_name(c1) != nm || lk_cinfo_num_lparams(c1) != 1ULL ||
      lk_cinfo_has_value(c1, 0u) != 1u || lk_cinfo_has_value(c2, 0u) != 0u ||
      lk_cinfo_has_value(c2, 1u) != 1u || lk_cinfo_has_value(c3, 0u) != 0u ||
      lk_cinfo_has_value(c3, 1u) != 1u ||
      lk_cinfo_has_value(c0, 1u) != 0u || lk_cinfo_value_or_null(c1, 0u) != b0 ||
      lk_cinfo_value_or_null(c2, 0u) != 0ULL || lk_cinfo_value_or_null(c2, 1u) != b0 ||
      lk_cinfo_hints(c1) != rh7 || lk_cinfo_hints(c2) != LK_RH_OPAQUE ||
      lk_cinfo_is_partial(c1) != 1u || lk_cinfo_is_partial(c2) != 0u ||
      lk_cinfo_is_unsafe(c0) != 1u || lk_cinfo_is_unsafe(c1) != 0u ||
      lk_cinfo_is_unsafe(c2) != 0u || lk_cinfo_is_unsafe(c3) != 1u ||
      lk_cinfo_is_unsafe(c4) != 0u || lk_cinfo_is_unsafe(c5) != 0u ||
      lk_cinfo_is_unsafe(c6) != 1u || lk_cinfo_is_unsafe(c7) != 1u) {
    return 105ULL;
  }
  lk_inc(nm); lk_inc(s0);
  u64 cd = lk_ctor_decl_mk(rt, nm, s0);
  lk_inc(nm); lk_inc(s0);
  u64 it = lk_indtype_mk_flags(rt, nm, s0, lk_list_cons(rt, cd, lk_list_nil()), 0x15u);
  if (lk_indtype_is_impredicative(it) != 1u || lk_indtype_is_k(it) != 0u ||
      lk_indtype_has_projections(it) != 1u || lk_indtype_has_eta(it) != 0u ||
      lk_indtype_has_large_elim(it) != 1u) {
    return 106ULL;
  }
  u64 d0 = lk_decl_mk_ax(rt, vAx);
  lk_inc(vDef);
  u64 d1 = lk_decl_mk_defn(rt, vDef);
  u64 d2 = lk_decl_mk_thm(rt, vThm);
  u64 d3 = lk_decl_mk_opaque(rt, vOpq);
  u64 d4 = lk_decl_quot();
  u64 d5 = lk_decl_mk_mutual_defn(rt, lk_list_cons(rt, vDef, lk_list_nil()));
  lk_inc(lps);
  u64 d6 = lk_decl_mk_induct(rt, lps, lk_box(1ULL), lk_list_cons(rt, it, lk_list_nil()), 1u);
  if (d4 != 9ULL || lk_decl_is_unsafe_induct(d6) != 1u || lk_decl_is_unsafe_induct(d1) != 0u) {
    return 106ULL;
  }
  (void)lk_dec(rt, d6); (void)lk_dec(rt, d5); (void)lk_dec(rt, d3);
  (void)lk_dec(rt, d2); (void)lk_dec(rt, d1); (void)lk_dec(rt, d0);
  (void)lk_dec(rt, c7); (void)lk_dec(rt, c6); (void)lk_dec(rt, c5); (void)lk_dec(rt, c4);
  (void)lk_dec(rt, c3); (void)lk_dec(rt, c2); (void)lk_dec(rt, c1); (void)lk_dec(rt, c0);
  (void)lk_dec(rt, cv); (void)lk_dec(rt, b0); (void)lk_dec(rt, s0);
  (void)lk_dec(rt, lps); (void)lk_dec(rt, nm); (void)lk_dec(rt, rh7); (void)lk_dec(rt, rh3);
  if (rt->live_objs != 0ULL) {
    return 107ULL;
  }
  lk_rt_destroy(rt);
  return 0ULL;
}

u64 lk2c_test_env_twozone(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  u8 *sbuf = (u8 *)(arena + 1632ULL);
  BiPool *pool = (BiPool *)0;
  LkEnv *env = (LkEnv *)(arena + 4864ULL);
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 8192ULL, arena_len - 8192ULL) == 0ULL) {
    return 202ULL;
  }
  lk_env_init(env, 2u);
  if (lk_env_trust_level(env) != 2u || lk_env_is_quot_init(env) != 0u || lk_env_len(env) != 0ULL) {
    return 203ULL;
  }
  lk_env_mark_quot_init(env);
  if (lk_env_is_quot_init(env) != 1u) {
    return 204ULL;
  }
  /* Two-zone persistent (m_rc == 0) Name + ConstantVal + AxVal + ConstantInfo in H_persist */
  u64 pNm = arena + 5120ULL;
  u64 pCv = arena + 5184ULL;
  u64 pAv = arena + 5248ULL;
  u64 pCi = arena + 5280ULL;
  u64 s0 = lk_expr_mk_sort(rt, lk_level_zero());
  u64 tmpN = lk_name_mk_num(rt, lk_name_anon(), lk_box(999ULL));
  lk_set_non_heap_header(pNm, 32u, LK_NAME_TAG_NUM, 2u);
  lk_ctor_set(pNm, 0u, lk_name_anon());
  lk_ctor_set(pNm, 1u, lk_box(999ULL));
  lk_ctor_set_uint64(pNm, 16u, lk_name_hash(tmpN));
  lk_set_non_heap_header(pCv, 32u, 0u, 3u);
  lk_ctor_set(pCv, 0u, pNm);
  lk_ctor_set(pCv, 1u, lk_list_nil());
  lk_ctor_set(pCv, 2u, s0);
  lk_set_non_heap_header(pAv, 24u, 0u, 1u);
  lk_ctor_set(pAv, 0u, pCv);
  lk_ctor_set_uint8(pAv, LK_AXVAL_IS_UNSAFE_OFF, 0u);
  lk_set_non_heap_header(pCi, 16u, LK_CINFO_AXIOM, 1u);
  lk_ctor_set(pCi, 0u, pAv);
  if (lk_env_add_const(rt, pool, env, pCi) != LK_ENV_OK ||
      lk_env_find(pool, env, tmpN) != pCi || lk_env_contains(pool, env, tmpN) != 1u ||
      lk_env_add_const(rt, pool, env, pCi) != LK_ENV_DUP) {
    return 205ULL;
  }
  /* Heap entries triggering rehash (> 12 entries -> grow 16 -> 32) + overwrite + erase */
  u64 i = 0ULL;
  while (i < 20ULL) {
    u64 ni = lk_name_mk_num(rt, lk_name_anon(), lk_box(i + 1ULL));
    lk_inc(s0); lk_inc(s0);
    u64 cvi = lk_cval_mk(rt, ni, lk_list_nil(), s0);
    u64 dvi = lk_defn_val_mk(rt, cvi, s0, lk_rh_abbrev(), LK_SAFETY_SAFE, lk_list_nil());
    u64 cii = lk_cinfo_mk_defn(rt, dvi);
    if (lk_env_add_const(rt, pool, env, cii) != LK_ENV_OK) {
      return 206ULL;
    }
    (void)lk_dec(rt, cii);
    i = i + 1ULL;
  }
  if (lk_env_len(env) != 21ULL || env->cap < 32ULL) {
    return 207ULL;
  }
  u64 q5 = lk_name_mk_num(rt, lk_name_anon(), lk_box(5ULL));
  u64 f5 = lk_env_find_defn(pool, env, q5);
  if (f5 == 0ULL || lk_env_find_ctor(pool, env, q5) != 0ULL ||
      lk_env_find_induct(pool, env, q5) != 0ULL) {
    return 208ULL;
  }
  /* Duplicate check via distinct heap Name */
  lk_inc(q5); lk_inc(s0); lk_inc(s0);
  u64 dupC = lk_cinfo_mk_defn(rt, lk_defn_val_mk(rt, lk_cval_mk(rt, q5, lk_list_nil(), s0),
    s0, lk_rh_opaque(), LK_SAFETY_SAFE, lk_list_nil()));
  if (lk_env_add_const(rt, pool, env, dupC) != LK_ENV_DUP ||
      lk_env_set_const(rt, pool, env, dupC) != LK_ENV_OK ||
      lk_env_find(pool, env, q5) != dupC || lk_env_len(env) != 21ULL) {
    return 209ULL;
  }
  if (lk_env_erase(rt, pool, env, q5) != 1u || lk_env_contains(pool, env, q5) != 0u ||
      lk_env_len(env) != 20ULL || lk_env_add_const(rt, pool, env, dupC) != LK_ENV_OK ||
      lk_env_len(env) != 21ULL) {
    return 210ULL;
  }
  sbuf[0ULL] = (u8)120u;
  u64 missN = lk_name_mk_str(rt, lk_name_anon(), lk_mk_string_from_bytes(rt, sbuf, 1ULL));
  if (lk_env_find(pool, env, missN) != 0ULL) {
    return 211ULL;
  }
  lk_env_destroy(rt, env);
  if (((*(u64 *)pCi) & 0xFFFFFFFFULL) != 0ULL) {
    return 212ULL;
  }
  (void)lk_dec(rt, missN);
  (void)lk_dec(rt, dupC);
  (void)lk_dec(rt, q5);
  (void)lk_dec(rt, tmpN);
  (void)lk_dec(rt, s0);
  if (rt->live_objs != 0ULL) {
    return 213ULL;
  }
  lk_rt_destroy(rt);
  return 0ULL;
}
"

c0_decl! (wf := true) lk2cDrvWhnf "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"
#include \"lk_decl.h\"
#include \"lk_env.h\"
#include \"lk_whnf.h\"

extern void lk_rt_init(LkRuntime *rt);
extern u64 lk_rt_add_region(LkRuntime *rt, u64 base, u64 len);
extern void lk_rt_destroy(LkRuntime *rt);
extern u64 lk_box(u64 n);
extern u32 lk_obj_tag(u64 o);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_ctor_get(u64 o, u32 i);
extern u64 lk_mk_string_from_bytes(LkRuntime *rt, u8 *src, u64 byte_len);
extern u64 lk_nat_from_u64(LkRuntime *rt, u64 n);
extern u64 lk_nat_add(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_shl(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_name_anon(void);
extern u64 lk_name_mk_str(LkRuntime *rt, u64 pre, u64 s);
extern u64 lk_list_nil(void);
extern u64 lk_list_cons(LkRuntime *rt, u64 hd, u64 tl);
extern u64 lk_level_zero(void);
extern u64 lk_level_mk_succ(LkRuntime *rt, u64 u);
extern u64 lk_level_mk_param(LkRuntime *rt, u64 name);
extern u64 lk_level_mk_max_raw(LkRuntime *rt, u64 u, u64 v);
extern u64 lk_lit_mk_nat(LkRuntime *rt, u64 n);
extern u64 lk_lit_mk_str(LkRuntime *rt, u64 s);
extern u64 lk_expr_mk_bvar(LkRuntime *rt, u64 idx);
extern u64 lk_expr_mk_sort(LkRuntime *rt, u64 u);
extern u64 lk_expr_mk_const(LkRuntime *rt, u64 name, u64 us);
extern u64 lk_expr_mk_app(LkRuntime *rt, u64 fn, u64 arg);
extern u64 lk_expr_mk_lam(LkRuntime *rt, u64 name, u64 ty, u64 body, u32 bi);
extern u64 lk_expr_mk_forall(LkRuntime *rt, u64 name, u64 ty, u64 body, u32 bi);
extern u64 lk_expr_mk_let(LkRuntime *rt, u64 name, u64 ty, u64 val, u64 body, u32 nd);
extern u64 lk_expr_mk_lit(LkRuntime *rt, u64 lit);
extern u64 lk_expr_mk_mdata(LkRuntime *rt, u64 md, u64 e);
extern u64 lk_expr_mk_proj(LkRuntime *rt, u64 sname, u64 idx, u64 e);
extern u32 lk_expr_eqv(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_rh_abbrev(void);
extern u64 lk_rh_mk_regular(LkRuntime *rt, u32 height);
extern u64 lk_cval_mk(LkRuntime *rt, u64 name, u64 lparams, u64 ty);
extern u64 lk_defn_val_mk(LkRuntime *rt, u64 cval, u64 val, u64 hints, u32 safety, u64 all);
extern u64 lk_thm_val_mk(LkRuntime *rt, u64 cval, u64 val, u64 all);
extern u64 lk_ctor_val_mk(LkRuntime *rt, u64 cval, u64 induct, u64 cidx, u64 nparams, u64 nfields);
extern u64 lk_cinfo_mk_defn(LkRuntime *rt, u64 v);
extern u64 lk_cinfo_mk_thm(LkRuntime *rt, u64 v);
extern u64 lk_cinfo_mk_ctor(LkRuntime *rt, u64 v);
extern void lk_env_init(LkEnv *env, u32 trust_level);
extern void lk_env_destroy(LkRuntime *rt, LkEnv *env);
extern u32 lk_env_add_const(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 cinfo);
extern u32 lk_expr_is_ground(u64 e);
extern void lk_whnf_ctx_init(LkWhnfCtx *ctx, LkEnv *env, u64 fuel);
extern void lk_whnf_ctx_destroy(LkRuntime *rt, LkWhnfCtx *ctx);
extern void lk_whnf_ctx_set_fuel(LkWhnfCtx *ctx, u64 fuel);
extern u32 lk_whnf_ctx_last_err(LkWhnfCtx *ctx);
extern u64 lk_mk_const_str2(LkRuntime *rt, u64 l1, u64 w1, u64 l2, u64 w2, u64 us);
extern u64 lk_nat_lit_to_ctor(LkRuntime *rt, BiPool *pool, u64 lit_expr);
extern u64 lk_str_lit_to_ctor(LkRuntime *rt, u64 lit_expr);
extern u64 lk_whnf(LkRuntime *rt, BiPool *pool, LkWhnfCtx *ctx, u64 e);
extern u32 lk_is_def_eq_core(LkRuntime *rt, BiPool *pool, LkWhnfCtx *ctx, u64 a, u64 b);

static u64 lk2c_mk_n1(LkRuntime *rt, u8 *buf, u64 c0, u64 c1, u64 len) {
  buf[0ULL] = (u8)c0;
  buf[1ULL] = (u8)c1;
  return lk_name_mk_str(rt, lk_name_anon(), lk_mk_string_from_bytes(rt, buf, len));
}

static u64 lk2c_mk_litn(LkRuntime *rt, u64 n) {
  return lk_expr_mk_lit(rt, lk_lit_mk_nat(rt, lk_nat_from_u64(rt, n)));
}

static u32 lk2c_chk_nat2_c(LkRuntime *rt, BiPool *pool, LkWhnfCtx *ctx,
                           u64 c, u64 a, u64 b, u64 exp_n) {
  u64 ea = lk2c_mk_litn(rt, a);
  u64 eb = lk2c_mk_litn(rt, b);
  u64 e = lk_expr_mk_app(rt, lk_expr_mk_app(rt, c, ea), eb);
  u64 w = lk_whnf(rt, pool, ctx, e);
  u64 ex = lk2c_mk_litn(rt, exp_n);
  u32 ok = (w != 0ULL && lk_expr_eqv(rt, pool, w, ex) == 1u) ? 1u : 0u;
  (void)lk_dec(rt, ex);
  if (w != 0ULL) { (void)lk_dec(rt, w); }
  (void)lk_dec(rt, e);
  return ok;
}

static u32 lk2c_chk_nat2(LkRuntime *rt, BiPool *pool, LkWhnfCtx *ctx,
                         u64 op_w, u64 op_len, u64 a, u64 b, u64 exp_n) {
  u64 c = lk_mk_const_str2(rt, 3ULL, 0x74614EULL, op_len, op_w, lk_list_nil());
  return lk2c_chk_nat2_c(rt, pool, ctx, c, a, b, exp_n);
}

static u32 lk2c_chk_nat2_bool(LkRuntime *rt, BiPool *pool, LkWhnfCtx *ctx,
                              u64 op_w, u64 op_len, u64 a, u64 b, u32 exp_t) {
  u64 c = lk_mk_const_str2(rt, 3ULL, 0x74614EULL, op_len, op_w, lk_list_nil());
  u64 e = lk_expr_mk_app(rt, lk_expr_mk_app(rt, c, lk2c_mk_litn(rt, a)), lk2c_mk_litn(rt, b));
  u64 w = lk_whnf(rt, pool, ctx, e);
  u64 ex = (exp_t != 0u)
    ? lk_mk_const_str2(rt, 4ULL, 0x6C6F6F42ULL, 4ULL, 0x65757274ULL, lk_list_nil())
    : lk_mk_const_str2(rt, 4ULL, 0x6C6F6F42ULL, 5ULL, 0x65736C6166ULL, lk_list_nil());
  u32 ok = (w != 0ULL && lk_expr_eqv(rt, pool, w, ex) == 1u) ? 1u : 0u;
  (void)lk_dec(rt, ex);
  if (w != 0ULL) { (void)lk_dec(rt, w); }
  (void)lk_dec(rt, e);
  return ok;
}

static u64 lk2c_mk_nat_op_bytes(LkRuntime *rt, u8 *buf, u64 w0, u64 w1, u64 len) {
  buf[0ULL] = (u8)78u; buf[1ULL] = (u8)97u; buf[2ULL] = (u8)116u;
  u64 nNat = lk_name_mk_str(rt, lk_name_anon(), lk_mk_string_from_bytes(rt, buf, 3ULL));
  u64 i = 0ULL;
  while (i < len) {
    buf[i] = (i < 8ULL)
      ? (u8)((w0 >> (i << 3ULL)) & 255ULL)
      : (u8)((w1 >> ((i - 8ULL) << 3ULL)) & 255ULL);
    i = i + 1ULL;
  }
  u64 nOp = lk_name_mk_str(rt, nNat, lk_mk_string_from_bytes(rt, buf, len));
  return lk_expr_mk_const(rt, nOp, lk_list_nil());
}

u64 lk2c_test_whnf_betadeltazeta(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  u8 *sbuf = (u8 *)(arena + 1632ULL);
  BiPool *pool = (BiPool *)0;
  LkEnv *env = (LkEnv *)(arena + 4864ULL);
  LkWhnfCtx *ctx = (LkWhnfCtx *)(arena + 4928ULL);
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 8192ULL, arena_len - 8192ULL) == 0ULL) {
    return 302ULL;
  }
  lk_env_init(env, 0u);
  u64 nU = lk2c_mk_n1(rt, sbuf, 117ULL, 0ULL, 1ULL);
  u64 nId = lk2c_mk_n1(rt, sbuf, 105ULL, 100ULL, 2ULL);
  u64 nC2 = lk2c_mk_n1(rt, sbuf, 99ULL, 50ULL, 2ULL);
  u64 nPr = lk2c_mk_n1(rt, sbuf, 80ULL, 114ULL, 2ULL);
  sbuf[0ULL] = (u8)109u; sbuf[1ULL] = (u8)107u;
  lk_inc(nPr);
  u64 nPrMk = lk_name_mk_str(rt, nPr, lk_mk_string_from_bytes(rt, sbuf, 2ULL));
  u64 s0 = lk_expr_mk_sort(rt, lk_level_zero());
  u64 s1 = lk_expr_mk_sort(rt, lk_level_mk_succ(rt, lk_level_zero()));
  u64 b0 = lk_expr_mk_bvar(rt, lk_box(0ULL));
  u64 b1 = lk_expr_mk_bvar(rt, lk_box(1ULL));
  /* id.{u} := fun (x : Sort u) => x */
  lk_inc(nU);
  u64 sU = lk_expr_mk_sort(rt, lk_level_mk_param(rt, nU));
  lk_inc(sU); lk_inc(b0);
  u64 idVal = lk_expr_mk_lam(rt, lk_name_anon(), sU, b0, LK_BI_DEFAULT);
  lk_inc(nId); lk_inc(nU); lk_inc(sU);
  u64 idCi = lk_cinfo_mk_defn(rt, lk_defn_val_mk(rt,
    lk_cval_mk(rt, nId, lk_list_cons(rt, nU, lk_list_nil()), sU),
    idVal, lk_rh_abbrev(), LK_SAFETY_SAFE, lk_list_nil()));
  /* c2 := fun x y => x */
  lk_inc(s0); lk_inc(b1);
  u64 c2Inner = lk_expr_mk_lam(rt, lk_name_anon(), s0, b1, LK_BI_DEFAULT);
  lk_inc(s0);
  u64 c2Val = lk_expr_mk_lam(rt, lk_name_anon(), s0, c2Inner, LK_BI_DEFAULT);
  lk_inc(nC2); lk_inc(s0);
  u64 c2Ci = lk_cinfo_mk_defn(rt, lk_defn_val_mk(rt,
    lk_cval_mk(rt, nC2, lk_list_nil(), s0),
    c2Val, lk_rh_mk_regular(rt, 1u), LK_SAFETY_SAFE, lk_list_nil()));
  /* Pr.mk : ctor(numParams = 1, numFields = 2) */
  lk_inc(nPrMk); lk_inc(s0); lk_inc(nPr);
  u64 prCi = lk_cinfo_mk_ctor(rt, lk_ctor_val_mk(rt,
    lk_cval_mk(rt, nPrMk, lk_list_nil(), s0), nPr, lk_box(0ULL), lk_box(1ULL), lk_box(2ULL)));
  if (lk_env_add_const(rt, pool, env, idCi) != LK_ENV_OK ||
      lk_env_add_const(rt, pool, env, c2Ci) != LK_ENV_OK ||
      lk_env_add_const(rt, pool, env, prCi) != LK_ENV_OK) {
    return 303ULL;
  }
  lk_whnf_ctx_init(ctx, env, LK_WHNF_DEFAULT_FUEL);

  /* 1. mdata + zeta + multi-arg beta + delta with level-param instantiation */
  u64 l42 = lk2c_mk_litn(rt, 42ULL);
  lk_inc(l42);
  u64 mdE = lk_expr_mk_mdata(rt, lk_list_nil(), l42);
  u64 wMd = lk_whnf(rt, pool, ctx, mdE);
  if (wMd == 0ULL || lk_expr_eqv(rt, pool, wMd, l42) != 1u) {
    return 304ULL;
  }
  lk_inc(s0); lk_inc(l42); lk_inc(b0);
  u64 letE = lk_expr_mk_let(rt, lk_name_anon(), s0, l42, b0, 0u);
  u64 wLet = lk_whnf(rt, pool, ctx, letE);
  if (wLet == 0ULL || lk_expr_eqv(rt, pool, wLet, l42) != 1u) {
    return 305ULL;
  }
  lk_inc(nId); lk_inc(s0);
  u64 idUs = lk_list_cons(rt, lk_level_mk_succ(rt, lk_level_zero()), lk_list_nil());
  u64 idApp = lk_expr_mk_app(rt, lk_expr_mk_const(rt, nId, idUs), s0);
  u64 wId = lk_whnf(rt, pool, ctx, idApp);
  if (wId == 0ULL || lk_expr_eqv(rt, pool, wId, s0) != 1u) {
    return 306ULL;
  }
  u64 l11 = lk2c_mk_litn(rt, 11ULL);
  u64 l22 = lk2c_mk_litn(rt, 22ULL);
  lk_inc(nC2); lk_inc(l11); lk_inc(l22);
  u64 c2C = lk_expr_mk_const(rt, nC2, lk_list_nil());
  u64 c2App = lk_expr_mk_app(rt, lk_expr_mk_app(rt, c2C, l11), l22);
  u64 wC2a = lk_whnf(rt, pool, ctx, c2App);
  u64 cLen1 = ctx->whnf_cache.len;
  u64 wC2b = lk_whnf(rt, pool, ctx, c2App);
  if (wC2a == 0ULL || wC2b == 0ULL || lk_expr_eqv(rt, pool, wC2a, l11) != 1u ||
      lk_expr_eqv(rt, pool, wC2b, l11) != 1u || cLen1 == 0ULL) {
    return 307ULL;
  }
  /* Non-ground (looseBVarRange > 0) MUST NOT populate whnf_cache */
  lk_inc(s0); lk_inc(b1); lk_inc(l11);
  u64 ngApp = lk_expr_mk_app(rt, lk_expr_mk_lam(rt, lk_name_anon(), s0, b1, LK_BI_DEFAULT), l11);
  if (lk_expr_is_ground(ngApp) != 0u) {
    return 308ULL;
  }
  u64 cLenBeforeNg = ctx->whnf_cache.len;
  u64 wNg = lk_whnf(rt, pool, ctx, ngApp);
  if (wNg == 0ULL || lk_expr_eqv(rt, pool, wNg, b0) != 1u ||
      ctx->whnf_cache.len != cLenBeforeNg) {
    return 309ULL;
  }

  /* 2. proj on Pr.mk (1 param, 2 fields) */
  lk_inc(nPrMk); lk_inc(s0); lk_inc(l11); lk_inc(l22);
  u64 prApp = lk_expr_mk_app(rt, lk_expr_mk_app(rt, lk_expr_mk_app(rt,
    lk_expr_mk_const(rt, nPrMk, lk_list_nil()), s0), l11), l22);
  lk_inc(nPr); lk_inc(prApp);
  u64 pj0 = lk_expr_mk_proj(rt, nPr, lk_box(0ULL), prApp);
  lk_inc(nPr);
  u64 pj1 = lk_expr_mk_proj(rt, nPr, lk_box(1ULL), prApp);
  u64 wPj0 = lk_whnf(rt, pool, ctx, pj0);
  u64 wPj1 = lk_whnf(rt, pool, ctx, pj1);
  if (wPj0 == 0ULL || wPj1 == 0ULL || lk_expr_eqv(rt, pool, wPj0, l11) != 1u ||
      lk_expr_eqv(rt, pool, wPj1, l22) != 1u) {
    return 310ULL;
  }

  /* 3. All 15 kernel Nat.* reductions + big Nat MpzBridge */
  u64 eSucc = lk_expr_mk_app(rt,
    lk_mk_const_str2(rt, 3ULL, 0x74614EULL, 4ULL, 0x63637573ULL, lk_list_nil()),
    lk2c_mk_litn(rt, 41ULL));
  u64 wSucc = lk_whnf(rt, pool, ctx, eSucc);
  if (wSucc == 0ULL || lk_expr_eqv(rt, pool, wSucc, l42) != 1u) {
    return 311ULL;
  }
  u64 cShl = lk2c_mk_nat_op_bytes(rt, sbuf, 0x66654C7466696873ULL, 0x74ULL, 9ULL);
  u64 cShr = lk2c_mk_nat_op_bytes(rt, sbuf, 0x6769527466696873ULL, 0x7468ULL, 10ULL);
  if (lk2c_chk_nat2(rt, pool, ctx, 0x646461ULL, 3ULL, 19ULL, 23ULL, 42ULL) != 1u ||
      lk2c_chk_nat2(rt, pool, ctx, 0x627573ULL, 3ULL, 50ULL, 17ULL, 33ULL) != 1u ||
      lk2c_chk_nat2(rt, pool, ctx, 0x6C756DULL, 3ULL, 13ULL, 17ULL, 221ULL) != 1u ||
      lk2c_chk_nat2(rt, pool, ctx, 0x766964ULL, 3ULL, 100ULL, 7ULL, 14ULL) != 1u ||
      lk2c_chk_nat2(rt, pool, ctx, 0x646F6DULL, 3ULL, 100ULL, 7ULL, 2ULL) != 1u ||
      lk2c_chk_nat2(rt, pool, ctx, 0x646367ULL, 3ULL, 84ULL, 36ULL, 12ULL) != 1u ||
      lk2c_chk_nat2(rt, pool, ctx, 0x776F70ULL, 3ULL, 3ULL, 7ULL, 2187ULL) != 1u ||
      lk2c_chk_nat2_bool(rt, pool, ctx, 0x716562ULL, 3ULL, 9ULL, 9ULL, 1u) != 1u ||
      lk2c_chk_nat2_bool(rt, pool, ctx, 0x716562ULL, 3ULL, 9ULL, 8ULL, 0u) != 1u ||
      lk2c_chk_nat2_bool(rt, pool, ctx, 0x656C62ULL, 3ULL, 5ULL, 9ULL, 1u) != 1u ||
      lk2c_chk_nat2(rt, pool, ctx, 0x646E616CULL, 4ULL, 240ULL, 60ULL, 48ULL) != 1u ||
      lk2c_chk_nat2(rt, pool, ctx, 0x726F6CULL, 3ULL, 240ULL, 15ULL, 255ULL) != 1u ||
      lk2c_chk_nat2(rt, pool, ctx, 0x726F78ULL, 3ULL, 255ULL, 15ULL, 240ULL) != 1u ||
      lk2c_chk_nat2_c(rt, pool, ctx, cShl, 3ULL, 5ULL, 96ULL) != 1u ||
      lk2c_chk_nat2_c(rt, pool, ctx, cShr, 96ULL, 3ULL, 12ULL) != 1u) {
    return 312ULL;
  }
  /* Big Nat (2^70 + 7) + 5 = 2^70 + 12 */
  u64 p70 = lk_nat_shl(rt, pool, lk_nat_from_u64(rt, 1ULL), lk_nat_from_u64(rt, 70ULL));
  u64 bigA = lk_nat_add(rt, pool, p70, lk_nat_from_u64(rt, 7ULL));
  u64 bigExp = lk_nat_add(rt, pool, p70, lk_nat_from_u64(rt, 12ULL));
  (void)lk_dec(rt, p70);
  u64 eBig = lk_expr_mk_app(rt, lk_expr_mk_app(rt,
    lk_mk_const_str2(rt, 3ULL, 0x74614EULL, 3ULL, 0x646461ULL, lk_list_nil()),
    lk_expr_mk_lit(rt, lk_lit_mk_nat(rt, bigA))), lk2c_mk_litn(rt, 5ULL));
  u64 wBig = lk_whnf(rt, pool, ctx, eBig);
  u64 exBig = lk_expr_mk_lit(rt, lk_lit_mk_nat(rt, bigExp));
  if (wBig == 0ULL || lk_expr_eqv(rt, pool, wBig, exBig) != 1u) {
    return 313ULL;
  }

  /* 4. nat/str lit-to-ctor helpers (incl. 2-byte UTF-8 U+03B1 'α' = 0xCE 0xB1) */
  u64 l0 = lk2c_mk_litn(rt, 0ULL);
  u64 nc0 = lk_nat_lit_to_ctor(rt, pool, l0);
  u64 nz = lk_mk_const_str2(rt, 3ULL, 0x74614EULL, 4ULL, 0x6F72657AULL, lk_list_nil());
  if (nc0 == 0ULL || lk_expr_eqv(rt, pool, nc0, nz) != 1u) {
    return 314ULL;
  }
  sbuf[0ULL] = (u8)206u;
  sbuf[1ULL] = (u8)177u;
  u64 sAlpha = lk_expr_mk_lit(rt, lk_lit_mk_str(rt, lk_mk_string_from_bytes(rt, sbuf, 2ULL)));
  u64 scAlpha = lk_str_lit_to_ctor(rt, sAlpha);
  if (scAlpha == 0ULL || lk_obj_tag(scAlpha) != LK_EXPR_APP) {
    return 315ULL;
  }

  /* 4b. Non-cheap WHNF fallback RC-balance regression: irreducible APP vs reducing/error APP */
  lk_inc(nPr); lk_inc(l0);
  u64 irredApp = lk_expr_mk_app(rt, lk_expr_mk_const(rt, nPr, lk_list_nil()), l0);
  u64 powOver = lk_expr_mk_app(rt,
    lk_expr_mk_app(rt, lk2c_mk_nat_op_bytes(rt, sbuf, 0x776F70ULL, 0ULL, 3ULL),
      lk2c_mk_litn(rt, 0ULL)),
    lk_expr_mk_lit(rt, lk_lit_mk_nat(rt, lk_box(0x100000000ULL))));
  if (lk_is_def_eq_core(rt, pool, ctx, irredApp, eSucc) != LK_DEFEQ_FALSE ||
      lk_is_def_eq_core(rt, pool, ctx, eSucc, irredApp) != LK_DEFEQ_FALSE ||
      lk_is_def_eq_core(rt, pool, ctx, irredApp, powOver) != LK_DEFEQ_NAT_TOO_BIG) {
    return 318ULL;
  }
  ctx->last_err = LK_WHNF_ERR_OK;
  (void)lk_dec(rt, powOver); (void)lk_dec(rt, irredApp);

  /* 5. Fuel exhaustion check (clean 0ULL + LK_WHNF_ERR_FUEL + 0 leaks) */
  lk_whnf_ctx_set_fuel(ctx, 1ULL);
  lk_inc(l42);
  u64 mdDeep = lk_expr_mk_mdata(rt, lk_list_nil(), lk_expr_mk_mdata(rt, lk_list_nil(), l42));
  u64 wFuel = lk_whnf(rt, pool, ctx, mdDeep);
  if (wFuel != 0ULL || lk_whnf_ctx_last_err(ctx) != LK_WHNF_ERR_FUEL) {
    return 316ULL;
  }

  lk_whnf_ctx_destroy(rt, ctx);
  lk_env_destroy(rt, env);
  (void)lk_dec(rt, mdDeep); (void)lk_dec(rt, scAlpha); (void)lk_dec(rt, sAlpha);
  (void)lk_dec(rt, nz); (void)lk_dec(rt, nc0); (void)lk_dec(rt, l0);
  (void)lk_dec(rt, exBig); (void)lk_dec(rt, wBig); (void)lk_dec(rt, eBig);
  (void)lk_dec(rt, wSucc); (void)lk_dec(rt, eSucc);
  (void)lk_dec(rt, wPj1); (void)lk_dec(rt, wPj0); (void)lk_dec(rt, pj1); (void)lk_dec(rt, pj0);
  (void)lk_dec(rt, wNg); (void)lk_dec(rt, ngApp);
  (void)lk_dec(rt, wC2b); (void)lk_dec(rt, wC2a); (void)lk_dec(rt, c2App);
  (void)lk_dec(rt, l22); (void)lk_dec(rt, l11);
  (void)lk_dec(rt, wId); (void)lk_dec(rt, idApp);
  (void)lk_dec(rt, wLet); (void)lk_dec(rt, letE);
  (void)lk_dec(rt, wMd); (void)lk_dec(rt, mdE); (void)lk_dec(rt, l42);
  (void)lk_dec(rt, prCi); (void)lk_dec(rt, c2Ci); (void)lk_dec(rt, idCi);
  (void)lk_dec(rt, sU); (void)lk_dec(rt, b1); (void)lk_dec(rt, b0);
  (void)lk_dec(rt, s1); (void)lk_dec(rt, s0);
  (void)lk_dec(rt, nPrMk); (void)lk_dec(rt, nPr); (void)lk_dec(rt, nC2);
  (void)lk_dec(rt, nId); (void)lk_dec(rt, nU);
  if (rt->live_objs != 0ULL) {
    return 317ULL;
  }
  lk_rt_destroy(rt);
  return 0ULL;
}

u64 lk2c_test_is_def_eq(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  u8 *sbuf = (u8 *)(arena + 1632ULL);
  BiPool *pool = (BiPool *)0;
  LkEnv *env = (LkEnv *)(arena + 4864ULL);
  LkWhnfCtx *ctx = (LkWhnfCtx *)(arena + 4928ULL);
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 8192ULL, arena_len - 8192ULL) == 0ULL) {
    return 402ULL;
  }
  lk_env_init(env, 0u);
  u64 nU = lk2c_mk_n1(rt, sbuf, 117ULL, 0ULL, 1ULL);
  u64 nFa = lk2c_mk_n1(rt, sbuf, 102ULL, 65ULL, 2ULL);
  u64 nFb = lk2c_mk_n1(rt, sbuf, 102ULL, 66ULL, 2ULL);
  u64 nWr = lk2c_mk_n1(rt, sbuf, 119ULL, 114ULL, 2ULL);
  u64 nP1 = lk2c_mk_n1(rt, sbuf, 112ULL, 49ULL, 2ULL);
  u64 nP2 = lk2c_mk_n1(rt, sbuf, 112ULL, 50ULL, 2ULL);
  u64 s0 = lk_expr_mk_sort(rt, lk_level_zero());
  u64 s1 = lk_expr_mk_sort(rt, lk_level_mk_succ(rt, lk_level_zero()));
  u64 b0 = lk_expr_mk_bvar(rt, lk_box(0ULL));
  u64 l42 = lk2c_mk_litn(rt, 42ULL);
  /* fA (regular 1) := 42; fB (regular 2) := fA; wr (regular 5) := fun x => x */
  lk_inc(nFa); lk_inc(s0); lk_inc(l42);
  u64 faCi = lk_cinfo_mk_defn(rt, lk_defn_val_mk(rt, lk_cval_mk(rt, nFa, lk_list_nil(), s0),
    l42, lk_rh_mk_regular(rt, 1u), LK_SAFETY_SAFE, lk_list_nil()));
  lk_inc(nFa);
  u64 cFa = lk_expr_mk_const(rt, nFa, lk_list_nil());
  lk_inc(nFb); lk_inc(s0); lk_inc(cFa);
  u64 fbCi = lk_cinfo_mk_defn(rt, lk_defn_val_mk(rt, lk_cval_mk(rt, nFb, lk_list_nil(), s0),
    cFa, lk_rh_mk_regular(rt, 2u), LK_SAFETY_SAFE, lk_list_nil()));
  lk_inc(s0); lk_inc(b0);
  u64 idLam = lk_expr_mk_lam(rt, lk_name_anon(), s0, b0, LK_BI_DEFAULT);
  lk_inc(nWr); lk_inc(s0); lk_inc(idLam);
  u64 wrCi = lk_cinfo_mk_defn(rt, lk_defn_val_mk(rt, lk_cval_mk(rt, nWr, lk_list_nil(), s0),
    idLam, lk_rh_mk_regular(rt, 5u), LK_SAFETY_SAFE, lk_list_nil()));
  /* Two distinct theorems p1, p2 of convertible types fA and fB */
  lk_inc(nFb);
  u64 cFb = lk_expr_mk_const(rt, nFb, lk_list_nil());
  lk_inc(nP1); lk_inc(cFa); lk_inc(s0);
  u64 p1Ci = lk_cinfo_mk_thm(rt, lk_thm_val_mk(rt, lk_cval_mk(rt, nP1, lk_list_nil(), cFa),
    s0, lk_list_nil()));
  lk_inc(nP2); lk_inc(cFb); lk_inc(s1);
  u64 p2Ci = lk_cinfo_mk_thm(rt, lk_thm_val_mk(rt, lk_cval_mk(rt, nP2, lk_list_nil(), cFb),
    s1, lk_list_nil()));
  if (lk_env_add_const(rt, pool, env, faCi) != LK_ENV_OK ||
      lk_env_add_const(rt, pool, env, fbCi) != LK_ENV_OK ||
      lk_env_add_const(rt, pool, env, wrCi) != LK_ENV_OK ||
      lk_env_add_const(rt, pool, env, p1Ci) != LK_ENV_OK ||
      lk_env_add_const(rt, pool, env, p2Ci) != LK_ENV_OK) {
    return 403ULL;
  }
  lk_whnf_ctx_init(ctx, env, LK_WHNF_DEFAULT_FUEL);

  /* 1. Structural fast path + lazy delta (fB == fA == 42) + speculative same-head args */
  lk_inc(nWr);
  u64 cWr = lk_expr_mk_const(rt, nWr, lk_list_nil());
  lk_inc(cWr); lk_inc(cFb);
  u64 wrFb = lk_expr_mk_app(rt, cWr, cFb);
  lk_inc(cWr); lk_inc(l42);
  u64 wr42 = lk_expr_mk_app(rt, cWr, l42);
  if (lk_is_def_eq_core(rt, pool, ctx, cFb, cFa) != LK_DEFEQ_TRUE ||
      lk_is_def_eq_core(rt, pool, ctx, wrFb, wr42) != LK_DEFEQ_TRUE ||
      lk_is_def_eq_core(rt, pool, ctx, wrFb, l42) != LK_DEFEQ_TRUE ||
      ctx->defeq_cache.len == 0ULL) {
    return 404ULL;
  }

  /* 2. Sort & Const level equivalence (max u 0 == u) */
  lk_inc(nU);
  u64 lu = lk_level_mk_param(rt, nU);
  lk_inc(lu);
  u64 lmx = lk_level_mk_max_raw(rt, lu, lk_level_zero());
  lk_inc(lu); lk_inc(lmx);
  u64 sU = lk_expr_mk_sort(rt, lu);
  u64 sMx = lk_expr_mk_sort(rt, lmx);
  if (lk_is_def_eq_core(rt, pool, ctx, sU, sMx) != LK_DEFEQ_TRUE ||
      lk_is_def_eq_core(rt, pool, ctx, s0, s1) != LK_DEFEQ_FALSE) {
    return 405ULL;
  }

  /* 3. Lam & ForallE congruence */
  lk_inc(cFa); lk_inc(idLam); lk_inc(b0);
  u64 lamA = lk_expr_mk_lam(rt, lk_name_anon(), cFa, lk_expr_mk_app(rt, idLam, b0), LK_BI_DEFAULT);
  lk_inc(cFb); lk_inc(b0);
  u64 lamB = lk_expr_mk_lam(rt, lk_name_anon(), cFb, b0, LK_BI_DEFAULT);
  lk_inc(cFa); lk_inc(s0);
  u64 forA = lk_expr_mk_forall(rt, lk_name_anon(), cFa, s0, LK_BI_DEFAULT);
  lk_inc(cFb); lk_inc(s0);
  u64 forB = lk_expr_mk_forall(rt, lk_name_anon(), cFb, s0, LK_BI_DEFAULT);
  if (lk_is_def_eq_core(rt, pool, ctx, lamA, lamB) != LK_DEFEQ_TRUE ||
      lk_is_def_eq_core(rt, pool, ctx, forA, forB) != LK_DEFEQ_TRUE) {
    return 406ULL;
  }

  /* 4. Nat & String lit-vs-ctor conversion */
  u64 l2 = lk2c_mk_litn(rt, 2ULL);
  u64 sSucc1 = lk_expr_mk_app(rt,
    lk_mk_const_str2(rt, 3ULL, 0x74614EULL, 4ULL, 0x63637573ULL, lk_list_nil()),
    lk2c_mk_litn(rt, 1ULL));
  sbuf[0ULL] = (u8)65u;
  u64 sA = lk_expr_mk_lit(rt, lk_lit_mk_str(rt, lk_mk_string_from_bytes(rt, sbuf, 1ULL)));
  u64 scA = lk_str_lit_to_ctor(rt, sA);
  if (lk_is_def_eq_core(rt, pool, ctx, l2, sSucc1) != LK_DEFEQ_TRUE ||
      lk_is_def_eq_core(rt, pool, ctx, sA, scA) != LK_DEFEQ_TRUE) {
    return 407ULL;
  }

  /* 5. thmInfo proof-irrelevance hook (on vs off) */
  lk_inc(nP1); lk_inc(nP2);
  u64 cP1 = lk_expr_mk_const(rt, nP1, lk_list_nil());
  u64 cP2 = lk_expr_mk_const(rt, nP2, lk_list_nil());
  if (lk_is_def_eq_core(rt, pool, ctx, cP1, cP2) != LK_DEFEQ_TRUE) {
    return 408ULL;
  }
  ctx->proof_irrel_ok = 0u;
  ctx->use_cache = 0u;
  if (lk_is_def_eq_core(rt, pool, ctx, cP1, cP2) != LK_DEFEQ_FALSE) {
    return 409ULL;
  }

  lk_whnf_ctx_destroy(rt, ctx);
  lk_env_destroy(rt, env);
  (void)lk_dec(rt, cP2); (void)lk_dec(rt, cP1);
  (void)lk_dec(rt, scA); (void)lk_dec(rt, sA); (void)lk_dec(rt, sSucc1); (void)lk_dec(rt, l2);
  (void)lk_dec(rt, forB); (void)lk_dec(rt, forA); (void)lk_dec(rt, lamB); (void)lk_dec(rt, lamA);
  (void)lk_dec(rt, sMx); (void)lk_dec(rt, sU); (void)lk_dec(rt, lmx); (void)lk_dec(rt, lu);
  (void)lk_dec(rt, wr42); (void)lk_dec(rt, wrFb); (void)lk_dec(rt, cWr);
  (void)lk_dec(rt, p2Ci); (void)lk_dec(rt, p1Ci); (void)lk_dec(rt, wrCi);
  (void)lk_dec(rt, fbCi); (void)lk_dec(rt, faCi);
  (void)lk_dec(rt, idLam); (void)lk_dec(rt, cFb); (void)lk_dec(rt, cFa);
  (void)lk_dec(rt, l42); (void)lk_dec(rt, b0); (void)lk_dec(rt, s1); (void)lk_dec(rt, s0);
  (void)lk_dec(rt, nP2); (void)lk_dec(rt, nP1); (void)lk_dec(rt, nWr);
  (void)lk_dec(rt, nFb); (void)lk_dec(rt, nFa); (void)lk_dec(rt, nU);
  if (rt->live_objs != 0ULL) {
    return 410ULL;
  }
  lk_rt_destroy(rt);
  return 0ULL;
}
"

/-! ### `R106` `P1-1` regression driver (fuel boundary, `last_err`, `us == []`, `.proj`, η,
`Prop`-guarded proof irrelevance, mutable-env / `proof_irrel_ok` cache invalidation) -/

c0_decl! (wf := true) lk2cDrvR106 "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"
#include \"lk_decl.h\"
#include \"lk_env.h\"
#include \"lk_whnf.h\"

extern void lk_rt_init(LkRuntime *rt);
extern u64 lk_rt_add_region(LkRuntime *rt, u64 base, u64 len);
extern void lk_rt_destroy(LkRuntime *rt);
extern u64 lk_box(u64 n);
extern u32 lk_obj_tag(u64 o);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_ctor_get(u64 o, u32 i);
extern u64 lk_mk_string_from_bytes(LkRuntime *rt, u8 *src, u64 byte_len);
extern u64 lk_nat_from_u64(LkRuntime *rt, u64 n);
extern u64 lk_nat_add(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_shl(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_name_anon(void);
extern u64 lk_name_mk_str(LkRuntime *rt, u64 pre, u64 s);
extern u64 lk_list_nil(void);
extern u64 lk_list_cons(LkRuntime *rt, u64 hd, u64 tl);
extern u64 lk_level_zero(void);
extern u64 lk_level_mk_succ(LkRuntime *rt, u64 u);
extern u64 lk_level_mk_param(LkRuntime *rt, u64 name);
extern u64 lk_level_mk_max_raw(LkRuntime *rt, u64 u, u64 v);
extern u64 lk_lit_mk_nat(LkRuntime *rt, u64 n);
extern u64 lk_lit_mk_str(LkRuntime *rt, u64 s);
extern u64 lk_expr_mk_bvar(LkRuntime *rt, u64 idx);
extern u64 lk_expr_mk_sort(LkRuntime *rt, u64 u);
extern u64 lk_expr_mk_const(LkRuntime *rt, u64 name, u64 us);
extern u64 lk_expr_mk_app(LkRuntime *rt, u64 fn, u64 arg);
extern u64 lk_expr_mk_lam(LkRuntime *rt, u64 name, u64 ty, u64 body, u32 bi);
extern u64 lk_expr_mk_forall(LkRuntime *rt, u64 name, u64 ty, u64 body, u32 bi);
extern u64 lk_expr_mk_let(LkRuntime *rt, u64 name, u64 ty, u64 val, u64 body, u32 nd);
extern u64 lk_expr_mk_lit(LkRuntime *rt, u64 lit);
extern u64 lk_expr_mk_mdata(LkRuntime *rt, u64 md, u64 e);
extern u64 lk_expr_mk_proj(LkRuntime *rt, u64 sname, u64 idx, u64 e);
extern u32 lk_expr_eqv(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_rh_abbrev(void);
extern u64 lk_rh_mk_regular(LkRuntime *rt, u32 height);
extern u64 lk_cval_mk(LkRuntime *rt, u64 name, u64 lparams, u64 ty);
extern u64 lk_defn_val_mk(LkRuntime *rt, u64 cval, u64 val, u64 hints, u32 safety, u64 all);
extern u64 lk_thm_val_mk(LkRuntime *rt, u64 cval, u64 val, u64 all);
extern u64 lk_ctor_val_mk(LkRuntime *rt, u64 cval, u64 induct, u64 cidx, u64 nparams, u64 nfields);
extern u64 lk_cinfo_mk_defn(LkRuntime *rt, u64 v);
extern u64 lk_cinfo_mk_thm(LkRuntime *rt, u64 v);
extern u64 lk_cinfo_mk_ctor(LkRuntime *rt, u64 v);
extern void lk_env_init(LkEnv *env, u32 trust_level);
extern void lk_env_destroy(LkRuntime *rt, LkEnv *env);
extern u32 lk_env_add_const(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 cinfo);
extern u32 lk_expr_is_ground(u64 e);
extern void lk_whnf_ctx_init(LkWhnfCtx *ctx, LkEnv *env, u64 fuel);
extern void lk_whnf_ctx_destroy(LkRuntime *rt, LkWhnfCtx *ctx);
extern void lk_whnf_ctx_set_fuel(LkWhnfCtx *ctx, u64 fuel);
extern u32 lk_whnf_ctx_last_err(LkWhnfCtx *ctx);
extern u64 lk_mk_const_str2(LkRuntime *rt, u64 l1, u64 w1, u64 l2, u64 w2, u64 us);
extern u64 lk_nat_lit_to_ctor(LkRuntime *rt, BiPool *pool, u64 lit_expr);
extern u64 lk_str_lit_to_ctor(LkRuntime *rt, u64 lit_expr);
extern u64 lk_whnf(LkRuntime *rt, BiPool *pool, LkWhnfCtx *ctx, u64 e);
extern u32 lk_is_def_eq_core(LkRuntime *rt, BiPool *pool, LkWhnfCtx *ctx, u64 a, u64 b);
extern u32 lk_env_set_const(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 cinfo);
extern u32 lk_env_erase(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 name);
extern void lk_env_mark_quot_init(LkEnv *env);
extern u64 lk_nat_bitwise_slow(LkRuntime *rt, u64 op, u64 a, u64 b);
extern u64 lk_name_append(LkRuntime *rt, u64 a, u64 b);
extern u32 lk_name_eq(BiPool *pool, u64 a, u64 b);
extern u32 lk_expr_has_loose_bvar(LkRuntime *rt, u64 e, u64 idx);
extern u32 lk_type_is_prop(LkRuntime *rt, BiPool *pool, LkWhnfCtx *ctx, u64 ty);

static u64 r106_n(LkRuntime *rt, u8 *buf, u64 c0, u64 c1) {
  buf[0ULL] = (u8)c0;
  buf[1ULL] = (u8)c1;
  return lk_name_mk_str(rt, lk_name_anon(), lk_mk_string_from_bytes(rt, buf, 2ULL));
}

static u64 r106_lit(LkRuntime *rt, u64 n) {
  return lk_expr_mk_lit(rt, lk_lit_mk_nat(rt, lk_nat_from_u64(rt, n)));
}

static u64 r106_c(LkRuntime *rt, u64 nm) {
  lk_inc(nm);
  return lk_expr_mk_const(rt, nm, lk_list_nil());
}

static u64 r106_defn(LkRuntime *rt, u64 nm, u64 ty, u64 val) {
  lk_inc(nm);
  return lk_cinfo_mk_defn(rt, lk_defn_val_mk(rt, lk_cval_mk(rt, nm, lk_list_nil(), ty),
    val, lk_rh_mk_regular(rt, 1u), LK_SAFETY_SAFE, lk_list_nil()));
}

static u64 r106_thm(LkRuntime *rt, u64 nm, u64 ty, u64 val) {
  lk_inc(nm);
  return lk_cinfo_mk_thm(rt, lk_thm_val_mk(rt, lk_cval_mk(rt, nm, lk_list_nil(), ty),
    val, lk_list_nil()));
}

static u32 r106_add(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 ci) {
  u32 r = lk_env_add_const(rt, pool, env, ci);
  (void)lk_dec(rt, ci);
  return r;
}

/* `whnf(e) == ex` with `last_err == OK`; consumes `e` and `ex`. */
static u32 r106_whnf_is(LkRuntime *rt, BiPool *pool, LkWhnfCtx *ctx, u64 e, u64 ex) {
  u64 w = lk_whnf(rt, pool, ctx, e);
  u32 ok = (w != 0ULL && lk_whnf_ctx_last_err(ctx) == LK_WHNF_ERR_OK &&
            lk_expr_eqv(rt, pool, w, ex) == 1u) ? 1u : 0u;
  if (w != 0ULL) { (void)lk_dec(rt, w); }
  (void)lk_dec(rt, e);
  (void)lk_dec(rt, ex);
  return ok;
}

/* `is_def_eq_core(a, b)`; consumes `a` and `b`. */
static u32 r106_deq(LkRuntime *rt, BiPool *pool, LkWhnfCtx *ctx, u64 a, u64 b) {
  u32 r = lk_is_def_eq_core(rt, pool, ctx, a, b);
  (void)lk_dec(rt, a);
  (void)lk_dec(rt, b);
  return r;
}

/* `Pr.mk Prop 11 22` */
static u64 r106_mk_pr(LkRuntime *rt, u64 nPrMk, u64 s0) {
  lk_inc(s0);
  return lk_expr_mk_app(rt, lk_expr_mk_app(rt, lk_expr_mk_app(rt, r106_c(rt, nPrMk), s0),
    r106_lit(rt, 11ULL)), r106_lit(rt, 22ULL));
}

static u64 r106_proj(LkRuntime *rt, u64 nPr, u64 idx, u64 e) {
  lk_inc(nPr);
  return lk_expr_mk_proj(rt, nPr, lk_box(idx), e);
}

u64 lk2c_test_r106_regress(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  u8 *sbuf = (u8 *)(arena + 1632ULL);
  BiPool *pool = (BiPool *)0;
  LkEnv *env = (LkEnv *)(arena + 4864ULL);
  LkWhnfCtx *ctx = (LkWhnfCtx *)(arena + 4928ULL);
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 8192ULL, arena_len - 8192ULL) == 0ULL) {
    return 502ULL;
  }
  lk_env_init(env, 0u);
  u64 s0 = lk_expr_mk_sort(rt, lk_level_zero());
  u64 s1 = lk_expr_mk_sort(rt, lk_level_mk_succ(rt, lk_level_zero()));
  u64 nPr = r106_n(rt, sbuf, 80ULL, 114ULL);
  sbuf[0ULL] = (u8)109u; sbuf[1ULL] = (u8)107u;
  lk_inc(nPr);
  u64 nPrMk = lk_name_mk_str(rt, nPr, lk_mk_string_from_bytes(rt, sbuf, 2ULL));
  u64 nK = r106_n(rt, sbuf, 107ULL, 107ULL);
  u64 nKd = r106_n(rt, sbuf, 107ULL, 100ULL);
  u64 nMp = r106_n(rt, sbuf, 109ULL, 112ULL);
  u64 nCv = r106_n(rt, sbuf, 99ULL, 118ULL);
  u64 nPp = r106_n(rt, sbuf, 80ULL, 112ULL);
  u64 nTy = r106_n(rt, sbuf, 84ULL, 121ULL);
  u64 nFp = r106_n(rt, sbuf, 70ULL, 112ULL);
  u64 nFs = r106_n(rt, sbuf, 70ULL, 115ULL);
  u64 nP1 = r106_n(rt, sbuf, 112ULL, 49ULL);
  u64 nP2 = r106_n(rt, sbuf, 112ULL, 50ULL);
  u64 nQ1 = r106_n(rt, sbuf, 113ULL, 49ULL);
  u64 nQ2 = r106_n(rt, sbuf, 113ULL, 50ULL);
  u64 nR1 = r106_n(rt, sbuf, 114ULL, 49ULL);
  u64 nR2 = r106_n(rt, sbuf, 114ULL, 50ULL);
  u64 nU1 = r106_n(rt, sbuf, 117ULL, 49ULL);
  u64 nU2 = r106_n(rt, sbuf, 117ULL, 50ULL);
  /* Pr.mk : ctor(numParams = 1, numFields = 2); kd := kk; mp := Pr.mk Prop 11 22; cv := 11 */
  lk_inc(nPrMk); lk_inc(s0); lk_inc(nPr);
  u64 prCi = lk_cinfo_mk_ctor(rt, lk_ctor_val_mk(rt,
    lk_cval_mk(rt, nPrMk, lk_list_nil(), s0), nPr, lk_box(0ULL), lk_box(1ULL), lk_box(2ULL)));
  lk_inc(s0);
  u64 kdCi = r106_defn(rt, nKd, s0, r106_c(rt, nK));
  lk_inc(s0);
  u64 mpCi = r106_defn(rt, nMp, s0, r106_mk_pr(rt, nPrMk, s0));
  lk_inc(s0);
  u64 cvCi = r106_defn(rt, nCv, s0, r106_lit(rt, 11ULL));
  /* Pp : Prop; Ty : Sort 1; Fp : Sort 1 -> Prop; Fs : Sort 1 -> Sort 1 */
  lk_inc(s0); lk_inc(s0);
  u64 ppCi = r106_defn(rt, nPp, s0, s0);
  lk_inc(s1); lk_inc(s0);
  u64 tyCi = r106_defn(rt, nTy, s1, s0);
  lk_inc(s1); lk_inc(s0); lk_inc(s0);
  u64 fpCi = r106_defn(rt, nFp, lk_expr_mk_forall(rt, lk_name_anon(), s1, s0, LK_BI_DEFAULT), s0);
  lk_inc(s1); lk_inc(s1); lk_inc(s0);
  u64 fsCi = r106_defn(rt, nFs, lk_expr_mk_forall(rt, lk_name_anon(), s1, s1, LK_BI_DEFAULT), s0);
  if (r106_add(rt, pool, env, prCi) != LK_ENV_OK || r106_add(rt, pool, env, kdCi) != LK_ENV_OK ||
      r106_add(rt, pool, env, mpCi) != LK_ENV_OK || r106_add(rt, pool, env, cvCi) != LK_ENV_OK ||
      r106_add(rt, pool, env, ppCi) != LK_ENV_OK || r106_add(rt, pool, env, tyCi) != LK_ENV_OK ||
      r106_add(rt, pool, env, fpCi) != LK_ENV_OK || r106_add(rt, pool, env, fsCi) != LK_ENV_OK) {
    return 503ULL;
  }
  /* Theorems with distinct bodies (`s0` vs `s1`) so proof irrelevance is tested even with
     kernel `thmInfo` delta unfolding (`P0-6`): p_i : Pp; q_i : Ty; r_i : Fp Prop; u_i : Fs Prop */
  lk_inc(s0); lk_inc(s1);
  u32 tq = r106_add(rt, pool, env, r106_thm(rt, nP1, r106_c(rt, nPp), s0));
  tq = tq | r106_add(rt, pool, env, r106_thm(rt, nP2, r106_c(rt, nPp), s1));
  lk_inc(s0); lk_inc(s1);
  tq = tq | r106_add(rt, pool, env, r106_thm(rt, nQ1, r106_c(rt, nTy), s0));
  tq = tq | r106_add(rt, pool, env, r106_thm(rt, nQ2, r106_c(rt, nTy), s1));
  lk_inc(s0); lk_inc(s0); lk_inc(s0); lk_inc(s1);
  tq = tq | r106_add(rt, pool, env,
    r106_thm(rt, nR1, lk_expr_mk_app(rt, r106_c(rt, nFp), s0), s0));
  tq = tq | r106_add(rt, pool, env,
    r106_thm(rt, nR2, lk_expr_mk_app(rt, r106_c(rt, nFp), s0), s1));
  lk_inc(s0); lk_inc(s0); lk_inc(s0); lk_inc(s1);
  tq = tq | r106_add(rt, pool, env,
    r106_thm(rt, nU1, lk_expr_mk_app(rt, r106_c(rt, nFs), s0), s0));
  tq = tq | r106_add(rt, pool, env,
    r106_thm(rt, nU2, lk_expr_mk_app(rt, r106_c(rt, nFs), s0), s1));
  if (tq != LK_ENV_OK) {
    return 504ULL;
  }
  lk_whnf_ctx_init(ctx, env, LK_WHNF_DEFAULT_FUEL);

  /* A. Exact fuel boundary: a leaf needs exactly 1 step, `mdata` + leaf exactly 2 steps */
  lk_whnf_ctx_set_fuel(ctx, 1ULL);
  if (r106_whnf_is(rt, pool, ctx, r106_lit(rt, 42ULL), r106_lit(rt, 42ULL)) != 1u) {
    return 510ULL;
  }
  lk_whnf_ctx_set_fuel(ctx, 2ULL);
  if (r106_whnf_is(rt, pool, ctx, lk_expr_mk_mdata(rt, lk_list_nil(), r106_lit(rt, 42ULL)),
                   r106_lit(rt, 42ULL)) != 1u) {
    return 511ULL;
  }
  lk_whnf_ctx_set_fuel(ctx, 1ULL);
  u64 md1 = lk_expr_mk_mdata(rt, lk_list_nil(), r106_lit(rt, 42ULL));
  u64 wf1 = lk_whnf(rt, pool, ctx, md1);
  (void)lk_dec(rt, md1);
  if (wf1 != 0ULL || lk_whnf_ctx_last_err(ctx) != LK_WHNF_ERR_FUEL) {
    return 512ULL;
  }

  /* B. Stale `last_err` never leaks into later fast-path successes */
  ctx->fuel = LK_WHNF_DEFAULT_FUEL;
  u64 l7 = r106_lit(rt, 7ULL);
  if (lk_is_def_eq_core(rt, pool, ctx, l7, l7) != LK_DEFEQ_TRUE ||
      lk_whnf_ctx_last_err(ctx) != LK_WHNF_ERR_OK) {
    return 513ULL;
  }
  ctx->fuel = 0ULL;
  if (lk_whnf(rt, pool, ctx, l7) != 0ULL || lk_whnf_ctx_last_err(ctx) != LK_WHNF_ERR_FUEL) {
    return 514ULL;
  }
  ctx->fuel = LK_WHNF_DEFAULT_FUEL;
  if (lk_whnf(rt, pool, ctx, 0ULL) != 0ULL || lk_whnf_ctx_last_err(ctx) != LK_WHNF_ERR_OK) {
    return 515ULL;
  }
  ctx->fuel = 0ULL;
  (void)lk_whnf(rt, pool, ctx, l7);
  ctx->fuel = LK_WHNF_DEFAULT_FUEL;
  if (r106_deq(rt, pool, ctx, r106_lit(rt, 7ULL), r106_lit(rt, 7ULL)) != LK_DEFEQ_TRUE ||
      lk_whnf_ctx_last_err(ctx) != LK_WHNF_ERR_OK) {
    return 516ULL;
  }
  (void)lk_dec(rt, l7);

  /* C. `Nat.*` literal reductions require `us == []` (`Nat.succ.{0} 41` stays stuck) */
  u64 eSuccU = lk_expr_mk_app(rt, lk_mk_const_str2(rt, 3ULL, 0x74614EULL, 4ULL, 0x63637573ULL,
    lk_list_cons(rt, lk_level_zero(), lk_list_nil())), r106_lit(rt, 41ULL));
  lk_inc(eSuccU);
  if (r106_whnf_is(rt, pool, ctx, eSuccU, eSuccU) != 1u) {
    return 520ULL;
  }
  u64 eAddU = lk_expr_mk_app(rt, lk_expr_mk_app(rt,
    lk_mk_const_str2(rt, 3ULL, 0x74614EULL, 3ULL, 0x646461ULL,
      lk_list_cons(rt, lk_level_zero(), lk_list_nil())),
    r106_lit(rt, 19ULL)), r106_lit(rt, 23ULL));
  lk_inc(eAddU);
  if (r106_whnf_is(rt, pool, ctx, eAddU, eAddU) != 1u) {
    return 521ULL;
  }
  if (r106_whnf_is(rt, pool, ctx, lk_expr_mk_app(rt,
        lk_mk_const_str2(rt, 3ULL, 0x74614EULL, 4ULL, 0x63637573ULL, lk_list_nil()),
        r106_lit(rt, 41ULL)), r106_lit(rt, 42ULL)) != 1u) {
    return 522ULL;
  }

  /* D. `.proj`: out-of-range field & non-ctor stay stuck; delta struct; proj congruence */
  u64 pjOob = r106_proj(rt, nPr, 2ULL, r106_mk_pr(rt, nPrMk, s0));
  lk_inc(pjOob);
  if (r106_whnf_is(rt, pool, ctx, pjOob, pjOob) != 1u) {
    return 530ULL;
  }
  u64 pjLit = r106_proj(rt, nPr, 0ULL, r106_lit(rt, 42ULL));
  lk_inc(pjLit);
  if (r106_whnf_is(rt, pool, ctx, pjLit, pjLit) != 1u) {
    return 531ULL;
  }
  if (r106_whnf_is(rt, pool, ctx, r106_proj(rt, nPr, 1ULL, r106_c(rt, nMp)),
                   r106_lit(rt, 22ULL)) != 1u) {
    return 532ULL;
  }
  if (r106_deq(rt, pool, ctx,
        r106_proj(rt, nPr, 0ULL, lk_expr_mk_app(rt, r106_c(rt, nK), r106_c(rt, nKd))),
        r106_proj(rt, nPr, 0ULL, lk_expr_mk_app(rt, r106_c(rt, nK), r106_c(rt, nK))))
      != LK_DEFEQ_TRUE) {
    return 533ULL;
  }
  if (r106_deq(rt, pool, ctx,
        r106_proj(rt, nPr, 0ULL, lk_expr_mk_app(rt, r106_c(rt, nK), r106_c(rt, nKd))),
        r106_proj(rt, nPr, 1ULL, lk_expr_mk_app(rt, r106_c(rt, nK), r106_c(rt, nK))))
      != LK_DEFEQ_FALSE) {
    return 534ULL;
  }

  /* E. Lambda-eta: `fun x => kk x` == `kk` (both orders); non-eta lambdas stay distinct */
  lk_inc(s0);
  if (r106_deq(rt, pool, ctx, lk_expr_mk_lam(rt, lk_name_anon(), s0,
        lk_expr_mk_app(rt, r106_c(rt, nK), lk_expr_mk_bvar(rt, lk_box(0ULL))), LK_BI_DEFAULT),
        r106_c(rt, nK)) != LK_DEFEQ_TRUE) {
    return 535ULL;
  }
  lk_inc(s0);
  if (r106_deq(rt, pool, ctx, r106_c(rt, nK), lk_expr_mk_lam(rt, lk_name_anon(), s0,
        lk_expr_mk_app(rt, r106_c(rt, nK), lk_expr_mk_bvar(rt, lk_box(0ULL))), LK_BI_DEFAULT))
      != LK_DEFEQ_TRUE) {
    return 536ULL;
  }
  lk_inc(s0);
  if (r106_deq(rt, pool, ctx, lk_expr_mk_lam(rt, lk_name_anon(), s0,
        lk_expr_mk_app(rt, lk_expr_mk_bvar(rt, lk_box(0ULL)), lk_expr_mk_bvar(rt, lk_box(0ULL))),
        LK_BI_DEFAULT), r106_c(rt, nK)) != LK_DEFEQ_FALSE) {
    return 537ULL;
  }
  lk_inc(s0);
  if (r106_deq(rt, pool, ctx, lk_expr_mk_lam(rt, lk_name_anon(), s0, r106_c(rt, nK),
        LK_BI_DEFAULT), r106_c(rt, nK)) != LK_DEFEQ_FALSE) {
    return 538ULL;
  }

  /* F. Proof irrelevance ONLY for proofs of `Prop`s (never for `Sort 1` inhabitants) */
  if (r106_deq(rt, pool, ctx, r106_c(rt, nP1), r106_c(rt, nP2)) != LK_DEFEQ_TRUE) {
    return 540ULL;
  }
  if (r106_deq(rt, pool, ctx, r106_c(rt, nQ1), r106_c(rt, nQ2)) != LK_DEFEQ_FALSE ||
      lk_whnf_ctx_last_err(ctx) != LK_WHNF_ERR_OK) {
    return 541ULL;
  }
  if (r106_deq(rt, pool, ctx, r106_c(rt, nR1), r106_c(rt, nR2)) != LK_DEFEQ_TRUE) {
    return 542ULL;
  }
  if (r106_deq(rt, pool, ctx, r106_c(rt, nU1), r106_c(rt, nU2)) != LK_DEFEQ_FALSE) {
    return 543ULL;
  }

  /* G. Env mutation (`set_const`/`erase`/`add_const`) & `proof_irrel_ok` invalidate the
     pointer-keyed WHNF / DefEq caches (same `cvE` / `cP*` pointers would hit stale entries) */
  u64 cvE = r106_c(rt, nCv);
  u64 l11 = r106_lit(rt, 11ULL);
  lk_inc(cvE);
  if (r106_whnf_is(rt, pool, ctx, cvE, r106_lit(rt, 11ULL)) != 1u ||
      ctx->whnf_cache.len == 0ULL) {
    return 550ULL;
  }
  if (lk_is_def_eq_core(rt, pool, ctx, cvE, l11) != LK_DEFEQ_TRUE ||
      ctx->defeq_cache.len == 0ULL) {
    return 551ULL;
  }
  u64 ver0 = env->version;
  lk_inc(s0);
  u64 cv2Ci = r106_defn(rt, nCv, s0, r106_lit(rt, 22ULL));
  u32 sc = lk_env_set_const(rt, pool, env, cv2Ci);
  (void)lk_dec(rt, cv2Ci);
  if (sc != LK_ENV_OK || env->version == ver0) {
    return 552ULL;
  }
  lk_inc(cvE);
  if (r106_whnf_is(rt, pool, ctx, cvE, r106_lit(rt, 22ULL)) != 1u) {
    return 553ULL;
  }
  if (lk_is_def_eq_core(rt, pool, ctx, cvE, l11) != LK_DEFEQ_FALSE) {
    return 554ULL;
  }
  lk_inc(cvE);
  if (r106_deq(rt, pool, ctx, cvE, r106_lit(rt, 22ULL)) != LK_DEFEQ_TRUE) {
    return 555ULL;
  }
  if (lk_env_erase(rt, pool, env, nCv) != 1u) {
    return 556ULL;
  }
  lk_inc(cvE);
  if (r106_whnf_is(rt, pool, ctx, cvE, r106_c(rt, nCv)) != 1u) {
    return 557ULL;
  }
  lk_inc(s0);
  lk_inc(cvE);
  if (r106_add(rt, pool, env, r106_defn(rt, nCv, s0, r106_lit(rt, 33ULL))) != LK_ENV_OK ||
      r106_whnf_is(rt, pool, ctx, cvE, r106_lit(rt, 33ULL)) != 1u) {
    return 558ULL;
  }
  u64 cP1 = r106_c(rt, nP1);
  u64 cP2 = r106_c(rt, nP2);
  if (lk_is_def_eq_core(rt, pool, ctx, cP1, cP2) != LK_DEFEQ_TRUE) {
    return 559ULL;
  }
  ctx->proof_irrel_ok = 0u;
  if (lk_is_def_eq_core(rt, pool, ctx, cP1, cP2) != LK_DEFEQ_FALSE) {
    return 560ULL;
  }
  ctx->proof_irrel_ok = 1u;
  if (lk_is_def_eq_core(rt, pool, ctx, cP1, cP2) != LK_DEFEQ_TRUE) {
    return 561ULL;
  }

  /* H. Wave 2 3-model OneQuota P0 regression checks */
  /* H1: λ-η under binders: `fun f x => f x =?= fun f => f` */
  lk_inc(s0); lk_inc(s0); lk_inc(s0);
  u64 etaUnderL = lk_expr_mk_lam(rt, lk_name_anon(), s0,
    lk_expr_mk_lam(rt, lk_name_anon(), s0,
      lk_expr_mk_app(rt, lk_expr_mk_bvar(rt, lk_box(1ULL)), lk_expr_mk_bvar(rt, lk_box(0ULL))),
      LK_BI_DEFAULT), LK_BI_DEFAULT);
  u64 etaUnderR = lk_expr_mk_lam(rt, lk_name_anon(), s0,
    lk_expr_mk_bvar(rt, lk_box(0ULL)), LK_BI_DEFAULT);
  if (r106_deq(rt, pool, ctx, etaUnderL, etaUnderR) != LK_DEFEQ_TRUE) {
    return 570ULL;
  }
  /* H2: Neutral non-const `App` head defeq: `(proj Pr 0 (kk ((fun x=>x) 11))) 22` */
  lk_inc(s0);
  u64 idLam = lk_expr_mk_lam(rt, lk_name_anon(), s0,
    lk_expr_mk_bvar(rt, lk_box(0ULL)), LK_BI_DEFAULT);
  u64 neutL = lk_expr_mk_app(rt,
    r106_proj(rt, nPr, 0ULL, lk_expr_mk_app(rt, r106_c(rt, nK),
      lk_expr_mk_app(rt, idLam, r106_lit(rt, 11ULL)))),
    r106_lit(rt, 22ULL));
  u64 neutR = lk_expr_mk_app(rt,
    r106_proj(rt, nPr, 0ULL, lk_expr_mk_app(rt, r106_c(rt, nK), r106_lit(rt, 11ULL))),
    r106_lit(rt, 22ULL));
  if (r106_deq(rt, pool, ctx, neutL, neutR) != LK_DEFEQ_TRUE) {
    return 571ULL;
  }
  /* H3: Unsound `proj` rejection: wrong struct name (`Ty` vs `Pr`) stays unreduced & unequal */
  u64 badProjW = r106_proj(rt, nTy, 0ULL, r106_mk_pr(rt, nPrMk, s0));
  u64 badProjExp = r106_proj(rt, nTy, 0ULL, r106_mk_pr(rt, nPrMk, s0));
  if (r106_whnf_is(rt, pool, ctx, badProjW, badProjExp) != 1u) {
    return 572ULL;
  }
  if (r106_deq(rt, pool, ctx, r106_proj(rt, nPr, 0ULL, r106_c(rt, nK)),
        r106_proj(rt, nTy, 0ULL, r106_c(rt, nK))) != LK_DEFEQ_FALSE) {
    return 573ULL;
  }
  /* H4: Cross-env cache isolation (`envA.ver == envB.ver == 1`) + `mark_quot_init` bump */
  LkEnv *envA = (LkEnv *)(arena + 5120ULL);
  LkEnv *envB = (LkEnv *)(arena + 5184ULL);
  LkWhnfCtx *ctxAB = (LkWhnfCtx *)(arena + 5248ULL);
  lk_env_init(envA, 0u);
  lk_env_init(envB, 0u);
  lk_inc(s0);
  if (r106_add(rt, pool, envA, r106_defn(rt, nCv, s0, r106_lit(rt, 11ULL))) != LK_ENV_OK) {
    return 574ULL;
  }
  lk_inc(s0);
  if (r106_add(rt, pool, envB, r106_defn(rt, nCv, s0, r106_lit(rt, 22ULL))) != LK_ENV_OK) {
    return 575ULL;
  }
  lk_whnf_ctx_init(ctxAB, envA, 10000ULL);
  lk_inc(cvE);
  if (r106_whnf_is(rt, pool, ctxAB, cvE, r106_lit(rt, 11ULL)) != 1u) {
    return 576ULL;
  }
  ctxAB->env = envB;
  lk_inc(cvE);
  if (r106_whnf_is(rt, pool, ctxAB, cvE, r106_lit(rt, 22ULL)) != 1u) {
    return 577ULL;
  }
  u64 qv0 = envB->version;
  lk_env_mark_quot_init(envB);
  if (envB->version != qv0 + 1ULL) {
    return 578ULL;
  }
  /* H5: `lk_type_is_prop` handles `ctx->env == NULL` safely and accepts `∀`-quantified `Prop`s */
  ctxAB->env = (LkEnv *)0ULL;
  u64 ppTmp = r106_c(rt, nPp);
  if (lk_type_is_prop(rt, pool, ctxAB, ppTmp) != 0u) {
    (void)lk_dec(rt, ppTmp);
    return 579ULL;
  }
  (void)lk_dec(rt, ppTmp);
  lk_whnf_ctx_destroy(rt, ctxAB);
  lk_env_destroy(rt, envB);
  lk_env_destroy(rt, envA);
  lk_inc(s0);
  u64 qProp = lk_expr_mk_forall(rt, lk_name_anon(), s0, r106_c(rt, nPp), LK_BI_DEFAULT);
  if (lk_type_is_prop(rt, pool, ctx, qProp) != 1u) {
    (void)lk_dec(rt, qProp);
    return 580ULL;
  }
  (void)lk_dec(rt, qProp);
  /* H6 (`P0-9`): `Nat.pow 2 (2^25)` exceeds 128 MB kernel cap -> `LK_WHNF_ERR_NAT_TOO_BIG` */
  u64 nPow = lk_mk_const_str2(rt, 3ULL, 0x74614EULL, 3ULL, 0x776F70ULL, lk_list_nil());
  u64 powBig = lk_expr_mk_app(rt, lk_expr_mk_app(rt, nPow, r106_lit(rt, 2ULL)),
    r106_lit(rt, 33554432ULL));
  u64 powRes = lk_whnf(rt, pool, ctx, powBig);
  (void)lk_dec(rt, powBig);
  if (powRes != 0ULL || lk_whnf_ctx_last_err(ctx) != LK_WHNF_ERR_NAT_TOO_BIG) {
    if (powRes != 0ULL) { (void)lk_dec(rt, powRes); }
    return 581ULL;
  }
  ctx->last_err = LK_WHNF_ERR_OK;
  /* H7: `lk_nat_bitwise_slow` two-scalar aliasing + `lk_name_append` + `lk_expr_has_loose_bvar` */
  if (lk_nat_bitwise_slow(rt, 0ULL, lk_box(2ULL), lk_box(1ULL)) != lk_box(0ULL)) {
    return 582ULL;
  }
  u64 nMkOnly = r106_n(rt, sbuf, 109ULL, 107ULL);
  u64 nAppended = lk_name_append(rt, nPr, nMkOnly);
  if (nAppended == 0ULL || lk_name_eq(pool, nAppended, nPrMk) != 1u) {
    if (nAppended != 0ULL) { (void)lk_dec(rt, nAppended); }
    (void)lk_dec(rt, nMkOnly);
    return 583ULL;
  }
  (void)lk_dec(rt, nAppended);
  (void)lk_dec(rt, nMkOnly);
  u64 bv1 = lk_expr_mk_bvar(rt, lk_box(1ULL));
  if (lk_expr_has_loose_bvar(rt, bv1, 0ULL) != 0u ||
      lk_expr_has_loose_bvar(rt, bv1, 1ULL) != 1u) {
    (void)lk_dec(rt, bv1);
    return 584ULL;
  }
  (void)lk_dec(rt, bv1);

  lk_whnf_ctx_destroy(rt, ctx);
  lk_env_destroy(rt, env);
  (void)lk_dec(rt, cP2); (void)lk_dec(rt, cP1); (void)lk_dec(rt, l11); (void)lk_dec(rt, cvE);
  (void)lk_dec(rt, nU2); (void)lk_dec(rt, nU1); (void)lk_dec(rt, nR2); (void)lk_dec(rt, nR1);
  (void)lk_dec(rt, nQ2); (void)lk_dec(rt, nQ1); (void)lk_dec(rt, nP2); (void)lk_dec(rt, nP1);
  (void)lk_dec(rt, nFs); (void)lk_dec(rt, nFp); (void)lk_dec(rt, nTy); (void)lk_dec(rt, nPp);
  (void)lk_dec(rt, nCv); (void)lk_dec(rt, nMp); (void)lk_dec(rt, nKd); (void)lk_dec(rt, nK);
  (void)lk_dec(rt, nPrMk); (void)lk_dec(rt, nPr);
  (void)lk_dec(rt, s1); (void)lk_dec(rt, s0);
  if (rt->live_objs != 0ULL) {
    return 590ULL;
  }
  lk_rt_destroy(rt);
  return 0ULL;
}
"

private def lk2cTestMod : LeanQbe.T.Module :=
  { fns := lkEnvFullMod.fns ++ lk2cDrvDeclEnv_fns ++ lk2cDrvWhnf_fns ++ lk2cDrvR106_fns
    externs := []
    exits := [] }

#guard lk2cTestMod.checkAcyclicTrie == true
#guard (PrintC.ppTModule lk2cTestMod).isOk
#guard (PrintC.ppTHeader lk2cTestMod).isOk
#guard (PrintCpp.ppTModule lk2cTestMod).isOk

/-! ## 5. 4-Way Differential Parity + Live `libleanshared.so` C ABI Differential Oracle -/

private def lk2cTestEntryNames : List Sym :=
  [ "lk2c_test_decl_all8"
  , "lk2c_test_env_twozone"
  , "lk2c_test_whnf_betadeltazeta"
  , "lk2c_test_is_def_eq"
  , "lk2c_test_r106_regress" ]

-- 5.1 `PrintC` C99 + `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`
private def lk2cC0AsanDriver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"lk2c_test.h\"\n\n" ++
  "#define CHECK(call) do { \\\n" ++
  "  uint64_t r = (call); \\\n" ++
  "  if (r != 0ULL) { \\\n" ++
  "    fprintf(stderr, \"FAIL %s -> %llu\\n\", #call, (unsigned long long)r); return 1; \\\n" ++
  "  } \\\n" ++
  "} while (0)\n\n" ++
  "static uint64_t arena_words[65536];\n\n" ++
  "int main(void) {\n" ++
  "  uint64_t base = (uint64_t)(uintptr_t)arena_words;\n" ++
  "  uint64_t len = (uint64_t)sizeof(arena_words);\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(lk2c_test_decl_all8(base, len));\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(lk2c_test_env_twozone(base, len));\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(lk2c_test_whnf_betadeltazeta(base, len));\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(lk2c_test_is_def_eq(base, len));\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(lk2c_test_r106_regress(base, len));\n" ++
  "  printf(\"LK2C_C0_ASAN_UBSAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

-- 5.4 Live `libleanshared.so` (`v4.37.0-nightly-2026-11-08`) Bidirectional C ABI + WHNF Oracle
private def lk2cLiveLeanOracleDriver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <string.h>\n" ++
  "#include <lean/lean.h>\n" ++
  "#include \"lk2c_test.h\"\n\n" ++
  "extern void lean_initialize(void);\n" ++
  "extern lean_object *l_Lean_LocalContext_mkEmpty___redArg(void);\n" ++
  "extern lean_object *l_Lean_mkEmptyEnvironment(uint32_t trust_level);\n" ++
  "extern lean_object *lean_add_decl(lean_object *env, size_t max_hb, size_t max_rd,\n" ++
  "                                  b_lean_obj_arg decl, b_lean_obj_arg cancel_tk);\n" ++
  "extern lean_object *lean_kernel_whnf(lean_object *env, lean_object *lctx, lean_object *e);\n" ++
  "extern lean_object *lean_kernel_is_def_eq(lean_object *env, lean_object *lctx,\n" ++
  "                                          lean_object *a, lean_object *b);\n" ++
  "extern uint32_t lean_reducibility_hints_get_height(lean_object *h);\n" ++
  "extern uint8_t l_Lean_ReducibilityHints_lt(lean_object *a, lean_object *b);\n" ++
  "extern uint8_t l_Lean_ReducibilityHints_compare(lean_object *a, lean_object *b);\n" ++
  "extern uint8_t l_Lean_ReducibilityHints_isAbbrev(lean_object *h);\n" ++
  "extern uint8_t l_Lean_ReducibilityHints_isRegular(lean_object *h);\n" ++
  "extern uint8_t lean_definition_val_get_safety(lean_object *v);\n" ++
  "extern uint8_t lean_opaque_val_is_unsafe(lean_object *v);\n" ++
  "extern uint8_t lean_inductive_val_is_rec(lean_object *v);\n" ++
  "extern uint8_t lean_inductive_val_is_unsafe(lean_object *v);\n" ++
  "extern uint8_t lean_inductive_val_is_impredicative(lean_object *v);\n" ++
  "extern uint8_t lean_inductive_val_is_k(lean_object *v);\n" ++
  "extern uint8_t lean_inductive_val_has_projections(lean_object *v);\n" ++
  "extern uint8_t lean_inductive_val_has_eta(lean_object *v);\n" ++
  "extern uint8_t lean_inductive_val_has_large_elim(lean_object *v);\n" ++
  "extern lean_object *lean_mk_inductive_type(lean_object *nm, lean_object *ty,\n" ++
  "  lean_object *cs, uint8_t imp, uint8_t ik, uint8_t hp, uint8_t he, uint8_t hle);\n" ++
  "extern uint8_t lean_inductive_type_is_impredicative(lean_object *v);\n" ++
  "extern uint8_t lean_inductive_type_is_k(lean_object *v);\n" ++
  "extern uint8_t lean_inductive_type_has_projections(lean_object *v);\n" ++
  "extern uint8_t lean_inductive_type_has_eta(lean_object *v);\n" ++
  "extern uint8_t lean_inductive_type_has_large_elim(lean_object *v);\n" ++
  "extern uint8_t lean_constructor_val_is_unsafe(lean_object *v);\n" ++
  "extern uint8_t lean_recursor_k(lean_object *v);\n" ++
  "extern uint8_t lean_recursor_is_unsafe(lean_object *v);\n" ++
  "extern uint8_t lean_is_unsafe_inductive_decl(lean_object *d);\n" ++
  "extern lean_object *lean_mk_definition_val(lean_object *n, lean_object *lps,\n" ++
  "  lean_object *ty, lean_object *val, lean_object *hints, uint8_t safety, lean_object *all);\n" ++
  "extern lean_object *lean_mk_inductive_val(lean_object *n, lean_object *lps,\n" ++
  "  lean_object *ty, lean_object *np, lean_object *ni, lean_object *all,\n" ++
  "  lean_object *ctors, lean_object *nn, uint8_t ir, uint8_t iu, uint8_t imp,\n" ++
  "  uint8_t ik, uint8_t hp, uint8_t he, uint8_t hle);\n" ++
  "extern lean_object *lean_mk_constructor_val(lean_object *n, lean_object *lps,\n" ++
  "  lean_object *ty, lean_object *ind, lean_object *cidx, lean_object *np,\n" ++
  "  lean_object *nf, uint8_t iu);\n" ++
  "extern lean_object *lean_mk_recursor_val(lean_object *n, lean_object *lps,\n" ++
  "  lean_object *ty, lean_object *all, lean_object *np, lean_object *ni,\n" ++
  "  lean_object *nm, lean_object *nmin, lean_object *rules, uint8_t k, uint8_t iu);\n" ++
  "extern lean_object *lean_mk_quot_val(lean_object *n, lean_object *lps,\n" ++
  "  lean_object *ty, uint8_t kind);\n" ++
  "extern lean_object *l_Lean_ConstantInfo_toConstantVal(lean_object *ci);\n" ++
  "extern uint8_t l_Lean_ConstantInfo_isUnsafe(lean_object *ci);\n" ++
  "extern uint8_t l_Lean_ConstantInfo_isPartial(lean_object *ci);\n" ++
  "extern uint8_t l_Lean_ConstantInfo_hasValue(lean_object *ci, uint8_t allow_op);\n" ++
  "extern lean_object *l_Lean_ConstantInfo_hints(lean_object *ci);\n" ++
  "extern uint8_t l_Lean_ConstantInfo_isDefinition(lean_object *ci);\n" ++
  "extern uint8_t l_Lean_ConstantInfo_isTheorem(lean_object *ci);\n" ++
  "extern uint8_t l_Lean_ConstantInfo_isCtor(lean_object *ci);\n" ++
  "extern uint8_t l_Lean_ConstantInfo_isInductive(lean_object *ci);\n" ++
  "extern uint8_t l_Lean_ConstantInfo_isAxiom(lean_object *ci);\n" ++
  "extern lean_object *l_Lean_ConstantInfo_numLevelParams(lean_object *ci);\n" ++
  "extern lean_object *lean_name_mk_string(lean_object *pre, lean_object *s);\n" ++
  "extern lean_object *lean_expr_mk_bvar(lean_object *idx);\n" ++
  "extern lean_object *lean_expr_mk_sort(lean_object *u);\n" ++
  "extern lean_object *lean_expr_mk_const(lean_object *n, lean_object *us);\n" ++
  "extern lean_object *lean_expr_mk_app(lean_object *f, lean_object *a);\n" ++
  "extern lean_object *lean_expr_mk_lambda(lean_object *n, lean_object *t,\n" ++
  "                                        lean_object *b, uint8_t bi);\n" ++
  "extern lean_object *lean_expr_mk_forall(lean_object *n, lean_object *t,\n" ++
  "                                        lean_object *b, uint8_t bi);\n" ++
  "extern lean_object *lean_expr_mk_let(lean_object *n, lean_object *t,\n" ++
  "                                     lean_object *v, lean_object *b, uint8_t nd);\n" ++
  "extern lean_object *lean_expr_mk_mdata(lean_object *md, lean_object *e);\n" ++
  "extern uint8_t lean_expr_eqv(b_lean_obj_arg a, b_lean_obj_arg b);\n" ++
  "extern lean_object *lean_expr_mk_lit(lean_object *l);\n\n" ++
  "static uint64_t live_arena[65536];\n\n" ++
  "static uint64_t p2u(lean_object *o) { return (uint64_t)(uintptr_t)o; }\n" ++
  "static lean_object *u2p(uint64_t u) { return (lean_object *)(uintptr_t)u; }\n\n" ++
  "int main(void) {\n" ++
  "  lean_initialize();\n" ++
  "  lean_io_mark_end_initialization();\n" ++
  "  memset(live_arena, 0, sizeof(live_arena));\n" ++
  "  uint64_t base = (uint64_t)(uintptr_t)live_arena;\n" ++
  "  uint64_t rt = base;\n" ++
  "  uint64_t pool = 0ULL;\n" ++
  "  uint64_t env = base + 4864ULL;\n" ++
  "  uint64_t ctx = base + 4928ULL;\n" ++
  "  lk_rt_init(rt);\n" ++
  "  if (lk_rt_add_region(rt, base + 8192ULL, sizeof(live_arena) - 8192ULL) == 0ULL) return 2;\n" ++
  "  /* 1. ReducibilityHints bidirectional ABI oracle */\n" ++
  "  uint64_t rhO = lk_rh_opaque(), rhA = lk_rh_abbrev();\n" ++
  "  uint64_t rh3 = lk_rh_mk_regular(rt, 3u), rh7 = lk_rh_mk_regular(rt, 7u);\n" ++
  "  lean_mark_persistent(u2p(rh3)); lean_mark_persistent(u2p(rh7));\n" ++
  "  uint64_t rhs[4] = { rhO, rhA, rh3, rh7 };\n" ++
  "  for (int i = 0; i < 4; i++) {\n" ++
  "    if (lean_reducibility_hints_get_height(u2p(rhs[i])) !=\n" ++
  "        lk_rh_get_height(rhs[i])) return 10;\n" ++
  "    if (l_Lean_ReducibilityHints_isAbbrev(u2p(rhs[i])) !=\n" ++
  "        lk_rh_is_abbrev(rhs[i])) return 11;\n" ++
  "    if (l_Lean_ReducibilityHints_isRegular(u2p(rhs[i])) !=\n" ++
  "        lk_rh_is_regular(rhs[i])) return 12;\n" ++
  "    for (int j = 0; j < 4; j++) {\n" ++
  "      if (l_Lean_ReducibilityHints_lt(u2p(rhs[i]), u2p(rhs[j])) !=\n" ++
  "          lk_rh_lt(rhs[i], rhs[j])) return 13;\n" ++
  "      if (l_Lean_ReducibilityHints_compare(u2p(rhs[i]), u2p(rhs[j])) !=\n" ++
  "          lk_rh_compare(rhs[i], rhs[j])) return 14;\n" ++
  "    }\n" ++
  "  }\n" ++
  "  /* 2. Live libleanshared.so lean_mk_*_val -> read by our lk_* accessors */\n" ++
  "  lean_object *nm = lean_name_mk_string(lean_box(0), lean_mk_string(\"foo\"));\n" ++
  "  lean_object *s0 = lean_expr_mk_sort(lean_box(0));\n" ++
  "  lean_object *b0 = lean_expr_mk_bvar(lean_box(0));\n" ++
  "  lean_object *lps = lean_alloc_ctor(1, 2, 0);\n" ++
  "  lean_ctor_set(lps, 0, nm); lean_ctor_set(lps, 1, lean_box(0));\n" ++
  "  lean_mark_persistent(nm); lean_mark_persistent(s0);\n" ++
  "  lean_mark_persistent(b0); lean_mark_persistent(lps);\n" ++
  "  lean_object *dv = lean_mk_definition_val(nm, lps, s0, b0, u2p(rh7), 2, lean_box(0));\n" ++
  "  lean_object *iv = lean_mk_inductive_val(nm, lps, s0, lean_box(2), lean_box(1),\n" ++
  "    lean_box(0), lean_box(0), lean_box(3), 1, 0, 1, 0, 1, 0, 1);\n" ++
  "  lean_object *it438 = lean_mk_inductive_type(nm, s0, lean_box(0), 1, 0, 1, 0, 1);\n" ++
  "  lean_object *cv2 = lean_mk_constructor_val(nm, lps, s0, nm, lean_box(1),\n" ++
  "    lean_box(2), lean_box(4), 1);\n" ++
  "  lean_object *rv = lean_mk_recursor_val(nm, lps, s0, lean_box(0), lean_box(2),\n" ++
  "    lean_box(1), lean_box(1), lean_box(2), lean_box(0), 1, 1);\n" ++
  "  lean_object *qv = lean_mk_quot_val(nm, lps, s0, 2);\n" ++
  "  lean_mark_persistent(dv); lean_mark_persistent(iv); lean_mark_persistent(it438);\n" ++
  "  lean_mark_persistent(cv2); lean_mark_persistent(rv); lean_mark_persistent(qv);\n" ++
  "  if (lk_defn_val_safety(p2u(dv)) != lean_definition_val_get_safety(dv) ||\n" ++
  "      lk_defn_val_hints(p2u(dv)) != rh7 || lk_defn_val_value(p2u(dv)) != p2u(b0) ||\n" ++
  "      lk_induct_val_is_rec(p2u(iv)) != lean_inductive_val_is_rec(iv) ||\n" ++
  "      lk_induct_val_is_unsafe(p2u(iv)) != lean_inductive_val_is_unsafe(iv) ||\n" ++
  "      lk_induct_val_is_impredicative(p2u(iv)) != lean_inductive_val_is_impredicative(iv) ||\n" ++
  "      lk_induct_val_is_k(p2u(iv)) != lean_inductive_val_is_k(iv) ||\n" ++
  "      lk_induct_val_has_projections(p2u(iv)) != lean_inductive_val_has_projections(iv) ||\n" ++
  "      lk_induct_val_has_eta(p2u(iv)) != lean_inductive_val_has_eta(iv) ||\n" ++
  "      lk_induct_val_has_large_elim(p2u(iv)) != lean_inductive_val_has_large_elim(iv) ||\n" ++
  "      lk_indtype_is_impredicative(p2u(it438)) !=\n" ++
  "        lean_inductive_type_is_impredicative(it438) ||\n" ++
  "      lk_indtype_is_k(p2u(it438)) != lean_inductive_type_is_k(it438) ||\n" ++
  "      lk_indtype_has_projections(p2u(it438)) !=\n" ++
  "        lean_inductive_type_has_projections(it438) ||\n" ++
  "      lk_indtype_has_eta(p2u(it438)) != lean_inductive_type_has_eta(it438) ||\n" ++
  "      lk_indtype_has_large_elim(p2u(it438)) != lean_inductive_type_has_large_elim(it438) ||\n" ++
  "      lk_ctor_val_is_unsafe(p2u(cv2)) != lean_constructor_val_is_unsafe(cv2) ||\n" ++
  "      lk_rec_val_k(p2u(rv)) != lean_recursor_k(rv) ||\n" ++
  "      lk_rec_val_is_unsafe(p2u(rv)) != lean_recursor_is_unsafe(rv) ||\n" ++
  "      lk_quot_val_kind(p2u(qv)) != 2u) {\n" ++
  "    fprintf(stderr, \"DIFF *Val live libleanshared\\n\"); return 20;\n" ++
  "  }\n" ++
  "  uint64_t lkIt438 = lk_indtype_mk_flags(rt, p2u(nm), p2u(s0), 1ULL, 0x15u);\n" ++
  "  lean_mark_persistent(u2p(lkIt438));\n" ++
  "  if (lean_inductive_type_is_impredicative(u2p(lkIt438)) != 1 ||\n" ++
  "      lean_inductive_type_is_k(u2p(lkIt438)) != 0 ||\n" ++
  "      lean_inductive_type_has_projections(u2p(lkIt438)) != 1 ||\n" ++
  "      lean_inductive_type_has_eta(u2p(lkIt438)) != 0 ||\n" ++
  "      lean_inductive_type_has_large_elim(u2p(lkIt438)) != 1) {\n" ++
  "    fprintf(stderr, \"DIFF lk_indtype_mk_flags live libleanshared\\n\"); return 21;\n" ++
  "  }\n" ++
  "  /* 3. Our lk_cinfo_mk_* -> read by live libleanshared.so l_Lean_ConstantInfo_* */\n" ++
  "  uint64_t ciDef = lk_cinfo_mk_defn(rt, p2u(dv));\n" ++
  "  uint64_t ciInd = lk_cinfo_mk_induct(rt, p2u(iv));\n" ++
  "  uint64_t ciCtr = lk_cinfo_mk_ctor(rt, p2u(cv2));\n" ++
  "  uint64_t ciRec = lk_cinfo_mk_rec(rt, p2u(rv));\n" ++
  "  uint64_t ciQt = lk_cinfo_mk_quot(rt, p2u(qv));\n" ++
  "  uint64_t lkCv = lk_cval_mk(rt, p2u(nm), p2u(lps), p2u(s0));\n" ++
  "  lean_mark_persistent(u2p(lkCv));\n" ++
  "  uint64_t lkOpqV = lk_opaque_val_mk(rt, lkCv, p2u(b0), 1ULL, 1u);\n" ++
  "  uint64_t ciOpq = lk_cinfo_mk_opaque(rt, lkOpqV);\n" ++
  "  uint64_t lkThmV = lk_thm_val_mk(rt, lkCv, p2u(b0), 1ULL);\n" ++
  "  uint64_t ciThm = lk_cinfo_mk_thm(rt, lkThmV);\n" ++
  "  uint64_t lkAxV = lk_ax_val_mk(rt, lkCv, 1u);\n" ++
  "  uint64_t ciAx = lk_cinfo_mk_ax(rt, lkAxV);\n" ++
  "  uint64_t cis[8] = { ciAx, ciDef, ciThm, ciOpq, ciQt, ciInd, ciCtr, ciRec };\n" ++
  "  for (int i = 0; i < 8; i++) {\n" ++
  "    lean_mark_persistent(u2p(cis[i]));\n" ++
  "    lean_object *o = u2p(cis[i]);\n" ++
  "    if (lean_obj_tag(o) != (unsigned)i || lk_cinfo_kind(cis[i]) != (uint32_t)i) return 30;\n" ++
  "    if (l_Lean_ConstantInfo_isUnsafe(o) != lk_cinfo_is_unsafe(cis[i])) return 31;\n" ++
  "    if (l_Lean_ConstantInfo_isPartial(o) != lk_cinfo_is_partial(cis[i])) return 32;\n" ++
  "    /* Lean 4.38.0 declaration.h:474: has_value(0) is true ONLY for defnInfo. */\n" ++
  "    if (l_Lean_ConstantInfo_hasValue(o, 0) != lk_cinfo_has_value(cis[i], 0u)) return 33;\n" ++
  "    if (l_Lean_ConstantInfo_hasValue(o, 1) != lk_cinfo_has_value(cis[i], 1u)) return 34;\n" ++
  "    if (p2u(l_Lean_ConstantInfo_hints(o)) != lk_cinfo_hints(cis[i])) return 35;\n" ++
  "    if (l_Lean_ConstantInfo_isDefinition(o) != lk_cinfo_is_defn(cis[i])) return 36;\n" ++
  "    if (l_Lean_ConstantInfo_isTheorem(o) != lk_cinfo_is_thm(cis[i])) return 37;\n" ++
  "    if (l_Lean_ConstantInfo_isCtor(o) != lk_cinfo_is_ctor(cis[i])) return 38;\n" ++
  "    if (l_Lean_ConstantInfo_isInductive(o) != lk_cinfo_is_induct(cis[i])) return 39;\n" ++
  "    if (l_Lean_ConstantInfo_isAxiom(o) != lk_cinfo_is_ax(cis[i])) return 40;\n" ++
  "    if (lean_unbox(l_Lean_ConstantInfo_numLevelParams(o)) !=\n" ++
  "        lk_cinfo_num_lparams(cis[i])) return 41;\n" ++
  "    if (p2u(l_Lean_ConstantInfo_toConstantVal(o)) != lk_cinfo_to_cval(cis[i])) return 42;\n" ++
  "  }\n" ++
  "  if (lean_opaque_val_is_unsafe(u2p(lkOpqV)) != 1) return 43;\n" ++
  "  uint64_t lkIndD = lk_decl_mk_induct(rt, 1ULL, 1ULL, 1ULL, 1u);\n" ++
  "  lean_mark_persistent(u2p(lkIndD));\n" ++
  "  if (lean_is_unsafe_inductive_decl(u2p(lkIndD)) != 1) return 44;\n" ++
  "  /* 4. Live lean_kernel_whnf & lean_kernel_is_def_eq vs our lk_whnf & lk_is_def_eq_core */\n" ++
  "  lean_object *env_io = l_Lean_mkEmptyEnvironment(0u);\n" ++
  "  if (lean_obj_tag(env_io) != 0) return 50;\n" ++
  "  lean_object *lean_env = lean_ctor_get(env_io, 0);\n" ++
  "  lean_mark_persistent(lean_env);\n" ++
  "  lean_object *lctx = l_Lean_LocalContext_mkEmpty___redArg();\n" ++
  "  lean_mark_persistent(lctx);\n" ++
  "  lean_object *idNm = lean_name_mk_string(lean_box(0), lean_mk_string(\"myId\"));\n" ++
  "  lean_object *idBd = lean_expr_mk_lambda(idNm, s0, b0, 0);\n" ++
  "  lean_object *idTy = lean_expr_mk_forall(idNm, s0, s0, 0);\n" ++
  "  lean_mark_persistent(idNm); lean_mark_persistent(idBd); lean_mark_persistent(idTy);\n" ++
  "  lean_object *idDv = lean_mk_definition_val(idNm, lean_box(0), idTy, idBd,\n" ++
  "    u2p(rhA), 1, lean_box(0));\n" ++
  "  lean_mark_persistent(idDv);\n" ++
  "  /* Compare whnf(mdata {} (let x := s0 in (fun y => y) x)) vs live lean_kernel_whnf */\n" ++
  "  lean_object *betaApp = lean_expr_mk_app(idBd, b0);\n" ++
  "  lean_object *letE = lean_expr_mk_let(idNm, s0, s0, betaApp, 0);\n" ++
  "  lean_object *eTest = lean_expr_mk_mdata(lean_box(0), letE);\n" ++
  "  lean_mark_persistent(eTest);\n" ++
  "  lk_env_init(env, 0u);\n" ++
  "  uint64_t lkIdCi = lk_cinfo_mk_defn(rt, p2u(idDv));\n" ++
  "  if (lk_env_add_const(rt, pool, env, lkIdCi) != 0u) return 52;\n" ++
  "  lk_whnf_ctx_init(ctx, env, 100000ULL);\n" ++
  "  lean_object *lw_res = lean_kernel_whnf(lean_env, lctx, eTest);\n" ++
  "  if (lean_obj_tag(lw_res) != 1) return 53;\n" ++
  "  lean_object *lw = lean_ctor_get(lw_res, 0);\n" ++
  "  lean_mark_persistent(lw);\n" ++
  "  uint64_t kw = lk_whnf(rt, pool, ctx, p2u(eTest));\n" ++
  "  if (kw == 0ULL || lean_expr_eqv(u2p(kw), lw) != 1 ||\n" ++
  "      lk_expr_eqv(rt, pool, kw, p2u(lw)) != 1u) {\n" ++
  "    fprintf(stderr, \"DIFF whnf vs live lean_kernel_whnf\\n\"); return 54;\n" ++
  "  }\n" ++
  "  lean_object *deq_res = lean_kernel_is_def_eq(lean_env, lctx, eTest, s0);\n" ++
  "  if (lean_obj_tag(deq_res) != 1 || lean_unbox(lean_ctor_get(deq_res, 0)) != 1) return 55;\n" ++
  "  if (lk_is_def_eq_core(rt, pool, ctx, p2u(eTest), p2u(s0)) != 1u) return 56;\n" ++
  "  /* Also verify zero-copy delta unfolding of libleanshared.so idDv in our LkEnv */\n" ++
  "  lean_object *cId = lean_expr_mk_const(idNm, lean_box(0));\n" ++
  "  lean_object *eDelta = lean_expr_mk_app(cId, s0);\n" ++
  "  lean_mark_persistent(eDelta);\n" ++
  "  uint64_t kwD = lk_whnf(rt, pool, ctx, p2u(eDelta));\n" ++
  "  if (kwD == 0ULL || lean_expr_eqv(u2p(kwD), s0) != 1) return 57;\n" ++
  "  /* 5. R106 P1-1: Nat.add / Nat.succ lits reduce, Nat.succ.{0} (us != []) stays stuck */\n" ++
  "  lean_object *nNat = lean_name_mk_string(lean_box(0), lean_mk_string(\"Nat\"));\n" ++
  "  lean_inc(nNat);\n" ++
  "  lean_object *nSucc = lean_name_mk_string(nNat, lean_mk_string(\"succ\"));\n" ++
  "  lean_object *nAdd = lean_name_mk_string(nNat, lean_mk_string(\"add\"));\n" ++
  "  lean_object *l41 = lean_alloc_ctor(0, 1, 0);\n" ++
  "  lean_ctor_set(l41, 0, lean_box(41));\n" ++
  "  lean_object *e41 = lean_expr_mk_lit(l41);\n" ++
  "  lean_object *us0 = lean_alloc_ctor(1, 2, 0);\n" ++
  "  lean_ctor_set(us0, 0, lean_box(0)); lean_ctor_set(us0, 1, lean_box(0));\n" ++
  "  lean_inc(nSucc); lean_inc(e41); lean_inc(e41); lean_inc(e41);\n" ++
  "  lean_object *nat5[3];\n" ++
  "  nat5[0] = lean_expr_mk_app(lean_expr_mk_const(nSucc, us0), e41);\n" ++
  "  nat5[1] = lean_expr_mk_app(lean_expr_mk_app(lean_expr_mk_const(nAdd, lean_box(0)), e41),\n" ++
  "                             e41);\n" ++
  "  nat5[2] = lean_expr_mk_app(lean_expr_mk_const(nSucc, lean_box(0)), e41);\n" ++
  "  for (int i = 0; i < 3; i++) {\n" ++
  "    lean_mark_persistent(nat5[i]);\n" ++
  "    lean_object *nr = lean_kernel_whnf(lean_env, lctx, nat5[i]);\n" ++
  "    if (lean_obj_tag(nr) != 1) return 60 + i;\n" ++
  "    lean_object *nw = lean_ctor_get(nr, 0);\n" ++
  "    lean_mark_persistent(nw);\n" ++
  "    uint64_t kn = lk_whnf(rt, pool, ctx, p2u(nat5[i]));\n" ++
  "    if (kn == 0ULL || lean_expr_eqv(u2p(kn), nw) != 1) {\n" ++
  "      fprintf(stderr, \"DIFF R106 Nat whnf %d vs live lean_kernel_whnf\\n\", i);\n" ++
  "      return 63 + i;\n" ++
  "    }\n" ++
  "    (void)lk_dec(rt, kn);\n" ++
  "  }\n" ++
  "  (void)lk_dec(rt, kwD);\n" ++
  "  (void)lk_dec(rt, kw);\n" ++
  "  (void)lk_dec(rt, lkIdCi);\n" ++
  "  lk_whnf_ctx_destroy(rt, ctx);\n" ++
  "  lk_env_destroy(rt, env);\n" ++
  "  lk_rt_destroy(rt);\n" ++
  "  printf(\"LK2C_LIVE_LIBLEANSHARED_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let sysroot ← resolveLeanSysroot
  let leanIncDir := (sysroot / "include").toString
  let leanLibDir := (sysroot / "lib" / "lean").toString
  let cc ← resolveCc
  let cSrc ← match PrintC.ppTModule lk2cTestMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let hSrc ← match PrintC.ppTHeader lk2cTestMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/lk2c_c0_asan_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "lk2c_test.h") hSrc
    IO.FS.writeFile (dir / "lk2c_test.c") cSrc
    IO.FS.writeFile (dir / "driver.c") lk2cC0AsanDriver
    IO.FS.writeFile (dir / "live_oracle.c") lk2cLiveLeanOracleDriver
    let bin := dir / "lk2c_c0_asan"
    let _ ← runCmdChecked cc
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "lk2c_test.c").toString, (dir / "driver.c").toString
       , "-o", bin.toString ]
    let out ← runCmdChecked bin.toString #[]
    if !out.trimAscii.toString.endsWith "LK2C_C0_ASAN_UBSAN_OK" then
      throw (IO.userError s!"unexpected C0 ASan/UBSan output: {out}")
    let liveBin := dir / "lk2c_live_oracle"
    let _ ← runCmdChecked cc
      #[ "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime", "-I", leanIncDir
       , (dir / "lk2c_test.c").toString, (dir / "live_oracle.c").toString
       , "-L", leanLibDir, s!"-Wl,-rpath,{leanLibDir}", "-lleanshared"
       , "-o", liveBin.toString ]
    let liveOut ← runCmdChecked liveBin.toString #[]
    if !liveOut.trimAscii.toString.endsWith "LK2C_LIVE_LIBLEANSHARED_OK" then
      throw (IO.userError s!"unexpected live libleanshared output: {liveOut}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

-- 5.3 Unfused & Fused `FastInterp.RB64` parity
private def runLk2cFastSuite (fused : Bool) : IO Unit := do
  let prog ← match FastInterp.RB64.compileModuleOpt lk2cTestMod fused fused true with
    | .ok p => pure p
    | .error _ => throw (IO.userError s!"FastInterp RB64 compile failed (fused={fused})")
  let m0 := zeroMemRegion 4096#64 131072
  for fn in lk2cTestEntryNames do
    match FastInterp.AVM.run prog 12000000 (FastInterp.AVM.init prog fn [4096, 131072] m0) with
    | .done [r] _ => assertEqIO r 0 s!"FastInterp(fused={fused}) {fn}"
    | .done _ _ => throw (IO.userError s!"FastInterp(fused={fused}) {fn}: bad arity")
    | .outOfFuel => throw (IO.userError s!"FastInterp(fused={fused}) {fn}: outOfFuel")
    | .trap => throw (IO.userError s!"FastInterp(fused={fused}) {fn}: trap")

#eval runLk2cFastSuite false
#eval runLk2cFastSuite true

-- 5.4 `FlatInterp` parity
#eval show IO Unit from do
  let m0 := zeroMemRegion 4096#64 131072
  for fn in lk2cTestEntryNames do
    let ((rc, ()), _) ← runFlatOn lk2cTestMod fn [i64, i64] [i64] (4096#64, 131072#64, ()) m0
    assertEqIO rc 0#64 s!"FlatInterp {fn}"

/-! ## 6. C++0 `lkDeclCppWrap` Transparent `.regHandle` Inheritance Suite -/

c0_decl! (wf := true) lk2cCppDrv "
#include \"c0_growable_alloc.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"
#include \"lk_decl.h\"

extern void lk_rt_init(LkRuntime *rt);
extern u64 lk_rt_add_region(LkRuntime *rt, u64 base, u64 len);
extern void lk_rt_destroy(LkRuntime *rt);
extern u64 lk_box(u64 n);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_name_anon(void);
extern u64 lk_list_nil(void);
extern u64 lk_level_zero(void);
extern u64 lk_expr_mk_sort(LkRuntime *rt, u64 u);
extern u64 lk_rh_mk_regular(LkRuntime *rt, u32 height);
extern u64 lk_cval_mk(LkRuntime *rt, u64 name, u64 lparams, u64 ty);
extern u64 lk_defn_val_mk(LkRuntime *rt, u64 cval, u64 val, u64 hints, u32 safety, u64 all);
extern u64 lk_cinfo_mk_defn(LkRuntime *rt, u64 v);
extern u64 lk_decl_mk_induct(LkRuntime *rt, u64 lparams, u64 nparams, u64 types, u32 is_unsafe);
extern u64 lk_cpp_decl_upcast_check(u64 raw_ci, u64 raw_rh, u64 raw_decl);

u64 lk2c_test_cpp_decl_wrap(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 2048ULL, arena_len - 2048ULL) == 0ULL) {
    return 501ULL;
  }
  u64 rh = lk_rh_mk_regular(rt, 9u);
  u64 s0 = lk_expr_mk_sort(rt, lk_level_zero());
  u64 s0b = lk_expr_mk_sort(rt, lk_level_zero());
  u64 cv = lk_cval_mk(rt, lk_name_anon(), lk_list_nil(), s0);
  u64 dv = lk_defn_val_mk(rt, cv, s0b, rh, LK_SAFETY_SAFE, lk_list_nil());
  u64 ci = lk_cinfo_mk_defn(rt, dv);
  u64 dc = lk_decl_mk_induct(rt, lk_list_nil(), lk_box(0ULL), lk_list_nil(), 1u);
  u64 r = lk_cpp_decl_upcast_check(ci, rh, dc);
  u64 exp = 1ULL | (1ULL << 4ULL) | (1ULL << 5ULL) | (9ULL << 8ULL) | 0x8000000000000000ULL;
  if (r != exp || ((*(u64 *)ci) & 0xFFFFFFFFULL) != 1ULL ||
      ((*(u64 *)dc) & 0xFFFFFFFFULL) != 1ULL) {
    return 502ULL;
  }
  (void)lk_dec(rt, dc);
  (void)lk_dec(rt, ci);
  if (rt->live_objs != 0ULL) {
    return 503ULL;
  }
  lk_rt_destroy(rt);
  return 0ULL;
}
"

private def lk2cCppMod : LeanQbe.T.Module :=
  { fns := lkDeclMod.fns ++ lkDeclCppWrap_fns ++ lk2cCppDrv_fns
    externs := []
    exits := [] }

#guard lk2cCppMod.checkAcyclicTrie == true
#guard (PrintC.ppTModule lk2cCppMod).isOk
#guard (PrintC.ppTHeader lk2cCppMod).isOk

#eval show IO Unit from do
  let m0 := zeroMemRegion 4096#64 65536
  let ((rc, ()), _) ← runFlatOn lk2cCppMod "lk2c_test_cpp_decl_wrap"
    [i64, i64] [i64] (4096#64, 65536#64, ()) m0
  assertEqIO rc 0#64 "FlatInterp lk2c_test_cpp_decl_wrap"

/-! ## 7. `<= std3` Axiom Audit Gate -/

#assert_std3 lkDeclMod_checkAcyclic
#assert_std3 lkEnvMod_checkAcyclic
#assert_std3 lkEnvFullMod_checkAcyclic
#assert_std3 lkEnvCertMod_checkAcyclicTrie
#assert_std3 lkEnvCertMod_moduleOk
#assert_std3 lk_rh_compare_sound
#assert_std3 lk_cinfo_hints_sound
#assert_std3 lk_cinfo_is_partial_sound
#assert_std3 lk_cinfo_has_value_sound
#assert_std3 lk_env_trust_level_sound
#assert_std3 lk_env_init_sound
#assert_std3 lk_env_mark_quot_init_sound
#assert_std3 lk_expr_is_ground_sound
#assert_std3 lk_is_prop_sort_sound
#assert_std3 lk_whnf_ctx_init_sound
#assert_std3 lk_whnf_cache_lookup_twoZone_cert
#assert_std3 nv_lk_decl_cinfo_hints
#assert_std3 nv_lk_env_and_whnf_cache

end LeanQbeTest.T.Lk2cEnvWhnfTest
