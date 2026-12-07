/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.IRFuzzDiffTest
import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Amd64.DebugAsm
meta import LeanQbeTest.T.IRFuzzGen
meta import LeanQbeTest.T.IRFuzzDiffTest
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.PrintCpp
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.DebugAsm

/-!
# x86-64 `-O0` vs `-O2` Backend Fuzzing & DebugAsm/C++ Artifact Generator (`IRFuzzX64Test`)

Validates `compileFlatFnO0`, `compileFlatFnO2`, and `emitX64DebugAsmChecked` (`some` vs `none`
CFI parity) on seeded multi-block `TFlat` functions (`IRFuzzGen`) via `x64Target`/`x64LegalTarget`,
and exports `-O0` vs `-O2` C++20 + native x86-64 ELF `.s` harnesses for `test/compiler/run.sh`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.IRFuzz.X64

open LeanQbe.T
open LeanQbe.T.Amd64
open LeanQbeTest.T.IRFuzz
open LeanQbeTest.T.IRFuzz.DiffTest

def checkX64One (seed : Nat) (checkCfi : Bool := false) : Except String Unit := do
  let f := genCoreTFlatFn seed
  let (d0, fn0, h0) ← compileFlatFnO0 x64Target.toIsa x64LegalTarget f
  let (d2, fn2, h2) ← compileFlatFnO2 x64Target.toIsa x64LegalTarget f
  if checkCfi then
    let ax0 ← emitX64DebugAsmChecked [fn0.toFn] d0 (some [h0])
    let ax0n ← emitX64DebugAsmChecked [fn0.toFn] d0 none
    if ax0 != ax0n then throw s!"seed {seed}: x64 -O0 DebugAsm parity mismatch"
    let ax2 ← emitX64DebugAsmChecked [fn2.toFn] d2 (some [h2])
    let ax2n ← emitX64DebugAsmChecked [fn2.toFn] d2 none
    if ax2 != ax2n then throw s!"seed {seed}: x64 -O2 DebugAsm parity mismatch"

def checkX64Batch (start count : Nat) (cfiStride : Nat := 8) : Bool :=
  (List.range count).all fun i =>
    (checkX64One (start + i) (i % cfiStride == 0)).isOk

def checkX64O0RawBatch (start count : Nat) : Bool :=
  (List.range count).all fun i =>
    (compileFlatFnO0Raw x64Target.toIsa x64LegalTarget (genCoreTFlatFn (start + i))).isOk

def renderU64Hex (v : BitVec 64) : String :=
  let digits := Nat.toDigits 16 v.toNat
  "0x" ++ String.ofList digits ++ "ULL"

def renderVal (t : Ty) (v : Val t) : String :=
  match t with
  | .bool => if v then "true" else "false"
  | .bits n => s!"tqbe::bits<{n}>(0x{String.ofList (Nat.toDigits 16 v.toNat)}ULL)"
  | .float .s =>
    s!"tqbe::fval<tqbe::Fmt::s>::from_u64(0x{String.ofList (Nat.toDigits 16 v.toNat)}ULL)"
  | .float .d =>
    s!"tqbe::fval<tqbe::Fmt::d>::from_u64(0x{String.ofList (Nat.toDigits 16 v.toNat)}ULL)"
  | _ => "{}"

def renderCoreDriverCpp (seeds : List Nat) : IO String := do
  let mut fnsO0 : List TFlatFn := []
  let mut fnsO2 : List TFlatFn := []
  let mut calls : List String := []
  for s in seeds do
    let f0 := { genCoreTFlatFn s with name := s!"fuzz_{s}_o0" }
    let ef := earlyOptFlat f0
    let mf := midStageFlat x64LegalTarget ef
    let f2 := { mf with name := s!"fuzz_{s}_o2" }
    fnsO0 := fnsO0 ++ [f0]
    fnsO2 := fnsO2 ++ [f2]
    let (base, x, y, z, c, ()) := mkCoreArgs s
    let exp ← match evalCoreFn f0 s with
      | .ok (.ok (r, ()) m') => pure (r, m')
      | .ok _ => throw <| IO.userError s!"core seed {s}: non-ok FlatInterp result"
      | .error e => throw <| IO.userError e
    let memInit := String.join <| (List.range fuzzMemBytes).map fun idx =>
      let b := ((s * 37 + idx * 13 + 0x5A) % 256)
      s!"    m0.map_byte(base + {idx}, {b}); m2.map_byte(base + {idx}, {b});\n"
    let memChecks := String.join <| (List.range fuzzMemBytes).map fun idx =>
      let addr := base + BitVec.ofNat 64 idx
      let expB := (exp.2.get? addr).getD 0
      s!"    if (m0.read_byte(base + {idx}) != {expB.toNat}U || " ++
      s!"m2.read_byte(base + {idx}) != {expB.toNat}U) return 10;\n"
    calls := calls ++
      [ s!"  \{\n"
      , s!"    tqbe::Mem m0, m2; uint64_t base = {renderU64Hex base};\n"
      , memInit
      , s!"    auto r0 = o0::fuzz_{s}_o0(m0, {renderVal i64 base}, {renderVal i64 x}, " ++
        s!"{renderVal i64 y}, {renderVal i32 z}, {renderVal .bool c});\n"
      , s!"    auto r2 = o2::fuzz_{s}_o2(m2, {renderVal i64 base}, {renderVal i64 x}, " ++
        s!"{renderVal i64 y}, {renderVal i32 z}, {renderVal .bool c});\n"
      , s!"    auto exp = {renderVal i64 exp.1};\n"
      , s!"    if (!tqbe::equiv_eq(r0, exp) || !tqbe::equiv_eq(r2, exp)) return 1;\n"
      , memChecks
      , s!"  }\n"
      ]
  let pp0 ← match PrintCpp.ppModule (fnsO0.map TFlatFn.toFn) with
    | .ok txt => pure txt | .error e => throw <| IO.userError e
  let pp2 ← match PrintCpp.ppModule (fnsO2.map TFlatFn.toFn) with
    | .ok txt => pure txt | .error e => throw <| IO.userError e
  pure <|
    "#include \"tqbe_rt.hpp\"\n#include <cstdio>\n#include <cstdint>\n\n" ++
    "namespace o0 {\n" ++ pp0 ++ "\n} // namespace o0\n\n" ++
    "namespace o2 {\n" ++ pp2 ++ "\n} // namespace o2\n\n" ++
    "int main() {\n" ++ String.join calls ++
    s!"  std::printf(\"core_cpp_diff PASS ({seeds.length} fuzzed fns)\\n\");\n" ++
    "  return 0;\n}\n"

def renderFloatDriverCpp (seeds : List Nat) : IO String := do
  let mut fnsO0 : List TFlatFn := []
  let mut fnsO2 : List TFlatFn := []
  let mut calls : List String := []
  for s in seeds do
    let f0 := { genFloatBitcntTFlatFn s with name := s!"ffuzz_{s}_o0" }
    let ef := earlyOptFlat f0
    let f2 := { ef with name := s!"ffuzz_{s}_o2" }
    fnsO0 := fnsO0 ++ [f0]
    fnsO2 := fnsO2 ++ [f2]
    let (x, s32, d64, (p0, p1), c, ()) := mkFloatArgs s
    let (ri, rf32, rf64, (rp0, rp1)) ← match evalFloatFn f0 s with
      | .ok (.ok (v0, v1, v2, v3, ()) _) => pure (v0, v1, v2, v3)
      | .ok _ => throw <| IO.userError s!"float seed {s}: non-ok FlatInterp result"
      | .error e => throw <| IO.userError e
    calls := calls ++
      [ s!"  \{\n    tqbe::Mem m0, m2;\n"
      , s!"    tqbe::pair<tqbe::fval<tqbe::Fmt::s>, tqbe::fval<tqbe::Fmt::s>> pin" ++
        s!"\{{renderVal f32 p0}, {renderVal f32 p1}};\n"
      , s!"    auto r0 = fo0::ffuzz_{s}_o0(m0, {renderVal i64 x}, {renderVal f32 s32}, " ++
        s!"{renderVal f64 d64}, pin, {renderVal .bool c});\n"
      , s!"    auto r2 = fo2::ffuzz_{s}_o2(m2, {renderVal i64 x}, {renderVal f32 s32}, " ++
        s!"{renderVal f64 d64}, pin, {renderVal .bool c});\n"
      , s!"    auto exp = std::make_tuple({renderVal i64 ri}, {renderVal f32 rf32}, " ++
        s!"{renderVal f64 rf64}, tqbe::pair<tqbe::fval<tqbe::Fmt::s>, " ++
        s!"tqbe::fval<tqbe::Fmt::s>>\{{renderVal f32 rp0}, {renderVal f32 rp1}});\n"
      , s!"    if (!tqbe::equiv_eq(r0, r2)) return 2;\n"
      , s!"    if (!tqbe::equiv_eq(r0, exp)) return 3;\n  }\n"
      ]
  let pp0 ← match PrintCpp.ppModule (fnsO0.map TFlatFn.toFn) with
    | .ok txt => pure txt | .error e => throw <| IO.userError e
  let pp2 ← match PrintCpp.ppModule (fnsO2.map TFlatFn.toFn) with
    | .ok txt => pure txt | .error e => throw <| IO.userError e
  pure <|
    "#include \"tqbe_rt.hpp\"\n#include <cstdio>\n#include <tuple>\n\n" ++
    "namespace fo0 {\n" ++ pp0 ++ "\n} // namespace fo0\n\n" ++
    "namespace fo2 {\n" ++ pp2 ++ "\n} // namespace fo2\n\n" ++
    "int main() {\n" ++ String.join calls ++
    s!"  std::printf(\"float_bitcnt_cpp_diff PASS ({seeds.length} fuzzed fns)\\n\");\n" ++
    "  return 0;\n}\n"

def renderNativeX64Harness (seeds : List Nat) : IO (String × String) := do
  let mut asmChunks : List String := []
  let mut decls : List String := []
  let mut calls : List String := []
  for s in seeds do
    let f0 := { genCoreTFlatFn s with name := s!"fuzz_{s}_o0" }
    let f2 := { genCoreTFlatFn s with name := s!"fuzz_{s}_o2" }
    let (d0, fn0, h0) ← match compileFlatFnO0 x64Target.toIsa x64LegalTarget f0 with
      | .ok r => pure r | .error e => throw <| IO.userError e
    let (d2, fn2, h2) ← match compileFlatFnO2 x64Target.toIsa x64LegalTarget f2 with
      | .ok r => pure r | .error e => throw <| IO.userError e
    let a0 ← match emitX64DebugAsmChecked [fn0.toFn] d0 (some [h0]) with
      | .ok txt => pure txt | .error e => throw <| IO.userError e
    let a2 ← match emitX64DebugAsmChecked [fn2.toFn] d2 (some [h2]) with
      | .ok txt => pure txt | .error e => throw <| IO.userError e
    asmChunks := asmChunks ++ [a0, a2]
    let (_, x, y, z, c, ()) := mkCoreArgs s
    let exp ← match evalCoreFn f0 s with
      | .ok (.ok (r, ()) m') => pure (r, m')
      | .ok _ => throw <| IO.userError s!"native x64 seed {s}: non-ok FlatInterp result"
      | .error e => throw <| IO.userError e
    let initC := String.join <| (List.range fuzzMemBytes).map fun idx =>
      let b := ((s * 37 + idx * 13 + 0x5A) % 256)
      s!"    b0[{idx}] = {b}; b2[{idx}] = {b};\n"
    let memCheckC := String.join <| (List.range fuzzMemBytes).map fun idx =>
      let addr := fuzzMemBase + BitVec.ofNat 64 idx
      let expB := (exp.2.get? addr).getD 0
      s!"    if (b0[{idx}] != {expB.toNat} || b2[{idx}] != {expB.toNat}) return 4;\n"
    decls := decls ++
      [ s!"extern uint64_t fuzz_{s}_o0(uint8_t*, uint64_t, uint64_t, uint32_t, bool);\n"
      , s!"extern uint64_t fuzz_{s}_o2(uint8_t*, uint64_t, uint64_t, uint32_t, bool);\n"
      ]
    calls := calls ++
      [ s!"  \{\n    uint8_t b0[64], b2[64];\n"
      , initC
      , s!"    uint64_t r0 = fuzz_{s}_o0(b0, {renderU64Hex x}, {renderU64Hex y}, " ++
        s!"{z.toNat}U, {if c then 1 else 0});\n"
      , s!"    uint64_t r2 = fuzz_{s}_o2(b2, {renderU64Hex x}, {renderU64Hex y}, " ++
        s!"{z.toNat}U, {if c then 1 else 0});\n"
      , s!"    uint64_t exp = {renderU64Hex exp.1};\n"
      , s!"    if (r0 != exp || r2 != exp) return 3;\n"
      , memCheckC
      , s!"  }\n"
      ]
  let fullAsm := String.intercalate "\n" asmChunks
  let fullC :=
    "#include <stdbool.h>\n#include <stdint.h>\n#include <stdio.h>\n\n" ++
    String.join decls ++ "\nint main(void) {\n" ++ String.join calls ++
    s!"  printf(\"x64_native_diff PASS ({seeds.length} fuzzed -O0/-O2/FlatInterp pairs)\\n\");\n" ++
    "  return 0;\n}\n"
  pure (fullAsm, fullC)

def main (args : List String) : IO UInt32 := do
  let outDir : System.FilePath := args.headD "/tmp/leanqbe-compiler-fuzz"
  IO.FS.createDirAll outDir
  let coreSeeds := List.range 128
  let floatSeeds := List.range 64
  let nativeSeeds := List.range 64
  IO.FS.writeFile (outDir / "fuzz_core_diff.cpp") (← renderCoreDriverCpp coreSeeds)
  IO.FS.writeFile (outDir / "fuzz_float_diff.cpp") (← renderFloatDriverCpp floatSeeds)
  let (x64Asm, x64C) ← renderNativeX64Harness nativeSeeds
  IO.FS.writeFile (outDir / "fuzz_x64_debug.s") x64Asm
  IO.FS.writeFile (outDir / "fuzz_x64_main.c") x64C
  IO.println s!"IRFuzzX64Test generated artifacts in {outDir}"
  return 0

#guard checkX64Batch 0 32 8
#guard checkX64O0RawBatch 0 16

end LeanQbeTest.T.IRFuzz.X64

public def main (args : List String) : IO UInt32 := LeanQbeTest.T.IRFuzz.X64.main args
