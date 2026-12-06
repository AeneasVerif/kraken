/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.IRFuzzDiffTest
import LeanQbe.T.Arm64.Targ
import LeanQbe.T.Arm64.DebugAsm
meta import LeanQbeTest.T.IRFuzzGen
meta import LeanQbeTest.T.IRFuzzDiffTest
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.DebugAsm

/-!
# AArch64 `-O0` vs `-O2` Backend Fuzzing & DebugAsm Export (`IRFuzzArm64Test`)

Validates `compileFlatFnO0`, `compileFlatFnO2`, and `emitArm64DebugAsmChecked` (`some` vs `none`
CFI parity) on seeded multi-block `TFlat` functions (`IRFuzzGen`) using `armTarget`/
`armLegalTarget`, and exports `-O0` vs `-O2` AArch64 DebugAsm + C harness when invoked as a CLI.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.IRFuzz.Arm64

open LeanQbe.T
open LeanQbe.T.Arm64
open LeanQbeTest.T.IRFuzz
open LeanQbeTest.T.IRFuzz.DiffTest

def checkArm64One (seed : Nat) (checkCfi : Bool := false) : Except String Unit := do
  let f := genCoreTFlatFn seed
  let (d0, fn0, h0) ← compileFlatFnO0 armTarget.toIsa armLegalTarget f
  let (d2, fn2, h2) ← compileFlatFnO2 armTarget.toIsa armLegalTarget f
  if checkCfi then
    let aa0 ← emitArm64DebugAsmChecked [fn0.toFn] d0 (some [h0])
    let aa0n ← emitArm64DebugAsmChecked [fn0.toFn] d0 none
    if aa0 != aa0n then throw s!"seed {seed}: arm64 -O0 DebugAsm parity mismatch"
    let aa2 ← emitArm64DebugAsmChecked [fn2.toFn] d2 (some [h2])
    let aa2n ← emitArm64DebugAsmChecked [fn2.toFn] d2 none
    if aa2 != aa2n then throw s!"seed {seed}: arm64 -O2 DebugAsm parity mismatch"

def checkArm64Batch (start count : Nat) (cfiStride : Nat := 8) : Bool :=
  (List.range count).all fun i =>
    (checkArm64One (start + i) (i % cfiStride == 0)).isOk

def checkArm64O0RawBatch (start count : Nat) : Bool :=
  (List.range count).all fun i =>
    (compileFlatFnO0Raw armTarget.toIsa armLegalTarget (genCoreTFlatFn (start + i))).isOk

def renderU64Hex (v : BitVec 64) : String :=
  "0x" ++ String.ofList (Nat.toDigits 16 v.toNat) ++ "ULL"

def renderNativeArm64Harness (seeds : List Nat) : IO (String × String) := do
  let mut asmChunks : List String := []
  let mut decls : List String := []
  let mut calls : List String := []
  for s in seeds do
    let f0 := { genCoreTFlatFn s with name := s!"fuzz_{s}_o0" }
    let f2 := { genCoreTFlatFn s with name := s!"fuzz_{s}_o2" }
    let (d0, fn0, h0) ← match compileFlatFnO0 armTarget.toIsa armLegalTarget f0 with
      | .ok r => pure r | .error e => throw <| IO.userError e
    let (d2, fn2, h2) ← match compileFlatFnO2 armTarget.toIsa armLegalTarget f2 with
      | .ok r => pure r | .error e => throw <| IO.userError e
    let a0 ← match emitArm64DebugAsmChecked [fn0.toFn] d0 (some [h0]) with
      | .ok txt => pure txt | .error e => throw <| IO.userError e
    let a2 ← match emitArm64DebugAsmChecked [fn2.toFn] d2 (some [h2]) with
      | .ok txt => pure txt | .error e => throw <| IO.userError e
    asmChunks := asmChunks ++ [a0, a2]
    let (_, x, y, z, c, ()) := mkCoreArgs s
    let exp ← match evalCoreFn f0 s with
      | .ok (.ok (r, ()) m') => pure (r, m')
      | .ok _ => throw <| IO.userError s!"native arm64 seed {s}: non-ok FlatInterp result"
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
    s!"  printf(\"arm64_native_diff PASS ({seeds.length} fuzzed " ++
    "-O0/-O2/FlatInterp pairs)\\n\");\n" ++
    "  return 0;\n}\n"
  pure (fullAsm, fullC)

def main (args : List String) : IO UInt32 := do
  let n := (args.head? >>= String.toNat?).getD 256
  IO.println s!"Running IRFuzzArm64Test diagnostics (n={n})..."
  for i in List.range n do
    match checkArm64One i (i % 8 == 0) with
    | .ok () => pure ()
    | .error e => IO.eprintln s!"FAIL arm64: {e}"; return 1
  if let some outStr := (args.drop 1).head? then
    let outDir : System.FilePath := outStr
    IO.FS.createDirAll outDir
    let (asmTxt, cTxt) ← renderNativeArm64Harness (List.range 64)
    IO.FS.writeFile (outDir / "fuzz_arm64_debug.s") asmTxt
    IO.FS.writeFile (outDir / "fuzz_arm64_main.c") cTxt
    IO.println s!"IRFuzzArm64Test generated artifacts in {outDir}"
  IO.println s!"IRFuzzArm64Test PASS ({n} seeds)"
  return 0

#guard checkArm64Batch 0 32 8
#guard checkArm64O0RawBatch 0 16

end LeanQbeTest.T.IRFuzz.Arm64

public def main (args : List String) : IO UInt32 := LeanQbeTest.T.IRFuzz.Arm64.main args
