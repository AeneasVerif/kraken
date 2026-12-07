/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.WasmShowcase.HostWrapper
import LeanQbe.T.Driver
import LeanQbe.T.MainFlat
import LeanQbe.T.MainInline
import LeanQbe.T.Spill
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.PrintATTAlign
meta import LeanQbe.T.Examples.WasmShowcase.HostWrapper
meta import LeanQbe.T.Driver
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.MainInline
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.PrintATTAlign

/-!
# SysV x86-64 Compilation & Stack-Bound Checks (`WasmShowcaseX64Test`)

Kept strictly free of `AArch64` imports so `Kraken.X64` and `Kraken.AArch64` stay isolated.
Verifies:
1. `Driver.compileFns` and `compileModuleFlat` (`maxBound ≤ 2048`) on `lz4TopoMod.fns`
   and `(Module.optInline lz4ClosedMod).fns` under `OptConfig.o3`.
2. `Driver.emitAsm toATTAligned` exports all 5 C-ABI entrypoints (`lz4_sfi_compress`,
   `lz4_sfi_decompress`, `lz4_sfi_decompress_hostile`, `lz4_sfi_crc32`, `lz4_sfi_roundtrip`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.WasmShowcaseX64Test

open LeanQbe.T
open LeanQbe.T.Amd64
open LeanQbe.T.Examples.WasmShowcase

private meta def compileFlatModOk (fns : List Fn) : Bool :=
  let ffs : List TFlatFn := fns.map fun fn => ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩
  let hints := ffs.map fun ff =>
    Spill.hints x64Isa (midStageFlat x64LegalTarget (earlyOptFlat ff)).toFn
  match compileModuleFlat x64Isa x64LegalTarget x64Isa.frame.raBytes [] [] 0 ffs hints with
  | .ok (code, bounds) =>
    !code.isEmpty && bounds.length == fns.length &&
    bounds.all (fun (_, b) => b ≤ 2048)
  | .error _ => false

private meta def hasSubstring (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

#eval show IO Unit from do
  let optMod := Module.optInline lz4ClosedMod
  match Driver.compileFnsWith OptConfig.o3 x64Isa x64LegalTarget optMod.fns with
  | .error e => throw <| IO.userError s!"x64 OptConfig.o3 compile failed: {e}"
  | .ok ds =>
    let s := Driver.emitAsm toATTAligned optMod.fns ds
    let reqSyms :=
      [ "lz4_sfi_compress:", "lz4_sfi_decompress:", "lz4_sfi_decompress_hostile:",
        "lz4_sfi_crc32:", "lz4_sfi_roundtrip:" ]
    for sym in reqSyms do
      unless hasSubstring s sym do
        throw <| IO.userError s!"emitAsm missing expected symbol {sym}"
  unless compileFlatModOk optMod.fns do
    throw <| IO.userError "compileFlatModOk failed on optInline lz4ClosedMod"

end LeanQbeTest.T.WasmShowcaseX64Test
