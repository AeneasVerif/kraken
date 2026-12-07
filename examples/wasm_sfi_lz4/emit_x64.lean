/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import LeanQbe.T.Examples.WasmShowcase.HostWrapper
import LeanQbe.T.Driver
import LeanQbe.T.MainInline
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.PrintATTAlign

/-!
# Standalone SysV x86-64 Assembly Emitter (`examples/wasm_sfi_lz4/emit_x64.lean`)

Emits `lz4ClosedMod` (`lz4TopoMod` + C-ABI `lz4_sfi_*` wrappers) via
`Module.optInline` + `Driver.compileFnsWith OptConfig.o3 x64Isa x64LegalTarget`.
-/

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.WasmShowcase

public def main (args : List String) : IO Unit := do
  let outPath ← match args with
    | p :: _ => pure p
    | [] => throw <| IO.userError "usage: emit_x64.lean <out.s>"
  let optMod := Module.optInline lz4ClosedMod
  match Driver.compileFnsWith OptConfig.o3 x64Isa x64LegalTarget optMod.fns with
  | .error e => throw <| IO.userError s!"compile error: {e}"
  | .ok ds =>
    let asm := Driver.emitAsm toATTAligned optMod.fns ds
    IO.FS.writeFile outPath asm
    IO.println s!"Emitted {outPath}: {optMod.fns.length} fns, {ds.length} directives"
