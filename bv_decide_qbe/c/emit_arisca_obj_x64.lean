import EmitCommon
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.Asm.Lower
import LeanQbe.T.Amd64.Asm.EmitElf
import LeanQbe.T.Examples.Arisca.WasmFull.Module
import LeanQbe.T.Examples.Bitblast.Build.Amd64.AEmitData

set_option autoImplicit false

private def ariscaExports : List String :=
  [ "bv_solve_bytes_arisca"
  , "arisca_full_solve_and_check_aig"
  , "arisca_full_solve_and_check_bytes"
  , "arisca_check_bytes" ]

def main (args : List String) : IO Unit := do
  let [outPath] := args | throw (IO.userError "usage: emit_arisca_obj_x64.lean <out.o>")
  let fns := LeanQbe.T.Examples.Bitblast.Build.Amd64.AEmitData.fns
  let hints := LeanQbe.T.Examples.Bitblast.Build.Amd64.AEmitData.hints
  let ext := [(LeanQbe.T.Examples.Arisca.WasmFull.wasmGuestExtern.sig, 30720)]
  let dirs ← EmitCommon.compileModDirs
    LeanQbe.T.Amd64.x64Isa LeanQbe.T.Amd64.x64LegalTarget 8 ext fns hints "x64 arisca"
  EmitCommon.emitElfFile "x64 arisca" outPath
    (LeanQbe.T.Amd64.Asm.lowerDirectives (fns.map (·.name)) dirs true true)
    (·.relocs) (EmitCommon.expectOnlyReloc "arisca_wasm_solve_aig")
    (LeanQbe.T.Amd64.Asm.emitElf64 · (some ariscaExports))
