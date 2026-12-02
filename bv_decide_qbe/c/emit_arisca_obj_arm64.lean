import EmitCommon
import LeanQbe.T.Arm64.Isa
import LeanQbe.T.Arm64.Asm.Lower
import LeanQbe.T.Arm64.Asm.EmitElf
import LeanQbe.T.Examples.Arisca.WasmFull.Module
import LeanQbe.T.Examples.Bitblast.Build.Arm64.AEmitData

set_option autoImplicit false

private def ariscaExports : List String :=
  [ "bv_solve_bytes_arisca"
  , "arisca_full_solve_and_check_aig"
  , "arisca_full_solve_and_check_bytes"
  , "arisca_check_bytes" ]

def main (args : List String) : IO Unit := do
  let [outPath] := args | throw (IO.userError "usage: emit_arisca_obj_arm64.lean <out.o>")
  let fns := LeanQbe.T.Examples.Bitblast.Build.Arm64.AEmitData.fns
  let hints := LeanQbe.T.Examples.Bitblast.Build.Arm64.AEmitData.hints
  let ext := [(LeanQbe.T.Examples.Arisca.WasmFull.wasmGuestExtern.sig, 30720)]
  let dirs ← EmitCommon.compileModDirs
    LeanQbe.T.Arm64.armIsa LeanQbe.T.Arm64.armLegalTarget 0 ext fns hints "arm64 arisca"
  EmitCommon.emitElfFile "arm64 arisca" outPath
    (LeanQbe.T.Arm64.Asm.lowerDirectives (fns.map (·.name)) dirs false true)
    (·.relocs) (EmitCommon.expectOnlyReloc "arisca_wasm_solve_aig")
    (LeanQbe.T.Arm64.Asm.emitElf64 · (some ariscaExports))
