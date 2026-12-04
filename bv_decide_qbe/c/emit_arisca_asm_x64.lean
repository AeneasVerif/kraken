import EmitCommon
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbe.T.Examples.Arisca.WasmFull.Module
import LeanQbe.T.Examples.Bitblast.Build.Amd64.AEmitData

set_option autoImplicit false

private def ariscaGlobals : List String :=
  [ "bv_solve_bytes_arisca"
  , "arisca_full_solve_and_check_aig"
  , "arisca_full_solve_and_check_bytes"
  , "arisca_check_bytes" ]

def main (args : List String) : IO Unit :=
  EmitCommon.emitAsmFile
    LeanQbe.T.Amd64.x64Isa LeanQbe.T.Amd64.x64LegalTarget 8
    [(LeanQbe.T.Examples.Arisca.WasmFull.wasmGuestExtern.sig, 30720)]
    LeanQbe.T.Examples.Bitblast.Build.Amd64.AEmitData.fns
    LeanQbe.T.Examples.Bitblast.Build.Amd64.AEmitData.hints
    ariscaGlobals
    (fun dirs => LeanQbe.T.Amd64.toATTWithAlign none dirs none ++ "\n")
    "usage: emit_arisca_asm_x64.lean <out.s>" args
