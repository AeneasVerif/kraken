import EmitCommon
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData

set_option autoImplicit false

def main (args : List String) : IO Unit :=
  EmitCommon.emitAsmFile
    LeanQbe.T.Amd64.x64Isa LeanQbe.T.Amd64.x64LegalTarget 8 []
    LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData.fns
    LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData.hints
    ["bv_solve_bytes"]
    (fun dirs => LeanQbe.T.Amd64.toATTWithAlign none dirs none ++ "\n")
    "usage: emit_asm_x64.lean <out.s>" args
