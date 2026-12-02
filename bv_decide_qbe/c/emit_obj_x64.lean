import EmitCommon
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.Asm.Lower
import LeanQbe.T.Amd64.Asm.EmitElf
import LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData

set_option autoImplicit false

def main (args : List String) : IO Unit := do
  let [outPath] := args | throw (IO.userError "usage: emit_obj_x64.lean <out.o>")
  let fns := LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData.fns
  let hints := LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData.hints
  let dirs ← EmitCommon.compileModDirs
    LeanQbe.T.Amd64.x64Isa LeanQbe.T.Amd64.x64LegalTarget 8 [] fns hints "x64 kissat"
  EmitCommon.emitElfFile "x64" outPath
    (LeanQbe.T.Amd64.Asm.lowerDirectives (fns.map (·.name)) dirs true true)
    (·.relocs) EmitCommon.expectNoRelocs
    (LeanQbe.T.Amd64.Asm.emitElf64 · (some ["bv_solve_bytes"]))
