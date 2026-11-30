import LeanQbe.T.Main
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.Asm.Lower
import LeanQbe.T.Amd64.Asm.EmitElf
import LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData

set_option autoImplicit false

private def solverExports : List String := ["bv_solve_bytes"]

def main (args : List String) : IO Unit := do
  let [outPath] := args | throw (IO.userError "usage: emit_obj_x64.lean <out.o>")
  let fns := LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData.fns
  let hints := LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData.hints
  let (dirs, _) ← match LeanQbe.T.compileModule
      LeanQbe.T.Amd64.x64Isa LeanQbe.T.Amd64.x64LegalTarget 8 [] [] 0 fns hints with
    | .ok res => pure res
    | .error e => throw (IO.userError e)
  let globals := fns.map (·.name)
  let lm ← match LeanQbe.T.Amd64.Asm.lowerDirectives globals dirs true true with
    | .ok lm => pure lm
    | .error e => throw (IO.userError s!"x64 lowerDirectives failed: {e}")
  if !lm.relocs.isEmpty then
    throw (IO.userError s!"x64 kissat_solver expected 0 relocations, got {lm.relocs.length}")
  let elf ← match LeanQbe.T.Amd64.Asm.emitElf64 lm (some solverExports) with
    | .ok bytes => pure bytes
    | .error e => throw (IO.userError s!"x64 emitElf64 failed: {e}")
  IO.FS.writeBinFile outPath elf
