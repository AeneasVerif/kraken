import LeanQbe.T.Main
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.Asm.Lower
import LeanQbe.T.Amd64.Asm.EmitElf
import LeanQbe.T.Examples.Bitblast.Build.Amd64.AEmitData

set_option autoImplicit false

private def ariscaExports : List String :=
  ["bv_solve_bytes_art", "bv_bitblast_to_amit", "arisca_check_bytes", "arisca_check_amit_bytes"]

def main (args : List String) : IO Unit := do
  let [outPath] := args | throw (IO.userError "usage: emit_arisca_obj_x64.lean <out.o>")
  let fns := LeanQbe.T.Examples.Bitblast.Build.Amd64.AEmitData.fns
  let hints := LeanQbe.T.Examples.Bitblast.Build.Amd64.AEmitData.hints
  let (dirs, _) ← match LeanQbe.T.compileModule
      LeanQbe.T.Amd64.x64Isa LeanQbe.T.Amd64.x64LegalTarget 8 [] [] 0 fns hints with
    | .ok res => pure res
    | .error e => throw (IO.userError e)
  let globals := fns.map (·.name)
  let lm ← match LeanQbe.T.Amd64.Asm.lowerDirectives globals dirs true true with
    | .ok lm => pure lm
    | .error e => throw (IO.userError s!"x64 arisca lowerDirectives failed: {e}")
  if !lm.relocs.isEmpty then
    throw (IO.userError s!"x64 arisca_chk expected 0 relocations, got {lm.relocs.length}")
  let elf ← match LeanQbe.T.Amd64.Asm.emitElf64 lm (some ariscaExports) with
    | .ok bytes => pure bytes
    | .error e => throw (IO.userError s!"x64 arisca emitElf64 failed: {e}")
  IO.FS.writeBinFile outPath elf
