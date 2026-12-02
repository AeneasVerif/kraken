import EmitCommon
import LeanQbe.T.Arm64.Isa
import LeanQbe.T.Arm64.Asm.Lower
import LeanQbe.T.Arm64.Asm.EmitElf
import LeanQbe.T.Examples.Bitblast.Build.Arm64.KEmitData

set_option autoImplicit false

def main (args : List String) : IO Unit := do
  let [outPath] := args | throw (IO.userError "usage: emit_obj_arm64.lean <out.o>")
  let fns := LeanQbe.T.Examples.Bitblast.Build.Arm64.KEmitData.fns
  let hints := LeanQbe.T.Examples.Bitblast.Build.Arm64.KEmitData.hints
  let dirs ← EmitCommon.compileModDirs
    LeanQbe.T.Arm64.armIsa LeanQbe.T.Arm64.armLegalTarget 0 [] fns hints "arm64 kissat"
  EmitCommon.emitElfFile "arm64" outPath
    (LeanQbe.T.Arm64.Asm.lowerDirectives (fns.map (·.name)) dirs false true)
    (·.relocs) EmitCommon.expectNoRelocs
    (LeanQbe.T.Arm64.Asm.emitElf64 · (some ["bv_solve_bytes"]))
