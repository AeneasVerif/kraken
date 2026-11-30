import LeanQbe.T.Main
import LeanQbe.T.Arm64.Isa
import LeanQbe.T.Arm64.Asm.Lower
import LeanQbe.T.Arm64.Asm.EmitElf
import LeanQbe.T.Examples.Bitblast.Build.Arm64.AEmitData

set_option autoImplicit false

private def ariscaExports : List String :=
  ["bv_solve_bytes_art", "bv_bitblast_to_amit", "arisca_check_bytes", "arisca_check_amit_bytes"]

def main (args : List String) : IO Unit := do
  let [outPath] := args | throw (IO.userError "usage: emit_arisca_obj_arm64.lean <out.o>")
  let fns := LeanQbe.T.Examples.Bitblast.Build.Arm64.AEmitData.fns
  let hints := LeanQbe.T.Examples.Bitblast.Build.Arm64.AEmitData.hints
  let (dirs, _) ← match LeanQbe.T.compileModule
      LeanQbe.T.Arm64.armIsa LeanQbe.T.Arm64.armLegalTarget 0 [] [] 0 fns hints with
    | .ok res => pure res
    | .error e => throw (IO.userError e)
  let globals := fns.map (·.name)
  let lm ← match LeanQbe.T.Arm64.Asm.lowerDirectives globals dirs false true with
    | .ok lm => pure lm
    | .error e => throw (IO.userError s!"arm64 arisca lowerDirectives failed: {e}")
  if !lm.relocs.isEmpty then
    throw (IO.userError s!"arm64 arisca_chk expected 0 relocations, got {lm.relocs.length}")
  let elf ← match LeanQbe.T.Arm64.Asm.emitElf64 lm (some ariscaExports) with
    | .ok bytes => pure bytes
    | .error e => throw (IO.userError s!"arm64 arisca emitElf64 failed: {e}")
  IO.FS.writeBinFile outPath elf
