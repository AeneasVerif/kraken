import LeanQbe.T.Main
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

private def baExt : List (LeanQbe.T.SigEntry × Nat) :=
  [(LeanQbe.T.Examples.Arisca.WasmFull.wasmGuestExtern.sig, 30720)]

def main (args : List String) : IO Unit := do
  let [outPath] := args | throw (IO.userError "usage: emit_arisca_obj_arm64.lean <out.o>")
  let fns := LeanQbe.T.Examples.Bitblast.Build.Arm64.AEmitData.fns
  let hints := LeanQbe.T.Examples.Bitblast.Build.Arm64.AEmitData.hints
  let (dirs, _) ← match LeanQbe.T.compileModule
      LeanQbe.T.Arm64.armIsa LeanQbe.T.Arm64.armLegalTarget 0 baExt [] 0 fns hints with
    | .ok res => pure res
    | .error e => throw (IO.userError e)
  let globals := fns.map (·.name)
  let lm ← match LeanQbe.T.Arm64.Asm.lowerDirectives globals dirs false true with
    | .ok lm => pure lm
    | .error e => throw (IO.userError s!"arm64 arisca lowerDirectives failed: {e}")
  let badRelocs := lm.relocs.filter (·.sym != "arisca_wasm_solve_aig")
  if lm.relocs.isEmpty || !badRelocs.isEmpty then
    let syms := lm.relocs.map (·.sym)
    throw (IO.userError
      s!"arm64 arisca_host expected only 'arisca_wasm_solve_aig' relocs, got {syms}")
  let elf ← match LeanQbe.T.Arm64.Asm.emitElf64 lm (some ariscaExports) with
    | .ok bytes => pure bytes
    | .error e => throw (IO.userError s!"arm64 arisca emitElf64 failed: {e}")
  IO.FS.writeBinFile outPath elf
