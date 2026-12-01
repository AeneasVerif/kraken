module

public import LeanQbe.T.Main
public import LeanQbe.T.Driver
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Amd64.Asm.Lower
public import LeanQbe.T.Amd64.Asm.EmitElf
public import LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData
public import LeanQbe.T.Examples.Cec.Src.Module

set_option autoImplicit false

private def cecExports : List String :=
  [ "cec_init_ctx"
  , "cec_run_ctx"
  , "cec_check_bytes"
  , "cec_eval_orig_cex"
  , "cec_compute_layout" ]

public def main (args : List String) : IO Unit := do
  let [outPath] := args | throw (IO.userError "usage: emit_cec_obj_x64 <out.o>")
  let kFns := LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData.fns
  let kHints := LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData.hints
  let cFns := LeanQbe.T.Examples.Cec.Src.Module.cecCoreFns
  let (kDirs, _) ← match LeanQbe.T.compileModule
      LeanQbe.T.Amd64.x64Isa LeanQbe.T.Amd64.x64LegalTarget 8 [] [] 0 kFns kHints with
    | .ok res => pure res
    | .error e => throw (IO.userError s!"x64 cec kFns compileModule failed: {e}")
  let cDirs ← match LeanQbe.T.Driver.compileFns
      LeanQbe.T.Amd64.x64Isa LeanQbe.T.Amd64.x64LegalTarget cFns with
    | .ok res => pure res
    | .error e => throw (IO.userError s!"x64 cec cFns compileFns failed: {e}")
  let globals := (kFns ++ cFns).map (·.name)
  let lm ← match LeanQbe.T.Amd64.Asm.lowerDirectives globals (kDirs ++ cDirs) true true with
    | .ok lm => pure lm
    | .error e => throw (IO.userError s!"x64 cec lowerDirectives failed: {e}")
  if !lm.relocs.isEmpty then
    throw (IO.userError s!"x64 cec expected 0 relocations, got {lm.relocs.length}")
  let elf ← match LeanQbe.T.Amd64.Asm.emitElf64 lm (some cecExports) with
    | .ok bytes => pure bytes
    | .error e => throw (IO.userError s!"x64 cec emitElf64 failed: {e}")
  IO.FS.writeBinFile outPath elf
