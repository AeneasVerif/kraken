module

public import EmitCommon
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
  let kDirs ← EmitCommon.compileModDirs
    LeanQbe.T.Amd64.x64Isa LeanQbe.T.Amd64.x64LegalTarget 8 [] kFns kHints "x64 cec kFns"
  let cDirs ← match LeanQbe.T.Driver.compileFns
      LeanQbe.T.Amd64.x64Isa LeanQbe.T.Amd64.x64LegalTarget cFns with
    | .ok res => pure res
    | .error e => throw (IO.userError s!"x64 cec cFns compileFns failed: {e}")
  let globals := (kFns ++ cFns).map (·.name)
  EmitCommon.emitElfFile "x64 cec" outPath
    (LeanQbe.T.Amd64.Asm.lowerDirectives globals (kDirs ++ cDirs) true true)
    (·.relocs) EmitCommon.expectNoRelocs
    (LeanQbe.T.Amd64.Asm.emitElf64 · (some cecExports))
