module

public import EmitCommon
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Arm64.Asm.Lower
public import LeanQbe.T.Arm64.Asm.EmitElf
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.KEmitData
public import LeanQbe.T.Examples.Cec.Src.Module

set_option autoImplicit false

private def cecExports : List String :=
  [ "cec_init_ctx"
  , "cec_run_ctx"
  , "cec_check_bytes"
  , "cec_eval_orig_cex"
  , "cec_compute_layout" ]

public def main (args : List String) : IO Unit := do
  let [outPath] := args | throw (IO.userError "usage: emit_cec_obj_arm64 <out.o>")
  let kFns := LeanQbe.T.Examples.Bitblast.Build.Arm64.KEmitData.fns
  let kHints := LeanQbe.T.Examples.Bitblast.Build.Arm64.KEmitData.hints
  let cFns := LeanQbe.T.Examples.Cec.Src.Module.cecCoreFns
  let kDirs ← EmitCommon.compileModDirs
    LeanQbe.T.Arm64.armIsa LeanQbe.T.Arm64.armLegalTarget 0 [] kFns kHints "arm64 cec kFns"
  let cDirs ← match LeanQbe.T.Driver.compileFns
      LeanQbe.T.Arm64.armIsa LeanQbe.T.Arm64.armLegalTarget cFns with
    | .ok res => pure res
    | .error e => throw (IO.userError s!"arm64 cec cFns compileFns failed: {e}")
  let globals := (kFns ++ cFns).map (·.name)
  EmitCommon.emitElfFile "arm64 cec" outPath
    (LeanQbe.T.Arm64.Asm.lowerDirectives globals (kDirs ++ cDirs) false true)
    (·.relocs) EmitCommon.expectNoRelocs
    (LeanQbe.T.Arm64.Asm.emitElf64 · (some cecExports))
