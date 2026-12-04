module

public import EmitCommon
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Arm64.AsmV2.ElfLower
public import LeanQbe.T.Examples.Cec.Build.Arm64.EmitData
meta import LeanQbe.T.Examples.Cec.Build.Arm64.EmitData

set_option autoImplicit false

private def cecExports : List String :=
  [ "cec_init_ctx"
  , "cec_run_ctx"
  , "cec_check_bytes"
  , "cec_eval_orig_cex"
  , "cec_compute_layout" ]

#guard LeanQbe.T.Examples.Cec.Build.Arm64.EmitData.fns.length == 523
#guard LeanQbe.T.Examples.Cec.Build.Arm64.EmitData.hints.length == 523
#guard (LeanQbe.T.Examples.Cec.Build.Arm64.EmitData.fns.map (·.name)).eraseDups.length == 523
#guard ["cec_init_ctx", "cec_run_ctx", "cec_check_bytes", "cec_eval_orig_cex",
    "cec_compute_layout"].all fun nm =>
  LeanQbe.T.Examples.Cec.Build.Arm64.EmitData.fns.any (·.name == nm)

public def main (args : List String) : IO Unit := do
  let [outPath] := args | throw (IO.userError "usage: emit_cec_obj_arm64 <out.o>")
  let fns := LeanQbe.T.Examples.Cec.Build.Arm64.EmitData.fns
  let hints := LeanQbe.T.Examples.Cec.Build.Arm64.EmitData.hints
  let dirs ← EmitCommon.compileModDirs
    LeanQbe.T.Arm64.armIsa LeanQbe.T.Arm64.armLegalTarget 0 [] fns hints "arm64 cec"
  EmitCommon.emitElfFile "arm64 cec" outPath
    (LeanQbe.T.Arm64.AsmV2.lowerDirectives (fns.map (·.name)) dirs false true)
    (·.relocs) EmitCommon.expectNoRelocs
    (LeanQbe.T.Arm64.AsmV2.emitElf64 · (some cecExports))
