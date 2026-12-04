import EmitCommon
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbe.T.Examples.Cec.Build.Amd64.EmitData

set_option autoImplicit false

private def cecGlobals : List String :=
  [ "cec_init_ctx"
  , "cec_run_ctx"
  , "cec_check_bytes"
  , "cec_eval_orig_cex"
  , "cec_compute_layout" ]

def main (args : List String) : IO Unit :=
  EmitCommon.emitAsmFile
    LeanQbe.T.Amd64.x64Isa LeanQbe.T.Amd64.x64LegalTarget 8 []
    LeanQbe.T.Examples.Cec.Build.Amd64.EmitData.fns
    LeanQbe.T.Examples.Cec.Build.Amd64.EmitData.hints
    cecGlobals
    (fun dirs => LeanQbe.T.Amd64.toATTWithAlign none dirs none ++ "\n")
    "usage: emit_cec_asm_x64.lean <out.s>" args
