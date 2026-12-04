import EmitCommon
import LeanQbe.T.Arm64.Isa
import Kraken.AArch64.Print
import LeanQbe.T.Examples.Cec.Build.Arm64.EmitData

set_option autoImplicit false

private def cecGlobals : List String :=
  [ "cec_init_ctx"
  , "cec_run_ctx"
  , "cec_check_bytes"
  , "cec_eval_orig_cex"
  , "cec_compute_layout" ]

def main (args : List String) : IO Unit :=
  EmitCommon.emitAsmFile
    LeanQbe.T.Arm64.armIsa LeanQbe.T.Arm64.armLegalTarget 0 []
    LeanQbe.T.Examples.Cec.Build.Arm64.EmitData.fns
    LeanQbe.T.Examples.Cec.Build.Arm64.EmitData.hints
    cecGlobals
    (fun dirs =>
      ".p2align 2\n" ++ String.intercalate "\n" (dirs.map Kraken.AArch64.Print.directive) ++ "\n")
    "usage: emit_cec_asm_arm64.lean <out.s>" args
