import EmitCommon
import LeanQbe.T.Arm64.Isa
import Kraken.AArch64.Print
import LeanQbe.T.Examples.Bitblast.Build.Arm64.KEmitData

set_option autoImplicit false

def main (args : List String) : IO Unit :=
  EmitCommon.emitAsmFile
    LeanQbe.T.Arm64.armIsa LeanQbe.T.Arm64.armLegalTarget 0 []
    LeanQbe.T.Examples.Bitblast.Build.Arm64.KEmitData.fns
    LeanQbe.T.Examples.Bitblast.Build.Arm64.KEmitData.hints
    ["bv_solve_bytes"]
    (fun dirs =>
      ".p2align 2\n" ++ String.intercalate "\n" (dirs.map Kraken.AArch64.Print.directive) ++ "\n")
    "usage: emit_asm_arm64.lean <out.s>" args
