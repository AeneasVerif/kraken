import EmitCommon

/-!
# AAPCS64 Arm64 Parameterized Emitter (`bv_decide_qbe/c/EmitArm64`)

Emits verified ELF64 `.o` or `.s` artifacts for `kissat`, `arisca`, `arisca_guest`, or `cec`
on AArch64 via `EmitCommon.runArchMain`.
-/

set_option autoImplicit false

private def arm64Arch : EmitCommon.ArchSpec :=
  { arch := "arm64"
    scriptName := "EmitArm64.lean"
    isaImport := "LeanQbe.T.Arm64.Isa"
    isaExpr := "LeanQbe.T.Arm64.armIsa"
    ltExpr := "LeanQbe.T.Arm64.armLegalTarget"
    nX := 0
    elfLowerImport := "LeanQbe.T.Arm64.AsmV2.ElfLower"
    lowerFn := "LeanQbe.T.Arm64.AsmV2.lowerDirectives"
    emitFn := "LeanQbe.T.Arm64.AsmV2.emitElf64"
    asmImport := "Kraken.AArch64.Print"
    asmFormatExpr :=
      "fun dirs => \".p2align 2\\n\" ++ String.intercalate \"\\n\" " ++
      "(dirs.map Kraken.AArch64.Print.directive) ++ \"\\n\""
    targets := EmitCommon.standardTargets "Arm64" }

def main (args : List String) : IO Unit :=
  EmitCommon.runArchMain arm64Arch args
