import EmitCommon

/-!
# SysV x64 Parameterized Emitter (`bv_decide_qbe/c/EmitX64`)

Emits verified ELF64 `.o` or `.s` artifacts for `kissat`, `arisca`, `arisca_guest`, or `cec`
on SysV x86-64 via `EmitCommon.runArchMain`.
-/

set_option autoImplicit false

private def x64Arch : EmitCommon.ArchSpec :=
  { arch := "x64"
    scriptName := "EmitX64.lean"
    isaImport := "LeanQbe.T.Amd64.Isa"
    isaExpr := "LeanQbe.T.Amd64.x64Isa"
    ltExpr := "LeanQbe.T.Amd64.x64LegalTarget"
    nX := 8
    elfLowerImport := "LeanQbe.T.Amd64.AsmV2.ElfLower"
    lowerFn := "LeanQbe.T.Amd64.AsmV2.lowerDirectives"
    emitFn := "LeanQbe.T.Amd64.AsmV2.emitElf64"
    asmImport := "LeanQbe.T.Amd64.PrintATTAlign"
    asmFormatExpr := "fun dirs => LeanQbe.T.Amd64.toATTWithAlign none dirs none ++ \"\\n\""
    targets := EmitCommon.standardTargets "Amd64" }

def main (args : List String) : IO Unit :=
  EmitCommon.runArchMain x64Arch args
