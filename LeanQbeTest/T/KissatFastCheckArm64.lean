module

meta import LeanQbeTest.T.KissatFastCheckCommon
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Src.Full
meta import LeanQbe.T.Examples.Kissat.Src.InlPolicy

/-!
# Dual-Arch Kissat Preflight Guard: Arm64 (`KissatFastCheckArm64`)

Non-kernel fast preflight check for all `Src.Full.kissatModule` functions on `armIsa`.
Zero `*Lemmas*` and zero `Build/*` imports.
-/

set_option autoImplicit false

namespace LeanQbeTest.T

open LeanQbe.T

private def armDirSize : LeanQbe.T.Arm64.armIsa.Directive → Nat
  | .instr _ => 4
  | .label _ => 0
  | .byteArray a => a.size
  | .word b _ => b
  | .align _ _ => 0
  | .nop _ => 4
  | .nops b => b

private def armDirLabel : LeanQbe.T.Arm64.armIsa.Directive → Option Sym
  | .label s => some s
  | _ => none

#eval show IO Unit from
  runFastModuleGuard {
    label := "kissat-fast-check/arm64"
    isa := LeanQbe.T.Arm64.armIsa
    lt := LeanQbe.T.Arm64.armLegalTarget
    mod := LeanQbe.T.Examples.Kissat.Src.Full.kissatModule
    policy := LeanQbe.T.Examples.Kissat.Src.InlPolicy.kissatInlPolicy
    dirSize := armDirSize
    dirLabel := armDirLabel
    maxBound := 2048
    jobs := 4
    entryFn? := some "kissat_solve_bytes"
  }

end LeanQbeTest.T
