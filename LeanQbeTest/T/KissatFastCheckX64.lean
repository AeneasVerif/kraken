module

meta import LeanQbeTest.T.KissatFastCheckCommon
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Src.Full
meta import LeanQbe.T.Examples.Kissat.Src.InlPolicy

/-!
# Dual-Arch Kissat Preflight Guard: x86-64 (`KissatFastCheckX64`)

Non-kernel fast preflight check for all `Src.Full.kissatModule` functions on `x64Isa`.
Zero `*Lemmas*` and zero `Build/*` imports.
-/

set_option autoImplicit false

namespace LeanQbeTest.T

open LeanQbe.T

private def x64DirSize : LeanQbe.T.Amd64.x64Isa.Directive → Nat
  | .instr _ => 15
  | .label _ => 0
  | .byteArray a => a.size
  | .word b _ => b
  | .align _ _ => 0
  | .nop _ => 15
  | .nops b => b

private def x64DirLabel : LeanQbe.T.Amd64.x64Isa.Directive → Option Sym
  | .label s => some s
  | _ => none

#eval show IO Unit from
  runFastModuleGuard {
    label := "kissat-fast-check/x64"
    isa := LeanQbe.T.Amd64.x64Isa
    lt := LeanQbe.T.Amd64.x64LegalTarget
    mod := LeanQbe.T.Examples.Kissat.Src.Full.kissatModule
    policy := LeanQbe.T.Examples.Kissat.Src.InlPolicy.kissatInlPolicy
    dirSize := x64DirSize
    dirLabel := x64DirLabel
    maxBound := 2048
    jobs := 4
    entryFn? := some "kissat_solve_bytes"
  }

end LeanQbeTest.T
