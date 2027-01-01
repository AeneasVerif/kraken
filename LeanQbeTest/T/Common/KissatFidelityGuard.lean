/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.CodeLayout
public import LeanQbe.T.CompileGuard
public import LeanQbe.T.Examples.Kissat.Src.Full
public import LeanQbe.T.Examples.Kissat.Src.InlPolicy

/-!
# Shared ISA-Free KissatFidelity Preflight Compile Guard (`KissatFidelityGuard`)

Target-parameterized `IO` preflight verifying that `Src.Full.kissatModule` (`418` fns) under
`Src.InlPolicy.kissatInlPolicy` passes acyclicity, legal signatures, `fnNameOk`, `stringsNodup`,
`supportsSource`, `Spill.hints`, `Rega.lowerFn`, `checkAndBoundExt <= 2048`, and `progSmall`
(`0` `Kraken.{X64,AArch64,RISCV}` imports).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Common.KissatFidelityGuard

public def krakenGuardDirSize {Instr Const : Type} : Kraken.Directive Instr Const → Nat
  | .instr _ => 4
  | .label _ => 0
  | .byteArray arr => arr.size
  | .word bytes _ => bytes
  | .align _ _ => 0
  | .nop _ => 4
  | .nops bytes => bytes

public def runKissatFidelityGuard {Instr Const : Type}
    (I : LeanQbe.T.Isa) (lt : LeanQbe.T.LegalTarget)
    (hdir : I.Directive = Kraken.Directive Instr Const) (label : String) : IO Unit :=
  LeanQbe.T.CompileGuard.runModuleGuard I lt (fun d => krakenGuardDirSize (hdir ▸ d))
    LeanQbe.T.Examples.Kissat.Src.Full.kissatModule
    LeanQbe.T.Examples.Kissat.Src.InlPolicy.kissatInlPolicy
    { label := label
      maxBound := 2048
      entryFn? := some "kissat_solve_bytes" }

end LeanQbeTest.T.Common.KissatFidelityGuard
