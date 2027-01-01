import LeanQbeTest.T.KissatFastCheckCommon
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbe.T.Examples.Kissat.Src.Full
import LeanQbe.T.Examples.Kissat.Src.InlPolicy

/-!
Standalone helper invoked via `lake env lean --run scripts/KissatEmitSmokeX64.lean` for
`scripts/kissat_fast_check.sh --smoke`. Emits x86-64 AT&T assembly for `kissatModule`
into the caller-supplied `/tmp` `.s` path using `LeanQbe.T.Amd64.toATTAligned`.
-/

open LeanQbe.T
open LeanQbeTest.T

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

private def parseArgs : List String → Nat → Option String → Except String (Nat × String)
  | [], _, some p => .ok (4, p)
  | [], _, none => .error "usage: KissatEmitSmokeX64.lean [--jobs N] <out.s>"
  | "--jobs" :: nStr :: rest, _, out? => do
    let some n := nStr.toNat? | throw s!"invalid --jobs value '{nStr}'"
    let (_, path) ← parseArgs rest n out?
    return (n, path)
  | p :: rest, j, none => do
    let (j', path) ← parseArgs rest j (some p)
    return (j', path)
  | extra :: _, _, some _ => .error s!"unexpected argument '{extra}'"

def main (args : List String) : IO UInt32 := do
  let (jobs, outPath) ←
    match parseArgs args 4 none with
    | .ok v => pure v
    | .error msg =>
      IO.eprintln msg
      return 2
  let out ← compileFastModule {
    label := "kissat-smoke-emit/x64"
    isa := LeanQbe.T.Amd64.x64Isa
    lt := LeanQbe.T.Amd64.x64LegalTarget
    mod := LeanQbe.T.Examples.Kissat.Src.Full.kissatModule
    policy := LeanQbe.T.Examples.Kissat.Src.InlPolicy.kissatInlPolicy
    dirSize := x64DirSize
    dirLabel := x64DirLabel
    maxBound := 2048
    jobs := jobs
    entryFn? := some "kissat_solve_bytes"
  }
  let allDirs := out.fns.foldr (fun cf acc => cf.dirs ++ acc) []
  let header := ".text\n" ++ String.join (out.fnNames.map fun n => s!".globl {n}\n")
  let asm := header ++ LeanQbe.T.Amd64.toATTAligned allDirs ++ "\n"
  IO.FS.writeFile outPath asm
  IO.println s!"kissat-smoke-emit/x64: wrote {outPath} ({out.fns.length} fns, \
    {out.totalDirs} dirs, total={out.totalMs}ms)"
  return 0
