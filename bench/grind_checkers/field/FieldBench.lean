/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Common.MetaBench
import Common.ExecJit
import Common.BenchCases
import LeanQbe.T.FastInterp.ExecAdapter
import LeanQbe.T.FastInterp.BenchProfile
import LeanQbe.T.Examples.GrindCheckers.Field.Proc

/-!
# Compiled Native Execution Benchmark Driver (`FieldBench`)

Measures verified `Pack64` `FastInterp` (`loadFastInterpPolyProc`) and verified `LeanQbeNative`
W^X x86-64 JIT (`Common.ExecJit.loadX64ModuleProgram`, zero `Amd64.Native.Realize`/`Amd64.Targ`!)
across all 16 `GrindCheckers.Field` instances, dumping `<dump_dir>/<label>.frat` binary payloads.
-/

set_option autoImplicit false

open LeanQbe.T LeanQbe.T.Exec LeanQbe.T.FastInterp
open LeanQbe.T.Examples.GrindCheckers.Field
open Common.MetaBench Common.ExecJit Common.BenchCases

private def allPayloads : Array (String × String × ByteArray) := Id.run do
  let sizes := #[10, 25, 50, 100]
  let mut out : Array (String × String × ByteArray) := #[]
  for n in sizes do
    let (l, r) := harmonicRpn n
    out := out.push (s!"Harmonic_{n}", "RPN", encodeFratRpnEq l r)
  for n in sizes do
    let (l, r) := fibCfRpn n
    out := out.push (s!"FibCF_{n}", "RPN", encodeFratRpnEq l r)
  for n in sizes do
    let (l, r) := highPowRpn n
    out := out.push (s!"HighPow_{n}", "RPN", encodeFratRpnEq l r)
  for n in sizes do
    out := out.push (s!"PolyQ_{n}", "PolyQ", polyQBytes n)
  return out

public def main (args : List String) : IO UInt32 := do
  let (dumpDir, reps) ← match args with
    | [d, repStr] => pure (d, repStr.toNat?.getD 5)
    | [d] => pure (d, 5)
    | _ =>
      IO.eprintln "Usage: field_bench <dump_dir> [reps]"
      return 2

  let fiProg ← match ← loadFastInterpPolyProc (fun n => fieldProc n) with
    | .ok p => pure p
    | .error e =>
      IO.eprintln s!"loadFastInterpPolyProc(fieldProc) failed: {reprStr e}"
      return 1
  let (img, _, _, jitProg) ← loadX64ModuleProgram fieldModule "field_rat_eq_bytes"

  IO.println ("STARTUP\tfi_compile_pack_ms=" ++ BenchProfile.fmtMs fiProg.initNs ++
    "\tx64_compile_load_ms=" ++ BenchProfile.fmtMs jitProg.initNs ++
    "\tx64_text_bytes=" ++ toString img.text.size)

  let abi := fieldAbi fieldDefaultWorkBytes
  for (lbl, mode, probBA) in allPayloads do
    IO.FS.writeBinFile ⟨s!"{dumpDir}/{lbl}.frat"⟩ probBA
    let fiIters := if lbl == "Harmonic_100" || lbl == "HighPow_100" then 5 else 50
    let fiMs ← measureProgBestMs fiProg "field_rat_eq_bytes" abi #[probBA, .empty] reps fiIters 1
    let jitMs ← measureProgBestMs jitProg "field_rat_eq_bytes" abi #[probBA, .empty] reps 50 1
    IO.println ("EXEC_ROW\t" ++ lbl ++ "\t" ++ mode ++ "\t" ++
      toString probBA.size ++ "\t" ++ fmtF6 fiMs ++ "\t" ++ fmtF6 jitMs)
    (← IO.getStdout).flush
  return 0
