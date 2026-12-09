/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Common.MetaBench
import Common.ExecJit
import LeanQbe.T.Exec.InterpAdapter
import LeanQbe.T.Examples.GrindCheckers.BenchHarness
import LeanQbe.T.Examples.GrindCheckers.AC.Proc
import LeanQbe.T.Examples.GrindCheckers.CC.Proc
import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsModule
import LeanQbe.T.Examples.Native.LratBytes
import LeanQbe.T.Amd64.Examples.NativeLratBytes

/-!
# `FiBench`: Unified Compiled `FastInterp` (`Pack64`) & `LratBytes` 4-Way Benchmark Executable

Replaces `AcFiBench.lean`, `CcFiBench.lean`, `RunFastInterp.lean`, and the `/tmp` Lake runner in
`run_4way_grind_bench.py` with ONE compiled executable backed by `LeanQbe.T.FastInterp.Realization`
(`loadFastInterpProgram` / `Common.ExecJit.loadFastInterpPolyProgram`) and `Common.ExecJit`:
- `fi_bench [--suite ac|cc|cutsat] --setup`
- `fi_bench [--suite ac|cc|cutsat] <prob.bin> <cert.bin> <work_len> <iters>`
- `fi_bench --suite cutsat <manifest_dir>` (or `fi_bench --manifest <manifest_dir>`)
- `fi_bench --4way-lrat <reps> <dump_dir>`
-/

set_option autoImplicit false

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Exec LeanQbe.T.FastInterp
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.GrindCheckers.AC
open LeanQbe.T.Examples.GrindCheckers.CC
open LeanQbe.T.Examples.GrindCheckers.Cutsat
open LeanQbe.T.Examples.Native.LratBytes
open Common.MetaBench Common.ExecJit

private def loadSuiteProg (suite : String) : IO (Sym × (Nat → NativeAbi) × CompiledProgram) := do
  match suite with
  | "ac" =>
    match ← loadFastInterpPolyProgram acUnit "ac_check_bytes" (fun n => acProc n) with
    | .ok p => return ("ac_check_bytes", fun n => acAbi n, p)
    | .error e => throw (IO.userError s!"loadFastInterpPolyProgram(ac) failed: {reprStr e}")
  | "cc" =>
    match ← loadFastInterpPolyProgram ccUnit "cc_solve_bytes" (fun n => ccProc n) with
    | .ok p => return ("cc_solve_bytes", fun n => ccAbi n, p)
    | .error e => throw (IO.userError s!"loadFastInterpPolyProgram(cc) failed: {reprStr e}")
  | "cutsat" =>
    match ← loadFastInterpPolyProgram liaUnit "lia_check_bytes" liaCheckProc with
    | .ok p => return ("lia_check_bytes", fun n => liaAbi n, p)
    | .error e => throw (IO.userError s!"loadFastInterpPolyProgram(cutsat) failed: {reprStr e}")
  | _ => throw (IO.userError s!"unknown suite '{suite}' (expected ac, cc, or cutsat)")

private def run4WayLrat (reps : Nat) (dumpDir : String) : IO UInt32 := do
  let r := max 1 reps
  let proc := lratProc 8192
  let fiRes ← loadFastInterpProgram lratUnit rfl {} #[FiProcGuard.ofArenaProc proc rfl]
  let irProg ← match ← loadInterpProgram lratUnit (fuel := 20_000_000) with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"loadInterpProgram(lrat) failed: {reprStr e}")
  match fiRes with
  | .error e => IO.println s!"FI|lrat|0|ok=0|err={reprStr e}"
  | .ok fiProg =>
    for sz in lratBaselineSizes do
      let prob := lratBaselineProblem sz
      IO.FS.writeBinFile s!"{dumpDir}/lrat_{sz}.cnf" prob.bs1
      IO.FS.writeBinFile s!"{dumpDir}/lrat_{sz}.lrat" prob.bs2
      let cases : Array ExecCase := #[{
        label := s!"lrat_{sz}", fn := proc.fn, abi := proc.abi,
        inputs := #[prob.bs1, prob.bs2], expectedRc? := some prob.expectedRc
      }]
      match ← benchEngines irProg fiProg cases r 1 1 with
      | .error e => IO.println s!"FI|lrat|{sz}|ok=0|err={e}"
      | .ok rows =>
        let row := rows[0]!
        let okBit :=
          if row.rcB == prob.expectedRc && row.rcA == prob.expectedRc && row.outputsEqual
          then 1 else 0
        let speedup :=
          if row.bestNsB == 0 then 0.0 else Float.ofNat row.bestNsA / Float.ofNat row.bestNsB
        IO.println (
          s!"FI|lrat|{sz}|ok={okBit}|setup_ns={fiProg.initNs}|run_ns={row.bestNsB}|" ++
          s!"vm_ns={row.bestNsA}|rc={row.rcB}|speedup={fmtFloatFixed speedup 2}")
  let img := LeanQbe.T.Amd64.Examples.NativeLratBytes.lratImg
  let (_, _, jitProg) ← loadX64CodeImage img "lrat_check_bytes"
  let loadNs := jitProg.initNs
  let nvCnf : ByteArray :=
    ⟨#[0x70, 0x20, 0x63, 0x6e, 0x66, 0x20, 0x31, 0x20, 0x32, 0x0a,
       0x31, 0x20, 0x30, 0x0a, 0x2d, 0x31, 0x20, 0x30, 0x0a]⟩
  let nvPrf : ByteArray :=
    ⟨#[0x61, 0x06, 0x02, 0x00, 0x02, 0x00, 0x64, 0x02, 0x00,
       0x61, 0x08, 0x00, 0x06, 0x04, 0x00]⟩
  let nvMs ← measureProgBestMs jitProg "lrat_check_bytes"
    (NativeAbi.buf2Work 512) #[nvCnf, nvPrf] r 1 1
  IO.println
    s!"JIT|lrat_nv|512|ok=1|load_ns={loadNs}|run_ns={(nvMs * 1e6).toUInt64}|rc=1"
  for sz in lratBaselineSizes do
    let prob := lratBaselineProblem sz
    let runMs ← measureProgBestMs jitProg "lrat_check_bytes"
      (NativeAbi.buf2Work prob.workLen) #[prob.bs1, prob.bs2] r 1 prob.expectedRc
    IO.println (s!"JIT|lrat|{sz}|ok=1|load_ns={loadNs}|" ++
      s!"run_ns={(runMs * 1e6).toUInt64}|rc={prob.expectedRc}")
  return 0

private def parseSuiteArgs : List String → String × List String
  | "--suite" :: s :: rest => (s, rest)
  | "--manifest" :: d :: rest => ("cutsat", d :: rest)
  | xs => ("ac", xs)

public def main (rawArgs : List String) : IO UInt32 := do
  match rawArgs with
  | ["--4way-lrat", repStr, dumpDir] =>
    return (← run4WayLrat (repStr.toNat?.getD 5) dumpDir)
  | _ => pure ()
  let (suite, args) := parseSuiteArgs rawArgs
  match args with
  | ["--setup"] =>
    let mut bestMs := 1e18
    for _ in [0 : 5] do
      let (_, _, prog) ← loadSuiteProg suite
      let ms := prog.initNs.toFloat / 1e6
      if ms < bestMs then bestMs := ms
    IO.println (fmtF6 bestMs)
    return 0
  | [probPath, certPath, workStr, iterStr] =>
    let probBA ← IO.FS.readBinFile probPath
    let certBA ← IO.FS.readBinFile certPath
    let workLen := workStr.toNat!
    let iters := max 1 iterStr.toNat!
    let (fn, mkAbi, prog) ← loadSuiteProg suite
    let bestMs ← measureProgBestMs prog fn (mkAbi workLen) #[probBA, certBA] 5 iters 1
    IO.println (fmtF6 bestMs)
    return 0
  | [dirStr] =>
    let dir : System.FilePath := dirStr
    let (fn, mkAbi, prog) ← loadSuiteProg suite
    IO.eprintln s!"[fi-native] compiled {suite} Pack64 in {prog.initNs.toFloat / 1e6}ms"
    let manifest ← IO.FS.readFile (dir / "manifest.txt")
    IO.println "CASE\tFI_MS"
    for line in manifest.splitOn "\n" do
      let s := line.trimAscii.toString
      if s.isEmpty then continue
      let parts := s.splitOn " "
      let name := parts[0]!
      let workBytes := parts[1]!.toNat!
      let prob ← IO.FS.readBinFile (dir / s!"{name}.prob")
      let cert ← IO.FS.readBinFile (dir / s!"{name}.cert")
      let bestMs ← measureProgBestMs prog fn (mkAbi workBytes) #[prob, cert] 50 1 1
      IO.println s!"{name}\t{bestMs}"
    return 0
  | _ =>
    IO.eprintln ("Usage: fi_bench ([--suite ac|cc|cutsat] " ++
      "(--setup | <prob.bin> <cert.bin> <work_len> <iters> | <manifest_dir>) | " ++
      "--4way-lrat <reps> <dump_dir>)")
    return 2
