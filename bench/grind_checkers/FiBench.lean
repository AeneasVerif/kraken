/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Common.MetaBench
import Common.ExecJit
import LeanQbe.T.FastInterp.ExecAdapter
import LeanQbe.T.FastInterp.AttestBridge
import LeanQbe.T.Examples.GrindCheckers.BenchHarness
import LeanQbe.T.Examples.GrindCheckers.AC.Proc
import LeanQbe.T.Examples.GrindCheckers.CC.Proc
import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsModule
import LeanQbe.T.Amd64.Examples.NativeLratBytes

/-!
# `FiBench`: Unified Compiled `FastInterp` (`Pack64`) & `LratBytes` 4-Way Benchmark Executable

Replaces `AcFiBench.lean`, `CcFiBench.lean`, `RunFastInterp.lean`, and the `/tmp` Lake runner in
`run_4way_grind_bench.py` with ONE compiled executable backed by `LeanQbe.T.FastInterp.ExecAdapter`
(`loadFastInterpPolyProc` / `Verified6.toCompiledProgram`) and `Common.ExecJit`:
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
open Common.MetaBench Common.ExecJit

private def loadSuiteProg (suite : String) : IO (Sym × (Nat → NativeAbi) × CompiledProgram) := do
  match suite with
  | "ac" =>
    match ← loadFastInterpPolyProc (fun n => acProc n) with
    | .ok p => return ("ac_check_bytes", fun n => acAbi n, p)
    | .error e => throw (IO.userError s!"loadFastInterpPolyProc(ac) failed: {reprStr e}")
  | "cc" =>
    match ← loadFastInterpPolyProc (fun n => ccProc n) with
    | .ok p => return ("cc_solve_bytes", fun n => ccAbi n, p)
    | .error e => throw (IO.userError s!"loadFastInterpPolyProc(cc) failed: {reprStr e}")
  | "cutsat" =>
    match ← loadFastInterpPolyProc (fun n => liaCheckProc n) with
    | .ok p => return ("lia_check_bytes", fun n => liaAbi n, p)
    | .error e => throw (IO.userError s!"loadFastInterpPolyProc(cutsat) failed: {reprStr e}")
  | _ => throw (IO.userError s!"unknown suite '{suite}' (expected ac, cc, or cutsat)")

private def run4WayLrat (reps : Nat) (dumpDir : String) : IO UInt32 := do
  let r := max 1 reps
  let lratProc := LeanQbe.T.Examples.Native.LratBytes.lratProc 8192
  let tSet0 ← IO.monoNanosNow
  let hRes := Pack64Handle.ofNativeProc ``LeanQbe.T.Examples.Native.LratBytes.lratUnit lratProc
  let tSet1 ← IO.monoNanosNow
  match hRes with
  | .error e => IO.println s!"FI|lrat|0|ok=0|err={e}"
  | .ok handle =>
    let setupNs := tSet1 - tSet0
    for sz in lratBaselineAdapter.sizes do
      let prob := lratBaselineAdapter.genProblem sz
      IO.FS.writeBinFile s!"{dumpDir}/lrat_{sz}.cnf" prob.bs1
      IO.FS.writeBinFile s!"{dumpDir}/lrat_{sz}.lrat" prob.bs2
      match ← benchInterpVMvsPack64 s!"lrat_{sz}" lratProc.unit.mod handle
          prob.bs1 prob.bs2 20000000 r with
      | .error e => IO.println s!"FI|lrat|{sz}|ok=0|err={e}"
      | .ok cmp =>
        let okBit :=
          if cmp.pack64Rc == prob.expectedRc && cmp.interpRc == prob.expectedRc && cmp.outsEqual
          then 1 else 0
        IO.println (
          s!"FI|lrat|{sz}|ok={okBit}|setup_ns={setupNs}|run_ns={cmp.pack64Ns}|" ++
          s!"vm_ns={cmp.interpVmNs}|rc={cmp.pack64Rc}|speedup={fmtFloatFixed cmp.speedup 2}")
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
  for sz in lratBaselineAdapter.sizes do
    let prob := lratBaselineAdapter.genProblem sz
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
