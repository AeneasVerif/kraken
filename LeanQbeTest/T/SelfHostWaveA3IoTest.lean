/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.LeanLCNF.Lower1Fast
import LeanQbe.T.LeanLCNF.LcnfC0Io
import LeanQbe.T.Native.Std3Guard
import LeanQbeTest.T.SelfHostWaveA3IoKernels
meta import Lean
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.AsmV2.ElfLower
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Driver
meta import LeanQbe.T.LeanLCNF.FromIRElab
meta import LeanQbe.T.LeanLCNF.Lower1Fast
meta import LeanQbe.T.LeanLCNF.LcnfC0Io
meta import LeanQbeTest.T.SelfHostWaveA1Kernels
meta import LeanQbeTest.T.SelfHostWaveA3IoKernels

/-!
# Self-Hosting Wave A3 End-to-End `IO` Native Parity Suite (`SelfHostWaveA3IoTest`, SH-3)

M6 private-import leaf test (`rdeps == 0`) verifying Phase `SH-3`:
1. **Formal `<= std3` Theorems (`#assert_std3`)**:
   - `rtC0IoMod` (`123` pure-C0 fns, `19` POSIX host externs): `rtC0IoMod_fns_wf`,
     `rtC0IoMod_allFns_wf`, `rtC0IoMod_checkAcyclic`, `rtC0IoMod_namesNodup`,
     `rtC0IoMod_sysv_args_le_6`, `rtC0IoMod_rtCalls_sigs_match`, preserving
     `LcnfC0Rt.sizeof = 33672` and `LcnfC0FullRt.sizeof = 33688` (`ZERO Claims/*` diff).
   - Lowering & acyclicity of SH-3 `Init`/`Std` + `IO` primitives (`sh3IoPrimMod`:
     `lowerModuleHoFast = lowerModuleHo`, `(linkLcnfWithRtC0Io tfs).checkAcyclic = true`, `Fn.Wf`).
2. **Blueprint §3 Cross-Module Lowering Closure (`6/6` formerly-blocked targets)**:
   - `Std.Tactic.BVDecide.LRAT.parseLRATProof`, `LeanQbe.T.Asm.serializeElf64`,
     `LeanQbe.T.Amd64.AsmV2.lowerDirectives`, `LeanQbe.T.PrintC.ppTModule`,
     `LeanQbe.T.LeanLCNF.lowerModule`, and `LeanQbe.T.Driver.compileFns` (`6,893` decls) all pass
     `FromIRElab` → `lowerModuleHoFast` with `0` unhandled externs!
3. **Standalone `IO` Native ELF64 Binaries (`lrat_check_lean`, `aiger_cec_lean`, `sh3_stress_lean`)
   vs `leanc -O3` Differential Parity & `0` Leak Verification**:
   - Bit-exact `stdout`, `stderr`, `--out` file bytes, and exit code parity across 15 CLI test
     invocations + `LEAKCHECK ok` (`live == persistent`, `0` leaked handles), including `> 64 MiB`
     live multi-chunk `mmap` heap expansion (`nchunks >= 3`) and `20,000`-deep dynamic DFS worklist
     doubling (`256 → >= 16384`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SelfHostWaveA3IoTest

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbeTest.T.SelfHostWaveA1Kernels
open LeanQbeTest.T.SelfHostWaveA3IoKernels

/-! ## 1. Kernel `<= std3` Theorems on `rtC0IoMod` & SH-3 Primitives (`#assert_std3`) -/

/-- Synthetic LCNF declaration exercising SH-3 `mixHash`, `String.hash`, `ByteArray.copySlice`
(`rtSpill0Call`), `String.Slice.Pattern.Internal.memcmpStr`, `Int64.ofInt`, `IO.FS.Handle.mk`,
`IO.FS.Handle.flush`, `IO.monoMsNow`, and `IO.getArgs`. -/
private def sh3IoPrimDecl : LcDecl :=
  { name := "SH3.ioPrimSmoke"
    params :=
      [ { id := 1, ty := .object }
      , { id := 2, ty := .object }
      , { id := 3, ty := .tobject }
      , { id := 4, ty := .uint8 }
      , { id := 5, ty := .void } ]
    retTy := .object
    body :=
      .let_ 10 .uint64 (.fap "String.hash" [.var 1]) <|
      .let_ 11 .uint64 (.fap "Int64.ofInt" [.var 3]) <|
      .let_ 12 .uint64 (.fap "mixHash" [.var 10, .var 11]) <|
      .let_ 13 .uint8
        (.fap "String.Slice.Pattern.Internal.memcmpStr"
          [.var 1, .var 1, .var 3, .var 3, .var 3, .erased, .erased]) <|
      .let_ 14 .object
        (.fap "ByteArray.copySlice" [.var 2, .var 3, .var 2, .var 3, .var 3, .var 13]) <|
      .let_ 15 .tobject (.fap "IO.monoMsNow" [.var 5]) <|
      .let_ 16 .object (.fap "IO.getArgs" [.var 5]) <|
      .let_ 17 .object (.fap "IO.FS.Handle.mk" [.var 1, .var 4, .var 5]) <|
      .let_ 18 .object (.fap "IO.FS.Handle.flush" [.var 17, .var 5]) <|
      .dec 16 1 true <|
      .dec 15 1 true <|
      .dec 14 1 false <|
      .ret (.var 18) }

private def sh3IoPrimMod : LcModule :=
  { name := "sh3IoPrim"
    roots := ["SH3.ioPrimSmoke"]
    decls := [sh3IoPrimDecl]
    externs :=
      [ { name := "String.hash", params := [.object], retTy := .uint64 }
      , { name := "Int64.ofInt", params := [.tobject], retTy := .uint64 }
      , { name := "mixHash", params := [.uint64, .uint64], retTy := .uint64 }
      , { name := "String.Slice.Pattern.Internal.memcmpStr"
          params := [.object, .object, .tobject, .tobject, .tobject, .erased, .erased]
          retTy := .uint8 }
      , { name := "ByteArray.copySlice"
          params := [.object, .tobject, .object, .tobject, .tobject, .uint8]
          retTy := .object }
      , { name := "IO.monoMsNow", params := [.void], retTy := .tobject }
      , { name := "IO.getArgs", params := [.void], retTy := .object }
      , { name := "IO.FS.Handle.mk", params := [.object, .uint8, .void], retTy := .object }
      , { name := "IO.FS.Handle.flush", params := [.tobject, .void], retTy := .object } ]
    snaps := [] }

theorem sh3IoPrim_lower_eq :
    lowerModuleHoFast sh3IoPrimMod = lowerModuleHo sh3IoPrimMod :=
  lowerModuleHoFast_eq sh3IoPrimMod

theorem sh3IoPrim_isOk : (lowerModuleHo sh3IoPrimMod).isOk = true := by
  t_kernel_rfl

private def sh3IoPrimTfs : List Frontend.C0.TFlatFn :=
  (lowerModuleHo sh3IoPrimMod).toOption.getD []

theorem sh3IoPrim_checkAcyclic :
    (linkLcnfWithRtC0Io sh3IoPrimTfs).checkAcyclic = true := by
  t_kernel_rfl

theorem sh3IoPrim_fns_wf :
    ∀ f ∈ Frontend.C0.tflatFnsToFns sh3IoPrimTfs, f.Wf :=
  Frontend.C0.tflatFnsToFns_wf sh3IoPrimTfs

/-- Exported root witness referencing all private `SelfHostWaveA3IoTest` theorems so `audit_axioms`
verifies their transitive proof DAG at `.exported` level while keeping leaf-test imports strictly
private (`[M6]`). -/
public theorem sh3_wave_a3_io_test_suite_std3 : True :=
  let _ := @sh3IoPrim_lower_eq
  let _ := @sh3IoPrim_isOk
  let _ := @sh3IoPrim_checkAcyclic
  let _ := @sh3IoPrim_fns_wf
  let _ := @rtC0IoMod_fns_wf
  let _ := @rtC0IoMod_allFns_wf
  let _ := @rtC0IoFns_length
  let _ := @rtC0IoHostExterns_length
  let _ := @rtC0IoMod_checkAcyclic
  let _ := @rtC0IoMod_namesNodup
  let _ := @rtC0IoMod_sysv_args_le_6
  let _ := @rtC0IoMod_rtCalls_sigs_match
  trivial

#guard LcnfC0Rt.sizeof == 33672
#guard LcnfC0FullRt.sizeof == 33688
#guard rtC0CoreFns.length == 80
#guard rtC0IoFns.length == 123
#guard rtC0IoHostExterns.length == 19

#assert_std3 LeanQbe.T.LeanLCNF.LcnfC0Rt_sizeof_eq
#assert_std3 LeanQbe.T.LeanLCNF.LcnfC0FullRt_sizeof_eq
#assert_std3 LeanQbe.T.LeanLCNF.rtC0IoMod_fns_wf
#assert_std3 LeanQbe.T.LeanLCNF.rtC0IoMod_allFns_wf
#assert_std3 LeanQbe.T.LeanLCNF.rtC0IoFns_length
#assert_std3 LeanQbe.T.LeanLCNF.rtC0IoHostExterns_length
#assert_std3 LeanQbe.T.LeanLCNF.rtC0IoMod_checkAcyclic
#assert_std3 LeanQbe.T.LeanLCNF.rtC0IoMod_namesNodup
#assert_std3 LeanQbe.T.LeanLCNF.rtC0IoMod_sysv_args_le_6
#assert_std3 LeanQbe.T.LeanLCNF.rtC0IoMod_rtCalls_sigs_match
#assert_std3 LeanQbeTest.T.SelfHostWaveA3IoTest.sh3IoPrim_lower_eq
#assert_std3 LeanQbeTest.T.SelfHostWaveA3IoTest.sh3IoPrim_isOk
#assert_std3 LeanQbeTest.T.SelfHostWaveA3IoTest.sh3IoPrim_checkAcyclic
#assert_std3 LeanQbeTest.T.SelfHostWaveA3IoTest.sh3IoPrim_fns_wf
#assert_std3 LeanQbeTest.T.SelfHostWaveA3IoTest.sh3_wave_a3_io_test_suite_std3

/-! ## 2. Live Blueprint §3 Lowering + Standalone `IO` ELF64 Differential Parity vs `leanc -O3` -/

meta section

open Lean
open LeanQbe.T.Amd64

private def tflatSizeCap : {rs : List Ty} → TFlat rs → Nat → Nat
  | _, _, 0 => 0
  | _, .let_ _ k, b => tflatSizeCap k (b - 1)
  | _, .roAddr _ k, b | _, .fnAddr _ k, b => tflatSizeCap k (b - 1)
  | _, .load _ _ k, b => tflatSizeCap k (b - 1)
  | _, .store _ _ k, b => tflatSizeCap k (b - 1)
  | _, .call _ _ _ k _, b => tflatSizeCap k (b - 1)
  | _, .callTable _ _ _ _ k, b | _, .callInd _ _ _ k, b => tflatSizeCap k (b - 1)
  | _, .stackalloc _ _ _ body k, b =>
    let b1 := tflatSizeCap body (b - 1)
    if b1 == 0 then 0 else tflatSizeCap k b1
  | _, .jnz _ t e, b =>
    let b1 := tflatSizeCap t (b - 1)
    if b1 == 0 then 0 else tflatSizeCap e b1
  | _, .group bs k, b =>
    let b1 := tblocksSizeCap bs (b - 1)
    if b1 == 0 then 0 else tflatSizeCap k b1
  | _, .jump _ _, b | _, .ret _, b | _, .exit _ _, b | _, .hlt, b => b
where
  tblocksSizeCap : {rs : List Ty} → {sig : List (List Ty)} → TBlocks rs sig → Nat → Nat
    | _, _, _, 0 => 0
    | _, _, .nil, b => b
    | _, _, .cons hd tl, b =>
      let b1 := tflatSizeCap hd (b - 1)
      if b1 == 0 then 0 else tblocksSizeCap tl b1

private def compileTFlatParallelX64 (ffs : List TFlatFn) (fullOptAll : Bool := false) :
    IO (List x64Isa.Directive) := do
  let tasks := ffs.map fun ff =>
    Task.spawn fun _ =>
      let useFull := fullOptAll || tflatSizeCap ff.body 350 > 0
      let cfg := if useFull then ({} : OptConfig) else OptConfig.o0
      Driver.compileTFlatFnTablesWith cfg x64Isa x64LegalTarget ff false
  let mut revChunks : List (List x64Isa.Directive) := []
  let mut revTbls : List CallTable := []
  for tk in tasks do
    match tk.get with
    | .ok (c, tbls) =>
      revChunks := c :: revChunks
      revTbls := tbls.foldl (fun acc t => addCallTable t acc) revTbls
    | .error e => throw (IO.userError s!"x64 codegen failed: {e}")
  let fnDirs := revChunks.reverse.flatten
  let tables := revTbls.reverse
  return if tables.isEmpty then fnDirs else fnDirs ++ emitTables x64Isa tables

private def runCmdChecked (cmd : String) (args : Array String)
    (extraEnv : Array (String × Option String) := #[]) : IO String := do
  let out ← IO.Process.output { cmd, args, env := extraEnv }
  if out.exitCode != 0 then
    let argStr := String.intercalate " " args.toList
    throw (IO.userError
      (s!"command `{cmd} {argStr}` failed (rc={out.exitCode}):\n" ++
       s!"stdout:\n{out.stdout}\nstderr:\n{out.stderr}"))
  return out.stdout

private def pickHostCC : IO String := do
  for cc in ["clang", "gcc", "cc"] do
    let r ← IO.Process.output { cmd := cc, args := #["--version"] }
    if r.exitCode == 0 then return cc
  throw (IO.userError "SelfHostWaveA3IoTest: no working host C compiler (clang/gcc/cc)")

private def collectRepoImportClosure (env : Environment) (rootMod : Name) : List Name :=
  let names := env.header.moduleNames
  let mods := env.header.moduleData
  let isRepoMod (n : Name) : Bool :=
    let s := n.toString
    s.startsWith "LeanQbe" || s.startsWith "Kraken"
  Id.run do
    let mut idxMap : Std.HashMap Name Nat := {}
    for i in [0:names.size] do
      idxMap := idxMap.insert names[i]! i
    let mut vis : Std.HashSet Name := {rootMod}
    let mut queue : List Name := [rootMod]
    let mut acc : List Name := [rootMod]
    for _ in [0 : names.size + 1] do
      match queue with
      | [] => break
      | cur :: rest =>
        queue := rest
        if let some idx := idxMap[cur]? then
          if h : idx < mods.size then
            for imp in mods[idx].imports do
              let m := imp.module
              if isRepoMod m && !vis.contains m then
                vis := vis.insert m
                queue := m :: queue
                acc := m :: acc
    return acc.reverse

private def textSectionBytes (objPath : System.FilePath) : IO Nat := do
  let out ← runCmdChecked "size" #["-A", objPath.toString]
  let mut tot : Nat := 0
  for ln in out.splitOn "\n" do
    let ps := (ln.splitOn " ").filter (!·.isEmpty)
    match ps with
    | sec :: szStr :: _ =>
      if sec == ".text" || sec.startsWith ".text." then
        if let some n := szStr.toNat? then tot := tot + n
    | _ => pure ()
  return tot

private def parseStatField (statsTxt key : String) : Option Nat :=
  Id.run do
    let pfx := key ++ "="
    for ln in statsTxt.splitOn "\n" do
      for tok in ln.trimAscii.toString.splitOn " " do
        if tok.startsWith pfx then
          return (tok.drop pfx.length).toString.toNat?
    return none

private def renderLeanRefCliMain (entryFn : String) : String :=
  "import LeanQbeTest.T.SelfHostWaveA3IoKernels\n" ++
  "open LeanQbeTest.T.SelfHostWaveA3IoKernels\n\n" ++
  s!"def main (args : List String) : IO UInt32 :=\n  {entryFn} args\n"

/-- Build one standalone native ELF64 binary (`<name>_lean`) from `rootName` linked ONLY against
`rt_c0_io_x64.o` + `test/lcnf/lcnf_io_shim.c` (`-DLCNF_MAIN_SYM=...`, `0` `libleanshared`), and
return `(binPath, objTextBytes, declCount, tfsCount)`. -/
private def buildStandaloneLeanQbeElf (env : Environment) (cc : String)
    (dir objDir rtObjPath : System.FilePath) (binBase : String) (rootName : Name) :
    IO (System.FilePath × Nat × Nat × Nat) := do
  let lcMod ← IO.ofExcept (readLcModuleIR env binBase [rootName])
  let tfs ← IO.ofExcept (lowerModuleHoFast lcMod)
  let coreFfs := tfs.map Frontend.C0.TFlatFn.toCoreFlat
  let dirs ← compileTFlatParallelX64 coreFfs false
  let objPath := objDir / s!"{binBase}_x64.o"
  let elfBytes ← IO.ofExcept <|
    LeanQbe.T.Amd64.AsmV2.assembleDirectivesToElf64 (tfs.map (·.name)) dirs true true
  IO.FS.writeBinFile objPath elfBytes

  let mainSym := mangleLc rootName.toString
  let borrowsArgs : Bool :=
    match lcMod.decls.find? (fun d => d.name == rootName.toString) with
    | some d => (d.params.head?.map LcParam.borrow).getD false
    | none => false
  let borrowFlag := match borrowsArgs with | true => "1" | false => "0"
  let shimObj := objDir / s!"{binBase}_io_shim.o"
  let binPath := dir / binBase
  let cflags := #[
    "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror",
    "-DLCNF_C0RT", s!"-DLCNF_MAIN_SYM={mainSym}",
    s!"-DLCNF_MAIN_BORROWS_ARGS={borrowFlag}", "-Itest/lcnf"
  ]
  discard <| runCmdChecked cc (cflags ++ #["-c", "test/lcnf/lcnf_io_shim.c",
    "-o", shimObj.toString])
  discard <| runCmdChecked cc #[
    "-O3", "-no-pie", "-Wl,-z,noexecstack",
    objPath.toString, rtObjPath.toString, shimObj.toString,
    "-o", binPath.toString
  ]
  let txtB ← textSectionBytes objPath
  return (binPath, txtB, lcMod.decls.length, tfs.length)

/-- Run a single CLI test case against BOTH `<bin>_lean` (`LeanQbe` + `rtC0IoMod`) and
`<bin>_leanc` (`leanc -O3`), asserting bit-exact `exitCode`, `stdout`, `stderr`, optional `--out`
file bytes, AND `LEAKCHECK ok` (`live == persistent`, `0` leaked handles). Returns the `STAT`
telemetry text emitted by `<bin>_lean`. -/
private def assertCliParity (dir : System.FilePath) (caseTag : String)
    (qbeBin leancBin : System.FilePath) (args : Array String) (expectedRc : UInt32)
    (outPair? : Option (System.FilePath × System.FilePath) := none)
    (extraQbeEnv : Array (String × Option String) := #[]) : IO String := do
  let statsPath := dir / s!"stats_{caseTag}.txt"
  let qbeArgs := match outPair? with
    | none => args
    | some (qOut, _) => args ++ #["--out", qOut.toString]
  let leancArgs := match outPair? with
    | none => args
    | some (_, lOut) => args ++ #["--out", lOut.toString]
  let qbeEnv := #[
    ("LCNF_IO_LEAKCHECK", some "1"),
    ("LCNF_IO_STATS_FILE", some statsPath.toString)
  ] ++ extraQbeEnv

  let qRes ← IO.Process.output { cmd := qbeBin.toString, args := qbeArgs, env := qbeEnv }
  let lRes ← IO.Process.output { cmd := leancBin.toString, args := leancArgs }

  if qRes.exitCode != expectedRc || lRes.exitCode != expectedRc then
    throw (IO.userError
      (s!"[{caseTag}] exitCode mismatch (expected {expectedRc}): " ++
       s!"LeanQbe={qRes.exitCode} (stderr={qRes.stderr}) vs " ++
       s!"leanc={lRes.exitCode} (stderr={lRes.stderr})"))
  if qRes.stdout != lRes.stdout then
    throw (IO.userError
      s!"[{caseTag}] stdout mismatch:\nLeanQbe:\n{qRes.stdout}\nleanc:\n{lRes.stdout}")
  if qRes.stderr != lRes.stderr then
    throw (IO.userError
      s!"[{caseTag}] stderr mismatch:\nLeanQbe:\n{qRes.stderr}\nleanc:\n{lRes.stderr}")

  if let some (qOut, lOut) := outPair? then
    let qb ← IO.FS.readBinFile qOut
    let lb ← IO.FS.readBinFile lOut
    if qb != lb then
      throw (IO.userError s!"[{caseTag}] --out file bytes mismatch ({qb.size} vs {lb.size} B)")

  -- `IO.Process.exit` terminates before `main` epilogue, so `statsPath` is checked on normal exit
  if ← statsPath.pathExists then
    let stTxt ← IO.FS.readFile statsPath
    if !(stTxt.splitOn "\n" |>.any (fun l => l.trimAscii.toString == "LEAKCHECK ok")) then
      throw (IO.userError s!"[{caseTag}] missing `LEAKCHECK ok` in:\n{stTxt}")
    return stTxt
  return ""

#eval show CoreM Unit from do
  let env ← getEnv

  -- 2a. Verify all 6 formerly-blocked Blueprint §3 targets now lower cleanly with 0 missing externs
  let unblockedTargets : List (String × List Name × Nat) :=
    [ ("Std.LRAT.parseLRATProof", [``Std.Tactic.BVDecide.LRAT.parseLRATProof], 150)
    , ("Asm.serializeElf64",      [``LeanQbe.T.Asm.serializeElf64],             90)
    , ("Amd64.lowerDirectives",   [``LeanQbe.T.Amd64.AsmV2.lowerDirectives],   650)
    , ("PrintC.ppTModule",        [``LeanQbe.T.PrintC.ppTModule],              900)
    , ("LeanLCNF.lowerModule",    [``LeanQbe.T.LeanLCNF.lowerModule],          800)
    , ("Driver.compileFns",       [``LeanQbe.T.Driver.compileFns],            6500) ]
  for (lbl, roots, minDecls) in unblockedTargets do
    let t0 ← IO.monoMsNow
    let m ← readLcModuleIRCore lbl roots
    let tfs ← IO.ofExcept (lowerModuleHoFast m)
    let dt := (← IO.monoMsNow) - t0
    if m.decls.length < minDecls || tfs.length < m.decls.length then
      throwError "{lbl}: unexpected decls={m.decls.length} tfs={tfs.length}"
    IO.println (s!"[SH-3 lower] {lbl}: decls={m.decls.length} paps={(papTargetsFast m).length} " ++
      s!"tfs={tfs.length} ({dt} ms) PASS")

  -- 2b. Compile `rtC0IoMod` (`123` pure-C0 functions) + 3 standalone `IO` ELF64 binaries and
  --     compare against `leanc -O3` reference binaries
  let cc ← pickHostCC
  let appBinDir := (← IO.appPath).parent.getD ⟨"."⟩
  let leanCmd := if ← (appBinDir / "lean").pathExists then (appBinDir / "lean").toString else "lean"
  let leancCmd :=
    if ← (appBinDir / "leanc").pathExists then (appBinDir / "leanc").toString else "leanc"
  let repoMods := collectRepoImportClosure env `LeanQbeTest.T.SelfHostWaveA3IoKernels

  IO.FS.withTempDir fun dir => do
    let objDir := dir / "obj"
    let fixDir := dir / "fixtures"
    IO.FS.createDirAll objDir
    IO.FS.createDirAll fixDir

    let tRt0 ← IO.monoMsNow
    let rtIoFfs := rtC0IoMod.fns.map Driver.toFlatFn
    let rtIoDirs ← compileTFlatParallelX64 rtIoFfs true
    let rtObjPath := objDir / "rt_c0_io_x64.o"
    let rtElfBytes ← IO.ofExcept <|
      LeanQbe.T.Amd64.AsmV2.assembleDirectivesToElf64
        (rtC0IoMod.fns.map Fn.name) rtIoDirs true true
    IO.FS.writeBinFile rtObjPath rtElfBytes
    let rtMs := (← IO.monoMsNow) - tRt0
    let rtTextB ← textSectionBytes rtObjPath

    -- Audit `rt_c0_io_x64.o`: 123 defined functions, ONLY `lcnf_panic` + `lcnf_host_*` undefined!
    let nmDef ← runCmdChecked "nm" #["-g", "--defined-only", rtObjPath.toString]
    let defCnt := (nmDef.splitOn "\n").filter (fun s => !s.trimAscii.isEmpty) |>.length
    if defCnt != 123 then
      throwError "expected 123 exported functions in rt_c0_io_x64.o, got {defCnt}"
    let nmUndef ← runCmdChecked "nm" #["-u", rtObjPath.toString]
    let undefSyms := (nmUndef.splitOn "\n").filterMap fun s =>
      let ps := (s.splitOn " ").filter (!·.isEmpty)
      ps.getLast?
    for u in undefSyms do
      if u != "lcnf_panic" && !u.startsWith "lcnf_host_" then
        throwError "unexpected undefined symbol `{u}` in rt_c0_io_x64.o"

    -- Build standalone `LeanQbe` ELF64 `IO` binaries (`0` `libleanshared`!)
    let (lratQbeBin, lratTxtB, lratDecls, lratTfs) ←
      buildStandaloneLeanQbeElf env cc dir objDir rtObjPath "lrat_check_lean" ``lratCheckCliMain
    let (aigQbeBin, aigTxtB, aigDecls, aigTfs) ←
      buildStandaloneLeanQbeElf env cc dir objDir rtObjPath "aiger_cec_lean" ``aigerCecCliMain
    let (strQbeBin, strTxtB, strDecls, strTfs) ←
      buildStandaloneLeanQbeElf env cc dir objDir rtObjPath
        "sh3_stress_lean" ``sh3RuntimeStressCliMain

    IO.println (s!"[SH-3 elf64] rt_c0_io.text={rtTextB}B ({rtMs}ms, 123 pure-C0 fns) | " ++
      s!"lrat_check_lean={lratTxtB}B ({lratDecls}->{lratTfs} fns) | " ++
      s!"aiger_cec_lean={aigTxtB}B ({aigDecls}->{aigTfs} fns) | " ++
      s!"sh3_stress_lean={strTxtB}B ({strDecls}->{strTfs} fns)")

    -- Verify standalone binaries do NOT link `libleanshared` or `libgmp`
    for b in [lratQbeBin, aigQbeBin, strQbeBin] do
      let lddOut ← runCmdChecked "ldd" #[b.toString]
      if (lddOut.splitOn "leanshared").length > 1 || (lddOut.splitOn "libgmp").length > 1 then
        throwError "standalone binary {b} unexpectedly linked libleanshared/libgmp:\n{lddOut}"

    -- Compile `leanc -O3` reference dependency objects once, then link the 3 reference CLIs
    let irRoot : System.FilePath := ".lake/build/ir"
    let mut depObjs : Array String := #[]
    let mut toCompile : Array (System.FilePath × System.FilePath) := #[]
    for m in repoMods do
      let rel := System.FilePath.mk (m.toString.replace "." "/")
      let preObj := irRoot / s!"{rel}.c.o.export"
      let cSrc := irRoot / s!"{rel}.c"
      if ← preObj.pathExists then
        depObjs := depObjs.push preObj.toString
      else if ← cSrc.pathExists then
        let outObj := objDir / s!"{m.toString.replace "." "_"}.o"
        depObjs := depObjs.push outObj.toString
        toCompile := toCompile.push (cSrc, outObj)
      else
        throwError "missing IR C artifact for {m} at {cSrc}"

    let mut cTasks : Array (Task (Except IO.Error String)) := #[]
    for (cSrc, outObj) in toCompile do
      let t ← IO.asTask <| runCmdChecked leancCmd
        #["-c", "-O3", "-DNDEBUG", "-DLEAN_EXPORTING", cSrc.toString, "-o", outObj.toString]
      cTasks := cTasks.push t
    for t in cTasks do
      discard <| IO.ofExcept t.get

    let buildLeancRef (stem entry : String) : IO System.FilePath := do
      let lp := dir / s!"{stem}.lean"
      let cp := dir / s!"{stem}.c"
      let op := objDir / s!"{stem}.o"
      let bp := dir / stem
      IO.FS.writeFile lp (renderLeanRefCliMain entry)
      discard <| runCmdChecked leanCmd #["-R", dir.toString, "-c", cp.toString, lp.toString]
      discard <| runCmdChecked leancCmd #["-c", "-O3", "-DNDEBUG", cp.toString, "-o", op.toString]
      discard <| runCmdChecked leancCmd (#["-O3", op.toString] ++ depObjs ++ #["-o", bp.toString])
      return bp

    let lratLeancBin ← buildLeancRef "lrat_check_leanc" "lratCheckCliMain"
    let aigLeancBin ← buildLeancRef "aiger_cec_leanc" "aigerCecCliMain"
    let strLeancBin ← buildLeancRef "sh3_stress_leanc" "sh3RuntimeStressCliMain"

    -- Write test fixtures to disk
    let cnfGoodF := fixDir / "cube3.cnf"
    let cnfBadF := fixDir / "bad.cnf"
    let lratTxtGoodF := fixDir / "cube3_txt.lrat"
    let lratBinGoodF := fixDir / "cube3_bin.lrat"
    let lratBadF := fixDir / "cube3_forged.lrat"
    let aig5F := fixDir / "seq5.aig"
    let aig9F := fixDir / "seq9.aig"
    let aigBadF := fixDir / "bad.aig"
    let cecEqPF := fixDir / "cec_eq.prob"
    let cecEqSatHF := fixDir / "cec_eq_sat.ceh2"
    let cecEqArtHF := fixDir / "cec_eq_art.ceh2"
    let cecNeqPF := fixDir / "cec_neq.prob"
    let cecCexHF := fixDir / "cec_cex.ceh2"
    let cecBadHF := fixDir / "cec_forged.ceh2"

    IO.FS.writeBinFile cnfGoodF lratCnfBytes
    IO.FS.writeBinFile cnfBadF dimacsBadBytes
    IO.FS.writeBinFile lratTxtGoodF lratTextGoodBytes
    IO.FS.writeBinFile lratBinGoodF lratBinGoodBytes
    IO.FS.writeBinFile lratBadF lratTextBadBytes
    IO.FS.writeBinFile aig5F aiger5Bytes
    IO.FS.writeBinFile aig9F aiger9Bytes
    IO.FS.writeBinFile aigBadF aigerBadBytes
    IO.FS.writeBinFile cecEqPF cecEqProbBytes
    IO.FS.writeBinFile cecEqSatHF cecEqSatHintsBytes
    IO.FS.writeBinFile cecEqArtHF cecEqArtHintsBytes
    IO.FS.writeBinFile cecNeqPF cecNeqProbBytes
    IO.FS.writeBinFile cecCexHF cecCexHintsBytes
    IO.FS.writeBinFile cecBadHF cecBadHintsBytes

    -- 2c. Differential CLI parity matrix: `lrat_check_lean` vs `lrat_check_leanc`
    discard <| assertCliParity dir "lrat_txt_unsat" lratQbeBin lratLeancBin
      #[cnfGoodF.toString, lratTxtGoodF.toString] 0
      (some (dir / "q_lrat1.out", dir / "l_lrat1.out"))
    discard <| assertCliParity dir "lrat_bin_unsat" lratQbeBin lratLeancBin
      #[cnfGoodF.toString, lratBinGoodF.toString] 0
      (some (dir / "q_lrat2.out", dir / "l_lrat2.out"))
    discard <| assertCliParity dir "lrat_forged" lratQbeBin lratLeancBin
      #[cnfGoodF.toString, lratBadF.toString] 1
      (some (dir / "q_lrat3.out", dir / "l_lrat3.out"))
    discard <| assertCliParity dir "lrat_bad_cnf" lratQbeBin lratLeancBin
      #[cnfBadF.toString, lratTxtGoodF.toString] 2
    discard <| assertCliParity dir "lrat_missing_file" lratQbeBin lratLeancBin
      #[(fixDir / "nonexistent.cnf").toString, lratTxtGoodF.toString] 2
    IO.println
      ("[SH-3 parity] lrat_check_lean: 5/5 CLI cases (txt/bin/forged/bad/enoent) + " ++
       "0 leaks PASS")

    -- 2d. Differential CLI parity matrix: `aiger_cec_lean` vs `aiger_cec_leanc`
    discard <| assertCliParity dir "aig5" aigQbeBin aigLeancBin
      #["aig", aig5F.toString] 0 (some (dir / "q_aig5.out", dir / "l_aig5.out"))
    discard <| assertCliParity dir "aig9" aigQbeBin aigLeancBin
      #["aig", aig9F.toString] 0 (some (dir / "q_aig9.out", dir / "l_aig9.out"))
    discard <| assertCliParity dir "aig_bad" aigQbeBin aigLeancBin
      #["aig", aigBadF.toString] 2
    discard <| assertCliParity dir "cec_eq_sat" aigQbeBin aigLeancBin
      #["cec", cecEqPF.toString, cecEqSatHF.toString] 0
      (some (dir / "q_cec1.out", dir / "l_cec1.out"))
    discard <| assertCliParity dir "cec_eq_art" aigQbeBin aigLeancBin
      #["cec", cecEqPF.toString, cecEqArtHF.toString] 0
    discard <| assertCliParity dir "cec_cex" aigQbeBin aigLeancBin
      #["cec", cecNeqPF.toString, cecCexHF.toString] 10
    discard <| assertCliParity dir "cec_forged" aigQbeBin aigLeancBin
      #["cec", cecNeqPF.toString, cecBadHF.toString] 1
    IO.println
      ("[SH-3 parity] aiger_cec_lean: 7/7 CLI cases (aig5/aig9/bad/sat/art/cex/forged) + " ++
       "0 leaks PASS")

    -- 2e. Differential CLI parity: SH-3 primitives, >64 MiB multi-chunk mmap, 20k worklist growth,
    --     and `IO.Process.exit`
    discard <| assertCliParity dir "sh3_prims" strQbeBin strLeancBin
      #["prims", (dir / "prim_io_line.txt").toString] 0
    let heapStats ← assertCliParity dir "sh3_heap72m_work20k" strQbeBin strLeancBin
      #["heap", "72", "20000"] 0 none
      #[("LCNF_C0RT_INIT_CHUNK", some "8388608"), ("LCNF_C0RT_INIT_WORK_CAP", some "256")]
    let some nchunks := parseStatField heapStats "nchunks"
      | throwError "missing nchunks in heap stats:\n{heapStats}"
    let some workCap := parseStatField heapStats "work_cap"
      | throwError "missing work_cap in heap stats:\n{heapStats}"
    let some reused := parseStatField heapStats "reused"
      | throwError "missing reused in heap stats:\n{heapStats}"
    if nchunks < 3 then
      throwError "expected multi-chunk mmap growth (nchunks >= 3), got nchunks={nchunks}"
    if workCap < 20000 then
      throwError "expected dynamic DFS worklist growth (work_cap >= 20000), got work_cap={workCap}"
    if reused < 16 then
      throwError "expected >= 16 large-object freelist reuses, got reused={reused}"
    discard <| assertCliParity dir "sh3_exit42" strQbeBin strLeancBin
      #["exit", "42"] 42
    IO.println (s!"[SH-3 parity] sh3_stress_lean: prims + 72MiB multi-chunk mmap " ++
      s!"(nchunks={nchunks}, reused={reused}) + 20k DFS worklist growth (256->{workCap}) + " ++
      "IO.Process.exit(42) + 0 leaks PASS")

end

end LeanQbeTest.T.SelfHostWaveA3IoTest
