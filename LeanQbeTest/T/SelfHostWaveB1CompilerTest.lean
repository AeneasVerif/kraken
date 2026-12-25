/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.LeanLCNF.LcnfC0Io
import LeanQbe.T.LeanLCNF.Lower1Fast
import LeanQbe.T.Native.Std3Guard
import LeanQbeTest.T.SelfHostWaveB1CompilerKernels
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ElfLower
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Examples.Dimacs.Format
meta import LeanQbe.T.LeanLCNF.Demo
meta import LeanQbe.T.LeanLCNF.FromIRElab
meta import LeanQbe.T.LeanLCNF.LcnfC0Io
meta import LeanQbe.T.LeanLCNF.Lower1Fast
meta import LeanQbeTest.T.SelfHostWaveA1Kernels
meta import LeanQbeTest.T.SelfHostWaveA3IoKernels
meta import LeanQbeTest.T.SelfHostWaveB1CompilerKernels

/-!
# Self-Hosting Wave B1 Standalone LeanQbe Compiler Parity Suite (`SelfHostWaveB1CompilerTest`, SH-4)

M6 private-import leaf test (`rdeps == 0`) verifying Phase `SH-4` (`Wave B1`):
1. **Formal `<= std3` Kernel Theorems (`#assert_std3`)**:
   - Overflow global once-cell layout (`globalSlotOff_of_lt`, `globalSlotOff_of_ge`, up to `65,536`
     closed constants/literals) preserving `LcnfC0Rt.sizeof = 33672` and
     `LcnfC0FullRt.sizeof = 33688` (`ZERO Claims/*` diff).
   - `rtC0SelfHostMod` (`152` pure-C0 functions = `123` `rtC0IoMod` + `27` IEEE-754 `SoftFloat` +
     `2` `rtSh4Ext`, `19` POSIX host externs, `0` C float wrappers): `rtC0SelfHostMod_fns_wf`,
     `rtC0SelfHostMod_allFns_wf`, `rtC0SelfHostFns_length`, `rtC0SelfHostMod_checkAcyclic`,
     `rtC0SelfHostMod_namesNodup`, `rtC0SelfHostMod_sysv_args_le_6`, and
     `rtC0SelfHostMod_rtCalls_sigs_match` (`38/38` `rtCalls` + `31/31` `sh3RtCalls` +
     `2/2` `sh4RtCalls`).
   - `O(N log N)` lowering equivalence (`sh4Prim_lower_eq`), total lowering (`sh4Prim_isOk`),
     well-formedness (`sh4Prim_fns_wf`), and full runtime-linked acyclicity
     (`sh4Prim_checkAcyclic`), plus `LCB1` binary `LcModule` round-trip `#guard`.
2. **Standalone Self-Hosted Native ELF64 Compiler (`leanqbe_selfhost_cli`) vs `leanc -O3`**:
   - Compiles LeanQbe's own multi-frontend x86-64 compiler (`Lower1Fast` + `Frontend.C0` +
     `Driver` + `Opt` + `Spill` + `Rega` + `Amd64.Isel` + `Amd64.AsmV2.lowerDirectives` /
     `Asm.Elf64.serializeElf64` + `PrintATTAlign` + `PrintC` + `PrintQbe`, `> 16,800` declarations)
     into a standalone native x86-64 ELF64 binary (`leanqbe_selfhost_cli`, `0` `libleanshared`,
     `0` `libgmp`, `0` `libm`).
   - Verifies **bit-exact identical ELF64 `.o`, AT&T `.s`, C99 `.c`/`.h`, and QBE IL `.ssa` output**
     against `leanc -O3` across real T-IR (`bignum_mul4x4`, `uf`, `chacha20`), verified LRAT
     checkers (`lrat_bytes`, `lrat_trim`), Kissat CDCL SAT C0 subsystems (`kissat_heap_backtrack`),
     external C0 translation units (`--c0`, including IEEE-754 scientific floats), and self-lowered
     `LeanLCNF` modules (`--lcnf` on `Demo.lcnfProgram` and `Dimacs.parseDimacs`), plus live native
     execution of ELF64 `.o` objects emitted by `leanqbe_selfhost_cli`, `0` leaks (`LEAKCHECK ok`),
     and 5-round interleaved wall-time ratio comparison.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SelfHostWaveB1CompilerTest

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbeTest.T.SelfHostWaveB1CompilerKernels

/-! ## 1. Kernel `<= std3` Theorems on `globalSlotOff`, `rtC0SelfHostMod` & `LCB1` (`#assert_std3`)
-/

private def sh4FoldStubDecl : LcDecl :=
  { name := "String.Internal.foldlImpl"
    params :=
      [ { id := 1, ty := .object }
      , { id := 2, ty := .object }
      , { id := 3, ty := .object } ]
    retTy := .object
    body :=
      .dec 3 1 false <|
      .dec 1 1 false <|
      .ret (.var 2) }

/-- Synthetic LCNF declaration exercising SH-4 `String.Internal.isEmpty`,
`String.Internal.ugetUTF8Byte`, `String.Internal.foldl`, and SoftFloat-backed `UInt64.toFloat`,
`Float.mul`, and `Float.div`. -/
private def sh4PrimDecl : LcDecl :=
  { name := "SH4.compilerPrimSmoke"
    params :=
      [ { id := 1, ty := .object }
      , { id := 2, ty := .object }
      , { id := 3, ty := .usize }
      , { id := 4, ty := .uint64 } ]
    retTy := .object
    body :=
      .inc 1 1 false <|
      .let_ 10 .uint8 (.fap "String.Internal.isEmpty" [.var 1]) <|
      .let_ 11 .uint8 (.fap "String.Internal.ugetUTF8Byte" [.var 1, .var 3, .erased]) <|
      .let_ 12 .uint8 (.fap "UInt8.add" [.var 10, .var 11]) <|
      .let_ 13 .object (.box .uint8 12) <|
      .dec 13 1 true <|
      .let_ 14 .float (.fap "UInt64.toFloat" [.var 4]) <|
      .let_ 15 .float (.fap "Float.mul" [.var 14, .var 14]) <|
      .let_ 16 .float (.fap "Float.div" [.var 15, .var 14]) <|
      .let_ 17 .object (.box .float 16) <|
      .dec 17 1 false <|
      .let_ 18 .object (.fap "String.Internal.foldl" [.var 2, .var 1, .var 1]) <|
      .ret (.var 18) }

private def sh4PrimMod : LcModule :=
  { name := "sh4Prim"
    roots := ["SH4.compilerPrimSmoke"]
    decls := [sh4FoldStubDecl, sh4PrimDecl]
    externs :=
      [ { name := "String.Internal.isEmpty", params := [.object], retTy := .uint8 }
      , { name := "String.Internal.ugetUTF8Byte"
          params := [.object, .usize, .erased], retTy := .uint8 }
      , { name := "UInt8.add", params := [.uint8, .uint8], retTy := .uint8 }
      , { name := "String.Internal.foldl"
          params := [.object, .object, .object], retTy := .object }
      , { name := "UInt64.toFloat", params := [.uint64], retTy := .float }
      , { name := "Float.mul", params := [.float, .float], retTy := .float }
      , { name := "Float.div", params := [.float, .float], retTy := .float } ]
    snaps := [] }

#guard (decodeLcModule (encodeLcModule sh4PrimMod)).toOption == some sh4PrimMod

theorem sh4Prim_lower_eq :
    lowerModuleHoFast sh4PrimMod = lowerModuleHo sh4PrimMod :=
  lowerModuleHoFast_eq sh4PrimMod

theorem sh4Prim_isOk : (lowerModuleHo sh4PrimMod).isOk = true := by
  t_kernel_rfl

private def sh4PrimTfs : List Frontend.C0.TFlatFn :=
  (lowerModuleHo sh4PrimMod).toOption.getD []

theorem sh4Prim_checkAcyclic :
    (linkLcnfWithRtC0SelfHost sh4PrimTfs).checkAcyclic = true := by
  t_kernel_rfl

theorem sh4Prim_fns_wf :
    ∀ f ∈ Frontend.C0.tflatFnsToFns sh4PrimTfs, f.Wf :=
  Frontend.C0.tflatFnsToFns_wf sh4PrimTfs

/-- Exported root witness referencing all private `SelfHostWaveB1CompilerTest` theorems so
`audit_axioms` verifies their transitive proof DAG at `.exported` level while keeping leaf-test
imports strictly private (`[M6]`). -/
public theorem sh4_wave_b1_compiler_test_suite_std3 : True :=
  let _ := @globalSlotOff_of_lt
  let _ := @globalSlotOff_of_ge
  let _ := @rtC0SelfHostMod_fns_wf
  let _ := @rtC0SelfHostMod_allFns_wf
  let _ := @rtC0SelfHostFns_length
  let _ := @rtC0SelfHostMod_checkAcyclic
  let _ := @rtC0SelfHostMod_namesNodup
  let _ := @rtC0SelfHostMod_sysv_args_le_6
  let _ := @rtC0SelfHostMod_rtCalls_sigs_match
  let _ := @sh4Prim_lower_eq
  let _ := @sh4Prim_isOk
  let _ := @sh4Prim_checkAcyclic
  let _ := @sh4Prim_fns_wf
  trivial

#guard globalSlotOff 0 == 256
#guard globalSlotOff 4095 == 256 + 8 * 4095
#guard globalSlotOff 4096 == 35736
#guard globalSlotOff 10000 == 35736 + 8 * (10000 - 4096)
#guard LcnfC0Rt.sizeof == 33672
#guard LcnfC0FullRt.sizeof == 33688
#guard rtC0CoreFns.length == 80
#guard rtC0IoFns.length == 123
#guard rtC0SelfHostFns.length == 152
#guard rtC0IoHostExterns.length == 19

#assert_std3 LeanQbe.T.LeanLCNF.LcnfC0Rt_sizeof_eq
#assert_std3 LeanQbe.T.LeanLCNF.LcnfC0FullRt_sizeof_eq
#assert_std3 LeanQbe.T.LeanLCNF.globalSlotOff_of_lt
#assert_std3 LeanQbe.T.LeanLCNF.globalSlotOff_of_ge
#assert_std3 LeanQbe.T.LeanLCNF.rtC0SelfHostMod_fns_wf
#assert_std3 LeanQbe.T.LeanLCNF.rtC0SelfHostMod_allFns_wf
#assert_std3 LeanQbe.T.LeanLCNF.rtC0SelfHostFns_length
#assert_std3 LeanQbe.T.LeanLCNF.rtC0SelfHostMod_checkAcyclic
#assert_std3 LeanQbe.T.LeanLCNF.rtC0SelfHostMod_namesNodup
#assert_std3 LeanQbe.T.LeanLCNF.rtC0SelfHostMod_sysv_args_le_6
#assert_std3 LeanQbe.T.LeanLCNF.rtC0SelfHostMod_rtCalls_sigs_match
#assert_std3 LeanQbeTest.T.SelfHostWaveB1CompilerTest.sh4Prim_lower_eq
#assert_std3 LeanQbeTest.T.SelfHostWaveB1CompilerTest.sh4Prim_isOk
#assert_std3 LeanQbeTest.T.SelfHostWaveB1CompilerTest.sh4Prim_checkAcyclic
#assert_std3 LeanQbeTest.T.SelfHostWaveB1CompilerTest.sh4Prim_fns_wf
#assert_std3 LeanQbeTest.T.SelfHostWaveB1CompilerTest.sh4_wave_b1_compiler_test_suite_std3

/-! ## 2. Live Self-Hosted Native ELF64 Compiler Build, Bit-Exact Parity & Wall-Time Suite -/

meta section

open Lean
open LeanQbe.T.Amd64
open LeanQbeTest.T.SelfHostWaveA1Kernels
open LeanQbeTest.T.SelfHostWaveA3IoKernels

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
  for cc in ["/usr/bin/clang", "gcc", "cc", "clang"] do
    try
      let r ← IO.Process.output
        { cmd := cc
          args := #["-x", "c", "-std=c11", "-Wall", "-Wextra", "-Werror",
            "-fsyntax-only", "/dev/null"] }
      if r.exitCode == 0 then return cc
    catch _ => pure ()
  throw (IO.userError "SelfHostWaveB1CompilerTest: no working host C compiler (clang/gcc/cc)")

private def collectRepoImportClosure (env : Environment) (rootMods : List Name) : List Name :=
  let names := env.header.moduleNames
  let mods := env.header.moduleData
  let isRepoMod (n : Name) : Bool :=
    let s := n.toString
    s.startsWith "LeanQbe" || s.startsWith "Kraken"
  Id.run do
    let mut idxMap : Std.HashMap Name Nat := {}
    for i in [0:names.size] do
      idxMap := idxMap.insert names[i]! i
    let mut vis : Std.HashSet Name := {}
    let mut queue : List Name := []
    let mut acc : List Name := []
    for r in rootMods do
      if !vis.contains r then
        vis := vis.insert r
        queue := r :: queue
        acc := r :: acc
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

private def renderLeanRefCliMain : String :=
  "import LeanQbeTest.T.SelfHostWaveB1CompilerKernels\n" ++
  "open LeanQbeTest.T.SelfHostWaveB1CompilerKernels\n\n" ++
  "def main (args : List String) : IO UInt32 :=\n" ++
  "  leanqbeSelfHostCliMain args\n"

/-- Pure-Lean Stage-0 emitter running LeanQbe's own `lowerModuleHoFast` →
`Driver.compileTFlatFnTablesWith` (`x64Isa`) → sharded parallel
`Amd64.AsmV2.assembleDirectivesToElf64` (`lowerDirectives` + `Asm.Elf64.serializeElf64`) to emit
`rt_c0_selfhost_x64.o` (`152` pure-C0 functions) and all ELF64 `.o` shards of
`leanqbe_selfhost_cli`. -/
private def renderStage0EmitterSrc : String :=
  "import LeanQbe.T.Amd64.AsmV2.ElfLower\n" ++
  "import LeanQbe.T.Amd64.Isa\n" ++
  "import LeanQbe.T.Driver\n" ++
  "import LeanQbe.T.LeanLCNF.LcnfC0Io\n" ++
  "import LeanQbe.T.LeanLCNF.Lower1Fast\n" ++
  "import LeanQbeTest.T.SelfHostWaveB1CompilerKernels\n\n" ++
  "open LeanQbe.T\n" ++
  "open LeanQbe.T.Amd64\n" ++
  "open LeanQbe.T.LeanLCNF\n" ++
  "open LeanQbeTest.T.SelfHostWaveB1CompilerKernels\n\n" ++
  "def tflatSizeCap : {rs : List Ty} → TFlat rs → Nat → Nat\n" ++
  "  | _, _, 0 => 0\n" ++
  "  | _, .let_ _ k, b | _, .roAddr _ k, b | _, .fnAddr _ k, b | _, .load _ _ k, b\n" ++
  "  | _, .store _ _ k, b | _, .call _ _ _ k _, b | _, .callTable _ _ _ _ k, b\n" ++
  "  | _, .callInd _ _ _ k, b => tflatSizeCap k (b - 1)\n" ++
  "  | _, .stackalloc _ _ _ body k, b =>\n" ++
  "    let b1 := tflatSizeCap body (b - 1)\n" ++
  "    if b1 == 0 then 0 else tflatSizeCap k b1\n" ++
  "  | _, .jnz _ t e, b =>\n" ++
  "    let b1 := tflatSizeCap t (b - 1)\n" ++
  "    if b1 == 0 then 0 else tflatSizeCap e b1\n" ++
  "  | _, .group bs k, b =>\n" ++
  "    let b1 := tblocksSizeCap bs (b - 1)\n" ++
  "    if b1 == 0 then 0 else tflatSizeCap k b1\n" ++
  "  | _, .jump _ _, b | _, .ret _, b | _, .exit _ _, b | _, .hlt, b => b\n" ++
  "where\n" ++
  "  tblocksSizeCap : {rs : List Ty} → {sig : List (List Ty)} → TBlocks rs sig → Nat → Nat\n" ++
  "    | _, _, _, 0 => 0\n" ++
  "    | _, _, .nil, b => b\n" ++
  "    | _, _, .cons hd tl, b =>\n" ++
  "      let b1 := tflatSizeCap hd (b - 1)\n" ++
  "      if b1 == 0 then 0 else tblocksSizeCap tl b1\n\n" ++
  "def splitChunks {α : Type} (sz : Nat) (xs : Array α) : Array (Array α) := Id.run do\n" ++
  "  let mut out : Array (Array α) := #[]\n" ++
  "  let mut i : Nat := 0\n" ++
  "  while i < xs.size do\n" ++
  "    let stop := Nat.min (i + sz) xs.size\n" ++
  "    out := out.push (xs.extract i stop)\n" ++
  "    i := stop\n" ++
  "  return out\n\n" ++
  "def main (args : List String) : IO UInt32 := do\n" ++
  "  let [lcBinPath, objDirStr, manifestPath] := args\n" ++
  "    | throw (IO.userError \"usage: stage0_emit <in.lcbin> <obj_dir> <manifest>\")\n" ++
  "  let objDir : System.FilePath := objDirStr\n" ++
  "  -- 1. Compile 152-fn pure-C0 rtC0SelfHostMod at -O3 -> rt_c0_selfhost_x64.o\n" ++
  "  let rtFfs := rtC0SelfHostMod.fns.map Driver.toFlatFn\n" ++
  "  let rtTasks := rtFfs.map fun ff =>\n" ++
  "    Task.spawn fun _ => Driver.compileTFlatFnTablesWith {} x64Isa x64LegalTarget ff false\n" ++
  "  let mut rtChunks : Array (List x64Isa.Directive) := Array.mkEmpty rtFfs.length\n" ++
  "  for tk in rtTasks do\n" ++
  "    let (c, _) ← IO.ofExcept tk.get\n" ++
  "    rtChunks := rtChunks.push c\n" ++
  "  let rtElf ← IO.ofExcept <|\n" ++
  "    LeanQbe.T.Amd64.AsmV2.assembleDirectivesToElf64\n" ++
  "      (rtC0SelfHostMod.fns.map Fn.name) rtChunks.toList.flatten true true\n" ++
  "  let rtObjPath := objDir / \"rt_c0_selfhost_x64.o\"\n" ++
  "  IO.FS.writeBinFile rtObjPath rtElf\n\n" ++
  "  -- 2. Decode LcModule & lower via lowerModuleHoFast\n" ++
  "  let lcBytes ← IO.FS.readBinFile lcBinPath\n" ++
  "  let lcMod ← IO.ofExcept (decodeLcModule lcBytes)\n" ++
  "  let tfs ← IO.ofExcept (lowerModuleHoFast lcMod)\n" ++
  "  let coreFfs := (tfs.map Frontend.C0.TFlatFn.toCoreFlat).toArray\n" ++
  "  let fnTasks := coreFfs.map fun ff =>\n" ++
  "    Task.spawn fun _ =>\n" ++
  "      let cfg := if tflatSizeCap ff.body 350 > 0 then ({} : OptConfig) else OptConfig.o0\n" ++
  "      (ff.name, ·) <$> Driver.compileTFlatFnTablesWith cfg x64Isa x64LegalTarget ff false\n" ++
  "  let mut compiled : Array (String × List x64Isa.Directive) := Array.mkEmpty coreFfs.size\n" ++
  "  let mut revTbls : List CallTable := []\n" ++
  "  for tk in fnTasks do\n" ++
  "    let (nm, (dirs, tbls)) ← IO.ofExcept tk.get\n" ++
  "    compiled := compiled.push (nm, dirs)\n" ++
  "    revTbls := tbls.foldl (fun acc t => addCallTable t acc) revTbls\n" ++
  "  let tables := revTbls.reverse\n\n" ++
  "  -- 3. Assemble parallel 1500-fn ELF64 .o shards via Amd64.AsmV2.assembleDirectivesToElf64\n" ++
  "  let shards := splitChunks 1500 compiled\n" ++
  "  let mut elfTasks : Array (System.FilePath × Task (Except String ByteArray)) := #[]\n" ++
  "  for idx in [0:shards.size] do\n" ++
  "    let sh := shards[idx]!\n" ++
  "    let p := objDir / s!\"selfhost_shard_{idx}.o\"\n" ++
  "    let tk := Task.spawn fun _ =>\n" ++
  "      let globs := (sh.map Prod.fst).toList\n" ++
  "      let dirs := (sh.map Prod.snd).toList.flatten\n" ++
  "      LeanQbe.T.Amd64.AsmV2.assembleDirectivesToElf64 globs dirs true true\n" ++
  "    elfTasks := elfTasks.push (p, tk)\n" ++
  "  if !tables.isEmpty then\n" ++
  "    let pTbl := objDir / \"selfhost_tables.o\"\n" ++
  "    let tkTbl := Task.spawn fun _ =>\n" ++
  "      LeanQbe.T.Amd64.AsmV2.assembleDirectivesToElf64\n" ++
  "        (tables.map (·.name)) (emitTables x64Isa tables) true false\n" ++
  "    elfTasks := elfTasks.push (pTbl, tkTbl)\n" ++
  "  let mut objPaths : Array String := #[]\n" ++
  "  for (p, tk) in elfTasks do\n" ++
  "    let bs ← IO.ofExcept tk.get\n" ++
  "    IO.FS.writeBinFile p bs\n" ++
  "    objPaths := objPaths.push p.toString\n" ++
  "  IO.FS.writeFile manifestPath (s!\"tfs={tfs.length} tables={tables.length}\\n\" ++\n" ++
  "    String.intercalate \"\\n\" objPaths.toList ++ \"\\n\")\n" ++
  "  return 0\n"

/-- Compile `.c` IR files in `repoMods` to `.o` once (preferring `.c` over `.c.o.export`, which
Lake may leave stale across commits) and return the object paths needed to link native Stage-0 /
`leanc -O3` reference binaries. -/
private def ensureRepoIrObjects (leancCmd : String) (objDir : System.FilePath)
    (repoMods : List Name) : IO (Array String) := do
  let irRoot : System.FilePath := ".lake/build/ir"
  let mut depObjs : Array String := #[]
  let mut toCompile : Array (System.FilePath × System.FilePath) := #[]
  for m in repoMods do
    let rel := System.FilePath.mk (m.toString.replace "." "/")
    let cSrc := irRoot / s!"{rel}.c"
    let preObj := irRoot / s!"{rel}.c.o.export"
    if ← cSrc.pathExists then
      let outObj := objDir / s!"ir_{m.toString.replace "." "_"}.o"
      depObjs := depObjs.push outObj.toString
      toCompile := toCompile.push (cSrc, outObj)
    else if ← preObj.pathExists then
      depObjs := depObjs.push preObj.toString
    else
      throw (IO.userError s!"missing IR C artifact for {m} at {cSrc}")
  let mut cTasks : Array (Task (Except IO.Error String)) := #[]
  for (cSrc, outObj) in toCompile do
    let t ← IO.asTask <| runCmdChecked leancCmd
      #["-c", "-O3", "-DNDEBUG", "-DLEAN_EXPORTING", cSrc.toString, "-o", outObj.toString]
    cTasks := cTasks.push t
  for t in cTasks do
    discard <| IO.ofExcept t.get
  return depObjs

private def buildLeancExe (leanCmd leancCmd : String) (dir objDir : System.FilePath)
    (depObjs : Array String) (stem src : String) : IO System.FilePath := do
  let lp := dir / s!"{stem}.lean"
  let cp := dir / s!"{stem}.c"
  let op := objDir / s!"{stem}.o"
  let bp := dir / stem
  IO.FS.writeFile lp src
  discard <| runCmdChecked leanCmd #["-R", dir.toString, "-c", cp.toString, lp.toString]
  discard <| runCmdChecked leancCmd #["-c", "-O3", "-DNDEBUG", cp.toString, "-o", op.toString]
  discard <| runCmdChecked leancCmd (#["-O3", op.toString] ++ depObjs ++ #["-o", bp.toString])
  return bp

/-- Run one CLI invocation on BOTH `leanqbe_selfhost_cli` and `leanqbe_selfhost_leanc`, verifying
bit-exact `exitCode`, `stdout`, `stderr`, optional `-o` output bytes, optional `--header` bytes,
and `LEAKCHECK ok` (`live == persistent`, `0` leaked handles). -/
private def assertSelfHostParity (dir : System.FilePath) (caseTag : String)
    (qbeBin leancBin : System.FilePath) (baseArgs : Array String) (expectedRc : UInt32)
    (outExt? : Option String := none) (withHdr : Bool := false) :
    IO (Option System.FilePath) := do
  let statsPath := dir / s!"stats_{caseTag}.txt"
  let outPair? := outExt?.map fun ext =>
    (dir / s!"q_{caseTag}.{ext}", dir / s!"l_{caseTag}.{ext}")
  let hdrPair? := if withHdr then
    some (dir / s!"q_{caseTag}.h", dir / s!"l_{caseTag}.h")
  else none
  let mkArgs (isQbe : Bool) : Array String := Id.run do
    let mut a := baseArgs
    if let some (qo, lo) := outPair? then
      a := a ++ #["-o", (if isQbe then qo else lo).toString]
    if let some (qh, lh) := hdrPair? then
      a := a ++ #["--header", (if isQbe then qh else lh).toString]
    return a
  let qbeEnv := #[
    ("LCNF_IO_LEAKCHECK", some "1"),
    ("LCNF_IO_STATS_FILE", some statsPath.toString)
  ]
  let qRes ← IO.Process.output { cmd := qbeBin.toString, args := mkArgs true, env := qbeEnv }
  let lRes ← IO.Process.output { cmd := leancBin.toString, args := mkArgs false }
  if qRes.exitCode != expectedRc || lRes.exitCode != expectedRc then
    throw (IO.userError
      (s!"[{caseTag}] exitCode mismatch (expected {expectedRc}): " ++
       s!"selfhost={qRes.exitCode} (stderr={qRes.stderr}) vs " ++
       s!"leanc={lRes.exitCode} (stderr={lRes.stderr})"))
  if qRes.stdout != lRes.stdout then
    throw (IO.userError
      s!"[{caseTag}] stdout mismatch ({qRes.stdout.length} vs {lRes.stdout.length} chars)")
  if qRes.stderr != lRes.stderr then
    throw (IO.userError
      s!"[{caseTag}] stderr mismatch:\nselfhost:\n{qRes.stderr}\nleanc:\n{lRes.stderr}")
  if let some (qo, lo) := outPair? then
    let qb ← IO.FS.readBinFile qo
    let lb ← IO.FS.readBinFile lo
    if qb != lb then
      throw (IO.userError
        s!"[{caseTag}] BIT-EXACT MISMATCH in .{outExt?.getD ""} ({qb.size} vs {lb.size} B)")
  if let some (qh, lh) := hdrPair? then
    let qb ← IO.FS.readBinFile qh
    let lb ← IO.FS.readBinFile lh
    if qb != lb then
      throw (IO.userError s!"[{caseTag}] header mismatch ({qb.size} vs {lb.size} B)")
  let stTxt ← IO.FS.readFile statsPath
  if !(stTxt.splitOn "\n" |>.any (fun l => l.trimAscii.toString == "LEAKCHECK ok")) then
    throw (IO.userError s!"[{caseTag}] missing `LEAKCHECK ok`:\n{stTxt}")
  return outPair?.map Prod.fst

/-- C test harness linking & executing three ELF64 `.o` objects emitted by `leanqbe_selfhost_cli`:
`lrat_bytes.o`, `kissat_heap_backtrack.o`, and `c0_kernel.o`. -/
private def emittedObjectsExecHarnessC : String :=
  "#include <stdint.h>\n" ++
  "#include <stdio.h>\n" ++
  "#include <stdlib.h>\n" ++
  "#include <string.h>\n\n" ++
  "typedef uint64_t u64;\n" ++
  "typedef uint32_t u32;\n" ++
  "typedef int8_t i8;\n\n" ++
  "extern u64 lrat_check_bytes(\n" ++
  "    u64 cnf, u64 cnf_len, u64 prf, u64 prf_len, u64 ws, u64 ws_bytes);\n" ++
  "extern u64 sh4_mul128_mix(u64 a, u64 b);\n" ++
  "extern u64 sh4_eval_box(u64 box_ptr, u64 arr_ptr, u64 n, u64 target);\n\n" ++
  "typedef struct { u64 lo; u64 hi; u32 count; u32 flags; } Sh4StatBox;\n\n" ++
  "int main(void) {\n" ++
  "  const char *cnf = \"p cnf 3 8\\n\"\n" ++
  "    \"1 2 3 0\\n1 2 -3 0\\n1 -2 3 0\\n1 -2 -3 0\\n\"\n" ++
  "    \"-1 2 3 0\\n-1 2 -3 0\\n-1 -2 3 0\\n-1 -2 -3 0\\n\";\n" ++
  "  const uint8_t prf_ok[] = {\n" ++
  "    97,18,2,4,0,2,4,0, 100,2,4,0, 97,20,2,0,18,6,8,0, 100,6,8,18,0,\n" ++
  "    97,22,4,0,20,10,12,0, 100,10,12,0, 97,24,0,20,22,14,16,0\n" ++
  "  };\n" ++
  "  const uint8_t prf_bad[] = { 97,18,2,4,0,2,0, 97,20,0,18,0 };\n" ++
  "  size_t ws_sz = 1U << 20;\n" ++
  "  void *ws = calloc(1, ws_sz);\n" ++
  "  u64 ok1 = lrat_check_bytes((u64)(uintptr_t)cnf, strlen(cnf),\n" ++
  "                             (u64)(uintptr_t)prf_ok, sizeof(prf_ok),\n" ++
  "                             (u64)(uintptr_t)ws, ws_sz);\n" ++
  "  memset(ws, 0, ws_sz);\n" ++
  "  u64 ok2 = lrat_check_bytes((u64)(uintptr_t)cnf, strlen(cnf),\n" ++
  "                             (u64)(uintptr_t)prf_bad, sizeof(prf_bad),\n" ++
  "                             (u64)(uintptr_t)ws, ws_sz);\n" ++
  "  free(ws);\n" ++
  "  if (ok1 != 1ULL || ok2 != 0ULL) { fprintf(stderr, \"lrat fail\\n\"); return 11; }\n\n" ++
  "  u64 arr[5] = {10ULL, 25ULL, 42ULL, 99ULL, 1234ULL};\n" ++
  "  Sh4StatBox box = { 0x1234ULL, 0x5678ULL, 8U, 0U };\n" ++
  "  u64 hval = sh4_eval_box((u64)(uintptr_t)&box, (u64)(uintptr_t)arr, 5ULL, 42ULL);\n" ++
  "  u64 mm = sh4_mul128_mix(0x123456789abcdef0ULL, 0xfedcba9876543211ULL);\n" ++
  "  if (box.flags != 1U || hval == 0ULL || mm == 0ULL) {\n" ++
  "    fprintf(stderr, \"c0 fail: flags=%u mm=%llu\\n\", box.flags, (unsigned long long)mm);\n" ++
  "    return 12;\n" ++
  "  }\n" ++
  "  printf(\"EXEC_OK lrat=%llu/%llu c0_flags=%u mm=%llx\\n\",\n" ++
  "         (unsigned long long)ok1, (unsigned long long)ok2, box.flags,\n" ++
  "         (unsigned long long)mm);\n" ++
  "  return 0;\n" ++
  "}\n"

/-- Execute `kissat_push_heap`, `kissat_pop_heap`, `kissat_assign_at_level`, and
`kissat_backtrack_after_conflict` from `kissat_heap_backtrack.o` (emitted by `leanqbe_selfhost_cli`)
against the exact 1,152-byte `FullHdr` solver struct layout. -/
private def kissatHeapSmokeC : String :=
  "#include <stddef.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <stdio.h>\n" ++
  "#include <stdlib.h>\n\n" ++
  "typedef uint64_t u64;\n" ++
  "typedef uint32_t u32;\n" ++
  "typedef int8_t i8;\n" ++
  "#define FL_ACTIVE 1u\n\n" ++
  "typedef struct { u64 mv, nc, cur, val; } KissatDimacs;\n" ++
  "typedef struct {\n" ++
  "  KissatDimacs d;\n" ++
  "  u64 arena_cap, wcap, arena_len, wlen;\n" ++
  "  u64 values, mark, level, reason, trail;\n" ++
  "  u64 watch_vec, arena, watch_stk, delayed, tmp_lits;\n" ++
  "  u64 trail_end, propagated, cur_level, fuel, confl_ref;\n" ++
  "  u64 tmp_cnt, tmp_len, heap, pos, score;\n" ++
  "  u64 phases, min_stk, min_clr, heap_len, scinc;\n" ++
  "  u64 min_depth, min_clr_len, min_clr_full, rel_period, rel_limit;\n" ++
  "  u64 rel_wait, rel_u, rel_v, rel_trigger, conflicts;\n" ++
  "  u64 learned_lits, min_removed, trail_pos, q_prev, q_next;\n" ++
  "  u64 q_stamp, phases_target, phases_best, wsort, shrink_stk;\n" ++
  "  u64 red_refs, glue_used, red_cap, delayed_cap, delayed_len;\n" ++
  "  u64 wusable, arena_garbage, first_reducible, num_irred, num_redundant;\n" ++
  "  u64 num_binary, unflushed, probing, confl_type, confl_lit0;\n" ++
  "  u64 confl_lit1, stable, switched, mode_count, mode_confl_lim;\n" ++
  "  u64 mode_tick_lim, mode_saved_ticks, search_ticks, q_first, q_last;\n" ++
  "  u64 q_search_idx, q_search_stamp, q_cur_stamp, target_assigned, best_assigned;\n" ++
  "  u64 rephase_limit, rephased, reduce_limit, reductions, tier1;\n" ++
  "  u64 tier2, restarts, restart_limit, ema_fast_biased, ema_fast_exp;\n" ++
  "  u64 ema_slow_biased, ema_slow_exp, oom;\n" ++
  "  u64 max_vars, cur_vars, bva_cap, unassigned;\n" ++
  "  u64 flags, lit_mark, repr, sim_sig;\n" ++
  "  u64 frame_trail, frame_dec, work_stk1, work_stk2;\n" ++
  "  u64 tarjan_mark, tarjan_reach, walk_vals, walk_best;\n" ++
  "  u64 extend_stk, extend_cap, extend_len;\n" ++
  "  u64 scratch_buf, scratch_cap, last_learned;\n" ++
  "  u64 rng_state, chrono_levels, otfs_cnt, eager_sub_cnt;\n" ++
  "  u64 probe_limit, probings, elim_limit, eliminations;\n" ++
  "  u64 elim_bound, dense_mode, inconsistent, iterating;\n" ++
  "  u64 hbr_cnt, trans_cnt, viv_cnt, subst_cnt;\n" ++
  "  u64 cong_cnt, sweep_cnt, bve_cnt, bce_cnt;\n" ++
  "  u64 bva_cnt, walk_cnt_stat, fwd_sub_cnt, fwd_str_cnt;\n" ++
  "  u64 ant_sz, res_sz;\n" ++
  "} FullHdr;\n" ++
  "_Static_assert(sizeof(FullHdr) == 1152, \"FullHdr must be 1152 bytes\");\n\n" ++
  "extern void kissat_push_heap(FullHdr *h, u32 v);\n" ++
  "extern u64 kissat_pop_heap(FullHdr *h);\n" ++
  "extern void kissat_assign_at_level(FullHdr *h, u32 lit, u32 rsn, u32 alvl);\n" ++
  "extern void kissat_backtrack_after_conflict(FullHdr *h, u64 target_lvl);\n\n" ++
  "int main(void) {\n" ++
  "  FullHdr h;\n" ++
  "  __builtin_memset(&h, 0, sizeof(h));\n" ++
  "  enum { N = 8 };\n" ++
  "  i8 vals[2 * N] = {0}, ph[N] = {0}, pt[N] = {0}, pb[N] = {0};\n" ++
  "  u32 fl[N], lvl[N] = {0}, rsn[N], trl[N] = {0}, tpos[N] = {0}, ftrl[N] = {0};\n" ++
  "  u32 qp[N], qn[N], qs[N] = {0}, hp[N] = {0}, pos[N];\n" ++
  "  u64 sc[N] = {10, 90, 40, 70, 20, 5, 1, 1};\n" ++
  "  for (int i = 0; i < N; ++i) {\n" ++
  "    fl[i] = FL_ACTIVE; rsn[i] = 0xFFFFFFFFu; pos[i] = 0xFFFFFFFFu;\n" ++
  "    qp[i] = 0xFFFFFFFFu; qn[i] = 0xFFFFFFFFu;\n" ++
  "  }\n" ++
  "  h.max_vars = N; h.cur_vars = 6; h.unassigned = 6; h.stable = 1;\n" ++
  "  h.values = (u64)(uintptr_t)vals; h.phases = (u64)(uintptr_t)ph;\n" ++
  "  h.phases_target = (u64)(uintptr_t)pt; h.phases_best = (u64)(uintptr_t)pb;\n" ++
  "  h.flags = (u64)(uintptr_t)fl; h.level = (u64)(uintptr_t)lvl;\n" ++
  "  h.reason = (u64)(uintptr_t)rsn; h.trail = (u64)(uintptr_t)trl;\n" ++
  "  h.trail_pos = (u64)(uintptr_t)tpos; h.frame_trail = (u64)(uintptr_t)ftrl;\n" ++
  "  h.q_prev = (u64)(uintptr_t)qp; h.q_next = (u64)(uintptr_t)qn;\n" ++
  "  h.q_stamp = (u64)(uintptr_t)qs; h.heap = (u64)(uintptr_t)hp;\n" ++
  "  h.pos = (u64)(uintptr_t)pos; h.score = (u64)(uintptr_t)sc;\n" ++
  "  for (u32 v = 0; v < 5; ++v) kissat_push_heap(&h, v);\n" ++
  "  u64 top1 = kissat_pop_heap(&h);\n" ++
  "  u64 top2 = kissat_pop_heap(&h);\n" ++
  "  h.cur_level = 1; ftrl[1] = 0;\n" ++
  "  kissat_assign_at_level(&h, 2u, 0xFFFFFFFFu, 1u);\n" ++
  "  h.cur_level = 2; ftrl[2] = 1;\n" ++
  "  kissat_assign_at_level(&h, 4u, 0xFFFFFFFFu, 2u);\n" ++
  "  h.cur_level = 3; ftrl[3] = 2;\n" ++
  "  kissat_assign_at_level(&h, 7u, 0xFFFFFFFFu, 3u);\n" ++
  "  kissat_backtrack_after_conflict(&h, 1ULL);\n" ++
  "  if (top1 != 1ULL || top2 != 3ULL || h.cur_level != 1ULL || h.trail_end != 1ULL ||\n" ++
  "      vals[2] != 1 || vals[4] != 0 || vals[7] != 0) {\n" ++
  "    fprintf(stderr, \"kissat fail: top=%llu/%llu lvl=%llu tend=%llu\\n\",\n" ++
  "            (unsigned long long)top1, (unsigned long long)top2,\n" ++
  "            (unsigned long long)h.cur_level, (unsigned long long)h.trail_end);\n" ++
  "    return 13;\n" ++
  "  }\n" ++
  "  printf(\"KISSAT_OK top=%llu,%llu lvl=%llu trail=%llu\\n\",\n" ++
  "         (unsigned long long)top1, (unsigned long long)top2,\n" ++
  "         (unsigned long long)h.cur_level, (unsigned long long)h.trail_end);\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show CoreM Unit from do
  let env ← getEnv
  let cc ← pickHostCC
  let appBinDir := (← IO.appPath).parent.getD ⟨"."⟩
  let leanCmd := if ← (appBinDir / "lean").pathExists then (appBinDir / "lean").toString else "lean"
  let leancCmd :=
    if ← (appBinDir / "leanc").pathExists then (appBinDir / "leanc").toString else "leanc"

  -- 2a. Extract full cross-module IR closure for `leanqbe_selfhost_cli` + real LCNF test fixtures
  let tExt0 ← IO.monoMsNow
  let selfLcMod ← readLcModuleIRCore "leanqbe_selfhost_cli" [``leanqbeSelfHostCliMain]
  let dimacsLcMod ← readLcModuleIRCore "dimacs_parse" [``Examples.Dimacs.parseDimacs]
  let constsCnt := (selfLcMod.decls.filter fun d => d.params.isEmpty && !d.retTy.isScalar).length
  let rawLits := collectModuleLits selfLcMod.decls
  let strCnt := (dedupStrFast rawLits.1).length
  let bigCnt := (dedupNatFast rawLits.2).length
  let totGlobals := constsCnt + strCnt + bigCnt
  if selfLcMod.decls.length < 15000 || totGlobals <= rtGlobalSlots then
    throwError
      "unexpected selfhost closure: decls={selfLcMod.decls.length} globals={totGlobals}"
  let extMs := (← IO.monoMsNow) - tExt0
  IO.println (s!"[SH-4 extract] leanqbe_selfhost_cli: decls={selfLcMod.decls.length} " ++
    s!"externs={selfLcMod.externs.length} globals={totGlobals} (>{rtGlobalSlots} globals_hi!) " ++
    s!"paps={(papTargetsFast selfLcMod).length} maxAp={maxApFast selfLcMod} ({extMs}ms)")

  let repoMods := collectRepoImportClosure env
    [ `LeanQbeTest.T.SelfHostWaveB1CompilerKernels
    , `LeanQbe.T.LeanLCNF.LcnfC0Io
    , `LeanQbe.T.Amd64.AsmV2.ElfLower ]

  IO.FS.withTempDir fun dir => do
    let objDir := dir / "obj"
    let fixDir := dir / "fixtures"
    IO.FS.createDirAll objDir
    IO.FS.createDirAll fixDir

    let selfLcBin := fixDir / "selfhost_cli.lcbin"
    let demoLcBin := fixDir / "lcnf_demo.lcbin"
    let dimacsLcBin := fixDir / "dimacs_parse.lcbin"
    let extC0File := fixDir / "sh4_ext_kernel.c"
    let fltC0File := fixDir / "sh4_float_const.c"
    IO.FS.writeBinFile selfLcBin (encodeLcModule selfLcMod)
    IO.FS.writeBinFile demoLcBin (encodeLcModule Demo.lcnfProgram)
    IO.FS.writeBinFile dimacsLcBin (encodeLcModule dimacsLcMod)
    IO.FS.writeFile extC0File sh4ExternalC0KernelSrc
    IO.FS.writeFile fltC0File sh4FloatC0Src

    -- 2b. Build Stage-0 emitter & `leanc -O3` reference compiler CLI
    let depObjs ← ensureRepoIrObjects leancCmd objDir repoMods
    let stage0Bin ← buildLeancExe leanCmd leancCmd dir objDir depObjs
      "stage0_emit_selfhost" renderStage0EmitterSrc
    let leancCliBin ← buildLeancExe leanCmd leancCmd dir objDir depObjs
      "leanqbe_selfhost_leanc" renderLeanRefCliMain

    -- 2c. Run Stage-0 LeanQbe compiler pipeline -> ELF64 `.o` shards + `rt_c0_selfhost_x64.o`
    let tS0 ← IO.monoMsNow
    let manifestPath := objDir / "selfhost_objs.txt"
    discard <| runCmdChecked stage0Bin.toString
      #[selfLcBin.toString, objDir.toString, manifestPath.toString]
      #[("LEAN_NUM_THREADS", some "4")]
    let s0Ms := (← IO.monoMsNow) - tS0
    let rtObjPath := objDir / "rt_c0_selfhost_x64.o"

    -- Audit `rt_c0_selfhost_x64.o`: 152 pure-C0 functions, ONLY `lcnf_panic` + `lcnf_host_*` undef!
    let nmDef ← runCmdChecked "nm" #["-g", "--defined-only", rtObjPath.toString]
    let defCnt := (nmDef.splitOn "\n").filter (fun s => !s.trimAscii.isEmpty) |>.length
    if defCnt != 152 then
      throwError "expected 152 exported functions in rt_c0_selfhost_x64.o, got {defCnt}"
    let nmUndef ← runCmdChecked "nm" #["-u", rtObjPath.toString]
    for ln in nmUndef.splitOn "\n" do
      let ps := (ln.splitOn " ").filter (!·.isEmpty)
      if let some u := ps.getLast? then
        if u != "lcnf_panic" && !u.startsWith "lcnf_host_" then
          throwError "unexpected undefined symbol `{u}` in rt_c0_selfhost_x64.o"

    let manifestLines := (← IO.FS.readFile manifestPath).splitOn "\n"
      |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty)
    let hdrInfo := manifestLines.headD ""
    let shardPaths := manifestLines.drop 1
    if shardPaths.isEmpty then
      throwError "Stage-0 produced 0 ELF64 object shards"

    -- Link standalone `leanqbe_selfhost_cli` (`0` `libleanshared`, `0` `libgmp`, `0` `libm`!)
    let rootStr := (``leanqbeSelfHostCliMain).toString
    let mainSym := mangleLc rootStr
    let borrowsArgs : Bool :=
      match selfLcMod.decls.find? (fun d => d.name == rootStr) with
      | some d => (d.params.head?.map LcParam.borrow).getD false
      | none => false
    let borrowFlag := match borrowsArgs with | true => "1" | false => "0"
    let shimObj := objDir / "selfhost_io_shim.o"
    let selfHostBin := dir / "leanqbe_selfhost_cli"
    discard <| runCmdChecked cc #[
      "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror",
      "-DLCNF_C0RT", s!"-DLCNF_MAIN_SYM={mainSym}",
      s!"-DLCNF_MAIN_BORROWS_ARGS={borrowFlag}", "-Itest/lcnf",
      "-c", "test/lcnf/lcnf_io_shim.c", "-o", shimObj.toString
    ]
    discard <| runCmdChecked cc
      (#["-O3", "-no-pie", "-Wl,-z,noexecstack"] ++ shardPaths.toArray ++
       #[rtObjPath.toString, shimObj.toString, "-o", selfHostBin.toString])

    let lddOut ← runCmdChecked "ldd" #[selfHostBin.toString]
    for banned in ["leanshared", "libgmp", "libm.so"] do
      if (lddOut.splitOn banned).length > 1 then
        throwError "leanqbe_selfhost_cli unexpectedly linked {banned}:\n{lddOut}"
    let binBytes := (← selfHostBin.metadata).byteSize
    let binTextB ← textSectionBytes selfHostBin
    let rtTextB ← textSectionBytes rtObjPath
    IO.println (s!"[SH-4 elf64] leanqbe_selfhost_cli: elf={binBytes}B .text={binTextB}B " ++
      s!"(rt_c0_selfhost.text={rtTextB}B, 152 pure-C0 fns, {hdrInfo}, " ++
      s!"shards={shardPaths.length}, stage0={s0Ms}ms, 0 libleanshared/libgmp/libm)")

    -- 2d. Live bit-exact differential parity matrix: `leanqbe_selfhost_cli` vs `leanc -O3`
    discard <| assertSelfHostParity dir "list" selfHostBin leancCliBin #["--list"] 0
    discard <| assertSelfHostParity dir "err_unknown" selfHostBin leancCliBin #["no_such_prog"] 2
    discard <| assertSelfHostParity dir "err_flag" selfHostBin leancCliBin #["--bad-flag"] 2

    -- Real T-IR (`bignum_mul4x4`, `uf`, `chacha20` SIMD) across ELF64 `.o`, AT&T `.s`, C99, QBE IL
    discard <| assertSelfHostParity dir "mul4x4_o3_obj" selfHostBin leancCliBin
      #["-O3", "--emit=obj", "bignum_mul4x4"] 0 (some "o")
    discard <| assertSelfHostParity dir "mul4x4_o3_asm" selfHostBin leancCliBin
      #["-O3", "--emit=asm", "bignum_mul4x4"] 0 (some "s")
    discard <| assertSelfHostParity dir "mul4x4_c99" selfHostBin leancCliBin
      #["--emit=c99", "--sym-prefix=sh4_", "bignum_mul4x4"] 0 (some "c") true
    discard <| assertSelfHostParity dir "mul4x4_il" selfHostBin leancCliBin
      #["--il", "bignum_mul4x4"] 0
    discard <| assertSelfHostParity dir "uf_o3_obj" selfHostBin leancCliBin
      #["-O3", "--emit=obj", "uf"] 0 (some "o")
    discard <| assertSelfHostParity dir "uf_o3_asm" selfHostBin leancCliBin
      #["-O3", "--emit=asm", "uf"] 0 (some "s")
    discard <| assertSelfHostParity dir "add25519_o3_obj" selfHostBin leancCliBin
      #["-O3", "--emit=obj", "bignum_add25519"] 0 (some "o")
    discard <| assertSelfHostParity dir "chacha20_noalign_asm" selfHostBin leancCliBin
      #["-O2", "--no-loop-align", "--emit=asm", "chacha20"] 0 (some "s")

    -- Real Verified LRAT Checkers (`lrat_bytes` 7 fns, `lrat_trim` 5 fns)
    let some lratBytesObj ← assertSelfHostParity dir "lrat_bytes_o3_obj" selfHostBin leancCliBin
      #["-O3", "--emit=obj", "lrat_bytes"] 0 (some "o")
      | throwError "missing lrat_bytes.o"
    discard <| assertSelfHostParity dir "lrat_bytes_o3_asm" selfHostBin leancCliBin
      #["-O3", "--emit=asm", "lrat_bytes"] 0 (some "s")
    discard <| assertSelfHostParity dir "lrat_trim_o3_obj" selfHostBin leancCliBin
      #["-O3", "--emit=obj", "lrat_trim"] 0 (some "o")
    discard <| assertSelfHostParity dir "lrat_trim_o3_asm" selfHostBin leancCliBin
      #["-O3", "--emit=asm", "lrat_trim"] 0 (some "s")

    -- Real Kissat CDCL SAT C0 Subsystems (`kissat_heap_backtrack` 11 fns)
    let some kissatObj ← assertSelfHostParity dir "kissat_hb_o3_obj" selfHostBin leancCliBin
      #["-O3", "--emit=obj", "kissat_heap_backtrack"] 0 (some "o")
      | throwError "missing kissat_hb.o"
    discard <| assertSelfHostParity dir "kissat_hb_o3_asm" selfHostBin leancCliBin
      #["-O3", "--emit=asm", "kissat_heap_backtrack"] 0 (some "s")
    discard <| assertSelfHostParity dir "kissat_hb_c99" selfHostBin leancCliBin
      #["--emit=c99", "kissat_heap_backtrack"] 0 (some "c")

    -- Real External C0 Translation Unit (`--c0`, structs + `C0_RET2` + SoftFloat scientific float)
    let some extC0Obj ← assertSelfHostParity dir "ext_c0_o3_obj" selfHostBin leancCliBin
      #["-O3", "--emit=obj", "--c0", extC0File.toString] 0 (some "o")
      | throwError "missing ext_c0.o"
    discard <| assertSelfHostParity dir "ext_c0_o3_asm" selfHostBin leancCliBin
      #["-O3", "--emit=asm", "--c0", extC0File.toString] 0 (some "s")
    discard <| assertSelfHostParity dir "ext_c0_c99" selfHostBin leancCliBin
      #["--emit=c99", "--c0", extC0File.toString] 0 (some "c")
    discard <| assertSelfHostParity dir "flt_c0_c99" selfHostBin leancCliBin
      #["--emit=c99", "--c0", fltC0File.toString] 0 (some "c")

    -- Real Self-Lowered `LeanLCNF` Programs (`Demo.lcnfProgram` closures + `Dimacs.parseDimacs`)
    discard <| assertSelfHostParity dir "lcnf_demo_o0_obj" selfHostBin leancCliBin
      #["-O0", "--emit=obj", "--lcnf", demoLcBin.toString] 0 (some "o")
    discard <| assertSelfHostParity dir "lcnf_demo_o0_asm" selfHostBin leancCliBin
      #["-O0", "--emit=asm", "--lcnf", demoLcBin.toString] 0 (some "s")
    discard <| assertSelfHostParity dir "lcnf_dimacs_o3_obj" selfHostBin leancCliBin
      #["-O3", "--emit=obj", "--lcnf", dimacsLcBin.toString] 0 (some "o")
    discard <| assertSelfHostParity dir "lcnf_dimacs_o3_asm" selfHostBin leancCliBin
      #["-O3", "--emit=asm", "--lcnf", dimacsLcBin.toString] 0 (some "s")

    IO.println
      ("[SH-4 parity] 26/26 CLI invocations BIT-EXACT (ELF64 .o + AT&T .s + C99 .c/.h + QBE IL) " ++
       "across T-IR/SIMD, LRAT, Kissat, C0+SoftFloat, and LeanLCNF + 0 leaks PASS")

    -- 2e. Link and natively execute the ELF64 `.o` objects emitted by `leanqbe_selfhost_cli`!
    let execC1 := dir / "exec_lrat_c0.c"
    let execBin1 := dir / "exec_lrat_c0"
    IO.FS.writeFile execC1 emittedObjectsExecHarnessC
    discard <| runCmdChecked cc #[
      "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
      execC1.toString, lratBytesObj.toString, extC0Obj.toString, "-o", execBin1.toString
    ]
    let out1 ← runCmdChecked execBin1.toString #[]
    let execC2 := dir / "exec_kissat.c"
    let execBin2 := dir / "exec_kissat"
    IO.FS.writeFile execC2 kissatHeapSmokeC
    discard <| runCmdChecked cc #[
      "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-I.",
      execC2.toString, kissatObj.toString, "-o", execBin2.toString
    ]
    let out2 ← runCmdChecked execBin2.toString #[]
    IO.println (s!"[SH-4 exec] live native execution of selfhost-emitted ELF64 .o: " ++
      s!"{out1.trimAscii} | {out2.trimAscii}")

    -- 2f. 5-round interleaved wall-time ratio comparison (`leanqbe_selfhost_cli` vs `leanc -O3`)
    let mut qbeTotMs : Nat := 0
    let mut leancTotMs : Nat := 0
    for r in [0:5] do
      let stFile := dir / s!"bench_stats_{r}.txt"
      let qEnv := #[("LCNF_IO_LEAKCHECK", some "1"), ("LCNF_IO_STATS_FILE", some stFile.toString)]
      if r % 2 == 0 then
        let tq0 ← IO.monoMsNow
        let qOut ← runCmdChecked selfHostBin.toString #["--bench", "4"] qEnv
        qbeTotMs := qbeTotMs + ((← IO.monoMsNow) - tq0)
        let tl0 ← IO.monoMsNow
        let lOut ← runCmdChecked leancCliBin.toString #["--bench", "4"]
        leancTotMs := leancTotMs + ((← IO.monoMsNow) - tl0)
        if qOut != lOut then
          throwError "bench round {r} digest mismatch:\n{qOut}\nvs\n{lOut}"
      else
        let tl0 ← IO.monoMsNow
        let lOut ← runCmdChecked leancCliBin.toString #["--bench", "4"]
        leancTotMs := leancTotMs + ((← IO.monoMsNow) - tl0)
        let tq0 ← IO.monoMsNow
        let qOut ← runCmdChecked selfHostBin.toString #["--bench", "4"] qEnv
        qbeTotMs := qbeTotMs + ((← IO.monoMsNow) - tq0)
        if qOut != lOut then
          throwError "bench round {r} digest mismatch:\n{qOut}\nvs\n{lOut}"
      let stTxt ← IO.FS.readFile stFile
      if !(stTxt.splitOn "\n" |>.any (fun l => l.trimAscii.toString == "LEAKCHECK ok")) then
        throwError "bench round {r} leakcheck failed:\n{stTxt}"
    let denom := Nat.max 1 leancTotMs
    let ratioX1000 := (qbeTotMs * 1000) / denom
    IO.println
      (s!"[SH-4 bench] 5x4 interleaved rounds (LRAT+Kissat+Bignum+UF -O2/-O3 -> ELF64+ATT): " ++
       s!"selfhost={qbeTotMs}ms vs leanc-O3={leancTotMs}ms " ++
       s!"(ratio={ratioX1000 / 1000}.{ratioX1000 % 1000}x, 0 leaks) PASS")

end

end LeanQbeTest.T.SelfHostWaveB1CompilerTest
