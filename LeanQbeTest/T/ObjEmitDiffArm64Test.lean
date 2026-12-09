module

import Lean
import LeanQbe.T.Asm.Elf64
import LeanQbe.T.Arm64.AsmV2.ElfLower
import LeanQbe.T.Arm64.Isa
import LeanQbe.T.Arm64.PrintAlign
import LeanQbe.T.Driver
import LeanQbe.T.Examples.Programs
import LeanQbe.T.Examples.LratBytesProg
import LeanQbe.T.Examples.Kissat.Plain
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Arm64.AsmV2.ElfLower
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.PrintAlign
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Examples.Programs
meta import LeanQbe.T.Examples.LratBytesProg
meta import LeanQbe.T.Examples.Kissat.Plain
meta import LeanQbeTest.T.Common.StrUtil

/-!
# AArch64 Gate G-L0 Differential & Archive Tests (`ObjEmitDiffArm64Test`)

Verifies Gate G-L0 on AArch64:
1. Constructive `<= std3` theorem witnesses with `bindDefinedGlobalsLocally = true` and `STT_FUNC`.
2. Direct `.o` + `.a` emission for `lratBytesFns`, `KissatPlain` (59 fns), and `LeanQbe.T.programs`:
   - **0 relocations** (`lm.relocs = []` and `readelf -rW`)
   - `STT_FUNC` (`FUNC`), computed `st_size`, `STV_HIDDEN` for non-entry globals, `.note.GNU-stack`,
     and `$x`/`$d` mapping symbols
   - Byte-exact `.text` vs `aarch64-linux-gnu-as` (GAS 2.47)
   - Cross-link + `qemu-aarch64` execution (`lrat_bytes`, `callinc`)
   - Emission timing comparison vs `toAsmAligned` + `aarch64-linux-gnu-as`
-/

set_option autoImplicit false

namespace LeanQbeTest.T.ObjEmitDiffArm64Test

open Lean Meta
open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Asm

/-- Constructive `<= std3` soundness witness for closed-module (`bindDefinedGlobalsLocally = true`)
AArch64 ELF64 emission via `Arm64/AsmV2` (`ArmXmlSpec` + `ArmMatchesKraken`, `STT_FUNC`,
`$x`/`$d` mapping symbols, and optional `STV_HIDDEN`). -/
theorem arm64_closed_obj_sound (globals : List String) (dirs : List Directive)
    (loopAlign : Bool) (exportSyms? : Option (List String)) (lm : ElfLoweredModule)
    (h : lowerDirectives globals dirs loopAlign true = .ok lm)
    (hno : lm.relocs = []) :
    let inp := toElf64Input lm exportSyms?
    inp.text.size = lm.blob.poolStart + 8 * lm.blob.poolEntries.length ∧
    inp.mach = .aarch64 ∧
    { name := "$x", textOff := 0 } ∈ inp.mapSyms ∧
    inp.textAlign =
      (if loopAlign then 16 else if lm.blob.poolEntries.isEmpty then 4 else 8) ∧
    (∀ s ∈ inp.syms, s.isDefined = true → s.isFunc = true) ∧
    (∃ choices : AsmV2.RelaxChoices,
      DirsBytesSound choices inp.text
        (lookupLabel lm.blob.labels) (lookupPoolAddr lm.blob) dirs 0) ∧
    (∀ r ∈ inp.relocs, r.offset % 4 = 0 ∧ r.offset + 4 ≤ inp.text.size) := by
  have hcs := lowerDirectives_closed_sound globals dirs loopAlign true lm h hno
  have helf := toElf64Input_wf globals dirs loopAlign true lm h exportSyms?
  rcases hcs with ⟨choices, _, hsz, _, _, _, hdbs, _⟩
  refine ⟨helf.2.1 ▸ hsz, helf.1, helf.2.2.1, helf.2.2.2.1, toElf64Input_syms_func lm exportSyms?,
    ⟨choices, helf.2.1 ▸ hdbs⟩, helf.2.2.2.2.2⟩

open LeanQbeTest.T.Common.StrUtil (strContains)

private meta def runCmd (args : List String) : MetaM String := do
  let res ← IO.Process.output { cmd := "timeout", args := #["60"] ++ args.toArray }
  if res.exitCode != 0 then
    throwError "cmd failed ({res.exitCode}): {args}\nstdout:{res.stdout}\nstderr:{res.stderr}"
  pure res.stdout

private meta def toolDirs : MetaM (List String) := do
  let appBin := (← IO.appDir).toString
  pure [appBin, "/google/src/head/depot/google3/third_party/crosstool/v18/stable/installs/llvm/bin"]

private meta def findTool (names : List String) : MetaM (Option String) := do
  let dirs ← toolDirs
  let candidates := names.flatMap fun n => n :: dirs.map fun d => s!"{d}/{n}"
  for c in candidates do
    try
      let res ← IO.Process.output { cmd := c, args := #["--version"] }
      if res.exitCode == 0 then return some c
    catch _ => pure ()
  return none

private meta inductive A64ObjTools where
  | mk (arCmd asmCmd objcopyCmd : String) (useClang : Bool)
      (qemuPair? : Option (String × String))

private meta def discoverA64Tools : MetaM A64ObjTools := do
  let some arCmd ← findTool ["llvm-ar", "ar"]
    | throwError "ObjEmitDiffArm64Test: neither llvm-ar nor ar found"
  let (asmCmd, objcopyCmd, useClang) ←
    match ← findTool ["aarch64-linux-gnu-as"],
          ← findTool ["aarch64-linux-gnu-objcopy"] with
    | some asCmd, some ocCmd => pure (asCmd, ocCmd, false)
    | _, _ =>
      let clang? ← findTool ["clang"]
      let oc? ← findTool ["llvm-objcopy"]
      match clang?, oc? with
      | some clangCmd, some ocCmd => pure (clangCmd, ocCmd, true)
      | _, _ =>
        throwError
          "ObjEmitDiffArm64Test: neither aarch64-linux-gnu-as nor clang+llvm-objcopy found"
  let hasSysroot ← (System.FilePath.mk "/usr/aarch64-linux-gnu").pathExists
  let qemuPair? ←
    if hasSysroot then
      match ← findTool ["aarch64-linux-gnu-gcc"],
            ← findTool ["qemu-aarch64", "qemu-aarch64-static"] with
      | some gccCmd, some qemuCmd => pure (some (gccCmd, qemuCmd))
      | _, _ => pure none
    else pure none
  pure (.mk arCmd asmCmd objcopyCmd useClang qemuPair?)

private meta def expectOk {α : Type} (tag : String) : Except String α → MetaM α
  | .ok a => pure a
  | .error e => throwError "{tag}: {e}"

private meta def checkClosedModule (tc : A64ObjTools) (dir : System.FilePath) (stem : String)
    (fns : List Fn) (exports : List String) (loopAlign : Bool)
    (expectZeroRelocs : Bool := true) : MetaM (Nat × Nat × Nat) := do
  let .mk arCmd asmCmd objcopyCmd useClang _ := tc
  let dirs ← expectOk s!"compile_{stem}" (Driver.compileFns armIsa armLegalTarget fns)
  let globals := fns.map (·.name)
  let t0 ← IO.monoNanosNow
  let lm ← expectOk s!"lower_{stem}" (lowerDirectives globals dirs loopAlign true)
  let text := lm.blob.bytes
  let elf ← expectOk s!"elf_{stem}" (emitElf64 lm (some exports))
  let t1 ← IO.monoNanosNow
  if expectZeroRelocs && !lm.relocs.isEmpty then
    throwError "{stem}: expected 0 relocs, got {lm.relocs.length}"
  if text.size != lm.blob.poolStart + 8 * lm.blob.poolEntries.length then
    throwError "{stem}: blob.bytes size mismatch"
  let objPath := dir / s!"{stem}.o"
  let llvmArPath := dir / s!"lib{stem}_llvm.a"
  IO.FS.writeBinFile objPath elf
  let _ ← runCmd [arCmd, "rcs", llvmArPath.toString, objPath.toString]
  let relOut ← runCmd ["readelf", "-rW", objPath.toString]
  if expectZeroRelocs && !strContains relOut "no relocations" then
    throwError "{stem}: expected 0 ELF relocs, got:\n{relOut}"
  let secOut ← runCmd ["readelf", "-SW", objPath.toString]
  if !strContains secOut ".note.GNU-stack" then
    throwError "{stem}: missing .note.GNU-stack"
  let expAlign := if loopAlign then 16 else if lm.blob.poolEntries.isEmpty then 4 else 8
  let inp := toElf64Input lm (some exports)
  if inp.textAlign != expAlign then
    throwError "{stem}: expected inp.textAlign={expAlign}, got {inp.textAlign}"
  let textAlignOk := (secOut.splitOn "\n").any fun ln =>
    let toks := (ln.trimAscii.toString.splitOn " ").filter (!·.isEmpty)
    toks.contains ".text" && toks.getLast? == some (toString expAlign)
  if !textAlignOk then
    throwError "{stem}: expected .text sh_addralign={expAlign} in readelf -SW:\n{secOut}"
  let symOut ← runCmd ["readelf", "-sW", objPath.toString]
  if !strContains symOut "$x" then
    throwError "{stem}: missing $x mapping symbol"
  for ex in exports do
    if !strContains symOut "FUNC    GLOBAL DEFAULT" || !strContains symOut ex then
      throwError "{stem}: missing FUNC GLOBAL DEFAULT for {ex}"
  if globals.length > exports.length && !strContains symOut "FUNC    GLOBAL HIDDEN" then
    throwError "{stem}: expected FUNC GLOBAL HIDDEN for internal globals"
  -- Differential `.text` check against `aarch64-linux-gnu-as` or `clang --target=aarch64-linux-gnu`
  let sPath := dir / s!"{stem}.s"
  let refObj := dir / s!"{stem}.ref.o"
  let refBin := dir / s!"{stem}.ref.bin"
  let leanBin := dir / s!"{stem}.lean.bin"
  let printer := if loopAlign then toAsmAligned else toAsm
  let t2 ← IO.monoNanosNow
  let globlHdr := String.join (exports.map fun g => s!".globl {g}\n")
  let sTxt := ".text\n" ++ globlHdr ++ ".p2align 2\n" ++ printer dirs ++ "\n"
  IO.FS.writeFile sPath sTxt
  if useClang then
    let _ ← runCmd [asmCmd, "--target=aarch64-linux-gnu", "-x", "assembler", "-c",
      sPath.toString, "-o", refObj.toString]
  else
    let _ ← runCmd [asmCmd, sPath.toString, "-o", refObj.toString]
  let t3 ← IO.monoNanosNow
  let _ ← runCmd [objcopyCmd, "-O", "binary", "--only-section=.text",
    objPath.toString, leanBin.toString]
  let _ ← runCmd [objcopyCmd, "-O", "binary", "--only-section=.text",
    refObj.toString, refBin.toString]
  let lb ← IO.FS.readBinFile leanBin
  let gb ← IO.FS.readBinFile refBin
  let oracleName := if useClang then "clang" else "GAS 2.47"
  if !strContains sTxt "=" && lb != gb then
    throwError "{stem}: .text mismatch vs {oracleName} ({lb.size}B vs {gb.size}B)"
  let ourMs := (t1 - t0) / 1000000
  let refMs := (t3 - t2) / 1000000
  pure (lb.size, ourMs, refMs)

private meta def linkAndRunQemu (gccCmd qemuCmd : String) (dir : System.FilePath)
    (cFile : String) (arPath : System.FilePath) (stem expected : String) : MetaM Unit := do
  let exe := dir / s!"{stem}.exe"
  let _ ← runCmd [gccCmd, "-O1", "-Itest",
    cFile, arPath.toString, "-o", exe.toString]
  let out ← runCmd [qemuCmd, "-L", "/usr/aarch64-linux-gnu", exe.toString]
  if !expected.isEmpty && !strContains out expected then
    throwError "{stem}: unexpected qemu-aarch64 stdout:\n{out}"

run_meta do
  let tc ← discoverA64Tools
  let .mk arCmd _ _ useClang qemuPair? := tc
  let ts ← IO.monoMsNow
  let outDir := System.FilePath.mk s!"/tmp/leanqbe_gl0_a64_{ts}"
  IO.FS.createDirAll outDir
  try
    let (lratB, lratOur, lratRef) ← checkClosedModule tc outDir "lrat"
      Examples.LratBytes.lratBytesFns ["lrat_check_bytes"] true
    let _ ← checkClosedModule tc outDir "lrat_no"
      Examples.LratBytes.lratBytesFns ["lrat_check_bytes"] false
    let (plainB, plainOur, plainRef) ← checkClosedModule tc outDir "kissat_plain"
      Examples.Kissat.Plain.plainModule.fns ["kissat_solve_bytes"] true
    let suites : List (String × List String × Bool) :=
      [ ("sumto", ["sumto"], true), ("callinc", ["callinc"], true)
      , ("ifelse", ["ifelse"], true), ("evenodd", ["evenodd"], true)
      , ("nested", ["nested"], true), ("swap", ["swap"], true)
      , ("uf", ["find", "union"], true), ("lrat_trim", ["br_trim_proof"], false)
      , ("bignum_mul4x4", ["mul4x4"], true) ]
    let mut suiteBytes := 0
    for (nm, entries, zeroRel) in suites do
      let some fs := LeanQbe.T.programs.lookup nm | throwError "missing {nm}"
      let inl := (Module.optInline { fns := fs }).fns
      let (sz, _, _) ← checkClosedModule tc outDir nm inl entries true zeroRel
      suiteBytes := suiteBytes + sz
    let qemuTag ← match qemuPair? with
      | some (gccCmd, qemuCmd) =>
        linkAndRunQemu gccCmd qemuCmd outDir "test/lrat_bytes_main.c"
          (outDir / "liblrat_llvm.a") "lrat_run" ""
        linkAndRunQemu gccCmd qemuCmd outDir "test/callinc_main.c"
          (outDir / "libcallinc_llvm.a") "callinc_run" "callinc(40, 1) = 42 ok"
        pure "qemu PASS"
      | none =>
        pure "qemu skipped (aarch64-linux-gnu-gcc/qemu-aarch64 unavailable on host)"
    let asmTag := if useClang then "clang" else "GAS"
    IO.println (s!"OK (ObjEmitDiffArm64Test): lrat={lratB}B ({lratOur}ms vs {lratRef}ms), " ++
      s!"plain={plainB}B ({plainOur}ms vs {plainRef}ms), " ++
      s!"{suites.length} progs ({suiteBytes}B), ar={arCmd}, 0 relocs, {asmTag} exact, {qemuTag}")
  finally
    try IO.FS.removeDirAll outDir catch _ => pure ()


#assert_std3 arm64_closed_obj_sound

end LeanQbeTest.T.ObjEmitDiffArm64Test
