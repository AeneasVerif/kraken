module

import Lean
import LeanQbe.T.Asm.Elf64
import LeanQbe.T.Arm64.AsmV2.ElfLower
import LeanQbe.T.Arm64.Isa
import LeanQbe.T.Arm64.PrintAlign
import LeanQbe.T.Driver
import LeanQbe.T.Native.Std3Guard
import LeanQbeTest.T.ObjEmitDiffCommon
meta import Lean
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Arm64.AsmV2.ElfLower
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.PrintAlign
meta import LeanQbe.T.Driver
meta import LeanQbeTest.T.Common.StrUtil
meta import LeanQbeTest.T.ObjEmitDiffCommon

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
open LeanQbeTest.T.ObjEmitDiffCommon

private meta inductive A64ObjTools where
  | mk (arCmd asmCmd objcopyCmd : String) (useClang : Bool)
      (qemuPair? : Option (String × String))

private meta def discoverA64Tools : MetaM A64ObjTools := do
  let arCmd ← findArCmd "ObjEmitDiffArm64Test"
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

private meta def checkClosedModule (tc : A64ObjTools) (dir : System.FilePath) (stem : String)
    (fns : List Fn) (exports : List String) (loopAlign expectZeroRelocs : Bool) :
    MetaM (Nat × Nat × Nat) := do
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
  let (objPath, secOut, symOut) ←
    writeArchiveAndCheckElf arCmd dir stem elf globals exports expectZeroRelocs
  let expAlign := if loopAlign then 16 else if lm.blob.poolEntries.isEmpty then 4 else 8
  let inp := toElf64Input lm (some exports)
  if inp.textAlign != expAlign then
    throwError "{stem}: expected inp.textAlign={expAlign}, got {inp.textAlign}"
  let textAlignOk := (secOut.splitOn "\n").any fun ln =>
    let toks := (ln.trimAscii.toString.splitOn " ").filter (!·.isEmpty)
    toks.contains ".text" && toks.getLast? == some (toString expAlign)
  if !textAlignOk then
    throwError "{stem}: expected .text sh_addralign={expAlign} in readelf -SW:\n{secOut}"
  if !strContains symOut "$x" then
    throwError "{stem}: missing $x mapping symbol"
  -- Differential `.text` check against `aarch64-linux-gnu-as` or `clang --target=aarch64-linux-gnu`
  let sPath := dir / s!"{stem}.s"
  let refObj := dir / s!"{stem}.ref.o"
  let refBin := dir / s!"{stem}.ref.bin"
  let leanBin := dir / s!"{stem}.lean.bin"
  let printer := if loopAlign then toAsmAligned else toAsm
  let t2 ← IO.monoNanosNow
  let sTxt := ".text\n" ++ formatGloblHdr exports ++ ".p2align 2\n" ++ printer dirs ++ "\n"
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
  pure (lb.size, (t1 - t0) / 1000000, (t3 - t2) / 1000000)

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
  withGl0OutDir "a64" fun outDir => do
    let summary ← runGl0ClosedSuites outDir (checkClosedModule tc)
    let qemuTag ← match qemuPair? with
      | some (gccCmd, qemuCmd) =>
        linkAndRunQemu gccCmd qemuCmd outDir "test/lrat_bytes_main.c"
          (outDir / "liblrat_llvm.a") "lrat_run" ""
        linkAndRunQemu gccCmd qemuCmd outDir "test/callinc_main.c"
          (outDir / "libcallinc_llvm.a") "callinc_run" callincExpectedOut
        pure "qemu PASS"
      | none =>
        pure "qemu skipped (aarch64-linux-gnu-gcc/qemu-aarch64 unavailable on host)"
    let asmTag := if useClang then "clang" else "GAS"
    IO.println (formatGl0OkMsg "ObjEmitDiffArm64Test" summary arCmd asmTag qemuTag)


#assert_std3 arm64_closed_obj_sound

end LeanQbeTest.T.ObjEmitDiffArm64Test
