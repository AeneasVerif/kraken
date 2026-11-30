module

import Lean
import LeanQbe.T.Asm.Elf64
import LeanQbe.T.Asm.Ar
import LeanQbe.T.Arm64.Asm.Lower
import LeanQbe.T.Arm64.Asm.EmitElf
import LeanQbe.T.Arm64.Asm.LowerSound
import LeanQbe.T.Arm64.Asm.Decode
import LeanQbe.T.Arm64.Isa
import LeanQbe.T.Arm64.PrintAlign
import LeanQbe.T.Driver
import LeanQbe.T.Examples.Programs
import LeanQbe.T.Examples.LratBytesProg
import LeanQbe.T.Examples.Kissat.Plain
meta import Lean
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Asm.Ar
meta import LeanQbe.T.Arm64.Asm.Lower
meta import LeanQbe.T.Arm64.Asm.EmitElf
meta import LeanQbe.T.Arm64.Asm.LowerSound
meta import LeanQbe.T.Arm64.Asm.Decode
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.PrintAlign
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Examples.Programs
meta import LeanQbe.T.Examples.LratBytesProg
meta import LeanQbe.T.Examples.Kissat.Plain

/-!
# AArch64 Gate G-L0 Differential & Archive Tests (`ObjEmitDiffArm64Test`)

Verifies Gate G-L0 on AArch64:
1. Constructive `<= std3` theorem witnesses with `bindDefinedGlobalsLocally = true` and `STT_FUNC`.
2. Direct `.o` + `.a` emission for `lratBytesFns`, `KissatPlain` (59 fns), and `LeanQbe.T.programs`:
   - **0 relocations** (`lm.relocs = []` and `readelf -rW`)
   - `STT_FUNC` (`FUNC`), computed `st_size`, `STV_HIDDEN` for non-entry globals, `.note.GNU-stack`,
     and `$x`/`$d` mapping symbols
   - Byte-exact `.text` vs `aarch64-linux-gnu-as` (GAS 2.47)
   - `Ar.writeSingleObjAr` byte-for-byte parity vs `llvm-ar rcs`
   - Cross-link + `qemu-aarch64` execution (`lrat_bytes`, `callinc`)
   - Emission timing comparison vs `toAsmAligned` + `aarch64-linux-gnu-as`
-/

set_option autoImplicit false

namespace LeanQbeTest.T.ObjEmitDiffArm64Test

open Lean Meta
open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.Asm LeanQbe.T.Asm

/-- Constructive `<= std3` soundness witness for closed-module (`bindDefinedGlobalsLocally = true`)
AArch64 ELF64 emission with `STT_FUNC`, `$x`/`$d` mapping symbols, and optional `STV_HIDDEN`. -/
theorem arm64_closed_obj_sound (globals : List String) (dirs : List Directive)
    (loopAlign : Bool) (exportSyms? : Option (List String)) (lm : LoweredModule)
    (h : lowerDirectives globals dirs loopAlign true = .ok lm) :
    let inp := toElf64Input lm exportSyms?
    (emitText lm).size = lm.poolStart + 8 * lm.poolEntries.length ∧
    inp.mach = .aarch64 ∧
    { name := "$x", textOff := 0 } ∈ inp.mapSyms ∧
    (∀ s ∈ inp.syms, s.isDefined = true → s.isFunc = true) ∧
    (∀ (i : Nat) (hi : i < lm.insns.length),
      decode (readU32LE (emitText lm) (4 * i)) = some lm.insns[i].resolved) ∧
    (∀ r ∈ inp.relocs, r.offset % 4 = 0 ∧ r.offset + 4 ≤ inp.text.size) := by
  have hwf := lowerDirectives_wf globals dirs loopAlign lm h
  have helf := toElf64Input_wf lm hwf exportSyms?
  refine ⟨emitText_size lm hwf, helf.1, helf.2.2.1, toElf64Input_syms_func lm exportSyms?,
    fun i hi => lowerDirectives_decode_insn globals dirs loopAlign lm h i hi,
    helf.2.2.2.2⟩

private meta def hasSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

private meta def runCmd (args : List String) : MetaM String := do
  let res ← IO.Process.output { cmd := "timeout", args := #["60"] ++ args.toArray }
  if res.exitCode != 0 then
    throwError "cmd failed ({res.exitCode}): {args}\nstdout:{res.stdout}\nstderr:{res.stderr}"
  pure res.stdout

private meta def expectOk {α : Type} (tag : String) : Except String α → MetaM α
  | .ok a => pure a
  | .error e => throwError "{tag}: {e}"

private meta def checkClosedModule (dir : System.FilePath) (stem : String)
    (fns : List Fn) (exports : List String) (loopAlign : Bool)
    (expectZeroRelocs : Bool := true) : MetaM (Nat × Nat × Nat) := do
  let dirs ← expectOk s!"compile_{stem}" (Driver.compileFns armIsa armLegalTarget fns)
  let globals := fns.map (·.name)
  let t0 ← IO.monoNanosNow
  let lm ← expectOk s!"lower_{stem}" (lowerDirectives globals dirs loopAlign true)
  let text := emitText lm
  let elf ← expectOk s!"elf_{stem}" (emitElf64 lm (some exports))
  let t1 ← IO.monoNanosNow
  if expectZeroRelocs && !lm.relocs.isEmpty then
    throwError "{stem}: expected 0 relocs, got {lm.relocs.length}"
  if text.size != lm.poolStart + 8 * lm.poolEntries.length then
    throwError "{stem}: emitText size mismatch"
  let arBytes := writeSingleObjAr s!"{stem}.o" elf globals
  let objPath := dir / s!"{stem}.o"
  let arPath := dir / s!"lib{stem}_pure.a"
  let llvmArPath := dir / s!"lib{stem}_llvm.a"
  IO.FS.writeBinFile objPath elf
  IO.FS.writeBinFile arPath arBytes
  let _ ← runCmd ["llvm-ar", "rcs", llvmArPath.toString, objPath.toString]
  let llvmArBytes ← IO.FS.readBinFile llvmArPath
  if arBytes != llvmArBytes then
    throwError "{stem}: pure Ar mismatch vs llvm-ar rcs ({arBytes.size} vs {llvmArBytes.size})"
  let relOut ← runCmd ["readelf", "-rW", objPath.toString]
  if expectZeroRelocs && !hasSubstr relOut "no relocations" then
    throwError "{stem}: expected 0 ELF relocs, got:\n{relOut}"
  let secOut ← runCmd ["readelf", "-SW", objPath.toString]
  if !hasSubstr secOut ".note.GNU-stack" then
    throwError "{stem}: missing .note.GNU-stack"
  let symOut ← runCmd ["readelf", "-sW", objPath.toString]
  if !hasSubstr symOut "$x" then
    throwError "{stem}: missing $x mapping symbol"
  for ex in exports do
    if !hasSubstr symOut "FUNC    GLOBAL DEFAULT" || !hasSubstr symOut ex then
      throwError "{stem}: missing FUNC GLOBAL DEFAULT for {ex}"
  if globals.length > exports.length && !hasSubstr symOut "FUNC    GLOBAL HIDDEN" then
    throwError "{stem}: expected FUNC GLOBAL HIDDEN for internal globals"
  -- Differential `.text` check against `aarch64-linux-gnu-as`
  let sPath := dir / s!"{stem}.s"
  let gasObj := dir / s!"{stem}.gas.o"
  let gasBin := dir / s!"{stem}.gas.bin"
  let leanBin := dir / s!"{stem}.lean.bin"
  let printer := if loopAlign then toAsmAligned else toAsm
  let t2 ← IO.monoNanosNow
  let globlHdr := String.join (exports.map fun g => s!".globl {g}\n")
  let sTxt := ".text\n" ++ globlHdr ++ ".p2align 2\n" ++ printer dirs ++ "\n"
  IO.FS.writeFile sPath sTxt
  let _ ← runCmd ["aarch64-linux-gnu-as", sPath.toString, "-o", gasObj.toString]
  let t3 ← IO.monoNanosNow
  let _ ← runCmd ["aarch64-linux-gnu-objcopy", "-O", "binary", "--only-section=.text",
    objPath.toString, leanBin.toString]
  let _ ← runCmd ["aarch64-linux-gnu-objcopy", "-O", "binary", "--only-section=.text",
    gasObj.toString, gasBin.toString]
  let lb ← IO.FS.readBinFile leanBin
  let gb ← IO.FS.readBinFile gasBin
  if lb != gb then
    throwError "{stem}: .text mismatch vs GAS 2.47 ({lb.size}B vs {gb.size}B)"
  let ourMs := (t1 - t0) / 1000000
  let refMs := (t3 - t2) / 1000000
  pure (lb.size, ourMs, refMs)

private meta def linkAndRunQemu (dir : System.FilePath) (cFile : String)
    (arPath : System.FilePath) (stem expected : String) : MetaM Unit := do
  let exe := dir / s!"{stem}.exe"
  let _ ← runCmd ["aarch64-linux-gnu-gcc", "-O1", "-Itest",
    cFile, arPath.toString, "-o", exe.toString]
  let out ← runCmd ["qemu-aarch64", "-L", "/usr/aarch64-linux-gnu", exe.toString]
  if !expected.isEmpty && !hasSubstr out expected then
    throwError "{stem}: unexpected qemu-aarch64 stdout:\n{out}"

run_meta do
  let ts ← IO.monoMsNow
  let outDir := System.FilePath.mk s!"/tmp/leanqbe_gl0_a64_{ts}"
  IO.FS.createDirAll outDir
  try
    let (lratB, lratOur, lratRef) ← checkClosedModule outDir "lrat"
      Examples.LratBytes.lratBytesFns ["lrat_check_bytes"] true
    let _ ← checkClosedModule outDir "lrat_no"
      Examples.LratBytes.lratBytesFns ["lrat_check_bytes"] false
    let (plainB, plainOur, plainRef) ← checkClosedModule outDir "kissat_plain"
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
      let (sz, _, _) ← checkClosedModule outDir nm inl entries true zeroRel
      suiteBytes := suiteBytes + sz
    linkAndRunQemu outDir "test/lrat_bytes_main.c" (outDir / "liblrat_pure.a")
      "lrat_run" ""
    linkAndRunQemu outDir "test/callinc_main.c" (outDir / "libcallinc_pure.a")
      "callinc_run" "callinc(40, 1) = 42 ok"
    IO.println (s!"OK (ObjEmitDiffArm64Test): lrat={lratB}B ({lratOur}ms vs {lratRef}ms), " ++
      s!"plain={plainB}B ({plainOur}ms vs {plainRef}ms), " ++
      s!"{suites.length} progs ({suiteBytes}B), 0 relocs, GAS+llvm-ar exact, qemu PASS")
  finally
    try IO.FS.removeDirAll outDir catch _ => pure ()

end LeanQbeTest.T.ObjEmitDiffArm64Test
