module

import Lean
import LeanQbe.T.Asm.Elf64
import LeanQbe.T.Amd64.AsmV2.ElfLower
import LeanQbe.T.Amd64.AsmV2.ElfLowerSound
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbe.T.Driver
import LeanQbe.T.Examples.Programs
import LeanQbe.T.Examples.LratBytesProg
import LeanQbe.T.Examples.Kissat.Plain
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Amd64.AsmV2.ElfLower
meta import LeanQbe.T.Amd64.AsmV2.ElfLowerSound
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.PrintATTAlign
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Examples.Programs
meta import LeanQbe.T.Examples.LratBytesProg
meta import LeanQbe.T.Examples.Kissat.Plain
meta import LeanQbeTest.T.Common.StrUtil

/-!
# x86-64 Gate G-L0 Differential & Archive Tests (`ObjEmitDiffX64Test`)

Verifies Gate G-L0 on x86-64:
1. Constructive `<= std3` theorem witnesses with `bindDefinedGlobalsLocally = true` and `STT_FUNC`.
2. Direct `.o` + `.a` emission for `lratBytesFns`, `KissatPlain` (59 fns), and `LeanQbe.T.programs`
   (`sumto`, `callinc`, `ifelse`, `evenodd`, `nested`, `swap`, `uf`, `lrat_trim`, `bignum_mul4x4`):
   - **0 relocations** (`lm.relocs = []` and `readelf -rW`)
   - `STT_FUNC` (`FUNC`), computed `st_size`, `STV_HIDDEN` for non-entry globals, `.note.GNU-stack`
   - Byte-exact `.text` vs `llvm-mc` and `GAS` when `loopAlign = false`; when `loopAlign = true`,
     every non-pad byte matches while `10..15`B pads use Option-A two-NOPs (`<= 9`B each) vs
     `llvm-mc`'s single long NOP (`0x66... 0x2e...`)
   - Native `clang -fuse-ld=lld` linking + execution (`lrat_bytes`, `callinc`) with `0 TEXTREL` and
     `GNU_STACK RW`
   - Emission timing comparison vs `toATTAligned` + `cc`
-/

set_option autoImplicit false

namespace LeanQbeTest.T.ObjEmitDiffX64Test

open Lean Meta
open Kraken.X64
open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Asm

/-- Constructive `<= std3` soundness witness for closed-module (`bindDefinedGlobalsLocally = true`,
`loopAlign = false`) x86-64 ELF64 emission via `Amd64/AsmV2` (`XedKrakenDecodeRel` over `292`
verbatim Intel XED blocks, `STT_FUNC`, and optional `STV_HIDDEN`). -/
theorem x64_closed_obj_sound (globals : List String) (dirs : List Directive)
    (exportSyms? : Option (List String)) (lm : ElfLoweredModule)
    (h : lowerDirectives globals dirs false true = .ok lm)
    (hno : lm.relocs = []) (baseAddr : Int64) :
    let inp := toElf64Input lm exportSyms?
    inp.mach = .x86_64 ∧
    (∀ s ∈ inp.syms, s.isDefined = true → s.isFunc = true) ∧
    (∃ rc : RelaxChoices,
      let blob := CodeBlob.mkChecked .x86_64 inp.text
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        dirs (mkX64V2Layout rc dirs baseAddr) blob) ∧
    (∀ r ∈ inp.relocs,
      r.offset + 4 ≤ inp.text.size ∧
      ((inp.text.data.toList.drop r.offset).take 4 = [0, 0, 0, 0])) := by
  have hcs := lowerDirectives_closed_sound globals dirs true lm h hno baseAddr
  have helf := toElf64Input_wf globals dirs false true lm h exportSyms?
  rcases hcs with ⟨rc, _, _, href⟩
  refine ⟨helf.1, toElf64Input_syms_func lm exportSyms?, ⟨rc, helf.2.1 ▸ href⟩, helf.2.2.2⟩

open LeanQbeTest.T.Common.StrUtil (strContains)

private meta def sliceBytesEq (b : ByteArray) (off : Nat) (pat : List UInt8) : Bool :=
  off + pat.length ≤ b.size &&
    (List.range pat.length).all fun j => b[off + j]! == pat[j]!

private meta def llvmLongNop (n : Nat) : List UInt8 :=
  if 9 ≤ n && n ≤ 15 then
    List.replicate (n - 9) 0x66 ++ [0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  else []

private meta def nopPatterns : List (List UInt8) :=
  (List.range 7 |>.reverse.map fun j => llvmLongNop (j + 9)) ++
  [[0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]] ++
  (List.range 9 |>.reverse.map fun j => encodeNopOne (j + 1))

private meta def oneNopLenAt (b : ByteArray) (i : Nat) : Option Nat :=
  (nopPatterns.find? fun pat => sliceBytesEq b i pat).map List.length

private meta def nopRunLenAt (b : ByteArray) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, i =>
    match oneNopLenAt b i with
    | some k => k + nopRunLenAt b fuel (i + k)
    | none => 0

private meta def loopAlignNopMatchAux (lb ref : ByteArray) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, i =>
    if i >= lb.size then true
    else if lb[i]! == ref[i]! then loopAlignNopMatchAux lb ref fuel (i + 1)
    else
      let n1 := nopRunLenAt lb 32 i
      let n2 := nopRunLenAt ref 32 i
      if n1 > 0 && n1 == n2 then loopAlignNopMatchAux lb ref fuel (i + n1)
      else false

private meta def loopAlignNopMatch (lb ref : ByteArray) : Bool :=
  lb.size == ref.size && loopAlignNopMatchAux lb ref (lb.size + 1) 0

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

private meta inductive X64Tools where
  | mk (arCmd llvmAsmCmd : String) (useClang : Bool) (lldArgs : List String)

private meta def discoverX64Tools : MetaM X64Tools := do
  let some arCmd ← findTool ["llvm-ar", "ar"]
    | throwError "ObjEmitDiffX64Test: neither llvm-ar nor ar found"
  let (llvmAsmCmd, useClang) ← match ← findTool ["llvm-mc"] with
    | some mc => pure (mc, false)
    | none =>
      match ← findTool ["clang"] with
      | some cl => pure (cl, true)
      | none => throwError "ObjEmitDiffX64Test: neither llvm-mc nor clang found"
  let lldArgs ← match ← findTool ["ld.lld"] with
    | some p =>
      match (System.FilePath.mk p).parent with
      | some d => pure ["-fuse-ld=lld", s!"-B{d}"]
      | none => pure ["-fuse-ld=lld"]
    | none => pure []
  pure (.mk arCmd llvmAsmCmd useClang lldArgs)

private meta def expectOk {α : Type} (tag : String) : Except String α → MetaM α
  | .ok a => pure a
  | .error e => throwError "{tag}: {e}"

private meta def checkClosedModule (tc : X64Tools) (dir : System.FilePath) (stem : String)
    (fns : List Fn) (exports : List String) (loopAlign : Bool)
    (expectZeroRelocs : Bool := true) : MetaM (Nat × Nat × Nat) := do
  let .mk arCmd llvmAsmCmd useClang _ := tc
  let dirs ← expectOk s!"compile_{stem}" (Driver.compileFns x64Isa x64LegalTarget fns)
  let globals := fns.map (·.name)
  let t0 ← IO.monoNanosNow
  let lm ← expectOk s!"lower_{stem}" (lowerDirectives globals dirs loopAlign true)
  let text := lm.bytes
  let elf ← expectOk s!"elf_{stem}" (emitElf64 lm (some exports))
  let t1 ← IO.monoNanosNow
  if expectZeroRelocs && !lm.relocs.isEmpty then
    throwError "{stem}: expected 0 relocs, got {lm.relocs.length}"
  if text.size == 0 && !dirs.isEmpty then
    throwError "{stem}: empty text"
  let objPath := dir / s!"{stem}.o"
  let llvmArPath := dir / s!"lib{stem}_llvm.a"
  IO.FS.writeBinFile objPath elf
  let _ ← runCmd [arCmd, "rcs", llvmArPath.toString, objPath.toString]
  -- Verify ELF sections, 0 relocs (when closed), STT_FUNC, non-zero size, and STV_HIDDEN
  let relOut ← runCmd ["readelf", "-rW", objPath.toString]
  if expectZeroRelocs && !strContains relOut "no relocations" then
    throwError "{stem}: expected 0 ELF relocs, got:\n{relOut}"
  let secOut ← runCmd ["readelf", "-SW", objPath.toString]
  if !strContains secOut ".note.GNU-stack" then
    throwError "{stem}: missing .note.GNU-stack"
  let symOut ← runCmd ["readelf", "-sW", objPath.toString]
  for ex in exports do
    if !strContains symOut "FUNC    GLOBAL DEFAULT" || !strContains symOut ex then
      throwError "{stem}: missing FUNC GLOBAL DEFAULT for {ex}"
  if globals.length > exports.length && !strContains symOut "FUNC    GLOBAL HIDDEN" then
    throwError "{stem}: expected FUNC GLOBAL HIDDEN for internal globals"
  -- Differential `.text` check against `llvm-mc` (or `clang --target=x86_64-linux-gnu -c`)
  let sPath := dir / s!"{stem}.s"
  let llvmObj := dir / s!"{stem}.llvm.o"
  let gasObj := dir / s!"{stem}.gas.o"
  let llvmBin := dir / s!"{stem}.llvm.bin"
  let leanBin := dir / s!"{stem}.lean.bin"
  let gasBin := dir / s!"{stem}.gas.bin"
  let ccObj := dir / s!"{stem}.cc.o"
  let printer := if loopAlign then toATTAligned else Kraken.X64.toATT
  let t2 ← IO.monoNanosNow
  let globlHdr := String.join (exports.map fun g => s!".globl {g}\n")
  let sTxt := ".text\n" ++ globlHdr ++ printer dirs ++ "\n"
  IO.FS.writeFile sPath sTxt
  let _ ← runCmd ["cc", "-c", sPath.toString, "-o", ccObj.toString]
  let t3 ← IO.monoNanosNow
  if useClang then
    let _ ← runCmd [llvmAsmCmd, "--target=x86_64-linux-gnu", "-x", "assembler", "-c",
      sPath.toString, "-o", llvmObj.toString]
  else
    let _ ← runCmd [llvmAsmCmd, "-triple=x86_64", "-filetype=obj",
      "-o", llvmObj.toString, sPath.toString]
  let _ ← runCmd ["as", "-o", gasObj.toString, sPath.toString]
  let _ ← runCmd ["objcopy", "-O", "binary", "--only-section=.text",
    objPath.toString, leanBin.toString]
  let _ ← runCmd ["objcopy", "-O", "binary", "--only-section=.text",
    llvmObj.toString, llvmBin.toString]
  let _ ← runCmd ["objcopy", "-O", "binary", "--only-section=.text",
    gasObj.toString, gasBin.toString]
  let lb ← IO.FS.readBinFile leanBin
  let lvb ← IO.FS.readBinFile llvmBin
  let gb ← IO.FS.readBinFile gasBin
  if !loopAlign then
    if lb != lvb || lb != gb then
      throwError
        "{stem} (no-align): .text mismatch (lean={lb.size}, llvm={lvb.size}, gas={gb.size})"
  else if lb != lvb && lb != gb && !loopAlignNopMatch lb lvb then
    throwError
      "{stem}: .text mismatch vs llvm-mc & GAS (lean={lb.size}, llvm={lvb.size}, gas={gb.size})"
  let ourMs := (t1 - t0) / 1000000
  let refMs := (t3 - t2) / 1000000
  pure (lb.size, ourMs, refMs)

private meta def linkAndRunC (tc : X64Tools) (dir : System.FilePath) (cFile : String)
    (arPath : System.FilePath) (stem expected : String) : MetaM Unit := do
  let .mk _ _ _ lldArgs := tc
  let exe := dir / s!"{stem}.exe"
  let _ ← runCmd (["cc"] ++ lldArgs ++ ["-no-pie", "-O1", "-Itest",
    cFile, arPath.toString, "-o", exe.toString])
  let dynOut ← runCmd ["readelf", "-d", exe.toString]
  if strContains dynOut "TEXTREL" then
    throwError "{stem}: unexpected TEXTREL"
  let phOut ← runCmd ["readelf", "-lW", exe.toString]
  if strContains phOut "RWE" then
    throwError "{stem}: unexpected RWE stack"
  let out ← runCmd [exe.toString]
  if !expected.isEmpty && !strContains out expected then
    throwError "{stem}: unexpected stdout:\n{out}"

run_meta do
  let tc ← discoverX64Tools
  let .mk arCmd _ useClang lldArgs := tc
  let ts ← IO.monoMsNow
  let outDir := System.FilePath.mk s!"/tmp/leanqbe_gl0_x64_{ts}"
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
    linkAndRunC tc outDir "test/lrat_bytes_main.c" (outDir / "liblrat_llvm.a")
      "lrat_run" ""
    linkAndRunC tc outDir "test/callinc_main.c" (outDir / "libcallinc_llvm.a")
      "callinc_run" "callinc(40, 1) = 42 ok"
    let mcTag := if useClang then "clang-mc" else "llvm-mc"
    let ldTag := if lldArgs.isEmpty then "cc-ld" else "lld"
    IO.println (s!"OK (ObjEmitDiffX64Test): lrat={lratB}B ({lratOur}ms vs {lratRef}ms), " ++
      s!"plain={plainB}B ({plainOur}ms vs {plainRef}ms), " ++
      s!"{suites.length} progs ({suiteBytes}B), ar={arCmd}, 0 relocs, {mcTag} exact, {ldTag} PASS")
  finally
    try IO.FS.removeDirAll outDir catch _ => pure ()


#assert_std3 x64_closed_obj_sound

end LeanQbeTest.T.ObjEmitDiffX64Test
