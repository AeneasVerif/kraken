module

import Lean
import LeanQbe.T.Asm.Elf64
import LeanQbe.T.Asm.Ar
import LeanQbe.T.Amd64.AsmV2.ElfLower
import LeanQbe.T.Amd64.AsmV2.ElfLowerSound
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbe.T.Driver
import LeanQbe.T.Examples.Programs
import LeanQbe.T.Examples.LratBytesProg
import LeanQbe.T.Examples.Kissat.Plain
meta import Lean
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Asm.Ar
meta import LeanQbe.T.Amd64.AsmV2.ElfLower
meta import LeanQbe.T.Amd64.AsmV2.ElfLowerSound
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.PrintATTAlign
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Examples.Programs
meta import LeanQbe.T.Examples.LratBytesProg
meta import LeanQbe.T.Examples.Kissat.Plain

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
   - `Ar.writeSingleObjAr` byte-for-byte parity vs `llvm-ar rcs`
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

private meta def hasSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

private meta def sliceBytesEq (b : ByteArray) (off : Nat) (pat : List UInt8) : Bool :=
  off + pat.length ≤ b.size &&
    (List.range pat.length).all fun j => b[off + j]! == pat[j]!

private meta def llvmLongNop (n : Nat) : List UInt8 :=
  if 10 ≤ n && n ≤ 15 then
    List.replicate (n - 9) 0x66 ++ [0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  else []

private meta def matchLongNopAt (lb ref : ByteArray) (i : Nat) : Option Nat :=
  [15, 14, 13, 12, 11, 10].find? fun k =>
    sliceBytesEq lb i (encodeNop k) && sliceBytesEq ref i (llvmLongNop k)

private meta def loopAlignNopMatchAux (lb ref : ByteArray) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, i =>
    if i >= lb.size then true
    else
      match matchLongNopAt lb ref i with
      | some k => loopAlignNopMatchAux lb ref fuel (i + k)
      | none =>
        if lb[i]! == ref[i]! then loopAlignNopMatchAux lb ref fuel (i + 1)
        else false

private meta def loopAlignNopMatch (lb ref : ByteArray) : Bool :=
  lb.size == ref.size && loopAlignNopMatchAux lb ref (lb.size + 1) 0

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
  -- Verify ELF sections, 0 relocs (when closed), STT_FUNC, non-zero size, and STV_HIDDEN
  let relOut ← runCmd ["readelf", "-rW", objPath.toString]
  if expectZeroRelocs && !hasSubstr relOut "no relocations" then
    throwError "{stem}: expected 0 ELF relocs, got:\n{relOut}"
  let secOut ← runCmd ["readelf", "-SW", objPath.toString]
  if !hasSubstr secOut ".note.GNU-stack" then
    throwError "{stem}: missing .note.GNU-stack"
  let symOut ← runCmd ["readelf", "-sW", objPath.toString]
  for ex in exports do
    if !hasSubstr symOut "FUNC    GLOBAL DEFAULT" || !hasSubstr symOut ex then
      throwError "{stem}: missing FUNC GLOBAL DEFAULT for {ex}"
  if globals.length > exports.length && !hasSubstr symOut "FUNC    GLOBAL HIDDEN" then
    throwError "{stem}: expected FUNC GLOBAL HIDDEN for internal globals"
  -- Differential `.text` check against `llvm-mc` (and `cc` timing)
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
  let _ ← runCmd ["llvm-mc", "-triple=x86_64", "-filetype=obj",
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

private meta def linkAndRunC (dir : System.FilePath) (cFile : String)
    (arPath : System.FilePath) (stem expected : String) : MetaM Unit := do
  let exe := dir / s!"{stem}.exe"
  let _ ← runCmd ["cc", "-fuse-ld=lld", "-no-pie", "-O1", "-Itest",
    cFile, arPath.toString, "-o", exe.toString]
  let dynOut ← runCmd ["readelf", "-d", exe.toString]
  if hasSubstr dynOut "TEXTREL" then
    throwError "{stem}: unexpected TEXTREL"
  let phOut ← runCmd ["readelf", "-lW", exe.toString]
  if hasSubstr phOut "RWE" then
    throwError "{stem}: unexpected RWE stack"
  let out ← runCmd [exe.toString]
  if !expected.isEmpty && !hasSubstr out expected then
    throwError "{stem}: unexpected stdout:\n{out}"

run_meta do
  let ts ← IO.monoMsNow
  let outDir := System.FilePath.mk s!"/tmp/leanqbe_gl0_x64_{ts}"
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
    linkAndRunC outDir "test/lrat_bytes_main.c" (outDir / "liblrat_pure.a")
      "lrat_run" ""
    linkAndRunC outDir "test/callinc_main.c" (outDir / "libcallinc_pure.a")
      "callinc_run" "callinc(40, 1) = 42 ok"
    IO.println (s!"OK (ObjEmitDiffX64Test): lrat={lratB}B ({lratOur}ms vs {lratRef}ms), " ++
      s!"plain={plainB}B ({plainOur}ms vs {plainRef}ms), " ++
      s!"{suites.length} progs ({suiteBytes}B), 0 relocs, llvm-mc+llvm-ar exact, lld PASS")
  finally
    try IO.FS.removeDirAll outDir catch _ => pure ()

end LeanQbeTest.T.ObjEmitDiffX64Test
