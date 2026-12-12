module

import Lean
import LeanQbe.T.Asm.Elf64
import LeanQbe.T.Amd64.AsmV2.ElfLower
import LeanQbe.T.Amd64.AsmV2.ElfLowerSound
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbe.T.Driver
import LeanQbe.T.Native.Std3Guard
import LeanQbeTest.T.ObjEmitDiffCommon
meta import Lean
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Amd64.AsmV2.ElfLower
meta import LeanQbe.T.Amd64.AsmV2.ElfLowerSound
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.PrintATTAlign
meta import LeanQbe.T.Driver
meta import LeanQbeTest.T.Common.StrUtil
meta import LeanQbeTest.T.ObjEmitDiffCommon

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
open LeanQbeTest.T.ObjEmitDiffCommon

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

private meta inductive X64Tools where
  | mk (arCmd llvmAsmCmd : String) (useClang : Bool) (lldArgs : List String)

private meta def discoverX64Tools : MetaM X64Tools := do
  let arCmd ← findArCmd "ObjEmitDiffX64Test"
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

private meta def checkClosedModule (tc : X64Tools) (dir : System.FilePath) (stem : String)
    (fns : List Fn) (exports : List String) (loopAlign expectZeroRelocs : Bool) :
    MetaM (Nat × Nat × Nat) := do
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
  let (objPath, _, _) ←
    writeArchiveAndCheckElf arCmd dir stem elf globals exports expectZeroRelocs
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
  let sTxt := ".text\n" ++ formatGloblHdr exports ++ printer dirs ++ "\n"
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
  pure (lb.size, (t1 - t0) / 1000000, (t3 - t2) / 1000000)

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
  withGl0OutDir "x64" fun outDir => do
    let summary ← runGl0ClosedSuites outDir (checkClosedModule tc)
    linkAndRunC tc outDir "test/lrat_bytes_main.c" (outDir / "liblrat_llvm.a") "lrat_run" ""
    linkAndRunC tc outDir "test/callinc_main.c" (outDir / "libcallinc_llvm.a")
      "callinc_run" callincExpectedOut
    let mcTag := if useClang then "clang-mc" else "llvm-mc"
    let ldTag := if lldArgs.isEmpty then "cc-ld" else "lld"
    IO.println (formatGl0OkMsg "ObjEmitDiffX64Test" summary arCmd mcTag s!"{ldTag} PASS")


#assert_std3 x64_closed_obj_sound

end LeanQbeTest.T.ObjEmitDiffX64Test
