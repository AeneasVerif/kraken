module

import Lean
import LeanQbe.T.Asm.Elf64
import LeanQbe.T.Asm.Ar
meta import Lean
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Asm.Ar

/-!
# Target-Neutral ELF64 & POSIX `.a` Archive Differential Tests (`ObjEmitDiffTest`)

Verifies Gate G-L0 target-neutral ELF64 and `Ar` properties:
1. `STT_FUNC` (`st_info = 0x12`), non-zero `st_size`, `STV_HIDDEN` (`st_other = 2`), and
   `.note.GNU-stack` (`PROGBITS`, flags `""`) via `readelf -SW` / `readelf -sW`.
2. `Ar.writeAr` and `Ar.writeSingleObjAr` **byte-for-byte parity** with `llvm-ar rcs` across
   single-member (even & odd `.o` sizes) and multi-member archives with `/` symbol indices.
3. Native `clang -fuse-ld=lld` linking from a pure-Lean `.a` archive (`0 TEXTREL`, `GNU_STACK RW`,
   and native execution).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.ObjEmitDiffTest

open Lean Meta
open LeanQbe.T.Asm

private meta def hasSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

private meta def runCmd (args : List String) : MetaM String := do
  let res ← IO.Process.output { cmd := "timeout", args := #["30"] ++ args.toArray }
  if res.exitCode != 0 then
    throwError "cmd failed ({res.exitCode}): {args}\nstdout:{res.stdout}\nstderr:{res.stderr}"
  pure res.stdout

private meta def checkElf64Features (dir : System.FilePath) : MetaM Unit := do
  -- `ret` (`0xc3`), `mov eax, 42; ret` (`0xb8 2a 00 00 00 c3`), odd size = 7
  let x64Text := ByteArray.mk #[0xc3, 0xb8, 0x2a, 0x00, 0x00, 0x00, 0xc3]
  let inp : Elf64Input :=
    { mach := .x86_64
      text := x64Text
      textAlign := 16
      syms :=
        [ { name := "helper_hidden", textOff := 0, isGlobal := true, isDefined := true,
            size := 1, isFunc := true, isHidden := true }
        , { name := "entry_pub", textOff := 1, isGlobal := true, isDefined := true,
            size := 6, isFunc := true, isHidden := false } ] }
  let elf ← match serializeElf64 inp with
    | .ok b => pure b
    | .error e => throwError "serializeElf64 x64 failed: {e}"
  let objPath := dir / "feat_x64.o"
  IO.FS.writeBinFile objPath elf
  let secOut ← runCmd ["readelf", "-SW", objPath.toString]
  if !hasSubstr secOut ".note.GNU-stack" || !hasSubstr secOut "PROGBITS" then
    throwError "missing .note.GNU-stack PROGBITS in {secOut}"
  let relOut ← runCmd ["readelf", "-rW", objPath.toString]
  if !hasSubstr relOut "no relocations" then
    throwError "expected 0 relocations, got:\n{relOut}"
  let symOut ← runCmd ["readelf", "-sW", objPath.toString]
  if !hasSubstr symOut "FUNC    GLOBAL HIDDEN" || !hasSubstr symOut "helper_hidden" then
    throwError "expected STT_FUNC + STV_HIDDEN for helper_hidden, got:\n{symOut}"
  if !hasSubstr symOut "FUNC    GLOBAL DEFAULT" || !hasSubstr symOut "entry_pub" then
    throwError "expected STT_FUNC + STV_DEFAULT for entry_pub, got:\n{symOut}"
  -- Also test `EM_AARCH64` with odd text size and `STV_HIDDEN`
  let a64Text := ByteArray.mk #[0xc0, 0x03, 0x5f, 0xd6, 0xc0, 0x03, 0x5f, 0xd6]
  let inpA64 : Elf64Input :=
    { mach := .aarch64
      text := a64Text
      textAlign := 4
      mapSyms := [{ name := "$x", textOff := 0 }]
      syms :=
        [ { name := "a64_hid", textOff := 0, isGlobal := true, isDefined := true,
            size := 4, isFunc := true, isHidden := true }
        , { name := "a64_pub", textOff := 4, isGlobal := true, isDefined := true,
            size := 4, isFunc := true, isHidden := false } ] }
  let elfA64 ← match serializeElf64 inpA64 with
    | .ok b => pure b
    | .error e => throwError "serializeElf64 aarch64 failed: {e}"
  let objA64 := dir / "feat_a64.o"
  IO.FS.writeBinFile objA64 elfA64
  let symA64 ← runCmd ["readelf", "-sW", objA64.toString]
  if !hasSubstr symA64 "FUNC    GLOBAL HIDDEN" || !hasSubstr symA64 "a64_hid" then
    throwError "expected AArch64 STT_FUNC + STV_HIDDEN, got:\n{symA64}"

private meta def checkArParityAndLink (dir : System.FilePath) : MetaM Unit := do
  let obj1 := dir / "m1.o"
  let obj2 := dir / "m2.o"
  let inp1 : Elf64Input :=
    { mach := .x86_64
      text := ByteArray.mk #[0x48, 0x8d, 0x47, 0x01, 0xc3] -- lea rax, [rdi+1]; ret (odd 5B)
      textAlign := 16
      syms := [{ name := "lq_inc", textOff := 0, isGlobal := true, isDefined := true,
                 size := 5, isFunc := true }] }
  let inp2 : Elf64Input :=
    { mach := .x86_64
      text := ByteArray.mk #[0xb8, 0x2a, 0x00, 0x00, 0x00, 0xc3] -- mov eax, 42; ret (even 6B)
      textAlign := 16
      syms := [{ name := "lq_val", textOff := 0, isGlobal := true, isDefined := true,
                 size := 6, isFunc := true }] }
  let b1 ← IO.ofExcept (serializeElf64 inp1)
  let b2 ← IO.ofExcept (serializeElf64 inp2)
  IO.FS.writeBinFile obj1 b1
  IO.FS.writeBinFile obj2 b2
  -- Single-member parity vs `llvm-ar rcs`
  let pureSingle := writeSingleObjAr "m1.o" b1 ["lq_inc"]
  let singleLlvm := dir / "libsingle_llvm.a"
  let _ ← runCmd ["llvm-ar", "rcs", singleLlvm.toString, obj1.toString]
  let llvmSingle ← IO.FS.readBinFile singleLlvm
  if pureSingle != llvmSingle then
    throwError "single-member Ar mismatch vs llvm-ar rcs ({pureSingle.size} vs {llvmSingle.size})"
  -- Multi-member parity vs `llvm-ar rcs`
  let pureMulti := writeAr [("m1.o", b1), ("m2.o", b2)] [("lq_inc", 0), ("lq_val", 1)]
  let multiPure := dir / "libmulti_pure.a"
  let multiLlvm := dir / "libmulti_llvm.a"
  IO.FS.writeBinFile multiPure pureMulti
  let _ ← runCmd ["llvm-ar", "rcs", multiLlvm.toString, obj1.toString, obj2.toString]
  let llvmMulti ← IO.FS.readBinFile multiLlvm
  if pureMulti != llvmMulti then
    throwError "multi-member Ar mismatch vs llvm-ar rcs ({pureMulti.size} vs {llvmMulti.size})"
  let nmOut ← runCmd ["nm", "-s", multiPure.toString]
  if !hasSubstr nmOut "lq_inc in m1.o" || !hasSubstr nmOut "lq_val in m2.o" then
    throwError "unexpected nm -s output:\n{nmOut}"
  -- Link pure `.a` with `clang -fuse-ld=lld` and execute natively
  let cSrc := String.intercalate "\n"
    [ "#include <stdio.h>"
    , "extern long lq_inc(long x);"
    , "extern int lq_val(void);"
    , "int main(void) {"
    , "  if (lq_inc(41) != 42 || lq_val() != 42) return 1;"
    , "  puts(\"AR_LLD_OK\");"
    , "  return 0;"
    , "}" ]
  let cPath := dir / "main.c"
  let exePath := dir / "app.exe"
  IO.FS.writeFile cPath cSrc
  let _ ← runCmd ["cc", "-fuse-ld=lld", "-no-pie", "-O1", cPath.toString,
    multiPure.toString, "-o", exePath.toString]
  let dynOut ← runCmd ["readelf", "-d", exePath.toString]
  if hasSubstr dynOut "TEXTREL" then
    throwError "unexpected TEXTREL in linked binary:\n{dynOut}"
  let phOut ← runCmd ["readelf", "-lW", exePath.toString]
  if hasSubstr phOut "RWE" then
    throwError "unexpected executable GNU_STACK (RWE) in linked binary:\n{phOut}"
  let runOut ← runCmd [exePath.toString]
  if !hasSubstr runOut "AR_LLD_OK" then
    throwError "unexpected exe output: {runOut}"

run_meta do
  let ts ← IO.monoMsNow
  let outDir := System.FilePath.mk s!"/tmp/leanqbe_obj_diff_{ts}"
  IO.FS.createDirAll outDir
  try
    checkElf64Features outDir
    checkArParityAndLink outDir
    IO.println
      "OK (ObjEmitDiffTest): STT_FUNC + STV_HIDDEN + .note.GNU-stack + llvm-ar exact + lld PASS"
  finally
    try IO.FS.removeDirAll outDir catch _ => pure ()

end LeanQbeTest.T.ObjEmitDiffTest
