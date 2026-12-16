/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbe.T.Examples.NumOpt.Amd64.NativeSlvs2Krawczyk

/-!
Standalone emitter invoked via `lake env lean --run scripts/EmitSlvs2Asm.lean`:
emits kernel-verified SysV x86-64 `.byte` machine-code assembly directly from
`NativeSlvs2Krawczyk.slvs2KrawczykImg` (`56` pure-GPR functions, `6` exported symbols).

Usage:
  lake env lean --run scripts/EmitSlvs2Asm.lean [--out <file.S>]
-/

private def hexByte (b : UInt8) : String :=
  let digits := "0123456789abcdef".toList
  let hi := digits[(b.toNat / 16) % 16]!
  let lo := digits[b.toNat % 16]!
  s!"0x{hi}{lo}"

private def renderAsm (thmName baseSym : String) (bytes : ByteArray)
    (entries : List (String × Nat)) : String := Id.run do
  let mut lines : Array String := #[
    "/* Auto-generated from LeanQbe kernel-verified Realization byteSem CodeImage */",
    s!"/* Theorem: {thmName} (<= std3, 0 sorry) */",
    s!"/* Exported verified x86-64 symbols: {entries.length} */",
    s!"/* Total verified x86-64 machine code bytes: {bytes.size} */",
    ".section .text",
    ".p2align 4",
    s!"{baseSym}:"
  ]
  let mut i := 0
  while i < bytes.size do
    let endIdx := min (i + 16) bytes.size
    let mut parts : Array String := #[]
    for j in [i:endIdx] do
      parts := parts.push (hexByte bytes[j]!)
    lines := lines.push s!"  .byte {String.intercalate ", " parts.toList}"
    i := endIdx
  for (name, off) in entries do
    lines := lines.push s!".globl leanqbe_{name}"
    lines := lines.push s!".type leanqbe_{name}, @function"
    lines := lines.push s!".set leanqbe_{name}, {baseSym} + {off}"
  lines := lines.push ".section .note.GNU-stack,\"\",@progbits"
  return String.intercalate "\n" lines.toList ++ "\n"

private def parseArgs : List String → Option String → Except String (Option String)
  | [], out? => .ok out?
  | "--out" :: p :: rest, _ => parseArgs rest (some p)
  | arg :: _, _ =>
    .error <| s!"unknown argument '{arg}'; usage: EmitSlvs2Asm.lean [--out <file.S>]"

def main (args : List String) : IO UInt32 := do
  let out? ←
    match parseArgs args none with
    | .ok v => pure v
    | .error msg =>
      IO.eprintln msg
      return 2
  let img := LeanQbe.T.Examples.NumOpt.Amd64.NativeSlvs2Krawczyk.slvs2KrawczykImg
  let asm := renderAsm
    "LeanQbe.T.Examples.NumOpt.Amd64.NativeSlvs2Krawczyk.slvs2KrawczykReal"
    "slvs2_krawczyk_img_base" img.text img.entries
  match out? with
  | some p =>
    IO.FS.writeFile p asm
    IO.println s!"EmitSlvs2Asm: wrote {p} ({img.text.size} bytes, {img.entries.length} exports)"
  | none =>
    IO.print asm
  return 0
