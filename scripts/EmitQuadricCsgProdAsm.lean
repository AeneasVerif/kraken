/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepQuadricCsgProd

/-!
Standalone emitter invoked via `lake env lean --run scripts/EmitQuadricCsgProdAsm.lean`:
emits kernel-verified SysV x86-64 `.byte` machine-code assembly directly from
`LeanQbe.T.Examples.BRep.Amd64.NativeBRepQuadricCsgProd.brepQuadricCsgProdImg` (`13` exported
pure-GPR functions, `0` relocations, ELF `.size` directives).

Usage:
  lake env lean --run scripts/EmitQuadricCsgProdAsm.lean \
    [--out <file.S>] [--sym-prefix <pfx>] [--stats]
-/

private def hexByte (b : UInt8) : String :=
  let digits := "0123456789abcdef".toList
  let hi := digits[(b.toNat / 16) % 16]!
  let lo := digits[b.toNat % 16]!
  s!"0x{hi}{lo}"

private def symSize (sortedOffs : Array Nat) (totalBytes off : Nat) : Nat := Id.run do
  for o in sortedOffs do
    if o > off then
      return o - off
  return if totalBytes > off then totalBytes - off else 0

private def renderAsm (thmName baseSym symPrefix : String) (bytes : ByteArray)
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
  let sortedOffs := (entries.map Prod.snd).toArray.qsort (· < ·)
  for (name, off) in entries do
    let sz := symSize sortedOffs bytes.size off
    lines := lines.push s!".globl {symPrefix}{name}"
    lines := lines.push s!".type {symPrefix}{name}, @function"
    lines := lines.push s!".set {symPrefix}{name}, {baseSym} + {off}"
    lines := lines.push s!".size {symPrefix}{name}, {sz}"
  lines := lines.push ".section .note.GNU-stack,\"\",@progbits"
  return String.intercalate "\n" lines.toList ++ "\n"

private structure Opts where
  out? : Option String := none
  symPrefix : String := "leanqbe_"
  stats : Bool := false

private def parseArgs : List String → Opts → Except String Opts
  | [], opts => .ok opts
  | "--out" :: p :: rest, opts => parseArgs rest { opts with out? := some p }
  | "--sym-prefix" :: pfx :: rest, opts => parseArgs rest { opts with symPrefix := pfx }
  | "--stats" :: rest, opts => parseArgs rest { opts with stats := true }
  | arg :: _, _ =>
    .error <| s!"unknown argument '{arg}'; " ++
      "usage: EmitQuadricCsgProdAsm.lean [--out <file.S>] [--sym-prefix <pfx>] [--stats]"

def main (args : List String) : IO UInt32 := do
  let opts ←
    match parseArgs args {} with
    | .ok v => pure v
    | .error msg =>
      IO.eprintln msg
      return 2
  let img := LeanQbe.T.Examples.BRep.Amd64.NativeBRepQuadricCsgProd.brepQuadricCsgProdImg
  let asm := renderAsm
    "LeanQbe.T.Examples.BRep.Amd64.NativeBRepQuadricCsgProd.brepQuadricCsgProdReal"
    "brep_quadric_csg_prod_img_base" opts.symPrefix img.text img.entries
  match opts.out? with
  | some p =>
    IO.FS.writeFile p asm
    if opts.stats then
      IO.println s!"STATS\tquadric_csg_prod\t{img.text.size}\t{img.entries.length}\t{p}"
    else
      IO.println s!"EmitQuadricCsgProdAsm: wrote {p}"
  | none =>
    IO.print asm
  return 0
