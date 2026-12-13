import LeanQbe.T.Examples.BRep.Amd64.NativeBRepPureGprFull
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepExactRat

/-!
Standalone emitter invoked via `lake env lean --run scripts/EmitBRepAsm.lean`:
emits kernel-verified SysV x86-64 `.byte` machine-code assembly directly from
`NativeBRepPureGprFull.brepPureGprFullImg` (`43` pure-GPR fns) or
`NativeBRepExactRat.brepExactRatImg` (`47` fns / `21` exported `BigInt`/`BigRat` + B-Rep fns).

Usage:
  lake env lean --run scripts/EmitBRepAsm.lean [--target pure_gpr_full|exact_rat] [--out <file.S>]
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

private def parseArgs :
    List String → String → Option String → Except String (String × Option String)
  | [], target, out? => .ok (target, out?)
  | "--target" :: t :: rest, _, out? => parseArgs rest t out?
  | "--out" :: p :: rest, target, _ => parseArgs rest target (some p)
  | arg :: _, _, _ =>
    .error <| s!"unknown argument '{arg}'; " ++
      "usage: EmitBRepAsm.lean [--target pure_gpr_full|exact_rat] [--out <file.S>]"

def main (args : List String) : IO UInt32 := do
  let (target, out?) ←
    match parseArgs args "pure_gpr_full" none with
    | .ok v => pure v
    | .error msg =>
      IO.eprintln msg
      return 2
  let asm ←
    match target with
    | "pure_gpr_full" =>
      let img := LeanQbe.T.Examples.BRep.Amd64.NativeBRepPureGprFull.brepPureGprFullImg
      pure <| renderAsm
        "LeanQbe.T.Examples.BRep.Amd64.NativeBRepPureGprFull.brepPureGprFullReal"
        "brep_pure_gpr_full_img_base" img.text img.entries
    | "exact_rat" =>
      let img := LeanQbe.T.Examples.BRep.Amd64.NativeBRepExactRat.brepExactRatImg
      pure <| renderAsm
        "LeanQbe.T.Examples.BRep.Amd64.NativeBRepExactRat.brepExactRatReal"
        "brep_exact_rat_img_base" img.text img.entries
    | other =>
      IO.eprintln s!"unknown target '{other}' (expected pure_gpr_full or exact_rat)"
      return 2
  match out? with
  | some p =>
    IO.FS.writeFile p asm
    IO.println s!"EmitBRepAsm: wrote {p} (target={target})"
  | none =>
    IO.print asm
  return 0
