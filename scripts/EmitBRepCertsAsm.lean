/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepMinkowskiCert
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepProfilesCert
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepBezierCert
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepDcel2D

/-!
Standalone emitter invoked via `lake env lean --run scripts/EmitBRepCertsAsm.lean`:
emits kernel-verified SysV x86-64 `.byte` machine-code assembly directly from the
B-Rep `Realization byteSem` `CodeImage`s:
* `minkowski_cert`: `NativeBRepMinkowskiCert.brepMinkowskiCertImg` (5 exported pure-GPR fns)
* `profiles_cert`:  `NativeBRepProfilesCert.brepProfilesCertImg` (9 exported pure-GPR fns)
* `bezier_cert`:    `NativeBRepBezierCert.brepBezierCertImg` (5 exported pure-GPR fns)
* `dcel2d_cert`:    `NativeBRepDcel2D.brepDcel2DImg` (11 exported pure-GPR fns)

Usage:
  lake env lean --run scripts/EmitBRepCertsAsm.lean \
    --target minkowski_cert|profiles_cert|bezier_cert|dcel2d_cert [--out <file.S>]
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
      "usage: EmitBRepCertsAsm.lean " ++
      "[--target minkowski_cert|profiles_cert|bezier_cert|dcel2d_cert] [--out <file.S>]"

def main (args : List String) : IO UInt32 := do
  let (target, out?) ←
    match parseArgs args "minkowski_cert" none with
    | .ok v => pure v
    | .error msg =>
      IO.eprintln msg
      return 2
  let asm ←
    match target with
    | "minkowski_cert" =>
      let img := LeanQbe.T.Examples.BRep.Amd64.NativeBRepMinkowskiCert.brepMinkowskiCertImg
      pure <| renderAsm
        "LeanQbe.T.Examples.BRep.Amd64.NativeBRepMinkowskiCert.brepMinkowskiCertReal"
        "brep_minkowski_cert_img_base" img.text img.entries
    | "profiles_cert" =>
      let img := LeanQbe.T.Examples.BRep.Amd64.NativeBRepProfilesCert.brepProfilesCertImg
      pure <| renderAsm
        "LeanQbe.T.Examples.BRep.Amd64.NativeBRepProfilesCert.brepProfilesCertReal"
        "brep_profiles_cert_img_base" img.text img.entries
    | "bezier_cert" =>
      let img := LeanQbe.T.Examples.BRep.Amd64.NativeBRepBezierCert.brepBezierCertImg
      pure <| renderAsm
        "LeanQbe.T.Examples.BRep.Amd64.NativeBRepBezierCert.brepBezierCertReal"
        "brep_bezier_cert_img_base" img.text img.entries
    | "dcel2d_cert" =>
      let img := LeanQbe.T.Examples.BRep.Amd64.NativeBRepDcel2D.brepDcel2DImg
      pure <| renderAsm
        "LeanQbe.T.Examples.BRep.Amd64.NativeBRepDcel2D.brepDcel2DReal"
        "brep_dcel2d_cert_img_base" img.text img.entries
    | other =>
      IO.eprintln <| s!"unknown target '{other}' " ++
        "(expected minkowski_cert, profiles_cert, bezier_cert, dcel2d_cert)"
      return 2
  match out? with
  | some p =>
    IO.FS.writeFile p asm
    IO.println s!"EmitBRepCertsAsm: wrote {p} (target={target})"
  | none =>
    IO.print asm
  return 0
