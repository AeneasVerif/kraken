/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepMinkowskiCert
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepProfilesCert
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepBezierCert
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepDcel2D
import LeanQbe.T.Examples.BRep.Query.Amd64.NativeCad2DCert
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepBsp3D

/-!
Standalone emitter invoked via `lake env lean --run scripts/EmitBRepCertsAsm.lean`:
emits kernel-verified SysV x86-64 `.byte` machine-code assembly directly from the
B-Rep `Realization byteSem` `CodeImage`s:
* `minkowski_cert`: `NativeBRepMinkowskiCert.brepMinkowskiCertImg` (5 exported pure-GPR fns)
* `profiles_cert`:  `NativeBRepProfilesCert.brepProfilesCertImg` (9 exported pure-GPR fns)
* `bezier_cert`:    `NativeBRepBezierCert.brepBezierCertImg` (5 exported pure-GPR fns)
* `dcel2d_cert`:    `NativeBRepDcel2D.brepDcel2DImg` (11 exported pure-GPR fns)
* `cad2d_cert`:     `NativeCad2DCert.bqCad2DCertImg` (22 exported pure-GPR fns)
* `bsp3d`:          `NativeBRepBsp3D.brepBsp3DImg` (10 exported pure-GPR fns; 12 verified fns total)

Usage:
  lake env lean --run scripts/EmitBRepCertsAsm.lean \
    --target minkowski_cert|profiles_cert|bezier_cert|dcel2d_cert|cad2d_cert|bsp3d [--out <file.S>]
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

private structure CertOpts where
  target : String := "minkowski_cert"
  out? : Option String := none
  symPrefix : String := "leanqbe_"
  stats : Bool := false

private def parseArgs : List String → CertOpts → Except String CertOpts
  | [], opts => .ok opts
  | "--target" :: t :: rest, opts => parseArgs rest { opts with target := t }
  | "--out" :: p :: rest, opts => parseArgs rest { opts with out? := some p }
  | "--sym-prefix" :: pfx :: rest, opts => parseArgs rest { opts with symPrefix := pfx }
  | "--stats" :: rest, opts => parseArgs rest { opts with stats := true }
  | arg :: _, _ =>
    .error <| s!"unknown argument '{arg}'; " ++
      "usage: EmitBRepCertsAsm.lean " ++
      "[--target minkowski_cert|profiles_cert|bezier_cert|dcel2d_cert|cad2d_cert|bsp3d] " ++
      "[--out <file.S>] [--sym-prefix <pfx>] [--stats]"

def main (args : List String) : IO UInt32 := do
  let opts ←
    match parseArgs args {} with
    | .ok v => pure v
    | .error msg =>
      IO.eprintln msg
      return 2
  let (thmName, baseSym, bytes, entries) ←
    match opts.target with
    | "minkowski_cert" =>
      let img := LeanQbe.T.Examples.BRep.Amd64.NativeBRepMinkowskiCert.brepMinkowskiCertImg
      pure (
        "LeanQbe.T.Examples.BRep.Amd64.NativeBRepMinkowskiCert.brepMinkowskiCertReal",
        "brep_minkowski_cert_img_base", img.text, img.entries)
    | "profiles_cert" =>
      let img := LeanQbe.T.Examples.BRep.Amd64.NativeBRepProfilesCert.brepProfilesCertImg
      pure (
        "LeanQbe.T.Examples.BRep.Amd64.NativeBRepProfilesCert.brepProfilesCertReal",
        "brep_profiles_cert_img_base", img.text, img.entries)
    | "bezier_cert" =>
      let img := LeanQbe.T.Examples.BRep.Amd64.NativeBRepBezierCert.brepBezierCertImg
      pure (
        "LeanQbe.T.Examples.BRep.Amd64.NativeBRepBezierCert.brepBezierCertReal",
        "brep_bezier_cert_img_base", img.text, img.entries)
    | "dcel2d_cert" =>
      let img := LeanQbe.T.Examples.BRep.Amd64.NativeBRepDcel2D.brepDcel2DImg
      pure (
        "LeanQbe.T.Examples.BRep.Amd64.NativeBRepDcel2D.brepDcel2DReal",
        "brep_dcel2d_cert_img_base", img.text, img.entries)
    | "cad2d_cert" =>
      let img := LeanQbe.T.Examples.BRep.Query.Amd64.NativeCad2DCert.bqCad2DCertImg
      pure (
        "LeanQbe.T.Examples.BRep.Query.Amd64.NativeCad2DCert.bqCad2DCertReal",
        "bq_cad2d_cert_img_base", img.text, img.entries)
    | "bsp3d" =>
      let img := LeanQbe.T.Examples.BRep.Amd64.NativeBRepBsp3D.brepBsp3DImg
      pure (
        "LeanQbe.T.Examples.BRep.Amd64.NativeBRepBsp3D.brepBsp3DReal",
        "brep_bsp3d_img_base", img.text, img.entries)
    | other =>
      IO.eprintln <| s!"unknown target '{other}' " ++
        "(expected minkowski_cert, profiles_cert, bezier_cert, dcel2d_cert, cad2d_cert, bsp3d)"
      return 2
  let asm := renderAsm thmName baseSym opts.symPrefix bytes entries
  match opts.out? with
  | some p =>
    IO.FS.writeFile p asm
    if opts.stats then
      IO.println s!"STATS\t{opts.target}\t{bytes.size}\t{entries.length}\t{p}"
    else
      IO.println s!"EmitBRepCertsAsm: wrote {p} (target={opts.target})"
  | none =>
    IO.print asm
  return 0
