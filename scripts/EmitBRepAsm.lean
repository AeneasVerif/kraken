/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepPureGprFull
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepExactRat
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepStepExport
import LeanQbe.T.Examples.BRep.Query.Amd64.NativeConstraintsSolve
import LeanQbe.T.Examples.BRep.Amd64.NativeValidMap2DCert
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepMinkowskiCert
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepProfilesCert
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepBezierCert
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepRurNfp
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepBsp3D
import LeanQbe.T.Examples.NumOpt.Amd64.NativeSlvs1Krawczyk
import LeanQbe.T.Examples.NumOpt.Amd64.NativeSlvs2Krawczyk

/-!
Standalone unified emitter invoked via `lake env lean --run scripts/EmitBRepAsm.lean`:
emits kernel-verified SysV x86-64 `.byte` machine-code assembly directly from ALL 12
closed host-free `Realization byteSem` `CodeImage`s (`<= std3`, `0 sorry`, `0` relocations):
* `pure_gpr_full`     (`NativeBRepPureGprFull.brepPureGprFullImg`, 43 exported fns)
* `exact_rat`         (`NativeBRepExactRat.brepExactRatImg`, 21 exported fns)
* `step_export`       (`NativeBRepStepExport.brepStepExportImg`, 12 exported fns)
* `constraints_solve` (`NativeConstraintsSolve.bqSolveImg`, 26 exported fns)
* `validmap2d_cert`   (`NativeValidMap2DCert.validMap2DCertImg`, 3 exported fns)
* `minkowski_cert`    (`NativeBRepMinkowskiCert.brepMinkowskiCertImg`, 5 exported fns)
* `profiles_cert`     (`NativeBRepProfilesCert.brepProfilesCertImg`, 9 exported fns)
* `bezier_cert`       (`NativeBRepBezierCert.brepBezierCertImg`, 5 exported fns)
* `rur_nfp`           (`NativeBRepRurNfp.brepRurNfpImg`, 23 exported fns / 349 total)
* `bsp3d`             (`NativeBRepBsp3D.brepBsp3DImg`, 10 exported fns / 12 total)
* `slvs1_krawczyk`    (`NativeSlvs1Krawczyk.slvs1KrawczykImg`, 3 exported fns)
* `slvs2_krawczyk`    (`NativeSlvs2Krawczyk.slvs2KrawczykImg`, 6 exported fns / 56 total)

Usage:
  lake env lean --run scripts/EmitBRepAsm.lean [--target <name>|all] [--out <file.S>]
  lake env lean --run scripts/EmitBRepAsm.lean --targets t1,t2,... --out-dir <dir>
  lake env lean --run scripts/EmitBRepAsm.lean --target all --out-dir <dir> [--stats]
  lake env lean --run scripts/EmitBRepAsm.lean --list
-/

private structure TargetDesc where
  name : String
  thmName : String
  baseSym : String
  defaultFile : String
  bytes : ByteArray
  entries : List (String × Nat)

private def directTargets : List TargetDesc :=
  let imgPure := LeanQbe.T.Examples.BRep.Amd64.NativeBRepPureGprFull.brepPureGprFullImg
  let imgRat := LeanQbe.T.Examples.BRep.Amd64.NativeBRepExactRat.brepExactRatImg
  let imgStep := LeanQbe.T.Examples.BRep.Amd64.NativeBRepStepExport.brepStepExportImg
  let imgCs := LeanQbe.T.Examples.BRep.Query.Amd64.NativeConstraintsSolve.bqSolveImg
  let imgVm2d := LeanQbe.T.Examples.BRep.Amd64.NativeValidMap2DCert.validMap2DCertImg
  let imgMink := LeanQbe.T.Examples.BRep.Amd64.NativeBRepMinkowskiCert.brepMinkowskiCertImg
  let imgProf := LeanQbe.T.Examples.BRep.Amd64.NativeBRepProfilesCert.brepProfilesCertImg
  let imgBez := LeanQbe.T.Examples.BRep.Amd64.NativeBRepBezierCert.brepBezierCertImg
  let imgRurNfp := LeanQbe.T.Examples.BRep.Amd64.NativeBRepRurNfp.brepRurNfpImg
  let imgBsp3d := LeanQbe.T.Examples.BRep.Amd64.NativeBRepBsp3D.brepBsp3DImg
  let imgSlvs := LeanQbe.T.Examples.NumOpt.Amd64.NativeSlvs1Krawczyk.slvs1KrawczykImg
  let imgSlvs2 := LeanQbe.T.Examples.NumOpt.Amd64.NativeSlvs2Krawczyk.slvs2KrawczykImg
  [ { name := "pure_gpr_full"
      thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepPureGprFull.brepPureGprFullReal"
      baseSym := "brep_pure_gpr_full_img_base"
      defaultFile := "verified_brep_pure_gpr_full_x64.S"
      bytes := imgPure.text
      entries := imgPure.entries }
  , { name := "exact_rat"
      thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepExactRat.brepExactRatReal"
      baseSym := "brep_exact_rat_img_base"
      defaultFile := "verified_brep_exact_rat_x64.S"
      bytes := imgRat.text
      entries := imgRat.entries }
  , { name := "step_export"
      thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepStepExport.brepStepExportReal"
      baseSym := "brep_step_export_img_base"
      defaultFile := "verified_brep_step_export_x64.S"
      bytes := imgStep.text
      entries := imgStep.entries }
  , { name := "constraints_solve"
      thmName := "LeanQbe.T.Examples.BRep.Query.Amd64.NativeConstraintsSolve.bqSolveReal"
      baseSym := "brep_constraints_solve_img_base"
      defaultFile := "verified_brep_constraints_solve_x64.S"
      bytes := imgCs.text
      entries := imgCs.entries }
  , { name := "validmap2d_cert"
      thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeValidMap2DCert.validMap2DCertReal"
      baseSym := "brep_validmap2d_cert_img_base"
      defaultFile := "verified_brep_validmap2d_cert_x64.S"
      bytes := imgVm2d.text
      entries := imgVm2d.entries }
  , { name := "minkowski_cert"
      thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepMinkowskiCert.brepMinkowskiCertReal"
      baseSym := "brep_minkowski_cert_img_base"
      defaultFile := "verified_brep_minkowski_cert_x64.S"
      bytes := imgMink.text
      entries := imgMink.entries }
  , { name := "profiles_cert"
      thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepProfilesCert.brepProfilesCertReal"
      baseSym := "brep_profiles_cert_img_base"
      defaultFile := "verified_brep_profiles_cert_x64.S"
      bytes := imgProf.text
      entries := imgProf.entries }
  , { name := "bezier_cert"
      thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepBezierCert.brepBezierCertReal"
      baseSym := "brep_bezier_cert_img_base"
      defaultFile := "verified_brep_bezier_cert_x64.S"
      bytes := imgBez.text
      entries := imgBez.entries }
  , { name := "rur_nfp"
      thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepRurNfp.brepRurNfpReal"
      baseSym := "brep_rur_nfp_img_base"
      defaultFile := "verified_brep_rur_nfp_x64.S"
      bytes := imgRurNfp.text
      entries := imgRurNfp.entries }
  , { name := "bsp3d"
      thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepBsp3D.brepBsp3DReal"
      baseSym := "brep_bsp3d_img_base"
      defaultFile := "verified_brep_bsp3d_x64.S"
      bytes := imgBsp3d.text
      entries := imgBsp3d.entries }
  , { name := "slvs1_krawczyk"
      thmName := "LeanQbe.T.Examples.NumOpt.Amd64.NativeSlvs1Krawczyk.slvs1KrawczykReal"
      baseSym := "slvs1_krawczyk_img_base"
      defaultFile := "verified_slvs1_krawczyk_x64.S"
      bytes := imgSlvs.text
      entries := imgSlvs.entries }
  , { name := "slvs2_krawczyk"
      thmName := "LeanQbe.T.Examples.NumOpt.Amd64.NativeSlvs2Krawczyk.slvs2KrawczykReal"
      baseSym := "slvs2_krawczyk_img_base"
      defaultFile := "verified_slvs2_krawczyk_x64.S"
      bytes := imgSlvs2.text
      entries := imgSlvs2.entries }
  ]

private def allTargetNames : List String :=
  directTargets.map TargetDesc.name

private def findDirectTarget (nm : String) : Option TargetDesc :=
  directTargets.find? fun t => t.name == nm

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

private def renderAsm (t : TargetDesc) (symPrefix : String := "leanqbe_") : String := Id.run do
  let mut lines : Array String := #[
    "/* Auto-generated from LeanQbe kernel-verified Realization byteSem CodeImage */",
    s!"/* Theorem: {t.thmName} (<= std3, 0 sorry) */",
    s!"/* Exported verified x86-64 symbols: {t.entries.length} */",
    s!"/* Total verified x86-64 machine code bytes: {t.bytes.size} */",
    ".section .text",
    ".p2align 4",
    s!"{t.baseSym}:"
  ]
  let mut i := 0
  while i < t.bytes.size do
    let endIdx := min (i + 16) t.bytes.size
    let mut parts : Array String := #[]
    for j in [i:endIdx] do
      parts := parts.push (hexByte t.bytes[j]!)
    lines := lines.push s!"  .byte {String.intercalate ", " parts.toList}"
    i := endIdx
  let sortedOffs := (t.entries.map Prod.snd).toArray.qsort (· < ·)
  for (name, off) in t.entries do
    let sz := symSize sortedOffs t.bytes.size off
    lines := lines.push s!".globl {symPrefix}{name}"
    lines := lines.push s!".type {symPrefix}{name}, @function"
    lines := lines.push s!".set {symPrefix}{name}, {t.baseSym} + {off}"
    lines := lines.push s!".size {symPrefix}{name}, {sz}"
  lines := lines.push ".section .note.GNU-stack,\"\",@progbits"
  return String.intercalate "\n" lines.toList ++ "\n"

private structure CliOpts where
  targets : List String := ["pure_gpr_full"]
  out? : Option String := none
  outDir? : Option String := none
  symPrefix : String := "leanqbe_"
  listOnly : Bool := false
  stats : Bool := false

private def usageMsg : String :=
  "usage: EmitBRepAsm.lean [--target <name>|all] [--targets t1,t2,...] " ++
  "[--out <file.S>] [--out-dir <dir>] [--sym-prefix <pfx>] [--stats] [--list]"

private def parseArgs : List String → CliOpts → Except String CliOpts
  | [], opts => .ok opts
  | "--target" :: "all" :: rest, opts =>
    parseArgs rest { opts with targets := allTargetNames }
  | "--target" :: t :: rest, opts =>
    parseArgs rest { opts with targets := [t] }
  | "--targets" :: ts :: rest, opts =>
    let split := (ts.splitOn ",").filter fun s => !s.isEmpty
    let expanded := if split == ["all"] then allTargetNames else split
    parseArgs rest { opts with targets := expanded }
  | "--out" :: p :: rest, opts =>
    parseArgs rest { opts with out? := some p }
  | "--out-dir" :: d :: rest, opts =>
    parseArgs rest { opts with outDir? := some d }
  | "--sym-prefix" :: pfx :: rest, opts =>
    parseArgs rest { opts with symPrefix := pfx }
  | "--list" :: rest, opts =>
    parseArgs rest { opts with listOnly := true }
  | "--stats" :: rest, opts =>
    parseArgs rest { opts with stats := true }
  | arg :: _, _ =>
    .error s!"unknown argument '{arg}'; {usageMsg}"

def main (args : List String) : IO UInt32 := do
  let opts ←
    match parseArgs args {} with
    | .ok v => pure v
    | .error msg =>
      IO.eprintln msg
      return 2
  if opts.listOnly then
    for t in directTargets do
      IO.println s!"{t.name}\t{t.bytes.size}\t{t.entries.length}\t{t.defaultFile}\t{t.thmName}"
    return 0
  if opts.targets.isEmpty then
    IO.eprintln s!"empty target list; {usageMsg}"
    return 2
  for nm in opts.targets do
    if (findDirectTarget nm).isNone then
      let known := String.intercalate ", " allTargetNames
      IO.eprintln s!"unknown target '{nm}' (expected one of: {known}, all)"
      return 2
  if opts.out?.isSome && opts.outDir?.isSome then
    IO.eprintln s!"conflicting flags --out and --out-dir; {usageMsg}"
    return 2
  if opts.targets.length > 1 && opts.outDir?.isNone then
    IO.eprintln s!"multiple targets require --out-dir <dir>; {usageMsg}"
    return 2
  if let some d := opts.outDir? then
    IO.FS.createDirAll d
  for nm in opts.targets do
    match findDirectTarget nm with
    | none => return 2
    | some td =>
      let asm := renderAsm td opts.symPrefix
      let dest? :=
        match opts.outDir?, opts.out? with
        | some d, _ => some s!"{d}/{td.defaultFile}"
        | none, some p => some p
        | none, none => none
      match dest? with
      | some p =>
        IO.FS.writeFile p asm
        if opts.stats then
          IO.println s!"STATS\t{td.name}\t{td.bytes.size}\t{td.entries.length}\t{p}"
        else
          IO.println <| s!"EmitBRepAsm: wrote {p} " ++
            s!"(target={td.name}, bytes={td.bytes.size}, syms={td.entries.length})"
      | none =>
        IO.print asm
  return 0
