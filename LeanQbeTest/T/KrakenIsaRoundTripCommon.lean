/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean
public import LeanQbe.T.Driver
public import LeanQbe.T.Examples.Programs
meta import Lean
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Examples.Programs

/-!
# Shared Arch-Free Printer/Parser Round-Trip Runner (`KrakenIsaRoundTripCommon`)

Architecture-neutral (`0` Amd64/Arm64/Kraken ISA imports) `.p2align` line stripper, duplicate
program filter, and `Driver.compileFns` -> plain/aligned assembly round-trip harness shared by
`KrakenIsaRoundTripX64Test` and `KrakenIsaRoundTripArm64Test`.
-/

set_option autoImplicit false

public section
namespace LeanQbeTest.T.KrakenIsaRoundTripCommon

open Lean Meta LeanQbe.T

meta def stripAlignLinesOf (drops : List String) (asm : String) : String :=
  "\n".intercalate <| (asm.splitOn "\n").filter fun ln => !drops.contains ln.trimAscii.toString

meta def dedupProgs : List (String × List Fn) → List String → List (String × List Fn)
  | [], _ => []
  | (nm, fs) :: rest, seen =>
    let key := String.intercalate "," (fs.map (·.name))
    if seen.contains key then dedupProgs rest seen
    else (nm, fs) :: dedupProgs rest (key :: seen)

meta def runIsaRoundTripSuites (suiteName : String) (isa : Isa) [BEq isa.Directive]
    (lt : LegalTarget) (drops : List String)
    (printPlain printAligned : List isa.Directive → String)
    (parseAsm : String → MetaM (List isa.Directive))
    (extraSuite : String × List Fn) : MetaM Unit := do
  let suites := dedupProgs LeanQbe.T.programs [] ++ [extraSuite]
  let mut totalDirs := 0
  for (name, fs) in suites do
    let inl := (Module.optInline { fns := fs }).fns
    let ds ← match Driver.compileFns isa lt inl with
      | .ok d => pure d
      | .error e => throwError "compile failed for {name}: {e}"
    let plainAsm := printPlain ds
    let stripped := stripAlignLinesOf drops (printAligned ds)
    if stripped != plainAsm then
      throwError "{suiteName}: stripped aligned != plain for {name}"
    if (← parseAsm plainAsm) != ds then
      throwError "{suiteName}: plain round-trip mismatch in {name}"
    if (← parseAsm stripped) != ds then
      throwError "{suiteName}: aligned round-trip mismatch in {name}"
    totalDirs := totalDirs + ds.length
  IO.println s!"OK ({suiteName}): {suites.length} suites, {totalDirs} dirs round-tripped"

end LeanQbeTest.T.KrakenIsaRoundTripCommon
