/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbe.T.Examples.BRep.Query.Ref.EmitC
import LeanQbe.T.Examples.BRep.Query.Ref.Demos

/-!
Standalone zero-IR PHOAS-to-C11 emitter invoked via:
  `lake env lean --run scripts/EmitBRepQueryC.lean --out-dir <dir>`

Emits the four canonical B-Rep Query demo C11 translation units:
  * `demo_bracket.c` (with `#validRange` `(0, 20)`)
  * `demo_flange.c` (with dual `ℚ(√2)` & `ℚ(√5)` `forEachPoint2D` countersunk holes)
  * `demo_kissing_pipes.c` (with `theTouchLine` & `theTouchFace`)
  * `demo_tight_clearance.c` (exact `10⁻⁸` mm two-shell union)
-/

open LeanQbe.T.Examples.BRep.Query.Ref

private def parseOutDir : List String → Option String → Except String String
  | [], some dir => .ok dir
  | [], none =>
    .error "missing required argument `--out-dir <dir>`"
  | "--out-dir" :: dir :: rest, _ => parseOutDir rest (some dir)
  | arg :: _, _ =>
    .error <| s!"unknown argument '{arg}'; " ++
      "usage: EmitBRepQueryC.lean --out-dir <dir>"

def main (args : List String) : IO UInt32 := do
  let outDir ←
    match parseOutDir args none with
    | .ok d => pure d
    | .error msg =>
      IO.eprintln msg
      return 2
  IO.FS.createDirAll outDir
  let halfEps : Rat := (1 : Rat) / (200000000 : Rat)
  let files : List (String × String) :=
    [ ("demo_bracket.c",
        emitDemoFile "bracket" bracketDemo
          (probeIn? := some ⟨30, 10, 3⟩)
          (probeOut? := some ⟨10, 10, 3⟩)
          (vr? := some bracketValidRange)),
      ("demo_flange.c",
        emitDemoFile "flange" flangeDemo
          (probeIn? := some ⟨20, 0, 4⟩)
          (probeOut? := some ⟨0, 0, 4⟩)),
      ("demo_kissing_pipes.c",
        emitDemoFile "kissing_pipes" kissingPipesDemo
          (probeIn? := some ⟨0, 0, 10⟩)
          (probeOut? := some ⟨0, 0, 30⟩)),
      ("demo_tight_clearance.c",
        emitDemoFile "tight_clearance" tightClearanceDemo
          (probeIn? := some ⟨5, 5, 5⟩)
          (probeOut? := some ⟨(10 : Rat) + halfEps, 5, 5⟩)) ]
  for (fname, content) in files do
    let path : System.FilePath := System.FilePath.mk outDir / fname
    IO.FS.writeFile path content
    IO.println s!"EmitBRepQueryC: wrote {path} ({content.length} bytes)"
  return 0
