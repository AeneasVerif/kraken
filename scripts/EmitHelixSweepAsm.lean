/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepHelixSweep
import scripts.EmitAsmCommon

/-!
Standalone emitter invoked via `lake env lean --run scripts/EmitHelixSweepAsm.lean`:
emits kernel-verified SysV x86-64 `.byte` machine-code assembly directly from
`NativeBRepHelixSweep.brepHxsImg` (5 exported verified helical rail, thread/coil-spring sweep,
rational `SO(2)` twist-extrusion, and multi-turn seam/AABB certifier symbols,
`<= std3`, `0 sorry`, `0` relocations).

Usage:
  lake env lean --run scripts/EmitHelixSweepAsm.lean [--out <file.S>]
    [--sym-prefix <pfx>] [--stats]
-/

def main (args : List String) : IO UInt32 :=
  let img := LeanQbe.T.Examples.BRep.Amd64.NativeBRepHelixSweep.brepHxsImg
  EmitAsmCommon.runSingle "EmitHelixSweepAsm"
    { name := "helix_sweep"
      thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepHelixSweep.brepHxsReal"
      baseSym := "brep_helix_sweep_img_base"
      bytes := img.text
      entries := img.entries }
    args
