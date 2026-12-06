/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Unified Offline Build Oracle CLI (`scripts/GenOracle.lean`)

Single entrypoint replacing the 12 per-ISA `*Oracle{X64,Arm64}.lean` CLIs and the
arch-neutral `scripts/KissatOracle.lean` CLI. Delegates to `scripts/GenOracleX64.lean`
or `scripts/GenOracleArm64.lean` so `Kraken.X64` and `Kraken.AArch64` stay in isolated
Lean environments.

Usage:
  `lake env lean --run scripts/GenOracle.lean <arch> <target> [<out-path>]`
  `<arch>`   : `x64` | `arm64` | `common`
  `<target>` : `arisca` | `bitblast` | `cec` | `cec-art` | `kissat` | `kissat-plain`
               (for `common`: `kissat` emits arch-neutral plans & exports)
-/

set_option autoImplicit false

private def usageText : String := String.intercalate "\n"
  [ "Usage: lake env lean --run scripts/GenOracle.lean <arch> <target> [<out-path>]"
  , "  <arch>   : x64 | arm64 | common"
  , "  <target> : arisca | bitblast | cec | cec-art | kissat | kissat-plain"
  , "             (for common: kissat)"
  , "  Options  : -h, --help" ]

private def validTargets : List String :=
  ["arisca", "bitblast", "cec", "cec-art", "kissat", "kissat-plain"]

private def archScript : String → Option String
  | "x64" | "amd64" | "common" | "neutral" => some "scripts/GenOracleX64.lean"
  | "arm64" | "aarch64" => some "scripts/GenOracleArm64.lean"
  | _ => none

def main (args : List String) : IO Unit := do
  if args.any (fun a => a == "-h" || a == "--help") then
    IO.println usageText
    return
  match args with
  | [] => IO.println usageText
  | [arch] =>
    if (archScript arch).isSome then
      throw (IO.userError s!"missing <target> for arch '{arch}'\n{usageText}")
    throw (IO.userError s!"unknown arch '{arch}'\n{usageText}")
  | arch :: target :: tail =>
    let some script := archScript arch
      | throw (IO.userError s!"unknown arch '{arch}'\n{usageText}")
    let isCommon := arch == "common" || arch == "neutral"
    let effTarget ←
      if isCommon then
        if target == "kissat" then pure "kissat-plans"
        else
          let msg := s!"unknown common target '{target}' (expected 'kissat')\n{usageText}"
          throw (IO.userError msg)
      else
        if !validTargets.contains target then
          throw (IO.userError s!"unknown target '{target}'\n{usageText}")
        pure target
    let hasLeanPath := match (← IO.getEnv "LEAN_PATH") with
      | some v => !v.isEmpty
      | none => false
    let (cmd, cmdArgs) :=
      if hasLeanPath then ("lean", #["--run", script, effTarget] ++ tail.toArray)
      else ("lake", #["env", "lean", "--run", script, effTarget] ++ tail.toArray)
    let child ← IO.Process.spawn { cmd := cmd, args := cmdArgs }
    let rc ← child.wait
    if rc != 0 then
      IO.Process.exit rc.toUInt8
