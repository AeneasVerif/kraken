/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Unified Offline Build Oracle CLI (`scripts/GenOracle.lean`)

Single entrypoint delegating to `scripts/GenOracleX64.lean` and/or `scripts/GenOracleArm64.lean`
so `Kraken.X64` and `Kraken.AArch64` stay in isolated Lean environments.

Usage:
  `lake env lean --run scripts/GenOracle.lean <arch> <target> [<out-path> ...]`
  `<arch>`   : `x64` | `arm64` | `both` | `common`
  `<target>` : `arisca` | `bitblast` | `cec` | `cec-art` | `cec-frontdoor` | `kissat` |
               `kissat-plain` | `vibesat` | `lcnf-c0`
               (for `common`: `kissat` | `kissat-detreloc`)
-/

set_option autoImplicit false

private def usageText : String := String.intercalate "\n"
  [ "Usage: lake env lean --run scripts/GenOracle.lean <arch> <target> [<out-path> ...]"
  , "  <arch>   : x64 | arm64 | both | common"
  , "  <target> : arisca | bitblast | cec | cec-art | cec-frontdoor | kissat |"
  , "             kissat-plain | vibesat | lcnf-c0"
  , "             (for common: kissat | kissat-detreloc)"
  , "  Options  : -h, --help" ]

private def validTargets : List String :=
  [ "arisca", "bitblast", "cec", "cec-art", "cec-frontdoor"
  , "kissat", "kissat-plain", "vibesat", "lcnf-c0" ]

private def archScripts : String → Option (List String)
  | "common" | "neutral" => some ["scripts/GenOracleCommon.lean"]
  | "x64" | "amd64" => some ["scripts/GenOracleX64.lean"]
  | "arm64" | "aarch64" => some ["scripts/GenOracleArm64.lean"]
  | "both" => some ["scripts/GenOracleX64.lean", "scripts/GenOracleArm64.lean"]
  | _ => none

private def runLeanScript (script effTarget : String) (tail : List String) : IO Unit := do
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

def main (args : List String) : IO Unit := do
  if args.any (fun a => a == "-h" || a == "--help") then
    IO.println usageText
    return
  match args with
  | [] => IO.println usageText
  | [arch] =>
    if (archScripts arch).isSome then
      throw (IO.userError s!"missing <target> for arch '{arch}'\n{usageText}")
    throw (IO.userError s!"unknown arch '{arch}'\n{usageText}")
  | arch :: target :: tail =>
    let some scripts := archScripts arch
      | throw (IO.userError s!"unknown arch '{arch}'\n{usageText}")
    let isCommon := arch == "common" || arch == "neutral"
    let effTarget ←
      if isCommon then
        if target == "kissat" then pure "kissat-plans"
        else if target == "kissat-detreloc" then pure "kissat-detreloc"
        else
          let msg :=
            s!"unknown common target '{target}' (expected 'kissat' or 'kissat-detreloc')\n" ++
            usageText
          throw (IO.userError msg)
      else
        if !validTargets.contains target then
          throw (IO.userError s!"unknown target '{target}'\n{usageText}")
        pure target
    for script in scripts do
      runLeanScript script effTarget tail
