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
  `<target>` : `all-downstream` | `arisca` | `bitblast` | `cec` | `cec-art` | `cec-frontdoor` |
               `cec-frontdoor19` | `cec-bmc` | `cec-witness` | `kissat` | `kissat-plain` |
               `vibesat` | `lcnf-c0`
               (for `common`: `kissat` | `kissat-detreloc`)
-/

set_option autoImplicit false

private def usageText : String := String.intercalate "\n"
  [ "Usage: gen_oracle [--interpreted] <arch> <target> [<out-path> ...]"
  , "  <arch>   : x64 | arm64 | both | common"
  , "  <target> : all-downstream | arisca | bitblast | cec | cec-art | cec-frontdoor |"
  , "             cec-frontdoor19 | cec-bmc | cec-witness | kissat | kissat-plain |"
  , "             vibesat | lcnf-c0"
  , "             (for common: kissat | kissat-finalize | kissat-detreloc)"
  , "  Options  : -h, --help, --interpreted, --out-root <dir>" ]

private def validTargets : List String :=
  [ "all-downstream", "arisca", "bitblast", "cec", "cec-art", "cec-frontdoor"
  , "cec-frontdoor19", "cec-bmc", "cec-witness", "kissat", "kissat-plain", "vibesat", "lcnf-c0" ]

private structure BackendSpec where
  script : String
  exe : String

private def archBackends : String → Option (List BackendSpec)
  | "common" | "neutral" =>
    some [⟨"scripts/GenOracleCommon.lean", "gen_oracle_common"⟩]
  | "x64" | "amd64" =>
    some [⟨"scripts/GenOracleX64.lean", "gen_oracle_x64"⟩]
  | "arm64" | "aarch64" =>
    some [⟨"scripts/GenOracleArm64.lean", "gen_oracle_arm64"⟩]
  | "both" =>
    some [ ⟨"scripts/GenOracleX64.lean", "gen_oracle_x64"⟩
         , ⟨"scripts/GenOracleArm64.lean", "gen_oracle_arm64"⟩ ]
  | _ => none

private def findCompiledExe (exeName : String) : IO (Option System.FilePath) := do
  let appDir := (← IO.appPath).parent
  let candidates : Array System.FilePath := match appDir with
    | some dir => #[dir / exeName, System.FilePath.mk ".lake/build/bin" / exeName]
    | none => #[System.FilePath.mk ".lake/build/bin" / exeName]
  for cand in candidates do
    if ← cand.pathExists then
      return some cand
  return none

private def resolveBackendCmd (interpreted : Bool) (spec : BackendSpec)
    (effTarget : String) (tail : List String) : IO (String × Array String) := do
  if !interpreted then
    if let some bin := (← findCompiledExe spec.exe) then
      return (bin.toString, #[effTarget] ++ tail.toArray)
  let hasLeanPath := match (← IO.getEnv "LEAN_PATH") with
    | some v => !v.isEmpty
    | none => false
  if hasLeanPath then
    return ("lean", #["--run", spec.script, effTarget] ++ tail.toArray)
  else
    return ("lake", #["env", "lean", "--run", spec.script, effTarget] ++ tail.toArray)

private def spawnBackendsParallel (interpreted : Bool) (items : List (BackendSpec × String))
    (tail : List String) : IO Unit := do
  let mut children : Array (IO.Process.Child ⟨.inherit, .inherit, .inherit⟩) := #[]
  for (spec, effTarget) in items do
    let (cmd, cmdArgs) ← resolveBackendCmd interpreted spec effTarget tail
    let child ← IO.Process.spawn { cmd := cmd, args := cmdArgs }
    children := children.push child
  let mut firstErr : UInt32 := 0
  for child in children do
    let rc ← child.wait
    if rc != 0 && firstErr == 0 then
      firstErr := rc
  if firstErr != 0 then
    IO.Process.exit firstErr.toUInt8

def main (args : List String) : IO Unit := do
  if args.any (fun a => a == "-h" || a == "--help") then
    IO.println usageText
    return
  let interpreted := args.contains "--interpreted"
  let cleanArgs := args.filter (· != "--interpreted")
  match cleanArgs with
  | [] => IO.println usageText
  | [arch] =>
    if (archBackends arch).isSome then
      throw (IO.userError s!"missing <target> for arch '{arch}'\n{usageText}")
    throw (IO.userError s!"unknown arch '{arch}'\n{usageText}")
  | arch :: target :: tail =>
    let some backends := archBackends arch
      | throw (IO.userError s!"unknown arch '{arch}'\n{usageText}")
    let isCommon := arch == "common" || arch == "neutral"
    let effTarget ←
      if isCommon then
        if target == "kissat" then pure "kissat-plans"
        else if target == "kissat-finalize" || target == "kissat-detreloc" then pure target
        else
          let msg :=
            s!"unknown common target '{target}' " ++
            s!"(expected 'kissat', 'kissat-finalize', or 'kissat-detreloc')\n" ++
            usageText
          throw (IO.userError msg)
      else
        if !validTargets.contains target then
          throw (IO.userError s!"unknown target '{target}'\n{usageText}")
        pure target
    let splitFinalize := arch == "both" && effTarget == "kissat" && !tail.contains "--no-finalize"
    let runTail := if splitFinalize then tail ++ ["--no-finalize"] else tail
    spawnBackendsParallel interpreted (backends.map (·, effTarget)) runTail
    if splitFinalize then
      let commonSpec : BackendSpec := ⟨"scripts/GenOracleCommon.lean", "gen_oracle_common"⟩
      spawnBackendsParallel interpreted [(commonSpec, "kissat-finalize")] tail
