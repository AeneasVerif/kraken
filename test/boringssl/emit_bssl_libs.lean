/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Dual-Arch BoringSSL ELF64 Object Emitter CLI (`emit_bssl_libs.lean`)

Arch-free Lean 4 CLI accepting `--arch=x64|arm64`, `--mode=full|crypto|ssl`, and `--out=<path>`,
dispatching to the strictly Strategy-A arch-isolated backend emitters
`emit_bssl_libs_x64.lean` (0 Arm64 imports) and `emit_bssl_libs_arm64.lean` (0 X64 imports).

Strategy A requires X64 (`Kraken.X64.Syntax`) and AArch64 (`Kraken.AArch64.Syntax`) not to be
co-imported into the same Lean environment; this lightweight driver preserves a single uniform CLI
while respecting strict arch isolation.
-/

private structure CliConfig where
  arch : String := "x64"
  mode : String := "full"
  outPath : Option String := none
  scriptDir : Option String := none

private def normArch (s : String) : Except String String :=
  match s.toLower with
  | "x64" | "x86_64" | "amd64" => .ok "x64"
  | "arm64" | "aarch64" => .ok "arm64"
  | other => .error s!"unsupported --arch '{other}' (expected x64|arm64)"

private def normMode (s : String) : Except String String :=
  match s.toLower with
  | "full" => .ok "full"
  | "crypto" => .ok "crypto"
  | "ssl" => .ok "ssl"
  | other => .error s!"unsupported --mode '{other}' (expected full|crypto|ssl)"

private def parseArgs (args : List String) (cfg : CliConfig := {}) : Except String CliConfig :=
  match args with
  | [] => .ok cfg
  | a :: rest =>
    if a == "--arch" then
      match rest with
      | v :: tail => do parseArgs tail { cfg with arch := ← normArch v }
      | [] => .error "missing value after --arch"
    else if a.startsWith "--arch=" then
      do parseArgs rest { cfg with arch := ← normArch (a.drop 7).toString }
    else if a == "--mode" then
      match rest with
      | v :: tail => do parseArgs tail { cfg with mode := ← normMode v }
      | [] => .error "missing value after --mode"
    else if a.startsWith "--mode=" then
      do parseArgs rest { cfg with mode := ← normMode (a.drop 7).toString }
    else if a == "--out" then
      match rest with
      | v :: tail => parseArgs tail { cfg with outPath := some v }
      | [] => .error "missing value after --out"
    else if a.startsWith "--out=" then
      parseArgs rest { cfg with outPath := some (a.drop 6).toString }
    else if a == "--script-dir" then
      match rest with
      | v :: tail => parseArgs tail { cfg with scriptDir := some v }
      | [] => .error "missing value after --script-dir"
    else if a.startsWith "--script-dir=" then
      parseArgs rest { cfg with scriptDir := some (a.drop 13).toString }
    else if a.startsWith "-" then
      .error s!"unknown flag '{a}' (usage: --arch=x64|arm64 --mode=full|crypto|ssl --out=<path>)"
    else
      parseArgs rest { cfg with outPath := some a }

private def findBackendScript (cfg : CliConfig) (fname : String) : IO System.FilePath := do
  let envDir ← IO.getEnv "BSSL_EMIT_DIR"
  let cands : List System.FilePath :=
    (match cfg.scriptDir with | some d => [System.FilePath.mk d / fname] | none => []) ++
    (match envDir with | some d => [System.FilePath.mk d / fname] | none => []) ++
    [ System.FilePath.mk "test" / "boringssl" / fname
    , System.FilePath.mk fname ]
  for p in cands do
    if ← p.pathExists then
      return p
  throw <| IO.userError s!"unable to locate backend emitter '{fname}' (pass --script-dir=<dir>)"

def main (args : List String) : IO Unit := do
  let cfg ← match parseArgs args with
    | .ok c => pure c
    | .error e => throw <| IO.userError e
  let fname := s!"emit_bssl_libs_{cfg.arch}.lean"
  let scriptPath ← findBackendScript cfg fname
  let outPath := cfg.outPath.getD s!"bssl_{cfg.mode}_{cfg.arch}.o"
  let leanBin ← IO.appPath
  let child ← IO.Process.output
    { cmd := leanBin.toString
      args := #["--run", scriptPath.toString, s!"--mode={cfg.mode}", s!"--out={outPath}"] }
  if child.exitCode != 0 then
    throw <| IO.userError s!"{fname} failed (exit={child.exitCode}):\n{child.stdout}{child.stderr}"
  if !child.stdout.isEmpty then
    IO.print child.stdout
