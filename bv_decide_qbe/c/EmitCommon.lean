module

public import LeanQbe.T.Main
public import LeanQbe.T.Driver
public import LeanQbe.T.Asm.Elf64
public import LeanQbe.T.TopoSort
public import LeanQbe.T.Wasm.Pipeline

/-!
# Shared Emitter & Parameterized Arch Dispatch (`bv_decide_qbe/c/EmitCommon`)

Deduplicates topological Wasm32 lowering (`withTopoGuest`), `compileModule` / parallel
`compileFnFlat`, export validation, ELF64 `.o` / `.s` emission, and target-scoped `lean --stdin`
invocation across `bv_decide_qbe/c/EmitX64.lean` and `bv_decide_qbe/c/EmitArm64.lean`.
-/

set_option autoImplicit false

public section

namespace EmitCommon

open LeanQbe.T LeanQbe.T.Wasm

/-- Per-target build specification inside an architecture emitter (`EmitX64` / `EmitArm64`). -/
structure TargetSpec where
  name : String
  extraImports : List String := []
  extExpr : String := "[]"
  fnsExpr : String
  hintsExpr : String := "[]"
  exports : List String
  relocCheckExpr : String := "EmitCommon.expectNoRelocs"
  supportsAsm : Bool := true
  supportsWasm : Bool := false

/-- Architecture-specific emitter configuration (`x64` / `arm64`). -/
structure ArchSpec where
  arch : String
  scriptName : String
  isaImport : String
  isaExpr : String
  ltExpr : String
  nX : Nat
  elfLowerImport : String
  lowerFn : String
  emitFn : String
  asmImport : String
  asmFormatExpr : String
  targets : List TargetSpec

/-- Compile `fns` in parallel using `Driver.compileFnFlatWith` (`copyWiden := false` for
`AsmV2` ELF compatibility when falling back past stale offline hints; retries single functions
with `enableLate := false` if late passes hit a pre-existing lowering failure). -/
def compileFnsParallel (I : Isa) (lt : LegalTarget) (fns : List Fn)
    (tag : String) : IO (List I.Directive) := do
  let cfg : OptConfig := { copyWiden := false }
  let tasks := fns.map fun f => Task.spawn fun () =>
    let r := Driver.compileFnFlatWith cfg I lt f
    if r.isOk then r else Driver.compileFnFlatWith { cfg with enableLate := false } I lt f
  let mut out : Array I.Directive := #[]
  for t in tasks do
    match t.get with
    | .ok ds => out := out ++ ds.toArray
    | .error e => throw (IO.userError s!"{tag} compileFnFlat failed: {e}")
  pure out.toList

/-- Compile `fns` through `compileModule` and return the lowered directive list.
When pre-baked oracle `hints` are out of sync with the current compiler pipeline, falls back
to `compileFnsParallel` (`Driver.compileFnFlat`). -/
def compileModDirs (I : Isa) (lt : LegalTarget) (nX : Nat) (ext : List (SigEntry × Nat))
    (fns : List Fn) (hints : List I.Hints) (tag : String := "compileModule") :
    IO (List I.Directive) := do
  match compileModule I lt nX ext [] 0 fns hints with
  | .ok (dirs, _) => pure dirs
  | .error _ => compileFnsParallel I lt fns tag

/-- Emit a `.s` file from `compileModule` using `formatBody` and a trailing `GNU-stack` note. -/
def emitAsmFile (I : Isa) (lt : LegalTarget) (nX : Nat) (ext : List (SigEntry × Nat))
    (fns : List Fn) (hints : List I.Hints) (globals : List String)
    (formatBody : List I.Directive → String) (usage : String)
    (args : List String) : IO Unit := do
  let [outPath] := args | throw (IO.userError usage)
  let dirs ← compileModDirs I lt nX ext fns hints
  let globls := String.join (globals.map fun s => s!".globl {s}\n")
  let asm := ".text\n" ++ globls ++ formatBody dirs ++
    ".section .note.GNU-stack,\"\",@progbits\n"
  IO.FS.writeFile outPath asm

/-- Validate zero relocations in a closed object file. -/
def expectNoRelocs : List LeanQbe.T.Asm.ElfReloc → Except String Unit
  | [] => .ok ()
  | rs => .error s!"expected 0 relocations, got {rs.length}"

/-- Validate that every relocation targets `sym` (and at least one relocation is present). -/
def expectOnlyReloc (sym : String) (rs : List LeanQbe.T.Asm.ElfReloc) : Except String Unit :=
  let bad := rs.filter (·.sym != sym)
  if rs.isEmpty || !bad.isEmpty then
    .error s!"expected only '{sym}' relocs, got {rs.map (·.sym)}"
  else .ok ()

/-- Sanity-check non-empty function list, unique function names, and exported ABI symbols. -/
def validateExports (tag : String) (fns : List Fn) (exports : List String) : IO Unit := do
  if fns.isEmpty then
    throw (IO.userError s!"{tag}: empty function list")
  let names := fns.map (·.name)
  if names.eraseDups.length != names.length then
    throw (IO.userError s!"{tag}: duplicate function name in module")
  for exp in exports do
    if !names.contains exp then
      throw (IO.userError s!"{tag}: missing exported function '{exp}'")

/-- Decode, normalize, lower, and topologically sort a checked-bounds Wasm32 guest module. -/
def withTopoGuest (tag wasmPath : String) (k : List Fn → IO Unit) : IO Unit := do
  let bs ← IO.FS.readBinFile wasmPath
  -- Strict checked-bounds Wasm32 lowering (`decodeNormalizeAndLowerWasm`, `.checked` mode only).
  let cfg : WNormConfig := { maxParams := 4, resetSpOnExportedEntry := true }
  match decodeNormalizeAndLowerWasm cfg bs with
  | .error e => throw (IO.userError s!"{tag} decodeNormalizeAndLowerWasm failed: {e}")
  | .ok (wm, mod) =>
    if wm.funcs.isEmpty || wm.funcs.length != mod.fns.length ||
        !wm.funcs.any (·.name == "arisca_wasm_solve_aig") then
      throw (IO.userError
        s!"{tag} unexpected shape: wm={wm.funcs.length}, mod={mod.fns.length}")
    match topoSortFns mod.fns with
    | .error e => throw (IO.userError e)
    | .ok topoFns =>
      let topoMod : Module := { mod with fns := topoFns }
      if !topoMod.checkAcyclic then
        throw (IO.userError s!"{tag} failed Module.checkAcyclic")
      k topoFns

/-- Run lowering, relocation validation, and ELF64 serialization, writing `outPath`. -/
def emitElfFile {LM : Type} (tag outPath : String)
    (lower : Except String LM) (relocsOf : LM → List LeanQbe.T.Asm.ElfReloc)
    (checkRelocs : List LeanQbe.T.Asm.ElfReloc → Except String Unit)
    (emit : LM → Except String ByteArray) : IO Unit := do
  let lm ← match lower with
    | .ok lm => pure lm
    | .error e => throw (IO.userError s!"{tag} lowerDirectives failed: {e}")
  match checkRelocs (relocsOf lm) with
  | .ok () => pure ()
  | .error e => throw (IO.userError s!"{tag} {e}")
  let elf ← match emit lm with
    | .ok bytes => pure bytes
    | .error e => throw (IO.userError s!"{tag} emitElf64 failed: {e}")
  IO.FS.writeBinFile outPath elf

private structure CliOpts where
  help : Bool := false
  dryRun : Bool := false
  target? : Option String := none
  mode? : Option String := none
  wasm? : Option String := none
  out? : Option String := none
  pos : List String := []

private partial def parseCli (usage : String) (o : CliOpts) : List String → IO CliOpts
  | [] => pure o
  | "-h" :: _ | "--help" :: _ => pure { o with help := true }
  | "--dry-run" :: rest => parseCli usage { o with dryRun := true } rest
  | "--obj" :: rest => parseCli usage { o with mode? := some "obj" } rest
  | "--asm" :: rest => parseCli usage { o with mode? := some "asm" } rest
  | "--target" :: t :: rest => parseCli usage { o with target? := some t } rest
  | "--mode" :: m :: rest => parseCli usage { o with mode? := some m } rest
  | "--wasm" :: w :: rest => parseCli usage { o with wasm? := some w } rest
  | "-o" :: out :: rest => parseCli usage { o with out? := some out } rest
  | flag :: rest =>
    if flag.startsWith "-" then
      throw (IO.userError s!"unknown flag: {flag}\n{usage}")
    else
      parseCli usage { o with pos := o.pos ++ [flag] } rest

private def buildChildScript (arch : ArchSpec) (tgt : TargetSpec)
    (mode outPath : String) (wasm? : Option String) : String :=
  let tag := s!"{arch.arch} {tgt.name}"
  let expsLit := reprStr tgt.exports
  if mode == "asm" then
    let imps := ["EmitCommon", arch.isaImport, arch.asmImport] ++ tgt.extraImports
    let impLines := String.join (imps.map fun m => s!"import {m}\n")
    impLines ++
    "\nset_option autoImplicit false\n\n" ++
    "private def runEmit : IO Unit := do\n" ++
    s!"  let fns := {tgt.fnsExpr}\n" ++
    s!"  let hints := {tgt.hintsExpr}\n" ++
    s!"  let globals : List String := {expsLit}\n" ++
    s!"  EmitCommon.validateExports {reprStr tag} fns globals\n" ++
    "  EmitCommon.emitAsmFile\n" ++
    s!"    {arch.isaExpr} {arch.ltExpr} {arch.nX} {tgt.extExpr}\n" ++
    s!"    fns hints globals ({arch.asmFormatExpr}) \"usage\" [{reprStr outPath}]\n\n" ++
    "#eval runEmit\n"
  else
    match wasm? with
    | some wasmPath =>
      let imps := ["EmitCommon", arch.isaImport, arch.elfLowerImport]
      let impLines := String.join (imps.map fun m => s!"import {m}\n")
      impLines ++
      "\nset_option autoImplicit false\n\n" ++
      "private def runEmit : IO Unit := do\n" ++
      s!"  EmitCommon.withTopoGuest {reprStr tag} {reprStr wasmPath} fun topoFns => do\n" ++
      s!"    let exports : List String := {expsLit}\n" ++
      s!"    EmitCommon.validateExports {reprStr tag} topoFns exports\n" ++
      "    let dirs ← EmitCommon.compileFnsParallel\n" ++
      s!"      {arch.isaExpr} {arch.ltExpr} topoFns {reprStr tag}\n" ++
      s!"    EmitCommon.emitElfFile {reprStr tag} {reprStr outPath}\n" ++
      s!"      ({arch.lowerFn} (topoFns.map (·.name)) dirs false true)\n" ++
      s!"      (·.relocs) ({tgt.relocCheckExpr})\n" ++
      s!"      ({arch.emitFn} · (some exports))\n\n" ++
      "#eval runEmit\n"
    | none =>
      let imps := ["EmitCommon", arch.isaImport, arch.elfLowerImport] ++ tgt.extraImports
      let impLines := String.join (imps.map fun m => s!"import {m}\n")
      impLines ++
      "\nset_option autoImplicit false\n\n" ++
      "private def runEmit : IO Unit := do\n" ++
      s!"  let fns := {tgt.fnsExpr}\n" ++
      s!"  let hints := {tgt.hintsExpr}\n" ++
      s!"  let exports : List String := {expsLit}\n" ++
      s!"  EmitCommon.validateExports {reprStr tag} fns exports\n" ++
      "  let dirs ← EmitCommon.compileModDirs\n" ++
      s!"    {arch.isaExpr} {arch.ltExpr} {arch.nX} {tgt.extExpr} fns hints {reprStr tag}\n" ++
      s!"  EmitCommon.emitElfFile {reprStr tag} {reprStr outPath}\n" ++
      s!"    ({arch.lowerFn} (fns.map (·.name)) dirs false true)\n" ++
      s!"    (·.relocs) ({tgt.relocCheckExpr})\n" ++
      s!"    ({arch.emitFn} · (some exports))\n\n" ++
      "#eval runEmit\n"

private def runLeanStdin (src : String) : IO (UInt32 × String × String) := do
  let child ← IO.Process.spawn {
    cmd := (← IO.appPath).toString
    args := #["--stdin"]
    stdin := .piped
    stdout := .piped
    stderr := .piped
  }
  let child ← do
    let (stdin, child) ← child.takeStdin
    stdin.putStr src
    stdin.flush
    pure child
  let outTask ← IO.asTask child.stdout.readToEnd
  let errTask ← IO.asTask child.stderr.readToEnd
  let rc ← child.wait
  let out ← IO.ofExcept outTask.get
  let err ← IO.ofExcept errTask.get
  pure (rc, out, err)

/-- Shared target table parameterized by `archDir` (`"Amd64"` or `"Arm64"`). -/
def standardTargets (archDir : String) : List TargetSpec :=
  [ { name := "kissat"
      extraImports := [s!"LeanQbe.T.Examples.Bitblast.Build.{archDir}.KEmitData"]
      fnsExpr := s!"LeanQbe.T.Examples.Bitblast.Build.{archDir}.KEmitData.fns"
      hintsExpr := s!"LeanQbe.T.Examples.Bitblast.Build.{archDir}.KEmitData.hints"
      exports := ["bv_solve_bytes"] }
  , { name := "arisca"
      extraImports :=
        [ "LeanQbe.T.Examples.Arisca.WasmFull.Module"
        , s!"LeanQbe.T.Examples.Bitblast.Build.{archDir}.AEmitData" ]
      extExpr := "[(LeanQbe.T.Examples.Arisca.WasmFull.wasmGuestExtern.sig, 30720)]"
      fnsExpr := s!"LeanQbe.T.Examples.Bitblast.Build.{archDir}.AEmitData.fns"
      hintsExpr := s!"LeanQbe.T.Examples.Bitblast.Build.{archDir}.AEmitData.hints"
      exports :=
        [ "bv_solve_bytes_arisca"
        , "arisca_full_solve_and_check_aig"
        , "arisca_full_solve_and_check_bytes"
        , "arisca_check_bytes" ]
      relocCheckExpr := "EmitCommon.expectOnlyReloc \"arisca_wasm_solve_aig\"" }
  , { name := "arisca_guest"
      extraImports :=
        [ "LeanQbe.T.Examples.Arisca.Build.GuestEmit"
        , s!"LeanQbe.T.Examples.Arisca.Build.Oracle.{archDir}.WasmGuestHints" ]
      fnsExpr := "LeanQbe.T.Examples.Arisca.Build.GuestEmit.fns"
      hintsExpr := s!"LeanQbe.T.Examples.Arisca.Build.Oracle.{archDir}.WasmGuestHints.hints"
      exports := ["arisca_wasm_solve_aig"]
      supportsAsm := false
      supportsWasm := true }
  , { name := "cec"
      extraImports := [s!"LeanQbe.T.Examples.Cec.Build.{archDir}.EmitData"]
      fnsExpr := s!"LeanQbe.T.Examples.Cec.Build.{archDir}.EmitData.fns"
      hintsExpr := s!"LeanQbe.T.Examples.Cec.Build.{archDir}.EmitData.hints"
      exports :=
        [ "cec_init_ctx"
        , "cec_run_ctx"
        , "cec_check_bytes"
        , "cec_eval_orig_cex"
        , "cec_compute_layout" ] } ]

/-- Shared CLI entrypoint for `EmitX64.lean` and `EmitArm64.lean`. -/
def runArchMain (arch : ArchSpec) (args : List String) : IO Unit := do
  let targetNames := String.intercalate "|" (arch.targets.map (·.name))
  let usage :=
    s!"usage: {arch.scriptName} [--target] <{targetNames}> " ++
    "[--mode obj|asm | --obj | --asm] [--wasm <in.wasm>] [--dry-run] [-o] <out>"
  let opts ← parseCli usage {} args
  if opts.help then
    IO.println usage
    return ()
  let (tgtName, mode?, wasm?, outPath) ← match opts.target?, opts.out?, opts.pos with
    | some t, some o, [] => pure (t, opts.mode?, opts.wasm?, o)
    | some t, none, [o] => pure (t, opts.mode?, opts.wasm?, o)
    | some t, none, [a, o] =>
      if opts.mode?.isNone && (a == "obj" || a == "asm") then
        pure (t, some a, opts.wasm?, o)
      else if opts.wasm?.isNone && t == "arisca_guest" then
        pure (t, opts.mode?, some a, o)
      else throw (IO.userError usage)
    | none, some o, [t] => pure (t, opts.mode?, opts.wasm?, o)
    | none, none, [t, o] => pure (t, opts.mode?, opts.wasm?, o)
    | none, none, [t, m, o] => pure (t, some m, opts.wasm?, o)
    | _, _, _ => throw (IO.userError usage)
  let some tgt := arch.targets.find? (·.name == tgtName)
    | throw (IO.userError s!"unknown target '{tgtName}' (expected {targetNames})")
  let mode := mode?.getD "obj"
  if mode != "obj" && mode != "asm" then
    throw (IO.userError s!"unknown mode '{mode}' (expected obj | asm)")
  if mode == "asm" && !tgt.supportsAsm then
    throw (IO.userError s!"target '{tgt.name}' does not support asm mode")
  if wasm?.isSome && (!tgt.supportsWasm || mode != "obj") then
    throw (IO.userError s!"--wasm is only supported for arisca_guest in obj mode")
  let src := buildChildScript arch tgt mode outPath wasm?
  if opts.dryRun then
    IO.print src
    return ()
  let (rc, out, err) ← runLeanStdin src
  if rc != 0 then
    throw (IO.userError s!"{arch.arch} {tgt.name} ({mode}) failed (exit {rc}):\n{err}{out}")

end EmitCommon
