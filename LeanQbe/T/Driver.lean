module

public import LeanQbe.T.Examples.Programs
public import LeanQbe.T.Main
public import LeanQbe.T.MainFlat
public import LeanQbe.T.PrintQbe
public import LeanQbe.T.Spill

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Driver

/-! # Target-Generic CLI Driver

Target-parameterized entrypoint matching `LeanQbe.Driver` without importing any
architecture backend. Note that SIMD-only programs (such as `chacha20`) cleanly
fail `--il` with exit code `1` because `PrintQbe` only lowers scalar QBE IL.
-/

/-- Emit the `.text` section header, `.globl` declarations for each function,
and target assembly directives. -/
def emitAsm {I : Isa} (printCode : List I.Directive → String)
    (fs : List Fn) (code : List I.Directive) : String :=
  ".text\n" ++ String.join (fs.map fun f => s!".globl {f.name}\n") ++ printCode code

/-- Look up a program by name, run a fallible emitter, and write stdout/stderr
with matching exit codes (`0` on success, `1` on compile/print error, `2` if unknown). -/
def runProgram (tool name : String)
    (emit : List Fn → Except String String) : IO UInt32 :=
  match programs.lookup name with
  | none => do
    IO.eprintln s!"{tool}: unknown program {name} (try --list)"
    pure 2
  | some fs =>
    match emit fs with
    | .ok out => do
      IO.print out
      pure 0
    | .error e => do
      IO.eprintln s!"{tool}: {e}"
      pure 1

/-- Materialize `fn.body` once into a concrete `TFlat`-backed `Fn` (kept for compatibility with
external bench drivers). -/
def matFn (fn : Fn) : Fn :=
  let tf := reifyFunc fn.body
  ⟨fn.name, fn.as, fn.rs, denoteFunc tf⟩

/-- Reify a PHOAS `Fn` once into a first-order `TFlatFn`. -/
def toFlatFn (fn : Fn) : TFlatFn :=
  ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩

/-- Lower a single function through the first-order `TFlat` pipeline (`reifyFunc → earlyOptFlat →
`midStageFlat → Spill.hints → TFlat.ext → Rega.lowerFlatFn`), sharing `midStageFlat` across
`Spill.hints`, `TFlat.ext`, and `Rega.lowerFlatFn` (matching `LeanQbe.T.compileFlatFn`). -/
def compileFnFlat (I : Isa) (lt : LegalTarget) (f : Fn) :
    Except String (List I.Directive) :=
  let ff := toFlatFn f
  if !ff.wfCheck then .error s!"{f.name}: flat wfCheck failed"
  else
    let mf := midStageFlat lt (earlyOptFlat ff)
    let h := Spill.hints I mf.toFn
    match Rega.lowerFlatFn I h (TFlat.ext mf.body) mf with
    | .ok c => .ok (I.postPair c)
    | .error e => .error s!"{f.name}: {e}"

/-- Lower each function through the first-order `TFlat` pipeline (`reifyFunc → earlyOptFlat →
`midStageFlat → Spill.hints → Rega.lowerFlatFn`), eliminating PHOAS runtime overhead. -/
def compileFns (I : Isa) (lt : LegalTarget) :
    List Fn → Except String (List I.Directive)
  | [] => .ok []
  | f :: fs =>
    match compileFnFlat I lt f, compileFns I lt fs with
    | .ok c, .ok cs => .ok (c ++ cs)
    | .error e, _ => .error e
    | _, .error e => .error e

/-- Output mode for the CLI driver. -/
inductive EmitMode where
  | asm
  | obj
  deriving DecidableEq

/-- Parsed CLI action for `LeanQbe.T.Driver`. -/
inductive CliAction where
  | list
  | il (name : String)
  | compile (mode : EmitMode) (out? : Option String) (name : String)

def parseCliArgsAux (tool : String) (mode : EmitMode) (out? prog? : Option String) :
    List String → Except String CliAction
  | [] =>
    match prog? with
    | none =>
      .error s!"usage: {tool} [--emit=asm|--emit=obj] [-o <out>] <program> | --il <p> | --list"
    | some name =>
      if mode == .obj && out?.isNone then
        .error s!"{tool}: --emit=obj requires -o <out.o>"
      else
        .ok (.compile mode out? name)
  | "--emit=asm" :: xs => parseCliArgsAux tool .asm out? prog? xs
  | "--emit=obj" :: xs => parseCliArgsAux tool .obj out? prog? xs
  | "--emit" :: "asm" :: xs => parseCliArgsAux tool .asm out? prog? xs
  | "--emit" :: "obj" :: xs => parseCliArgsAux tool .obj out? prog? xs
  | "-o" :: path :: xs =>
    if out?.isSome then .error s!"{tool}: duplicate -o flag"
    else parseCliArgsAux tool mode (some path) prog? xs
  | ["-o"] => .error s!"{tool}: -o requires an output path"
  | flag :: xs =>
    if flag.startsWith "-" then .error s!"{tool}: unknown option '{flag}'"
    else if prog?.isSome then .error s!"{tool}: unexpected extra program argument '{flag}'"
    else parseCliArgsAux tool mode out? (some flag) xs

def parseCliArgs (tool : String) : List String → Except String CliAction
  | ["--list"] => .ok .list
  | ["--il", name] => .ok (.il name)
  | rest => parseCliArgsAux tool .asm none none rest

/-- Run the target-generic CLI with an optional ELF64 `.o` emitter callback (`--emit=obj`).
Supported modes: `--list`, `--il <program>`, and `[--emit=asm|--emit=obj] [-o <out>] <program>`. -/
def mainWithObj (tool : String) (I : Isa) (lt : LegalTarget)
    (printCode : List I.Directive → String)
    (emitObj : List String → List I.Directive → Except String ByteArray)
    (args : List String) : IO UInt32 :=
  match parseCliArgs tool args with
  | .error msg => do
    IO.eprintln msg
    pure 2
  | .ok .list => do
    for (n, _) in programs do
      IO.println n
    pure 0
  | .ok (.il name) =>
    runProgram tool name fun fs => (· ++ "\n") <$> PrintQbe.fns fs
  | .ok (.compile .asm out? name) =>
    match programs.lookup name with
    | none => do
      IO.eprintln s!"{tool}: unknown program {name} (try --list)"
      pure 2
    | some fs =>
      let fs' := (Module.optInline { fns := fs }).fns
      match emitAsm printCode fs' <$> compileFns I lt fs' with
      | .ok out => do
        match out? with
        | some path => IO.FS.writeFile path out
        | none => IO.print out
        pure 0
      | .error e => do
        IO.eprintln s!"{tool}: {e}"
        pure 1
  | .ok (.compile .obj out? name) =>
    match programs.lookup name, out? with
    | none, _ => do
      IO.eprintln s!"{tool}: unknown program {name} (try --list)"
      pure 2
    | some fs, some path =>
      let fs' := (Module.optInline { fns := fs }).fns
      let globals := fs'.map (·.name)
      let res := do
        let code ← compileFns I lt fs'
        emitObj globals code
      match res with
      | .ok bytes => do
        IO.FS.writeBinFile path bytes
        pure 0
      | .error e => do
        IO.eprintln s!"{tool}: {e}"
        pure 1
    | some _, none => do
      IO.eprintln s!"{tool}: --emit=obj requires -o <out.o>"
      pure 2

/-- Run the target-generic CLI: `--list`, `--il <program>`, or `<program>`. -/
def main (tool : String) (I : Isa) (lt : LegalTarget)
    (printCode : List I.Directive → String) (args : List String) : IO UInt32 :=
  mainWithObj tool I lt printCode
    (fun _ _ => .error s!"{tool}: --emit=obj is not supported by this driver") args

end LeanQbe.T.Driver
