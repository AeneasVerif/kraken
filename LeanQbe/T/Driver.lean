module

public import LeanQbe.T.Examples.Programs
public import LeanQbe.T.Main
public import LeanQbe.T.MainFlat
public import LeanQbe.T.PrintC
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

/-- Materialize `fn.body` once into a concrete `TFlat`-backed `Fn` (alias for `Fn.renorm`, kept
for compatibility with external bench drivers). -/
abbrev matFn : Fn → Fn := Fn.renorm

/-- Reify a PHOAS `Fn` once into a first-order `TFlatFn`. -/
def toFlatFn (fn : Fn) : TFlatFn :=
  ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩

/-- Apply one comma-separated `--opt-flags` token to an `OptConfig`. -/
def applyOptFlag (cfg : OptConfig) (rawTok : String) : Except String OptConfig :=
  let tok := rawTok.trimAscii.toString
  if tok.isEmpty then .ok cfg
  else
    match tok with
    | "o0" | "O0" => .ok OptConfig.o0
    | "o1" | "O1" => .ok OptConfig.o1
    | "o2" | "O2" => .ok OptConfig.o2
    | "o3" | "O3" => .ok OptConfig.o3
    | "early" => .ok { cfg with enableEarly := true }
    | "no-early" => .ok { cfg with enableEarly := false }
    | "late" => .ok { cfg with enableLate := true }
    | "no-late" => .ok { cfg with enableLate := false }
    | "skip-leaf-loop" => .ok { cfg with skipLeafLoopPasses := true }
    | "no-skip-leaf-loop" => .ok { cfg with skipLeafLoopPasses := false }
    | "if-opt" => .ok { cfg with ifOpt := true }
    | "no-if-opt" => .ok { cfg with ifOpt := false }
    | "simplify-group" => .ok { cfg with simplifyGroup := true }
    | "no-simplify-group" => .ok { cfg with simplifyGroup := false }
    | "peel" => .ok { cfg with peel := true }
    | "no-peel" => .ok { cfg with peel := false }
    | "zero-peel" => .ok { cfg with zeroPeel := true }
    | "no-zero-peel" => .ok { cfg with zeroPeel := false }
    | "dce-p" => .ok { cfg with dceP := true }
    | "no-dce-p" => .ok { cfg with dceP := false }
    | "div-const" => .ok { cfg with divConst := true }
    | "no-div-const" => .ok { cfg with divConst := false }
    | "mem-load" => .ok { cfg with memLoad := true }
    | "no-mem-load" => .ok { cfg with memLoad := false }
    | "load-gather" => .ok { cfg with loadGather := true }
    | "no-load-gather" => .ok { cfg with loadGather := false }
    | "assume-bits" => .ok { cfg with assumeBits := true }
    | "no-assume-bits" => .ok { cfg with assumeBits := false }
    | "assume-elim" => .ok { cfg with assumeElim := true }
    | "no-assume-elim" => .ok { cfg with assumeElim := false }
    | "dead-load-elim" => .ok { cfg with deadLoadElim := true }
    | "no-dead-load-elim" => .ok { cfg with deadLoadElim := false }
    | "copy-widen" => .ok { cfg with copyWiden := true }
    | "no-copy-widen" => .ok { cfg with copyWiden := false }
    | "addr-range" => .ok { cfg with addrRange := true }
    | "no-addr-range" => .ok { cfg with addrRange := false }
    | "gvn" => .ok { cfg with gvn := true }
    | "no-gvn" => .ok { cfg with gvn := false }
    | "licm" => .ok { cfg with licm := true }
    | "no-licm" => .ok { cfg with licm := false }
    | "loop-rotate" => .ok { cfg with loopRotate := true }
    | "no-loop-rotate" => .ok { cfg with loopRotate := false }
    | "path-cond" => .ok { cfg with pathCond := true }
    | "no-path-cond" => .ok { cfg with pathCond := false }
    | "cond-thread" => .ok { cfg with condThread := true }
    | "no-cond-thread" => .ok { cfg with condThread := false }
    | "tail-dup" => .ok { cfg with tailDup := true }
    | "no-tail-dup" => .ok { cfg with tailDup := false }
    | "merge-rets" => .ok { cfg with mergeRets := true }
    | "no-merge-rets" => .ok { cfg with mergeRets := false }
    | _ =>
      match tok.splitOn "=" with
      | [k, v] =>
        match v.toNat? with
        | none => .error s!"invalid numeric value '{v}' in --opt-flags '{tok}'"
        | some n =>
          match k with
          | "dce-rounds" => .ok { cfg with dcePRounds := n }
          | "peel-max-size" => .ok { cfg with peelMaxSize := n }
          | "peel-budget" => .ok { cfg with peelBudget := n }
          | "zero-peel-budget" => .ok { cfg with zeroPeelBudget := n }
          | "late-tail-min-size" => .ok { cfg with lateTailMinSize := n }
          | "path-cond-min-size" => .ok { cfg with pathCondMinSize := n }
          | _ => .error s!"unknown --opt-flags key '{k}'"
      | _ => .error s!"unknown --opt-flags token '{tok}'"

/-- Parse a comma-separated `--opt-flags` specification on top of `base`. -/
def parseOptFlags (base : OptConfig) (spec : String) : Except String OptConfig :=
  (spec.splitOn ",").foldlM applyOptFlag base

/-- Lower a first-order `TFlatFn` under `cfg : OptConfig` (`earlyOptFlatWith →
midStageFlatWithCfgTables → Spill.hints → TFlat.ext → Rega.lowerFlatFnTables`), returning both
the post-paired target directives and any deduplicated `CallTable`s referenced by the body. -/
def compileTFlatFnTablesWith (cfg : OptConfig) (I : Isa) (lt : LegalTarget)
    (ff : TFlatFn) (checkWf : Bool := true) :
    Except String (List I.Directive × List CallTable) :=
  if checkWf && !ff.wfCheck then .error s!"{ff.name}: flat wfCheck failed"
  else
    let mf := midStageFlatWithCfgTables cfg lt [] (earlyOptFlatWith cfg ff)
    let h := Spill.hints I mf.toFn
    let tbls := TFlat.tables mf.body
    match Rega.lowerFlatFnTables I h (TFlat.ext mf.body) mf tbls with
    | .ok c => .ok (I.postPair c, tbls)
    | .error e => .error s!"{ff.name}: {e}"

/-- Config-parameterized single-function first-order lowering (`reifyFunc → earlyOptFlatWith →
`midStageFlatWithCfgTables → Spill.hints → TFlat.ext → Rega.lowerFlatFnTables`). -/
def compileFnFlatWith (cfg : OptConfig) (I : Isa) (lt : LegalTarget) (f : Fn) :
    Except String (List I.Directive) :=
  (compileTFlatFnTablesWith cfg I lt (toFlatFn f)).map (·.1)

/-- Lower a single function through the first-order `TFlat` pipeline (`reifyFunc → earlyOptFlat →
`midStageFlatTables → Spill.hints → TFlat.ext → Rega.lowerFlatFnTables`), sharing `midStageFlat`
across `Spill.hints`, `TFlat.ext`, and `Rega.lowerFlatFnTables`. -/
def compileFnFlat (I : Isa) (lt : LegalTarget) (f : Fn) :
    Except String (List I.Directive) :=
  compileFnFlatWith {} I lt f

/-- Lower a list of `TFlatFn`s under `cfg : OptConfig` (appending `.text` trampoline tables
`emitTables I tables` once at the end when any function uses `.callTable`). -/
def compileTFlatFnsWith (cfg : OptConfig) (I : Isa) (lt : LegalTarget)
    (ffs : List TFlatFn) (checkWf : Bool := true) :
    Except String (List I.Directive) :=
  let rec go (revChunks : List (List I.Directive)) (revTbls : List CallTable) :
      List TFlatFn → Except String (List I.Directive)
    | [] =>
      let fnDirs := revChunks.reverse.flatten
      match revTbls.reverse with
      | [] => .ok fnDirs
      | tables => .ok (fnDirs ++ emitTables I tables)
    | ff :: rest =>
      match compileTFlatFnTablesWith cfg I lt ff checkWf with
      | .ok (c, tbls) =>
        let revTbls' := tbls.foldl (fun acc t => addCallTable t acc) revTbls
        go (c :: revChunks) revTbls' rest
      | .error e => .error e
  go [] [] ffs

/-- Lower a list of `TFlatFn`s under default `OptConfig`. -/
def compileTFlatFns (I : Isa) (lt : LegalTarget) (ffs : List TFlatFn)
    (checkWf : Bool := true) : Except String (List I.Directive) :=
  compileTFlatFnsWith {} I lt ffs checkWf

/-- Lower each function under `cfg : OptConfig` through the table-aware first-order `TFlat`
pipeline, appending `emitTables I tables` when `.callTable` trampolines are referenced. -/
def compileFnsWith (cfg : OptConfig) (I : Isa) (lt : LegalTarget)
    (fs : List Fn) : Except String (List I.Directive) :=
  compileTFlatFnsWith cfg I lt (fs.map toFlatFn) true

/-- Lower each function through the table-aware first-order `TFlat` pipeline (`reifyFunc →
earlyOptFlat → midStageFlatTables → Spill.hints → Rega.lowerFlatFnTables`), eliminating PHOAS
runtime overhead. -/
def compileFns (I : Isa) (lt : LegalTarget) (fs : List Fn) :
    Except String (List I.Directive) :=
  compileFnsWith {} I lt fs

/-- Output mode for the CLI driver. -/
inductive EmitMode where
  | asm
  | obj
  | c99
  | header
  deriving DecidableEq

/-- Parsed CLI action for `LeanQbe.T.Driver`. -/
inductive CliAction where
  | list
  | il (name : String)
  | compile (mode : EmitMode) (out? headerOut? symPfx? : Option String) (name : String)
      (optCfg : OptConfig := {})

def parseCliArgsAux (tool : String) (mode : EmitMode)
    (out? hdr? pfx? prog? : Option String) (optCfg : OptConfig) :
    List String → Except String CliAction
  | [] =>
    match prog? with
    | none =>
      .error (s!"usage: {tool} [-O0|-O1|-O2|-O3] [--opt-flags=<spec>] " ++
        "[--emit=asm|--emit=obj|--emit=c99|--emit=h] [-o <out>] " ++
        "[--header <out.h>] [--sym-prefix <pfx>] <program> | --il <p> | --list")
    | some name =>
      if mode == .obj && out?.isNone then
        .error s!"{tool}: --emit=obj requires -o <out.o>"
      else
        .ok (.compile mode out? hdr? pfx? name optCfg)
  | "-O0" :: xs => parseCliArgsAux tool mode out? hdr? pfx? prog? OptConfig.o0 xs
  | "-O1" :: xs => parseCliArgsAux tool mode out? hdr? pfx? prog? OptConfig.o1 xs
  | "-O2" :: xs => parseCliArgsAux tool mode out? hdr? pfx? prog? OptConfig.o2 xs
  | "-O3" :: xs => parseCliArgsAux tool mode out? hdr? pfx? prog? OptConfig.o3 xs
  | "--opt-flags" :: spec :: xs => do
    let cfg' ← parseOptFlags optCfg spec
    parseCliArgsAux tool mode out? hdr? pfx? prog? cfg' xs
  | ["--opt-flags"] => .error s!"{tool}: --opt-flags requires a comma-separated flag list"
  | "--emit=asm" :: xs => parseCliArgsAux tool .asm out? hdr? pfx? prog? optCfg xs
  | "--emit=obj" :: xs => parseCliArgsAux tool .obj out? hdr? pfx? prog? optCfg xs
  | "--emit=c99" :: xs => parseCliArgsAux tool .c99 out? hdr? pfx? prog? optCfg xs
  | "--emit=h" :: xs => parseCliArgsAux tool .header out? hdr? pfx? prog? optCfg xs
  | "--emit=header" :: xs => parseCliArgsAux tool .header out? hdr? pfx? prog? optCfg xs
  | "--emit" :: "asm" :: xs => parseCliArgsAux tool .asm out? hdr? pfx? prog? optCfg xs
  | "--emit" :: "obj" :: xs => parseCliArgsAux tool .obj out? hdr? pfx? prog? optCfg xs
  | "--emit" :: "c99" :: xs => parseCliArgsAux tool .c99 out? hdr? pfx? prog? optCfg xs
  | "--emit" :: "h" :: xs => parseCliArgsAux tool .header out? hdr? pfx? prog? optCfg xs
  | "--emit" :: "header" :: xs => parseCliArgsAux tool .header out? hdr? pfx? prog? optCfg xs
  | "-o" :: path :: xs =>
    if out?.isSome then .error s!"{tool}: duplicate -o flag"
    else parseCliArgsAux tool mode (some path) hdr? pfx? prog? optCfg xs
  | ["-o"] => .error s!"{tool}: -o requires an output path"
  | "--header" :: path :: xs =>
    if hdr?.isSome then .error s!"{tool}: duplicate --header flag"
    else parseCliArgsAux tool mode out? (some path) pfx? prog? optCfg xs
  | ["--header"] => .error s!"{tool}: --header requires an output path"
  | "--sym-prefix" :: pfx :: xs =>
    if pfx?.isSome then .error s!"{tool}: duplicate --sym-prefix flag"
    else parseCliArgsAux tool mode out? hdr? (some pfx) prog? optCfg xs
  | ["--sym-prefix"] => .error s!"{tool}: --sym-prefix requires a prefix string"
  | flag :: xs =>
    if flag.startsWith "--opt-flags=" then do
      let spec := (flag.drop "--opt-flags=".length).toString
      let cfg' ← parseOptFlags optCfg spec
      parseCliArgsAux tool mode out? hdr? pfx? prog? cfg' xs
    else if flag.startsWith "--header=" then
      if hdr?.isSome then .error s!"{tool}: duplicate --header flag"
      else
        let hdr := String.ofList (flag.toList.drop 9)
        parseCliArgsAux tool mode out? (some hdr) pfx? prog? optCfg xs
    else if flag.startsWith "--sym-prefix=" then
      if pfx?.isSome then .error s!"{tool}: duplicate --sym-prefix flag"
      else
        let pfx := String.ofList (flag.toList.drop 13)
        parseCliArgsAux tool mode out? hdr? (some pfx) prog? optCfg xs
    else if flag.startsWith "-" then .error s!"{tool}: unknown option '{flag}'"
    else if prog?.isSome then .error s!"{tool}: unexpected extra program argument '{flag}'"
    else parseCliArgsAux tool mode out? hdr? pfx? (some flag) optCfg xs

def parseCliArgs (tool : String) : List String → Except String CliAction
  | ["--list"] => .ok .list
  | ["--il", name] => .ok (.il name)
  | rest => parseCliArgsAux tool .asm none none none none {} rest

def writeTextOut (out? : Option String) (text : String) : IO Unit :=
  match out? with
  | some path => IO.FS.writeFile path text
  | none => IO.print text

/-- Run the target-generic CLI with an optional ELF64 `.o` emitter callback (`--emit=obj`).
Supported modes: `--list`, `--il <program>`, and
`[-O0|-O1|-O2|-O3] [--opt-flags=<spec>] [--emit=asm|--emit=obj|--emit=c99|--emit=h]
[-o <out>] [--header <out.h>] [--sym-prefix <pfx>] <program>`. -/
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
  | .ok (.compile .asm out? _ _ name optCfg) =>
    match programs.lookup name with
    | none => do
      IO.eprintln s!"{tool}: unknown program {name} (try --list)"
      pure 2
    | some fs =>
      let fs' := if optCfg.enableEarly then (Module.optInline { fns := fs }).fns else fs
      match emitAsm printCode fs' <$> compileFnsWith optCfg I lt fs' with
      | .ok out => do
        writeTextOut out? out
        pure 0
      | .error e => do
        IO.eprintln s!"{tool}: {e}"
        pure 1
  | .ok (.compile .obj out? _ _ name optCfg) =>
    match programs.lookup name, out? with
    | none, _ => do
      IO.eprintln s!"{tool}: unknown program {name} (try --list)"
      pure 2
    | some fs, some path =>
      let fs' := if optCfg.enableEarly then (Module.optInline { fns := fs }).fns else fs
      let globals := fs'.map (·.name)
      let res := do
        let code ← compileFnsWith optCfg I lt fs'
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
  | .ok (.compile .c99 out? hdr? pfx? name _) =>
    match programs.lookup name with
    | none => do
      IO.eprintln s!"{tool}: unknown program {name} (try --list)"
      pure 2
    | some fs =>
      let pfx := pfx?.getD ""
      let res := do
        let csrc ← PrintC.ppModulePrefixed pfx fs
        let hsrc? ← hdr?.mapM fun _ => PrintC.ppHeaderPrefixed pfx fs
        pure (csrc, hsrc?)
      match res with
      | .ok (csrc, hsrc?) => do
        if let (some hpath, some hsrc) := (hdr?, hsrc?) then
          IO.FS.writeFile hpath hsrc
        writeTextOut out? csrc
        pure 0
      | .error e => do
        IO.eprintln s!"{tool}: {e}"
        pure 1
  | .ok (.compile .header out? hdr? pfx? name _) =>
    match programs.lookup name with
    | none => do
      IO.eprintln s!"{tool}: unknown program {name} (try --list)"
      pure 2
    | some fs =>
      let pfx := pfx?.getD ""
      match PrintC.ppHeaderPrefixed pfx fs with
      | .ok hsrc => do
        writeTextOut (out?.orElse fun _ => hdr?) hsrc
        pure 0
      | .error e => do
        IO.eprintln s!"{tool}: {e}"
        pure 1

/-- Run the target-generic CLI: `--list`, `--il <program>`, or `<program>`. -/
def main (tool : String) (I : Isa) (lt : LegalTarget)
    (printCode : List I.Directive → String) (args : List String) : IO UInt32 :=
  mainWithObj tool I lt printCode
    (fun _ _ => .error s!"{tool}: --emit=obj is not supported by this driver") args

end LeanQbe.T.Driver
