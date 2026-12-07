module

public import LeanQbe.T.Main
public import LeanQbe.T.Driver
public import LeanQbe.T.Asm.Elf64

/-!
# Shared Emitter & Arch-Dispatch Boilerplate (`bv_decide_qbe/c/EmitCommon`)

Deduplicates host-arch detection/dispatch, `compileModule` / parallel `compileFnFlat`,
and ELF64 `.o` / `.s` emission error-handling across `bv_decide_qbe/c/emit_*.lean`.
-/

set_option autoImplicit false

public section

namespace EmitCommon

open LeanQbe.T

private def detectHostArch : IO String := do
  let out ← IO.Process.output { cmd := "uname", args := #["-m"] }
  let m := out.stdout.trimAscii.toString
  if m == "aarch64" || m == "arm64" then pure "arm64"
  else if m == "x86_64" || m == "amd64" then pure "x64"
  else throw (IO.userError s!"unsupported host arch: {m}")

private def normalizeArch (a : String) : IO String := do
  let al := a.toLower
  if al == "x64" || al == "amd64" || al == "x86_64" then pure "x64"
  else if al == "arm64" || al == "aarch64" then pure "arm64"
  else throw (IO.userError s!"unknown --arch '{a}' (expected x64 | arm64)")

private def findScript (dir? : Option String) (name : String) : IO System.FilePath := do
  let cands := (dir?.toArray.map (System.FilePath.mk ·)) ++
    #[System.FilePath.mk "c", System.FilePath.mk "bv_decide_qbe" / "c"]
  for d in cands do
    if ← (d / name).pathExists then return d / name
  throw (IO.userError s!"cannot locate {name}")

private partial def parseDispatchArgs (usage : String) (allowWasm needsWasm : Bool)
    (arch? dir? wasm? out? : Option String) :
    List String → IO (Option String × Option String × Option String × String)
  | [] =>
    match out?, needsWasm, wasm? with
    | some o, false, w => pure (arch?, dir?, w, o)
    | some o, true, some w => pure (arch?, dir?, some w, o)
    | _, _, _ => throw (IO.userError usage)
  | "--arch" :: a :: rest =>
    parseDispatchArgs usage allowWasm needsWasm (some a) dir? wasm? out? rest
  | "--dir" :: d :: rest =>
    parseDispatchArgs usage allowWasm needsWasm arch? (some d) wasm? out? rest
  | "--wasm" :: w :: rest =>
    if !(allowWasm || needsWasm) then throw (IO.userError "unknown flag: --wasm")
    else parseDispatchArgs usage allowWasm needsWasm arch? dir? (some w) out? rest
  | "-o" :: o :: rest =>
    parseDispatchArgs usage allowWasm needsWasm arch? dir? wasm? (some o) rest
  | o :: rest =>
    if o.startsWith "-" then throw (IO.userError s!"unknown flag: {o}")
    else parseDispatchArgs usage allowWasm needsWasm arch? dir? wasm? (some o) rest

/-- Parse `[--arch x64|arm64] [--dir <c_dir>] [--wasm <in.wasm>] [-o] <out>` and invoke
`<stem>_{x64,arm64}.lean` under `lean --run`. -/
def dispatchMain (tool stem : String) (allowWasm : Bool := false) (needsWasm : Bool := false)
    (args : List String) : IO Unit := do
  let usage :=
    if needsWasm then
      s!"usage: {tool}.lean [--arch x64|arm64] [--dir <c_dir>] --wasm <in.wasm> [-o] <out.o>"
    else if allowWasm then
      s!"usage: {tool}.lean [--arch x64|arm64] [--dir <c_dir>] [--wasm <in.wasm>] [-o] <out.o>"
    else
      let ext := if stem.endsWith "_asm" then "out.s" else "out.o"
      s!"usage: {tool}.lean [--arch x64|arm64] [--dir <c_dir>] [-o] <{ext}>"
  let (arch?, dir?, wasm?, outPath) ←
    parseDispatchArgs usage allowWasm needsWasm none none none none args
  let arch ← match arch? with
    | some a => normalizeArch a
    | none => detectHostArch
  let script ← findScript dir? s!"{stem}_{arch}.lean"
  let childArgs :=
    match wasm? with
    | some w => #["--run", script.toString, w, outPath]
    | none => #["--run", script.toString, outPath]
  let child ← IO.Process.output { cmd := "lean", args := childArgs }
  if child.exitCode != 0 then
    throw (IO.userError
      s!"{tool} ({arch}) failed (exit {child.exitCode}):\n{child.stderr}{child.stdout}")

/-- Compile `fns` in parallel using `Driver.compileFnFlatWith` (`copyWiden := false` for
`AsmV2` ELF compatibility when falling back past stale offline hints). -/
def compileFnsParallel (I : Isa) (lt : LegalTarget) (fns : List Fn)
    (tag : String) : IO (List I.Directive) := do
  let cfg : OptConfig := { copyWiden := false }
  let tasks := fns.map fun f => Task.spawn fun () => Driver.compileFnFlatWith cfg I lt f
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

end EmitCommon
