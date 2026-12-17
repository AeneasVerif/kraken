/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
Shared SysV x86-64 `.byte` machine-code assembly renderer and CLI drivers for the standalone
`scripts/Emit*Asm.lean` emitters (`<= std3`, `Init`-only, zero repo imports).
-/

set_option autoImplicit false

namespace EmitAsmCommon

public section

structure TargetDesc where
  name : String
  thmName : String
  baseSym : String
  defaultFile : String := ""
  bytes : ByteArray
  entries : List (String × Nat)

def hexByte (b : UInt8) : String :=
  let digits := "0123456789abcdef".toList
  let hi := digits[(b.toNat / 16) % 16]!
  let lo := digits[b.toNat % 16]!
  s!"0x{hi}{lo}"

def symSize (sortedOffs : Array Nat) (totalBytes off : Nat) : Nat := Id.run do
  for o in sortedOffs do
    if o > off then
      return o - off
  return if totalBytes > off then totalBytes - off else 0

def renderAsm (thmName baseSym symPrefix : String) (bytes : ByteArray)
    (entries : List (String × Nat)) : String := Id.run do
  let mut lines : Array String := #[
    "/* Auto-generated from LeanQbe kernel-verified Realization byteSem CodeImage */",
    s!"/* Theorem: {thmName} (<= std3, 0 sorry) */",
    s!"/* Exported verified x86-64 symbols: {entries.length} */",
    s!"/* Total verified x86-64 machine code bytes: {bytes.size} */",
    ".section .text",
    ".p2align 4",
    s!"{baseSym}:"
  ]
  let mut i := 0
  while i < bytes.size do
    let endIdx := min (i + 16) bytes.size
    let mut parts : Array String := #[]
    for j in [i:endIdx] do
      parts := parts.push (hexByte bytes[j]!)
    lines := lines.push s!"  .byte {String.intercalate ", " parts.toList}"
    i := endIdx
  let sortedOffs := (entries.map Prod.snd).toArray.qsort (· < ·)
  for (name, off) in entries do
    let sz := symSize sortedOffs bytes.size off
    lines := lines.push s!".globl {symPrefix}{name}"
    lines := lines.push s!".type {symPrefix}{name}, @function"
    lines := lines.push s!".set {symPrefix}{name}, {baseSym} + {off}"
    lines := lines.push s!".size {symPrefix}{name}, {sz}"
  lines := lines.push ".section .note.GNU-stack,\"\",@progbits"
  return String.intercalate "\n" lines.toList ++ "\n"

private structure SingleOpts where
  out? : Option String := none
  symPrefix : String := "leanqbe_"
  stats : Bool := false

private def parseSingleArgs (scriptTag : String) :
    List String → SingleOpts → Except String SingleOpts
  | [], opts => .ok opts
  | "--out" :: p :: rest, opts => parseSingleArgs scriptTag rest { opts with out? := some p }
  | "--sym-prefix" :: pfx :: rest, opts =>
    parseSingleArgs scriptTag rest { opts with symPrefix := pfx }
  | "--stats" :: rest, opts => parseSingleArgs scriptTag rest { opts with stats := true }
  | arg :: _, _ =>
    .error <| s!"unknown argument '{arg}'; " ++
      s!"usage: {scriptTag}.lean [--out <file.S>] [--sym-prefix <pfx>] [--stats]"

def runSingle (scriptTag : String) (t : TargetDesc) (args : List String) : IO UInt32 := do
  let opts ←
    match parseSingleArgs scriptTag args {} with
    | .ok v => pure v
    | .error msg =>
      IO.eprintln msg
      return 2
  let asm := renderAsm t.thmName t.baseSym opts.symPrefix t.bytes t.entries
  match opts.out? with
  | some p =>
    IO.FS.writeFile p asm
    if opts.stats then
      IO.println s!"STATS\t{t.name}\t{t.bytes.size}\t{t.entries.length}\t{p}"
    else
      IO.println s!"{scriptTag}: wrote {p}"
  | none =>
    IO.print asm
  return 0

private structure MultiOpts where
  target : String
  out? : Option String := none
  symPrefix : String := "leanqbe_"
  stats : Bool := false

private def parseMultiArgs (usage : String) : List String → MultiOpts → Except String MultiOpts
  | [], opts => .ok opts
  | "--target" :: t :: rest, opts => parseMultiArgs usage rest { opts with target := t }
  | "--out" :: p :: rest, opts => parseMultiArgs usage rest { opts with out? := some p }
  | "--sym-prefix" :: pfx :: rest, opts => parseMultiArgs usage rest { opts with symPrefix := pfx }
  | "--stats" :: rest, opts => parseMultiArgs usage rest { opts with stats := true }
  | arg :: _, _ => .error s!"unknown argument '{arg}'; {usage}"

def runMulti (scriptTag : String) (targets : List TargetDesc) (args : List String)
    (showTarget : Bool := false) : IO UInt32 := do
  let names := targets.map TargetDesc.name
  let defaultName := names.headD ""
  let usage := s!"usage: {scriptTag}.lean [--target {String.intercalate "|" names}] " ++
    "[--out <file.S>] [--sym-prefix <pfx>] [--stats]"
  let opts ←
    match parseMultiArgs usage args { target := defaultName } with
    | .ok v => pure v
    | .error msg =>
      IO.eprintln msg
      return 2
  let some t := targets.find? fun td => td.name == opts.target
    | do
      IO.eprintln s!"unknown target '{opts.target}' (expected {String.intercalate ", " names})"
      return 2
  let asm := renderAsm t.thmName t.baseSym opts.symPrefix t.bytes t.entries
  match opts.out? with
  | some p =>
    IO.FS.writeFile p asm
    if opts.stats then
      IO.println s!"STATS\t{t.name}\t{t.bytes.size}\t{t.entries.length}\t{p}"
    else if showTarget then
      IO.println s!"{scriptTag}: wrote {p} (target={t.name})"
    else
      IO.println s!"{scriptTag}: wrote {p}"
  | none =>
    IO.print asm
  return 0

private structure UnifiedOpts where
  targets : List String
  out? : Option String := none
  outDir? : Option String := none
  symPrefix : String := "leanqbe_"
  listOnly : Bool := false
  stats : Bool := false

private def parseUnifiedArgs (allNames : List String) (usage : String) :
    List String → UnifiedOpts → Except String UnifiedOpts
  | [], opts => .ok opts
  | "--target" :: "all" :: rest, opts =>
    parseUnifiedArgs allNames usage rest { opts with targets := allNames }
  | "--target" :: t :: rest, opts =>
    parseUnifiedArgs allNames usage rest { opts with targets := [t] }
  | "--targets" :: ts :: rest, opts =>
    let split := (ts.splitOn ",").filter fun s => !s.isEmpty
    let expanded := if split == ["all"] then allNames else split
    parseUnifiedArgs allNames usage rest { opts with targets := expanded }
  | "--out" :: p :: rest, opts =>
    parseUnifiedArgs allNames usage rest { opts with out? := some p }
  | "--out-dir" :: d :: rest, opts =>
    parseUnifiedArgs allNames usage rest { opts with outDir? := some d }
  | "--sym-prefix" :: pfx :: rest, opts =>
    parseUnifiedArgs allNames usage rest { opts with symPrefix := pfx }
  | "--list" :: rest, opts =>
    parseUnifiedArgs allNames usage rest { opts with listOnly := true }
  | "--stats" :: rest, opts =>
    parseUnifiedArgs allNames usage rest { opts with stats := true }
  | arg :: _, _ =>
    .error s!"unknown argument '{arg}'; {usage}"

def runUnified (scriptTag : String) (targets : List TargetDesc) (args : List String) :
    IO UInt32 := do
  let allNames := targets.map TargetDesc.name
  let defaultTargets := match allNames with | n :: _ => [n] | [] => []
  let usage := s!"usage: {scriptTag}.lean [--target <name>|all] [--targets t1,t2,...] " ++
    "[--out <file.S>] [--out-dir <dir>] [--sym-prefix <pfx>] [--stats] [--list]"
  let opts ←
    match parseUnifiedArgs allNames usage args { targets := defaultTargets } with
    | .ok v => pure v
    | .error msg =>
      IO.eprintln msg
      return 2
  if opts.listOnly then
    for t in targets do
      IO.println s!"{t.name}\t{t.bytes.size}\t{t.entries.length}\t{t.defaultFile}\t{t.thmName}"
    return 0
  if opts.targets.isEmpty then
    IO.eprintln s!"empty target list; {usage}"
    return 2
  for nm in opts.targets do
    if (targets.find? fun t => t.name == nm).isNone then
      let known := String.intercalate ", " allNames
      IO.eprintln s!"unknown target '{nm}' (expected one of: {known}, all)"
      return 2
  if opts.out?.isSome && opts.outDir?.isSome then
    IO.eprintln s!"conflicting flags --out and --out-dir; {usage}"
    return 2
  if opts.targets.length > 1 && opts.outDir?.isNone then
    IO.eprintln s!"multiple targets require --out-dir <dir>; {usage}"
    return 2
  if let some d := opts.outDir? then
    IO.FS.createDirAll d
  for nm in opts.targets do
    match targets.find? fun t => t.name == nm with
    | none => return 2
    | some td =>
      let asm := renderAsm td.thmName td.baseSym opts.symPrefix td.bytes td.entries
      let dest? :=
        match opts.outDir?, opts.out? with
        | some d, _ => some s!"{d}/{td.defaultFile}"
        | none, some p => some p
        | none, none => none
      match dest? with
      | some p =>
        IO.FS.writeFile p asm
        if opts.stats then
          IO.println s!"STATS\t{td.name}\t{td.bytes.size}\t{td.entries.length}\t{p}"
        else
          IO.println <| s!"{scriptTag}: wrote {p} " ++
            s!"(target={td.name}, bytes={td.bytes.size}, syms={td.entries.length})"
      | none =>
        IO.print asm
  return 0

end

end EmitAsmCommon
