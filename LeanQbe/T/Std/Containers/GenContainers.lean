/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Containers.GenVec
public import LeanQbe.T.Std.Containers.GenMap
meta import Lean.Elab.Command
meta import LeanQbe.T.Std.Containers.GenVec
meta import LeanQbe.T.Std.Containers.GenMap

/-!
# Top-Level `C0++` Container Generator Commands (`Std.Containers.GenContainers`)

Umbrella module re-exporting `GenVec` & `GenMap` and exposing the user-facing Lean 4
metaprogramming commands (M3-compliant: zero `public meta import`, zero `public import *Elab`):
- `c0_vec! [(opts)] <Name> <ElemTy>`
- `c0_fxmap! [(opts)] <Name> <KeyTy> <ValTy>`
- `c0_fxset! [(opts)] <Name> <KeyTy>`
- `c0_undo_trail! [(opts)] <Name> <ElemTy>`

Callers should import `LeanQbe.T.Frontend.C0.Cpp.Elab` (for `cpp0_*!` command syntax) and
`LeanQbe.T.Std.Containers.GenContainers`.

Supported options `(k := v, ...)`:
- `wf := true|false` (default `true`): prove `<fn>_wf` & `<pfx>_fns_wf` via `c0_wf_of_denote`
- `prune_inline := true|false` (default `false`): prune unreferenced inline helpers
- `c0alloc := true|false` (default `false`): emit `C0Alloc` (`C0Heap *`) dynamic growth/free ops
- `raii := true|false` (default `false`): emit `<Name>_Guard` RAII scope destructor (with `c0alloc`)
- `record_bytes := true|false` (default `true`): emit `c0_record_bytes!` views & `@[fc_bytes]`
- `spec := true|false` (default `false`): for `c0_vec!`, emit `<Name>.VecAt` & bijection lemmas
- `bytes := <nat>` / `val_bytes := <nat>`: explicit element/key or value byte size
- `scalar := true|false` / `val_scalar := true|false`: override `optional<T>` scalar check
- `ns := "<cpp_ns>"`: wrap emitted C++0 declarations in `namespace <cpp_ns>`
- `pfx := <lean_ident>`: override Lean `<pfx>_fns` / `<pfx>_module` prefix (default `<Name>`)
- `header := "<hdr.hpp>"`: register C++0 source in `c0HeaderExt` instead of elaborating fns
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Containers

open Lean Elab Command

@[expose] public section

/-- Combined C++0 container bundle item for multi-container header generation. -/
inductive ContainerSpec where
  | vec (cfg : VecConfig)
  | fxmap (cfg : FxMapConfig)
  | fxset (cfg : FxSetConfig)
  | undoTrail (cfg : UndoTrailConfig)
  deriving Repr, BEq, Inhabited

/-- Render a list of `ContainerSpec`s into one deduplicated C++0 source/header string
(emitting the `C0Alloc` buddy preamble at most once). -/
def genContainerBundleCpp0 (specs : List ContainerSpec) : String := Id.run do
  let mut emittedAlloc := false
  let mut parts : List String := []
  for sp in specs do
    match sp with
    | .vec cfg =>
      let s := genVecCpp0 { cfg with emitAllocPreamble := !emittedAlloc }
      if cfg.withC0Alloc then emittedAlloc := true
      parts := parts ++ [s]
    | .fxmap cfg =>
      let s := genFxMapCpp0 { cfg with emitAllocPreamble := !emittedAlloc }
      if cfg.withC0Alloc then emittedAlloc := true
      parts := parts ++ [s]
    | .fxset cfg =>
      let s := genFxSetCpp0 { cfg with emitAllocPreamble := !emittedAlloc }
      if cfg.withC0Alloc then emittedAlloc := true
      parts := parts ++ [s]
    | .undoTrail cfg =>
      let s := genUndoTrailCpp0 { cfg with emitAllocPreamble := !emittedAlloc }
      if cfg.withC0Alloc then emittedAlloc := true
      parts := parts ++ [s]
  return String.intercalate "\n" parts

end

public section

declare_syntax_cat c0ContVal
syntax ident : c0ContVal
syntax str : c0ContVal
syntax num : c0ContVal

syntax c0ContOpt := ident " := " c0ContVal
syntax c0ContOpts := "(" sepBy1(c0ContOpt, ",") ")"

declare_syntax_cat c0ContTy
syntax ident : c0ContTy
syntax str : c0ContTy

end

meta section

private structure GenContOpts where
  emitWf : Bool := true
  pruneInline : Bool := false
  withC0Alloc : Bool := false
  withRaii : Bool := false
  recordBytes : Bool := true
  emitSpec : Bool := false
  elemBytes? : Option Nat := none
  valBytes? : Option Nat := none
  elemScalar? : Option Bool := none
  valScalar? : Option Bool := none
  ns? : Option String := none
  pfx? : Option Name := none
  header? : Option String := none

private def parseContTy : TSyntax `c0ContTy → CommandElabM String
  | `(c0ContTy| $id:ident) => pure id.getId.toString
  | `(c0ContTy| $s:str) => pure s.getString
  | stx => throwErrorAt stx "expected C0++ type identifier or string"

private def parseBoolVal (v : TSyntax `c0ContVal) : CommandElabM Bool := do
  match v with
  | `(c0ContVal| $id:ident) =>
    match id.getId with
    | `true => pure true
    | `false => pure false
    | _ => throwErrorAt v s!"expected 'true' or 'false', got '{id.getId}'"
  | _ => throwErrorAt v "expected boolean 'true' or 'false'"

private def parseNatVal (v : TSyntax `c0ContVal) : CommandElabM Nat := do
  match v with
  | `(c0ContVal| $n:num) => pure n.getNat
  | _ => throwErrorAt v "expected natural number literal"

private def parseStrVal (v : TSyntax `c0ContVal) : CommandElabM String := do
  match v with
  | `(c0ContVal| $s:str) => pure s.getString
  | `(c0ContVal| $id:ident) => pure id.getId.toString
  | _ => throwErrorAt v "expected string literal or identifier"

private def parseIdentVal (v : TSyntax `c0ContVal) : CommandElabM Name := do
  match v with
  | `(c0ContVal| $id:ident) => pure id.getId
  | _ => throwErrorAt v "expected identifier"

private def parseGenContOpts (opts? : Option (TSyntax ``c0ContOpts)) :
    CommandElabM GenContOpts := do
  let some opts := opts? | return {}
  let mut cfg : GenContOpts := {}
  match opts with
  | `(c0ContOpts| ($[$items],*)) =>
    for item in items do
      match item with
      | `(c0ContOpt| $k:ident := $v:c0ContVal) =>
        match k.getId with
        | `wf => cfg := { cfg with emitWf := ← parseBoolVal v }
        | `prune_inline => cfg := { cfg with pruneInline := ← parseBoolVal v }
        | `c0alloc => cfg := { cfg with withC0Alloc := ← parseBoolVal v }
        | `raii => cfg := { cfg with withRaii := ← parseBoolVal v }
        | `record_bytes => cfg := { cfg with recordBytes := ← parseBoolVal v }
        | `spec => cfg := { cfg with emitSpec := ← parseBoolVal v }
        | `bytes => cfg := { cfg with elemBytes? := some (← parseNatVal v) }
        | `val_bytes => cfg := { cfg with valBytes? := some (← parseNatVal v) }
        | `scalar => cfg := { cfg with elemScalar? := some (← parseBoolVal v) }
        | `val_scalar => cfg := { cfg with valScalar? := some (← parseBoolVal v) }
        | `ns => cfg := { cfg with ns? := some (← parseStrVal v) }
        | `pfx => cfg := { cfg with pfx? := some (← parseIdentVal v) }
        | `header => cfg := { cfg with header? := some (← parseStrVal v) }
        | _ => throwErrorAt k s!"unknown container option '{k.getId}'"
      | _ => throwErrorAt item "invalid container option"
  | _ => throwErrorAt opts "invalid container options"
  return cfg

private def inferLeanC0TyStr (tyStr : String) : Option String :=
  let t := tyStr.trimAscii.toString
  if t.endsWith "*" then some "LeanQbe.T.i64"
  else match t with
  | "bool" | "_Bool" => some "LeanQbe.T.Ty.bool"
  | "u8" | "i8" | "uint8_t" | "int8_t" => some "LeanQbe.T.i8"
  | "u16" | "i16" | "uint16_t" | "int16_t" => some "LeanQbe.T.i16"
  | "u32" | "i32" | "uint32_t" | "int32_t" => some "LeanQbe.T.i32"
  | "u64" | "i64" | "uint64_t" | "int64_t" | "size_t" | "uintptr_t" | "intptr_t" =>
    some "LeanQbe.T.i64"
  | _ => none

private def escapeLeanStrLit (s : String) : String := Id.run do
  let mut out : List Char := []
  for c in s.toList do
    match c with
    | '\\' => out := '\\' :: '\\' :: out
    | '"' => out := '"' :: '\\' :: out
    | '\n' => out := 'n' :: '\\' :: out
    | '\r' => out := 'r' :: '\\' :: out
    | '\t' => out := 't' :: '\\' :: out
    | _ => out := c :: out
  return "\"" ++ String.ofList out.reverse ++ "\""

private def runCmdStr (tag cmdStr : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command cmdStr tag with
  | .ok stx => elabCommand stx
  | .error err => throwError "{tag}: failed to parse generated command: {err}\n{cmdStr}"

private def elabGenSrc (opts : GenContOpts) (defaultPfx : Name)
    (recNames : List String) (src : String) : CommandElabM Unit := do
  let srcLit := escapeLeanStrLit src
  if let some hdr := opts.header? then
    runCmdStr "<c0_container header>" s!"cpp0_header! {escapeLeanStrLit hdr} {srcLit}"
    return
  let pfx := opts.pfx?.getD defaultPfx
  let wfStr := if opts.emitWf then "true" else "false"
  let piStr := if opts.pruneInline then "true" else "false"
  let optsStr := s!"(wf := {wfStr}, prune_inline := {piStr})"
  let recList := recNames.map fun r =>
    match opts.ns? with | some ns => s!"{ns}__{r}" | none => r
  if opts.recordBytes then
    let filterStr := "[" ++ String.intercalate ", " recList ++ "]"
    runCmdStr "<c0_container decl_and_record_bytes>"
      s!"cpp0_decl_and_record_bytes! {optsStr} {pfx} {filterStr} {srcLit}"
  else
    runCmdStr "<c0_container decl>" s!"cpp0_decl! {optsStr} {pfx} {srcLit}"

private def elabVecSpecDecls (opts : GenContOpts) (structRaw elemTy : String) :
    CommandElabM Unit := do
  if !opts.emitSpec || opts.header?.isSome then
    return
  if !opts.recordBytes then
    throwError "c0_vec! (spec := true) requires (record_bytes := true)"
  let some c0TyStr := inferLeanC0TyStr elemTy
    | throwError "c0_vec! (spec := true): unsupported scalar C0 Ty for '{elemTy}'"
  let structNm := match opts.ns? with
    | some ns => s!"{ns}__{structRaw}"
    | none => structRaw
  let env ← getEnv
  let pubCont := env.header.imports.any fun imp =>
    imp.module == `LeanQbe.T.Std.Containers.GenContainers && imp.isExported && !imp.isMeta
  let vecAtVis := if pubCont then "@[expose] public def" else "def"
  let thmVis := if pubCont then "public theorem" else "theorem"
  let vecAtCmd :=
    s!"{vecAtVis} {structNm}.VecAt " ++
    "(pVec data : BitVec 64) (cap : BitVec 32) " ++
    s!"(xs slack : List (LeanQbe.T.Val {c0TyStr})) : _root_.Mem 64 → Prop :=\n" ++
    s!"  LeanQbe.T.Std.Containers.VecStateAt {c0TyStr}\n" ++
    s!"    (fun p d l c => Eq (({structNm}.mk d l c).At p)) pVec data cap xs slack\n"
  let bijCmd :=
    s!"{thmVis} {structNm}.vec_bij (v : {structNm}) :\n" ++
    s!"    {structNm}.fromBytes ({structNm}.toBytes v) = v :=\n" ++
    s!"  {structNm}.fromBytes_toBytes v\n"
  runCmdStr "<c0_vec! VecAt>" vecAtCmd
  runCmdStr "<c0_vec! vec_bij>" bijCmd

end

public section

/-- Generate and elaborate a typed `C0++` `Vec_<T>` container (`init`, `push`, `pop`, `get`, `set`,
`reserve`, `clear`, `free`, `as_span`, plus optional `C0Alloc` heap growth & `VecAt` spec). -/
syntax "c0_vec! " (c0ContOpts)? ident c0ContTy : command

/-- Generate and elaborate a typed `C0++` open-addressed Robin-Hood `FxMap_<K, V>` container. -/
syntax "c0_fxmap! " (c0ContOpts)? ident c0ContTy c0ContTy : command

/-- Generate and elaborate a typed `C0++` open-addressed Robin-Hood `FxSet_<K>` container. -/
syntax "c0_fxset! " (c0ContOpts)? ident c0ContTy : command

/-- Generate and elaborate a typed `C0++` LIFO `UndoTrail_<T>` checkpoint/rollback stack. -/
syntax "c0_undo_trail! " (c0ContOpts)? ident c0ContTy : command

elab_rules : command
  | `(c0_vec! $[$optsStx:c0ContOpts]? $nm:ident $elemStx:c0ContTy) => do
    let opts ← parseGenContOpts optsStx
    let elemTy ← parseContTy elemStx
    let cfg : VecConfig := {
      name := nm.getId.toString
      elemTy
      elemBytes := opts.elemBytes?
      elemIsScalar := opts.elemScalar?
      withC0Alloc := opts.withC0Alloc
      withRaiiGuard := opts.withRaii
      ns? := opts.ns?
    }
    let src := genVecCpp0 cfg
    elabGenSrc opts nm.getId [cfg.name] src
    elabVecSpecDecls opts cfg.name elemTy
  | `(c0_fxmap! $[$optsStx:c0ContOpts]? $nm:ident $keyStx:c0ContTy $valStx:c0ContTy) => do
    let opts ← parseGenContOpts optsStx
    let keyTy ← parseContTy keyStx
    let valTy ← parseContTy valStx
    let cfg : FxMapConfig := {
      name := nm.getId.toString
      keyTy
      valTy
      keyBytes := opts.elemBytes?
      valBytes := opts.valBytes?
      valIsScalar := opts.valScalar?
      withC0Alloc := opts.withC0Alloc
      withRaiiGuard := opts.withRaii
      ns? := opts.ns?
    }
    let src := genFxMapCpp0 cfg
    elabGenSrc opts nm.getId [cfg.slotName, cfg.name] src
  | `(c0_fxset! $[$optsStx:c0ContOpts]? $nm:ident $keyStx:c0ContTy) => do
    let opts ← parseGenContOpts optsStx
    let keyTy ← parseContTy keyStx
    let cfg : FxSetConfig := {
      name := nm.getId.toString
      keyTy
      keyBytes := opts.elemBytes?
      withC0Alloc := opts.withC0Alloc
      withRaiiGuard := opts.withRaii
      ns? := opts.ns?
    }
    let src := genFxSetCpp0 cfg
    elabGenSrc opts nm.getId [cfg.slotName, cfg.name] src
  | `(c0_undo_trail! $[$optsStx:c0ContOpts]? $nm:ident $elemStx:c0ContTy) => do
    let opts ← parseGenContOpts optsStx
    let elemTy ← parseContTy elemStx
    let cfg : UndoTrailConfig := {
      name := nm.getId.toString
      elemTy
      elemBytes := opts.elemBytes?
      elemIsScalar := opts.elemScalar?
      withC0Alloc := opts.withC0Alloc
      withRaiiGuard := opts.withRaii
      ns? := opts.ns?
    }
    let src := genUndoTrailCpp0 cfg
    elabGenSrc opts nm.getId [cfg.name] src

end

end LeanQbe.T.Std.Containers
