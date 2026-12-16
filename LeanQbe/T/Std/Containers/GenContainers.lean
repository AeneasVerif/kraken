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
set_option compiler.extract_closed false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false

namespace LeanQbe.T.Std.Containers

open Lean Elab Command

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

/-- Generate and elaborate a typed `C0++` `Vec_<T>` container (`init`, `push`, `pop`, `get`, `set`,
`reserve`, `clear`, `free`, `as_span`, plus optional `C0Alloc` heap growth & `VecAt` spec). -/
syntax (name := c0VecCmd) "c0_vec! " (c0ContOpts)? ident c0ContTy : command

/-- Generate and elaborate a typed `C0++` open-addressed Robin-Hood `FxMap_<K, V>` container. -/
syntax (name := c0FxMapCmd) "c0_fxmap! " (c0ContOpts)? ident c0ContTy c0ContTy : command

/-- Generate and elaborate a typed `C0++` open-addressed Robin-Hood `FxSet_<K>` container. -/
syntax (name := c0FxSetCmd) "c0_fxset! " (c0ContOpts)? ident c0ContTy : command

/-- Generate and elaborate a typed `C0++` LIFO `UndoTrail_<T>` checkpoint/rollback stack. -/
syntax (name := c0UndoTrailCmd) "c0_undo_trail! " (c0ContOpts)? ident c0ContTy : command

end

meta section

private abbrev ContOpts := List (String × String)

private def getOpt (opts : ContOpts) (k : String) : Option String :=
  match opts with
  | [] => none
  | (k', v) :: rest => if k == k' then some v else getOpt rest k

private def getOptBool (opts : ContOpts) (k : String) : Option Bool :=
  (getOpt opts k).map (· == "true")

private def getBoolD (opts : ContOpts) (k : String) (d : Bool) : Bool :=
  (getOptBool opts k).getD d

private def getOptNat (opts : ContOpts) (k : String) : Option Nat :=
  (getOpt opts k).bind String.toNat?

private def lookupKVGo (pfx : String) : List String → Option String
  | [] => none
  | item :: rest =>
    if item.startsWith pfx then some (item.drop pfx.length).toString
    else lookupKVGo pfx rest

@[noinline] private def lookupKV (tbl key : String) : Option String :=
  lookupKVGo (key ++ ":") (tbl.splitOn "|")

private def parseContTy (stx : Syntax) : Except (Syntax × String) String :=
  if stx.getNumArgs == 1 then
    let a := stx.getArg 0
    if a.isIdent then .ok a.getId.toString
    else match a.isStrLit? with
      | some s => .ok s
      | none => .error (stx, "expected C0++ type identifier or string")
  else .error (stx, "expected C0++ type identifier or string")

private def parseContVal (kind : String) (v : Syntax) : Except (Syntax × String) String :=
  if v.getNumArgs != 1 then .error (v, "invalid container option value")
  else
    let a := v.getArg 0
    if kind == "b" then
      if a.isIdent then
        let s := a.getId.toString
        if s == "true" || s == "false" then .ok s
        else .error (v, "expected 'true' or 'false', got '" ++ s ++ "'")
      else .error (v, "expected boolean 'true' or 'false'")
    else if kind == "n" then
      match a.isNatLit? with
      | some n => .ok (toString n)
      | none => .error (v, "expected natural number literal")
    else if kind == "s" then
      match a.isStrLit? with
      | some s => .ok s
      | none => if a.isIdent then .ok a.getId.toString
                else .error (v, "expected string literal or identifier")
    else
      if a.isIdent then .ok a.getId.toString
      else .error (v, "expected identifier")

private def parseOptItems (acc : ContOpts) : List Syntax → Except (Syntax × String) ContOpts
  | [] => .ok acc
  | item :: rest => do
    if !item.isOfKind ``c0ContOpt || item.getNumArgs != 3 then
      .error (item, "invalid container option")
    let k := item.getArg 0
    if !k.isIdent then .error (item, "invalid container option")
    let kStr := k.getId.toString
    let optTbl :=
      "wf:b|prune_inline:b|c0alloc:b|raii:b|record_bytes:b|spec:b|" ++
      "bytes:n|val_bytes:n|scalar:b|val_scalar:b|ns:s|pfx:i|header:s"
    let some kind := lookupKV optTbl kStr
      | .error (k, "unknown container option '" ++ kStr ++ "'")
    let val ← parseContVal kind (item.getArg 2)
    parseOptItems ((kStr, val) :: acc) rest

private def parseGenContOpts (optNode : Syntax) : Except (Syntax × String) ContOpts :=
  if optNode.isNone then .ok []
  else
    let opts := optNode.getArg 0
    if opts.isOfKind ``c0ContOpts && opts.getNumArgs == 3 then
      parseOptItems [] (opts.getArg 1).getSepArgs.toList
    else .error (opts, "invalid container options")

private def inferLeanC0TyStr (tyStr : String) : Option String :=
  let t := tyStr.trimAscii.toString
  let tyTbl :=
    "bool:Ty.bool|_Bool:Ty.bool|u8:i8|i8:i8|uint8_t:i8|int8_t:i8|" ++
    "u16:i16|i16:i16|uint16_t:i16|int16_t:i16|u32:i32|i32:i32|uint32_t:i32|int32_t:i32|" ++
    "u64:i64|i64:i64|uint64_t:i64|int64_t:i64|size_t:i64|uintptr_t:i64|intptr_t:i64"
  let suf? := if t.endsWith "*" then some "i64" else lookupKV tyTbl t
  suf?.map ("LeanQbe.T." ++ ·)

private def escapeChar (acc : String) (c : Char) : String :=
  if c == '\\' then acc ++ "\\\\"
  else if c == '"' then acc ++ "\\\""
  else if c == '\n' then acc ++ "\\n"
  else if c == '\r' then acc ++ "\\r"
  else if c == '\t' then acc ++ "\\t"
  else acc.push c

private def escapeLeanStrLit (s : String) : String :=
  (s.foldl escapeChar "\"") ++ "\""

private def prefixRecNames (ns? : Option String) : List String → List String
  | [] => []
  | r :: rs =>
    (match ns? with | some ns => ns ++ "__" ++ r | none => r) :: prefixRecNames ns? rs

private def buildGenSrcCmd (opts : ContOpts) (defaultPfx : String)
    (recNames : List String) (src : String) : String × String :=
  let srcLit := escapeLeanStrLit src
  match getOpt opts "header" with
  | some hdr => ("<c0_container header>", "cpp0_header! " ++ escapeLeanStrLit hdr ++ " " ++ srcLit)
  | none =>
    let pfx := (getOpt opts "pfx").getD defaultPfx
    let wfStr := if getBoolD opts "wf" true then "true" else "false"
    let piStr := if getBoolD opts "prune_inline" false then "true" else "false"
    let optsStr := "(wf := " ++ wfStr ++ ", prune_inline := " ++ piStr ++ ") " ++ pfx ++ " "
    if getBoolD opts "record_bytes" true then
      let filterStr :=
        "[" ++ String.intercalate ", " (prefixRecNames (getOpt opts "ns") recNames) ++ "] "
      ("<c0_container decl_and_record_bytes>",
       "cpp0_decl_and_record_bytes! " ++ optsStr ++ filterStr ++ srcLit)
    else
      ("<c0_container decl>", "cpp0_decl! " ++ optsStr ++ srcLit)

private def hasPubContImp : List Import → Bool
  | [] => false
  | imp :: rest =>
    if imp.module == `LeanQbe.T.Std.Containers.GenContainers && imp.isExported && !imp.isMeta then
      true
    else hasPubContImp rest

private def buildVecSpecCmds (opts : ContOpts) (structRaw elemTy : String) (pubCont : Bool) :
    Except String (List (String × String)) := do
  if !getBoolD opts "spec" false || (getOpt opts "header").isSome then return []
  if !getBoolD opts "record_bytes" true then
    .error "c0_vec! (spec := true) requires (record_bytes := true)"
  let some c0TyStr := inferLeanC0TyStr elemTy
    | .error ("c0_vec! (spec := true): unsupported scalar C0 Ty for '" ++ elemTy ++ "'")
  let sn := match getOpt opts "ns" with | some ns => ns ++ "__" ++ structRaw | none => structRaw
  let vecAtVis := if pubCont then "@[expose] public def " else "def "
  let thmVis := if pubCont then "public theorem " else "theorem "
  let vecAtCmd :=
    vecAtVis ++ sn ++ ".VecAt (pVec data : BitVec 64) (cap : BitVec 32) " ++
    "(xs slack : List (LeanQbe.T.Val " ++ c0TyStr ++ ")) : _root_.Mem 64 → Prop :=\n" ++
    "  LeanQbe.T.Std.Containers.VecStateAt " ++ c0TyStr ++
    "\n    (fun p d l c => Eq ((" ++ sn ++ ".mk d l c).At p)) pVec data cap xs slack\n"
  let bijCmd :=
    thmVis ++ sn ++ ".vec_bij (v : " ++ sn ++ ") :\n    " ++
    sn ++ ".fromBytes (" ++ sn ++ ".toBytes v) = v :=\n  " ++ sn ++ ".fromBytes_toBytes v\n"
  return [("<c0_vec! VecAt>", vecAtCmd), ("<c0_vec! vec_bij>", bijCmd)]

private def prepareContCmd (kind : UInt8) (stx : Syntax) :
    Except (Syntax × String) (ContOpts × String × List String × String × Option String) := do
  let opts ← parseGenContOpts (stx.getArg 1)
  let name := (stx.getArg 2).getId.toString
  let ty1 ← parseContTy (stx.getArg 3)
  let withC0Alloc := getBoolD opts "c0alloc" false
  let withRaiiGuard := getBoolD opts "raii" false
  let ns? := getOpt opts "ns"
  let elemBytes := getOptNat opts "bytes"
  if kind == 0 then
    let cfg : VecConfig := {
      name, elemTy := ty1, elemBytes, elemIsScalar := getOptBool opts "scalar",
      withC0Alloc, withRaiiGuard, ns?
    }
    return (opts, name, [cfg.name], genVecCpp0 cfg, some ty1)
  else if kind == 1 then
    let ty2 ← parseContTy (stx.getArg 4)
    let cfg : FxMapConfig := {
      name, keyTy := ty1, valTy := ty2, keyBytes := elemBytes,
      valBytes := getOptNat opts "val_bytes", valIsScalar := getOptBool opts "val_scalar",
      withC0Alloc, withRaiiGuard, ns?
    }
    return (opts, name, [cfg.slotName, cfg.name], genFxMapCpp0 cfg, none)
  else if kind == 2 then
    let cfg : FxSetConfig := {
      name, keyTy := ty1, keyBytes := elemBytes, withC0Alloc, withRaiiGuard, ns?
    }
    return (opts, name, [cfg.slotName, cfg.name], genFxSetCpp0 cfg, none)
  else
    let cfg : UndoTrailConfig := {
      name, elemTy := ty1, elemBytes, elemIsScalar := getOptBool opts "scalar",
      withC0Alloc, withRaiiGuard, ns?
    }
    return (opts, name, [cfg.name], genUndoTrailCpp0 cfg, none)

@[noinline] private def failCmdAt (ref : Syntax) (msg : String) : CommandElabM Empty :=
  throw (.error ref (MessageData.ofFormat msg))

private def runCmdStrs : List (String × String) → CommandElabM Unit
  | [] => pure ()
  | (tag, cmdStr) :: rest => do
    match Parser.runParserCategory (← getEnv) `command cmdStr tag with
    | .ok stx => elabCommand stx; runCmdStrs rest
    | .error err => nomatch (← failCmdAt (← getRef)
        (tag ++ ": failed to parse generated command: " ++ err ++ "\n" ++ cmdStr))

@[noinline] private def elabContCmd (kind : UInt8) (expectedKind : Name) (arity : Nat)
    (stx : Syntax) : CommandElabM Unit := do
  unless stx.isOfKind expectedKind && stx.getNumArgs == arity do
    throw (.internal unsupportedSyntaxExceptionId)
  let (opts, name, recNames, src, vecElemTy?) ← match prepareContCmd kind stx with
    | .ok r => pure r
    | .error (ref, msg) => nomatch (← failCmdAt ref msg)
  runCmdStrs [buildGenSrcCmd opts name recNames src]
  if let some elemTy := vecElemTy? then
    let pubCont := hasPubContImp (← getEnv).header.imports.toList
    match buildVecSpecCmds opts name elemTy pubCont with
    | .error msg => nomatch (← failCmdAt (← getRef) msg)
    | .ok cmds => runCmdStrs cmds

@[command_elab c0VecCmd] public def elabC0Vec : CommandElab :=
  elabContCmd 0 ``c0VecCmd 4

@[command_elab c0FxMapCmd] public def elabC0FxMap : CommandElab :=
  elabContCmd 1 ``c0FxMapCmd 5

@[command_elab c0FxSetCmd] public def elabC0FxSet : CommandElab :=
  elabContCmd 2 ``c0FxSetCmd 4

@[command_elab c0UndoTrailCmd] public def elabC0UndoTrail : CommandElab :=
  elabContCmd 3 ``c0UndoTrailCmd 4

end

end LeanQbe.T.Std.Containers
