/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Layout
public import LeanQbe.T.Frontend.C0.Lower
public import LeanQbe.T.Frontend.C0.Elab
public import LeanQbe.T.Frontend.C0.ProjectElab
public import LeanQbe.T.Frontend.C0.RecordBytesElab
public import LeanQbe.T.Frontend.C0.ConstTableElab
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Lexer
public import LeanQbe.T.Frontend.C0.Cpp.Parser
public import LeanQbe.T.Frontend.C0.Cpp.EmitC0
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import LeanQbe.T.Frontend.C0.Cpp.ConstRef
public import LeanQbe.T.Frontend.C0.Cpp.ElabCore
public import LeanQbe.T.Frontend.C0.Cpp.CoreElab
public import LeanQbe.T.Frontend.C0.Cpp.ClassRaiiLower
public import LeanQbe.T.Frontend.C0.Cpp.ClassRaii
public import LeanQbe.T.Frontend.C0.Cpp.StdTypes
public import LeanQbe.T.Frontend.C0.Cpp.OverloadStd
public import LeanQbe.T.Frontend.C0.Cpp.Cxx17Sugar
public import LeanQbe.T.Frontend.C0.Cpp.BoringContainers
public import LeanQbe.T.Frontend.C0.Cpp.MoveSem
public import LeanQbe.T.Frontend.C0.Cpp.Obj.Hierarchy
public import LeanQbe.T.Frontend.C0.Cpp.Obj.VTable
public import LeanQbe.T.Frontend.C0.Cpp.Obj.ObjLower
public import LeanQbe.T.Frontend.C0.Cpp.Lower
public import LeanQbe.T.Notation
public meta import Lean.Elab.Command
public meta import LeanQbe.T.Frontend.C0.Syntax
public meta import LeanQbe.T.Frontend.C0.Layout
public meta import LeanQbe.T.Frontend.C0.Lower
public meta import LeanQbe.T.Frontend.C0.Elab
public meta import LeanQbe.T.Frontend.C0.ProjectElab
public meta import LeanQbe.T.Frontend.C0.RecordBytesElab
public meta import LeanQbe.T.Frontend.C0.ConstTableElab
public meta import LeanQbe.T.Frontend.C0.Cpp.EmitC0
public meta import LeanQbe.T.Frontend.C0.Cpp.ElabCore
public meta import LeanQbe.T.Frontend.C0.Cpp.CoreElab
public meta import LeanQbe.T.Frontend.C0.Cpp.Lower
public meta import LeanQbe.T.Notation

/-!
# Production C++0 User Elaboration Commands & Multi-File Project Support (`Cpp.Elab`)

Full-pipeline (`Cpp.Lower.compileCpp0ToC0`) Lean 4 elaboration commands mirroring `C0.Elab` and
`C0.ProjectElab` (named `*Elab.lean` per M3; callers MUST privately `import` this module):

* `cpp0_header! <name> "..."` / `cpp0_header_file! <name> "path.hpp"`: register reusable C++0
  headers in `C0.c0HeaderExt` (shared seamlessly with `c0_header!`).
* `cpp0_decl! [(opts)] [pfx] "..."`: compile & elaborate inline C++0 source into `<fn>_body`,
  `<fn>`, `<pfx>_fns`, `<pfx>_module`, and (with `wf := true`) `O(|lfn|)` `Func.Wf` (`<= std3`).
* `cpp0_file! [(opts)] [pfx] "path.cpp"` and `cpp0_file! [(opts)] [pfx] ["a.cpp", "b.cpp", ...]`:
  single-file and multi-file C++0 project elaboration with automatic recursive relative
  `#include "..."` resolution from both `c0HeaderExt` and disk (skipping host-only `c0.h`/`cpp0.h`
  so the exact same `.cpp` files compile under `clang++ -std=c++17 -fsanitize=undefined,address`!).
* `cpp0_record_bytes! [[S1, ...]] "..."`, `cpp0_decl_and_record_bytes!`, and
  `cpp0_file_and_record_bytes!`: zero-diff `c0_record_bytes!` integration (`S.At`, `S.toBytes`,
  `S.fromBytes`, `@[fc_bytes]` slice/set lemmas).
* `#cpp0_desugar "..."` and `#cpp0_shape <fn>`: inspect desugared C0 output and lowered `FnShape`.
* `elabProjectCpp0` / `elabProjectCpp0Files`: multi-file project driver mirroring
  `C0.ProjectElab.elabProjectC0` (`forceExpose := true` + `elabProjectSrcPostlude`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.C0.Cpp

open Lean Elab Command Term Meta
open LeanQbe.T
open LeanQbe.T.Frontend.C0

/-! ## Disk `#include "..."` Discovery for Multi-File Projects -/

private meta def isHostCompatHeader (hdrName : String) : Bool :=
  hdrName == "c0.h" || hdrName.endsWith "/c0.h" ||
  hdrName == "cpp0.h" || hdrName.endsWith "/cpp0.h"

/-- Scan `src` for quoted `#include "name"` directives (skipping lines not starting with `#`). -/
private meta def scanQuotedIncludes (src : String) : List String := Id.run do
  let mut out : List String := []
  for rawLine in src.splitOn "\n" do
    let line := rawLine.trimAscii.toString
    if line.startsWith "#" then
      let rest := (line.drop 1).trimAscii.toString
      if rest.startsWith "include" then
        let afterInc := (rest.drop 7).trimAscii.toString
        if afterInc.startsWith "\"" then
          let cs := afterInc.toList.drop 1
          let nmCs := cs.takeWhile (· != '"')
          if (cs.drop nmCs.length).head? == some '"' then
            let nm := String.ofList nmCs
            if !nm.isEmpty then
              out := out ++ [nm]
  return out

/-- Recursively load local relative `#include "..."` headers from disk into `hdrMap` (preserving
any headers already registered in `C0.c0HeaderExt`, and skipping host-only `c0.h` / `cpp0.h`). -/
private meta partial def collectDiskHeaders (baseDir : System.FilePath) (src : String)
    (hdrMap : Std.HashMap String String) (visited : Std.HashSet String := {})
    (depth : Nat := 32) : IO (Std.HashMap String String) := do
  if depth == 0 then return hdrMap
  let mut curMap := hdrMap
  let mut curVisited := visited
  for inc in scanQuotedIncludes src do
    if isHostCompatHeader inc || curVisited.contains inc then
      continue
    curVisited := curVisited.insert inc
    if (lookupHeader curMap inc).isSome then
      continue
    let candPath := baseDir / inc
    if ← candPath.pathExists then
      let hdrSrc ← IO.FS.readFile candPath
      curMap := curMap.insert inc hdrSrc
      let subDir := candPath.parent.getD baseDir
      curMap ← collectDiskHeaders subDir hdrSrc curMap curVisited (depth - 1)
  return curMap

private meta def loadCpp0FileUnit (baseHdrs : Std.HashMap String String)
    (fp : System.FilePath) : IO (String × Std.HashMap String String) := do
  let src ← IO.FS.readFile fp
  let dir := fp.parent.getD (System.FilePath.mk ".")
  let hdrs ← collectDiskHeaders dir src baseHdrs
  pure (src, hdrs)

/-! ## Full-Pipeline Elaboration Drivers -/

/-- Register a C++0 header loaded from disk in `C0.c0HeaderExt`. -/
meta def elabCpp0HeaderFile (name : String) (pathStr : String) : CommandElabM Unit := do
  let fp ← resolveRepoFilePath pathStr
  let src ← IO.FS.readFile fp
  elabCpp0Header name src

/-- Compile inline C++0 source with the full 7-pass pipeline and elaborate all definitions
(including C++0 surface `FnInlineAttr` / `InlineHint` attributes). -/
public meta def elabCpp0Module (modPrefix? : Option Name) (src : String)
    (exits : List Sym := []) (forceExpose : Bool := false)
    (registerShapes : Bool := true) (emitModule : Bool := true)
    (emitWf : Bool := false) (pruneInline : Bool := false)
    (flattenElseIf : Bool := false) (balancedSwitch : Bool := true)
    (cyclic : Bool := false) (forceCompact : Bool := false)
    (realFnPtr : Bool := true)
    (contextParam? : Option ContextParamCfg := none) : CommandElabM Unit := do
  let hdrMap := getC0Headers (← getEnv)
  let (tu, fnAttrs) ← match compileCpp0ToC0WithAttrs src hdrMap (realFnPtr := realFnPtr)
      (contextParam? := contextParam?) with
    | .ok r => pure r
    | .error err => throwError err
  elabCpp0TU modPrefix? tu exits forceExpose registerShapes emitModule
    emitWf pruneInline flattenElseIf balancedSwitch cyclic
    (forceCompact := forceCompact) (fnAttrs := fnAttrs)

/-- Compile a single on-disk C++0 file (with automatic local `#include` discovery + `c0HeaderExt`)
and elaborate all functions & module definitions. -/
meta def elabCpp0File (modPrefix? : Option Name) (pathStr : String)
    (exits : List Sym := []) (forceExpose : Bool := false)
    (registerShapes : Bool := true) (emitModule : Bool := true)
    (emitWf : Bool := false) (pruneInline : Bool := false)
    (flattenElseIf : Bool := false) (balancedSwitch : Bool := true)
    (cyclic : Bool := false) (forceCompact : Bool := false)
    (realFnPtr : Bool := true)
    (contextParam? : Option ContextParamCfg := none) : CommandElabM Unit := do
  let baseHdrs := getC0Headers (← getEnv)
  let fp ← resolveRepoFilePath pathStr
  let (src, hdrs) ← loadCpp0FileUnit baseHdrs fp
  let (tu, fnAttrs) ← match compileCpp0ToC0WithAttrs src hdrs (realFnPtr := realFnPtr)
      (contextParam? := contextParam?) with
    | .ok r => pure r
    | .error err => throwError "cpp0_file! ({pathStr}): {err}"
  elabCpp0TU modPrefix? tu exits forceExpose registerShapes emitModule
    emitWf pruneInline flattenElseIf balancedSwitch cyclic
    (forceCompact := forceCompact) (fnAttrs := fnAttrs)

/-- Compile and link multiple on-disk C++0 translation units into a single elaborated module
(preserving per-TU header/macro/`using` isolation and verifying cross-TU link consistency). -/
public meta def elabCpp0Files (modPrefix? : Option Name) (paths : List String)
    (exits : List Sym := []) (forceExpose : Bool := false)
    (registerShapes : Bool := true) (emitModule : Bool := true)
    (emitWf : Bool := false) (pruneInline : Bool := false)
    (flattenElseIf : Bool := false) (balancedSwitch : Bool := true)
    (cyclic : Bool := false) (forceCompact : Bool := false)
    (realFnPtr : Bool := true)
    (contextParam? : Option ContextParamCfg := none) : CommandElabM Unit := do
  let baseHdrs := getC0Headers (← getEnv)
  let units ← paths.mapM fun p => do
    let fp ← resolveRepoFilePath p
    liftIO (loadCpp0FileUnit baseHdrs fp)
  let (tu, fnAttrs) ← match compileCpp0MultiToC0WithAttrs units (realFnPtr := realFnPtr)
      (contextParam? := contextParam?) with
    | .ok r => pure r
    | .error err => throwError "cpp0_file! (multi-file): {err}"
  elabCpp0TU modPrefix? tu exits forceExpose registerShapes emitModule
    emitWf pruneInline flattenElseIf balancedSwitch cyclic
    (forceCompact := forceCompact) (fnAttrs := fnAttrs)

/-- Generate `c0_record_bytes!` views & `@[fc_bytes]` lemmas from C++0 source. -/
meta def elabCpp0RecordBytes (filter? : Option (List String)) (src : String)
    (realFnPtr : Bool := true) (contextParam? : Option ContextParamCfg := none) :
    CommandElabM Unit :=
  elabCpp0RecordBytesWith
    (fun s h => compileCpp0ToC0 s h (realFnPtr := realFnPtr) (contextParam? := contextParam?))
    filter? src

/-- Compile C++0 source once and elaborate BOTH `c0_record_bytes!` views and functions/module. -/
public meta def elabCpp0DeclAndRecordBytes (modPrefix? : Option Name)
    (filter? : Option (List String)) (src : String)
    (exits : List Sym := []) (forceExpose : Bool := false)
    (registerShapes : Bool := true) (emitModule : Bool := true)
    (emitWf : Bool := false) (pruneInline : Bool := false)
    (flattenElseIf : Bool := false) (balancedSwitch : Bool := true)
    (cyclic : Bool := false) (forceCompact : Bool := false)
    (realFnPtr : Bool := true)
    (contextParam? : Option ContextParamCfg := none) : CommandElabM Unit := do
  let hdrMap := getC0Headers (← getEnv)
  let (tu, fnAttrs) ← match compileCpp0ToC0WithAttrs src hdrMap (realFnPtr := realFnPtr)
      (contextParam? := contextParam?) with
    | .ok r => pure r
    | .error err => throwError err
  let structsSrc := emitC0StructsOnly tu
  elabC0RecordBytes filter? structsSrc
  emitCpp0RecordF64Markers tu filter?
  elabCpp0TU modPrefix? tu exits forceExpose registerShapes emitModule
    emitWf pruneInline flattenElseIf balancedSwitch cyclic
    (forceCompact := forceCompact) (fnAttrs := fnAttrs)

/-- Compile an on-disk C++0 file once and elaborate BOTH `c0_record_bytes!` views and functions. -/
meta def elabCpp0FileAndRecordBytes (modPrefix? : Option Name)
    (filter? : Option (List String)) (pathStr : String)
    (exits : List Sym := []) (forceExpose : Bool := false)
    (registerShapes : Bool := true) (emitModule : Bool := true)
    (emitWf : Bool := false) (pruneInline : Bool := false)
    (flattenElseIf : Bool := false) (balancedSwitch : Bool := true)
    (cyclic : Bool := false) (forceCompact : Bool := false)
    (realFnPtr : Bool := true)
    (contextParam? : Option ContextParamCfg := none) : CommandElabM Unit := do
  let baseHdrs := getC0Headers (← getEnv)
  let fp ← resolveRepoFilePath pathStr
  let (src, hdrs) ← loadCpp0FileUnit baseHdrs fp
  let (tu, fnAttrs) ← match compileCpp0ToC0WithAttrs src hdrs (realFnPtr := realFnPtr)
      (contextParam? := contextParam?) with
    | .ok r => pure r
    | .error err => throwError "cpp0_file_and_record_bytes! ({pathStr}): {err}"
  let structsSrc := emitC0StructsOnly tu
  elabC0RecordBytes filter? structsSrc
  emitCpp0RecordF64Markers tu filter?
  elabCpp0TU modPrefix? tu exits forceExpose registerShapes emitModule
    emitWf pruneInline flattenElseIf balancedSwitch cyclic
    (forceCompact := forceCompact) (fnAttrs := fnAttrs)

/-- Project-level C++0 elaboration mirroring `C0.ProjectElab.elabProjectC0`: emits
`@[expose] public` `<fn>_body`, `<fn>`, and `<pfx>_fns` declarations, optionally followed by
`elabProjectSrcPostlude` (`fns`, `<fn>_wf`, balanced-tree `fns_wf`, `<= std3`). -/
meta def elabProjectCpp0 (pfx : Name) (src : String) (postlude : Bool := false)
    (tag : String := "cpp0_src_postlude!")
    (pruneInline : Bool := false) (flattenElseIf : Bool := false)
    (balancedSwitch : Bool := true) (cyclic : Bool := false)
    (realFnPtr : Bool := true)
    (contextParam? : Option ContextParamCfg := none) : CommandElabM Unit := do
  elabCpp0Module (some pfx) src (forceExpose := true) (emitModule := false)
    (pruneInline := pruneInline) (flattenElseIf := flattenElseIf)
    (balancedSwitch := balancedSwitch) (cyclic := cyclic) (realFnPtr := realFnPtr)
    (contextParam? := contextParam?)
  if postlude then
    elabProjectSrcPostlude pfx tag

/-- Multi-file project-level C++0 elaboration linking `paths` and emitting `@[expose] public`
definitions + optional `elabProjectSrcPostlude`. -/
meta def elabProjectCpp0Files (pfx : Name) (paths : List String) (postlude : Bool := false)
    (tag : String := "cpp0_src_postlude!")
    (pruneInline : Bool := false) (flattenElseIf : Bool := false)
    (balancedSwitch : Bool := true) (cyclic : Bool := false)
    (realFnPtr : Bool := true)
    (contextParam? : Option ContextParamCfg := none) : CommandElabM Unit := do
  elabCpp0Files (some pfx) paths (forceExpose := true) (emitModule := false)
    (pruneInline := pruneInline) (flattenElseIf := flattenElseIf)
    (balancedSwitch := balancedSwitch) (cyclic := cyclic) (realFnPtr := realFnPtr)
    (contextParam? := contextParam?)
  if postlude then
    elabProjectSrcPostlude pfx tag

/-! ## Production User Commands (`cpp0_*!`, `#cpp0_desugar`, `#cpp0_shape`) -/

public section

declare_syntax_cat cpp0DeclOpt
syntax ident " := " ident : cpp0DeclOpt
syntax ident " := " "(" str "," str ")" : cpp0DeclOpt
syntax cpp0DeclOpts := "(" sepBy1(cpp0DeclOpt, ",") ")"

meta def parseFullCpp0DeclOpts (opts? : Option (TSyntax ``cpp0DeclOpts)) :
    CommandElabM Cpp0DeclOptsCfg := do
  let some opts := opts? | return {}
  let items := (opts.raw.getArg 1).getSepArgs
  if items.isEmpty then
    throwErrorAt opts "invalid cpp0 options"
  let mut cfg : Cpp0DeclOptsCfg := {}
  for item in items do
    match (⟨item⟩ : TSyntax `cpp0DeclOpt) with
    | `(cpp0DeclOpt| $k:ident := ($nm:str, $ty:str)) =>
      match k.getId with
      | `contextParam =>
        let nmStr := nm.getString
        let tyStr := ty.getString
        if nmStr.isEmpty || tyStr.isEmpty then
          throwErrorAt k "cpp0 option 'contextParam' requires non-empty (name, type) strings"
        cfg := { cfg with contextParam := some { name := nmStr, tyStr } }
      | _ => throwErrorAt k s!"unknown cpp0 pair option '{k.getId}'"
    | `(cpp0DeclOpt| $k:ident := $v:ident) =>
      let b ← match v.getId with
        | `true => pure true
        | `false => pure false
        | _ => throwErrorAt v s!"expected 'true' or 'false', got '{v.getId}'"
      cfg ← match k.getId with
        | `wf => pure { cfg with emitWf := b }
        | `prune_inline => pure { cfg with pruneInline := b }
        | `flattenElseIf => pure { cfg with flattenElseIf := b }
        | `balancedSwitch => pure { cfg with balancedSwitch := b }
        | `cyclic => pure { cfg with cyclic := b }
        | `compact => pure { cfg with forceCompact := b }
        | `expose => pure { cfg with forceExpose := b }
        | `real_fnptr =>
          if !b then
            throwErrorAt k ("cpp0 option 'real_fnptr := false' is retired in Phase FN-4; " ++
              "real 8-byte function pointers are always enabled")
          else pure { cfg with realFnPtr := true }
        | _ => throwErrorAt k s!"unknown cpp0 option '{k.getId}'"
    | _ => throwErrorAt item "invalid cpp0 option"
  pure cfg

syntax "cpp0_header! " ident str : command
syntax "cpp0_header! " str str : command
syntax "cpp0_header_file! " ident str : command
syntax "cpp0_header_file! " str str : command
syntax "cpp0_decl! " (cpp0DeclOpts)? (ident)? str : command
syntax "cpp0_file! " (cpp0DeclOpts)? (ident)? str : command
syntax "cpp0_file! " (cpp0DeclOpts)? (ident)? "[" str,+ "]" : command
syntax "cpp0_record_bytes! " (cpp0DeclOpts)? ("[" ident,* "]")? str : command
syntax "cpp0_decl_and_record_bytes! " (cpp0DeclOpts)? (ident)? ("[" ident,* "]")? str : command
syntax "cpp0_file_and_record_bytes! " (cpp0DeclOpts)? (ident)? ("[" ident,* "]")? str : command
syntax "#cpp0_desugar " (cpp0DeclOpts)? str : command
syntax "#cpp0_shape " ident : command
syntax "#cpp0_shape " str : command

elab_rules : command
  | `(cpp0_header! $id:ident $src:str) =>
    elabCpp0Header id.getId.toString src.getString
  | `(cpp0_header! $id:str $src:str) =>
    elabCpp0Header id.getString src.getString
  | `(cpp0_header_file! $id:ident $path:str) =>
    elabCpp0HeaderFile id.getId.toString path.getString
  | `(cpp0_header_file! $id:str $path:str) =>
    elabCpp0HeaderFile id.getString path.getString
  | `(cpp0_decl! $[$opts:cpp0DeclOpts]? $[$pfx:ident]? $src:str) => do
    let cfg ← parseFullCpp0DeclOpts opts
    elabCpp0Module (pfx.map (·.getId)) src.getString
      (emitWf := cfg.emitWf) (pruneInline := cfg.pruneInline)
      (flattenElseIf := cfg.flattenElseIf) (balancedSwitch := cfg.balancedSwitch)
      (cyclic := cfg.cyclic) (forceCompact := cfg.forceCompact)
      (realFnPtr := cfg.realFnPtr) (contextParam? := cfg.contextParam)
  | `(cpp0_file! $[$opts:cpp0DeclOpts]? $[$pfx:ident]? $path:str) => do
    let cfg ← parseFullCpp0DeclOpts opts
    elabCpp0File (pfx.map (·.getId)) path.getString
      (emitWf := cfg.emitWf) (pruneInline := cfg.pruneInline)
      (flattenElseIf := cfg.flattenElseIf) (balancedSwitch := cfg.balancedSwitch)
      (cyclic := cfg.cyclic) (forceCompact := cfg.forceCompact)
      (realFnPtr := cfg.realFnPtr) (contextParam? := cfg.contextParam)
  | `(cpp0_file! $[$opts:cpp0DeclOpts]? $[$pfx:ident]? [ $paths:str,* ]) => do
    let cfg ← parseFullCpp0DeclOpts opts
    let pathList := paths.getElems.toList.map (·.getString)
    elabCpp0Files (pfx.map (·.getId)) pathList
      (emitWf := cfg.emitWf) (pruneInline := cfg.pruneInline)
      (flattenElseIf := cfg.flattenElseIf) (balancedSwitch := cfg.balancedSwitch)
      (cyclic := cfg.cyclic) (forceCompact := cfg.forceCompact)
      (realFnPtr := cfg.realFnPtr) (contextParam? := cfg.contextParam)
  | `(cpp0_record_bytes! $[$opts:cpp0DeclOpts]? $[ [ $ss:ident,* ] ]? $src:str) => do
    let cfg ← parseFullCpp0DeclOpts opts
    elabCpp0RecordBytes
      (ss.map fun xs => xs.getElems.toList.map (·.getId.toString)) src.getString
      (realFnPtr := cfg.realFnPtr) (contextParam? := cfg.contextParam)
  | `(cpp0_decl_and_record_bytes! $[$opts:cpp0DeclOpts]? $[$pfx:ident]?
        $[ [ $ss:ident,* ] ]? $src:str) => do
    let cfg ← parseFullCpp0DeclOpts opts
    elabCpp0DeclAndRecordBytes (pfx.map (·.getId))
      (ss.map fun xs => xs.getElems.toList.map (·.getId.toString)) src.getString
      (emitWf := cfg.emitWf) (pruneInline := cfg.pruneInline)
      (flattenElseIf := cfg.flattenElseIf) (balancedSwitch := cfg.balancedSwitch)
      (cyclic := cfg.cyclic) (forceCompact := cfg.forceCompact)
      (realFnPtr := cfg.realFnPtr) (contextParam? := cfg.contextParam)
  | `(cpp0_file_and_record_bytes! $[$opts:cpp0DeclOpts]? $[$pfx:ident]?
        $[ [ $ss:ident,* ] ]? $path:str) => do
    let cfg ← parseFullCpp0DeclOpts opts
    elabCpp0FileAndRecordBytes (pfx.map (·.getId))
      (ss.map fun xs => xs.getElems.toList.map (·.getId.toString)) path.getString
      (emitWf := cfg.emitWf) (pruneInline := cfg.pruneInline)
      (flattenElseIf := cfg.flattenElseIf) (balancedSwitch := cfg.balancedSwitch)
      (cyclic := cfg.cyclic) (forceCompact := cfg.forceCompact)
      (realFnPtr := cfg.realFnPtr) (contextParam? := cfg.contextParam)
  | `(#cpp0_desugar $[$opts:cpp0DeclOpts]? $src:str) => do
    let cfg ← parseFullCpp0DeclOpts opts
    elabCpp0DesugarWith
      (fun s h => compileCpp0ToC0 s h (realFnPtr := cfg.realFnPtr)
        (contextParam? := cfg.contextParam))
      src.getString
  | `(#cpp0_shape $id:ident) => do
    let (byLean, byC) := c0ShapeExt.getState (← getEnv)
    let ns ← getCurrNamespace
    let sh? := byLean.find? id.getId <|> byLean.find? (ns ++ id.getId) <|>
      byC.get? id.getId.toString
    match sh? with
    | some sh => logInfo sh.format
    | none => throwErrorAt id s!"no C++0 shape metadata registered for '{id.getId}'"
  | `(#cpp0_shape $nm:str) => do
    let (_, byC) := c0ShapeExt.getState (← getEnv)
    match byC.get? nm.getString with
    | some sh => logInfo sh.format
    | none => throwErrorAt nm s!"no C++0 shape metadata registered for \"{nm.getString}\""

end

end LeanQbe.T.Frontend.C0.Cpp
