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
public import LeanQbe.T.Notation
public meta import Lean.Elab.Command
public meta import LeanQbe.T.Frontend.C0.Syntax
public meta import LeanQbe.T.Frontend.C0.Layout
public meta import LeanQbe.T.Frontend.C0.Lower
public meta import LeanQbe.T.Frontend.C0.Elab
public meta import LeanQbe.T.Frontend.C0.ProjectElab
public meta import LeanQbe.T.Frontend.C0.RecordBytesElab
public meta import LeanQbe.T.Frontend.C0.ConstTableElab
public meta import LeanQbe.T.Frontend.C0.Cpp.Syntax
public meta import LeanQbe.T.Frontend.C0.Cpp.Lexer
public meta import LeanQbe.T.Frontend.C0.Cpp.Parser
public meta import LeanQbe.T.Frontend.C0.Cpp.EmitC0
public meta import LeanQbe.T.Frontend.C0.Cpp.Mangle
public meta import LeanQbe.T.Frontend.C0.Cpp.ConstRef
public meta import LeanQbe.T.Frontend.C0.Cpp.ElabCore
public meta import LeanQbe.T.Notation

/-!
# Parameterized C++0 Command Elaboration Core (`CoreElab`)

Zero-diff bridge from any C++0 compiler pass pipeline (`String → HeaderMap → Except String
C0.TranslationUnit`) into the existing verified C0 & `LeanQbe.T` pipeline (named `*Elab.lean`
per LeanQbe's M3 module-system firewall convention; pure non-meta helpers live in `ElabCore`):

* `elabCpp0TU`: lowers a `C0.TranslationUnit` via `C0.lowerTranslationUnit`, checks acyclicity
  via `C0.checkLModuleAcyclic`, emits `<fn>_body : Func as rs` and `<fn> : Fn` via
  `C0.lFnToLeanExprM`, registers `#c0_shape` / `c0LFnExt` metadata, and (when `emitWf := true`)
  proves `<fn>_wf : Func.Wf <fn>_body` and `<pfx>_fns_wf` via `C0.c0_wf_of_denote` (`O(|lfn|)`,
  `0` `FlatLemmas` needed, `<= std3`).
* `elabCpp0ModuleWith`, `elabCpp0RecordBytesWith`, `elabCpp0DeclAndRecordBytesWith`,
  `elabCpp0Header`, and `elabCpp0DesugarWith`: parameterized drivers shared by PR-CPP-1,
  PR-CPP-2 (`ClassRaii`), PR-CPP-3 (`OverloadStd`), and PR-CPP-4 (`Elab`).
* `cpp0_core_header!`, `cpp0_core_decl!`, `cpp0_core_record_bytes!`,
  `cpp0_core_decl_and_record_bytes!`, `#cpp0_core_desugar`: PR-CPP-1 commands (reserving
  the unsuffixed `cpp0_*!` names for PR-CPP-4's full `Elab.lean`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open Lean Elab Command Term Meta
open LeanQbe.T
open LeanQbe.T.Notation
open LeanQbe.T.Frontend.C0

/-- Build a balanced binary `fns_wf` proof tree using `c0_fns_wf_*` (`depth ≤ ⌈log₂ N⌉`). -/
private meta partial def buildCppFnsWfTree (fnType listFnTy : Lean.Expr)
    (entries : Array (Name × Name)) (lo hi : Nat) : Lean.Expr × Lean.Expr :=
  if hi ≤ lo then
    (mkApp (Lean.mkConst ``List.nil [.one]) fnType, Lean.mkConst ``C0.c0_fns_wf_nil)
  else if lo + 1 == hi then
    let (fnName, wfName) := entries[lo]!
    let fnC := Lean.mkConst fnName
    let nilE := mkApp (Lean.mkConst ``List.nil [.one]) fnType
    let singE := mkApp3 (Lean.mkConst ``List.cons [.one]) fnType fnC nilE
    let pf := mkApp2 (Lean.mkConst ``C0.c0_fns_wf_singleton) fnC (Lean.mkConst wfName)
    (singE, pf)
  else
    let mid := (lo + hi) / 2
    let (xsE, hxPf) := buildCppFnsWfTree fnType listFnTy entries lo mid
    let (ysE, hyPf) := buildCppFnsWfTree fnType listFnTy entries mid hi
    let sliceConsts := (entries.extract lo hi).toList.map (fun (fnNm, _) => Lean.mkConst fnNm)
    let zsE := listLit fnType sliceConsts .one
    let eqPf := mkApp2 (Lean.mkConst ``Eq.refl [.succ .one]) listFnTy zsE
    let pf := mkAppN (Lean.mkConst ``C0.c0_fns_wf_append) #[xsE, ysE, zsE, eqPf, hxPf, hyPf]
    (zsE, pf)

private meta def addExposedCppAbbrev (name : Name) (type value : Lean.Expr)
    (forceExpose : Bool := false) : CoreM Unit := do
  let decl := .defnDecl {
    name, levelParams := [], type, value, hints := .abbrev, safety := .safe
  }
  addDecl decl (forceExpose := forceExpose)
  setReducibleAttribute name
  compileDecl decl
  enableRealizationsForConst name

/-- Elaborate an already-lowered `C0.TranslationUnit` into kernel `Func`/`Fn`/`Module`
definitions, optionally emitting `O(|lfn|)` `Func.Wf` proofs via `C0.c0_wf_of_denote`. -/
meta def elabCpp0TU (modPrefix? : Option Name) (tu : TranslationUnit)
    (exits : List Sym := []) (forceExpose : Bool := false)
    (registerShapes : Bool := true) (emitModule : Bool := true)
    (emitWf : Bool := false) (pruneInline : Bool := false)
    (flattenElseIf : Bool := false) (balancedSwitch : Bool := true)
    (cyclic : Bool := false) (rodataTables : Bool := false)
    (forceCompact : Bool := false) :
    CommandElabM Unit := do
  let layout ← match buildLayoutEnv tu (allowRodata := rodataTables) with
    | .ok e => pure e
    | .error err => throwError err
  let tblList ← match buildConstTables layout tu (allowRodata := rodataTables) with
    | .ok ts => pure ts
    | .error err => throwError err
  let lmod ← match lowerTranslationUnit tu (pruneInline := pruneInline)
      (flattenElseIf := flattenElseIf) (balancedSwitch := balancedSwitch)
      (rodataTables := rodataTables) with
    | .ok m => pure m
    | .error err => throwError err
  let lmod : LModule := if exits.isEmpty then lmod else
    { lmod with fns := lmod.fns.map fun f => { f with body := promoteExitCalls exits f.body } }
  if cyclic then
    if let .error err := checkLModuleCyclic lmod then
      throwError err
  else
    if let .error err := checkLModuleAcyclic lmod then
      throwError err
  let env ← getEnv
  let ns ← getCurrNamespace
  let hasWp := env.contains `LeanQbe.T.wp_join_group
  for tbl in tblList do
    elabConstTableDecls ns tbl forceExpose hasWp (asRodata := rodataTables)
  for ct in lmod.callTables do
    let ctName := ns ++ Name.mkSimple ct.name
    let ctVal := mkApp2 (Lean.mkConst ``LeanQbe.T.CallTable.mk)
      (mkStrLit ct.name)
      (listLit (Lean.mkConst ``LeanQbe.T.Sym) (ct.targets.map mkStrLit))
    let (ctTy, ctVal) ← c0ShareCommon (Lean.mkConst ``LeanQbe.T.CallTable, ctVal)
    liftCoreM <| addExposedCppAbbrev ctName ctTy ctVal forceExpose
  if emitWf && !env.contains ``C0.c0_wf_of_denote then
    throwError
      "elabCpp0TU (emitWf := true): import LeanQbe.T.Frontend.C0.ProjectElab"
  let hasLocalWp := hasWp || env.contains `LeanQbe.T.FC.cell_i64_eq
  let useCompactDenote :=
    emitWf && !forceExpose && (forceCompact || !hasLocalWp) &&
      env.contains ``C0.c0_wf_decode_func
  let mut fnConstNames : Array Name := #[]
  let mut wfEntries : Array (Name × Name) := #[]
  for lfn in lmod.fns do
    let leanName := ns ++ Name.mkSimple lfn.name
    let bodyName := ns ++ Name.mkSimple (lfn.name ++ "_body")
    if useCompactDenote then
      let (rawAs, rawRs) := lFnSigExprs lfn
      match encodeLFnTFlat lfn with
      | .ok (fuel, blob) =>
        let (asExpr, rsExpr, fuelExpr, blobExpr) ←
          c0ShareCommon (rawAs, rawRs, mkNatLit fuel, mkStrLit blob)
        let tfApp := mkApp3 (Lean.mkConst ``C0.c0_decode_tflat) rsExpr fuelExpr blobExpr
        let (funcTy, funcExpr) ← c0ShareCommon
          (mkApp2 (Lean.mkConst ``LeanQbe.T.Func) asExpr rsExpr,
            mkApp3 (Lean.mkConst ``C0.c0_denote_func) asExpr rsExpr tfApp)
        liftCoreM <| addExposedDecl bodyName funcTy funcExpr forceExpose
        modifyEnv fun env => c0LFnExt.modifyState env (·.insert bodyName lfn)
        let fnExpr := mkApp4 (Lean.mkConst ``LeanQbe.T.Fn.mk)
          (mkStrLit lfn.name) asExpr rsExpr (Lean.mkConst bodyName)
        let (fnTy, fnExpr) ← c0ShareCommon (Lean.mkConst ``LeanQbe.T.Fn, fnExpr)
        liftCoreM <| addExposedDecl leanName fnTy fnExpr forceExpose
        let wfName := ns ++ Name.mkSimple (lfn.name ++ "_wf")
        let wfTy := mkApp3 (Lean.mkConst ``LeanQbe.T.Func.Wf) asExpr rsExpr (Lean.mkConst bodyName)
        let wfVal := mkApp4 (Lean.mkConst ``C0.c0_wf_decode_func) asExpr rsExpr fuelExpr blobExpr
        let (wfTy, wfVal) ← c0ShareCommon (wfTy, wfVal)
        liftCoreM <| addDecl (.thmDecl {
          name := wfName, levelParams := [], type := wfTy, value := wfVal
        })
        wfEntries := wfEntries.push (leanName, wfName)
      | .error _ =>
        let rawTf ← match lFnToTFlatExpr lfn with
          | .ok e => pure e
          | .error err => throwError "elabCpp0TU: {err}"
        let (asExpr, rsExpr, tfExpr) ← c0ShareCommon (rawAs, rawRs, rawTf)
        let (funcTy, funcExpr) ← c0ShareCommon
          (mkApp2 (Lean.mkConst ``LeanQbe.T.Func) asExpr rsExpr,
            mkApp3 (Lean.mkConst ``C0.c0_denote_func) asExpr rsExpr tfExpr)
        liftCoreM <| addExposedDecl bodyName funcTy funcExpr forceExpose
        modifyEnv fun env => c0LFnExt.modifyState env (·.insert bodyName lfn)
        let fnExpr := mkApp4 (Lean.mkConst ``LeanQbe.T.Fn.mk)
          (mkStrLit lfn.name) asExpr rsExpr (Lean.mkConst bodyName)
        let (fnTy, fnExpr) ← c0ShareCommon (Lean.mkConst ``LeanQbe.T.Fn, fnExpr)
        liftCoreM <| addExposedDecl leanName fnTy fnExpr forceExpose
        let wfName := ns ++ Name.mkSimple (lfn.name ++ "_wf")
        let wfTy := mkApp3 (Lean.mkConst ``LeanQbe.T.Func.Wf) asExpr rsExpr (Lean.mkConst bodyName)
        let wfVal := mkApp3 (Lean.mkConst ``C0.c0_wf_denote_func) asExpr rsExpr tfExpr
        let (wfTy, wfVal) ← c0ShareCommon (wfTy, wfVal)
        liftCoreM <| addDecl (.thmDecl {
          name := wfName, levelParams := [], type := wfTy, value := wfVal
        })
        wfEntries := wfEntries.push (leanName, wfName)
    else
      let (funcExpr, asExpr, rsExpr) ← liftTermElabM (lFnToLeanExprM lfn)
      let (funcTy, funcExpr) ← c0ShareCommon
        (mkApp2 (Lean.mkConst ``LeanQbe.T.Func) asExpr rsExpr, funcExpr)
      liftCoreM <| addExposedDecl bodyName funcTy funcExpr forceExpose
      modifyEnv fun env => c0LFnExt.modifyState env (·.insert bodyName lfn)
      let fnExpr := mkApp4 (Lean.mkConst ``LeanQbe.T.Fn.mk)
        (mkStrLit lfn.name) asExpr rsExpr (Lean.mkConst bodyName)
      let (fnTy, fnExpr) ← c0ShareCommon (Lean.mkConst ``LeanQbe.T.Fn, fnExpr)
      liftCoreM <| addExposedDecl leanName fnTy fnExpr forceExpose
      if emitWf then
        let wfName := ns ++ Name.mkSimple (lfn.name ++ "_wf")
        let wfTy := mkApp3 (Lean.mkConst ``LeanQbe.T.Func.Wf) asExpr rsExpr (Lean.mkConst bodyName)
        let tfExpr ← match lFnToTFlatExpr lfn with
          | .ok e => pure e
          | .error err => throwError "elabCpp0TU: {err}"
        let funcUniv ← liftTermElabM (getLevel funcTy)
        let reflPf := mkApp2 (Lean.mkConst ``Eq.refl [funcUniv]) funcTy (Lean.mkConst bodyName)
        let wfVal := mkAppN (Lean.mkConst ``C0.c0_wf_of_denote)
          #[asExpr, rsExpr, Lean.mkConst bodyName, tfExpr, reflPf]
        let (wfTy, wfVal) ← c0ShareCommon (wfTy, wfVal)
        liftCoreM <| addDecl (.thmDecl {
          name := wfName, levelParams := [], type := wfTy, value := wfVal
        })
        wfEntries := wfEntries.push (leanName, wfName)
    if registerShapes then
      modifyEnv fun env =>
        let env := c0ShapeExt.addEntry env (leanName, lfn.shape)
        c0ShapeExt.addEntry env (bodyName, lfn.shape)
    fnConstNames := fnConstNames.push leanName
  if let some pfx := modPrefix? then
    let fnType := Lean.mkConst ``LeanQbe.T.Fn
    let fnsName := ns ++ Name.mkSimple (pfx.toString ++ "_fns")
    let fnsTy := mkApp (Lean.mkConst ``List [.one]) fnType
    let fnsVal := listLit fnType (fnConstNames.toList.map Lean.mkConst) .one
    let (fnsTy, fnsVal) ← c0ShareCommon (fnsTy, fnsVal)
    liftCoreM <| addExposedDecl fnsName fnsTy fnsVal forceExpose
    if emitWf then
      let fnsWfName := ns ++ Name.mkSimple (pfx.toString ++ "_fns_wf")
      let fnsConst := Lean.mkConst fnsName
      let fnsWfTy ← liftTermElabM <| withLocalDeclD `f fnType fun f => do
        let memTy ← mkAppM ``Membership.mem #[fnsConst, f]
        let bodyTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Fn.Wf) f
        mkForallFVars #[f] (← mkArrow memTy bodyTy)
      let (_, fnsWfVal) := buildCppFnsWfTree fnType fnsTy wfEntries 0 wfEntries.size
      let (fnsWfTy, fnsWfVal) ← c0ShareCommon (fnsWfTy, fnsWfVal)
      liftCoreM <| addDecl (.thmDecl {
        name := fnsWfName, levelParams := [], type := fnsWfTy, value := fnsWfVal
      })
    if emitModule then
      let modName := ns ++ Name.mkSimple (pfx.toString ++ "_module")
      let extsExpr := listLit (Lean.mkConst ``LeanQbe.T.Extern) <| lmod.externs.map fun ex =>
        mkApp3 (Lean.mkConst ``LeanQbe.T.Extern.mk) (mkStrLit ex.name)
          (listLit tyConst (ex.as.map tyToExpr)) (listLit tyConst (ex.rs.map tyToExpr))
      let exitsExpr := listLit (Lean.mkConst ``LeanQbe.T.Sym) (lmod.exits.map mkStrLit)
      let roExpr :=
        if lmod.rodata.isEmpty then
          listLit (Lean.mkConst ``LeanQbe.T.RodataDef) []
        else
          listLit (Lean.mkConst ``LeanQbe.T.RodataDef) (lmod.rodata.map fun rd =>
            Lean.mkConst (ns ++ Name.mkSimple (rd.name ++ "_rodata")))
      let modVal := mkApp4 (Lean.mkConst ``LeanQbe.T.Module.mk)
        (Lean.mkConst fnsName) extsExpr exitsExpr roExpr
      let (modTy, modVal) ← c0ShareCommon (Lean.mkConst ``LeanQbe.T.Module, modVal)
      liftCoreM <| addExposedDecl modName modTy modVal forceExpose

/-- Compile C++0 source with `compile` and elaborate all functions & module definitions. -/
meta def elabCpp0ModuleWith
    (compile : String → Std.HashMap String String → Except String TranslationUnit)
    (modPrefix? : Option Name) (src : String) (exits : List Sym := [])
    (forceExpose : Bool := false) (registerShapes : Bool := true)
    (emitModule : Bool := true) (emitWf : Bool := false)
    (pruneInline : Bool := false) (flattenElseIf : Bool := false)
    (balancedSwitch : Bool := true) (cyclic : Bool := false)
    (forceCompact : Bool := false) : CommandElabM Unit := do
  let hdrMap := getC0Headers (← getEnv)
  let tu ← match compile src hdrMap with
    | .ok tu => pure tu
    | .error err => throwError err
  elabCpp0TU modPrefix? tu exits forceExpose registerShapes emitModule
    emitWf pruneInline flattenElseIf balancedSwitch cyclic (forceCompact := forceCompact)

/-- Compile C++0 source with `compile` and generate `c0_record_bytes!` views & `@[fc_bytes]`
lemmas for all structs/classes via `EmitC0.emitC0StructsOnly`. -/
meta def elabCpp0RecordBytesWith
    (compile : String → Std.HashMap String String → Except String TranslationUnit)
    (filter? : Option (List String)) (src : String) : CommandElabM Unit := do
  let hdrMap := getC0Headers (← getEnv)
  let tu ← match compile src hdrMap with
    | .ok tu => pure tu
    | .error err => throwError err
  let structsSrc := emitC0StructsOnly tu
  elabC0RecordBytes filter? structsSrc

/-- Compile C++0 source once with `compile` and elaborate BOTH `c0_record_bytes!` struct views
and all lowered functions/module definitions. -/
meta def elabCpp0DeclAndRecordBytesWith
    (compile : String → Std.HashMap String String → Except String TranslationUnit)
    (modPrefix? : Option Name) (filter? : Option (List String)) (src : String)
    (exits : List Sym := []) (forceExpose : Bool := false)
    (registerShapes : Bool := true) (emitModule : Bool := true)
    (emitWf : Bool := false) (pruneInline : Bool := false)
    (flattenElseIf : Bool := false) (balancedSwitch : Bool := true)
    (cyclic : Bool := false) (forceCompact : Bool := false) : CommandElabM Unit := do
  let hdrMap := getC0Headers (← getEnv)
  let tu ← match compile src hdrMap with
    | .ok tu => pure tu
    | .error err => throwError err
  let structsSrc := emitC0StructsOnly tu
  elabC0RecordBytes filter? structsSrc
  elabCpp0TU modPrefix? tu exits forceExpose registerShapes emitModule
    emitWf pruneInline flattenElseIf balancedSwitch cyclic (forceCompact := forceCompact)

/-- Register a C++0 header in `C0.c0HeaderExt` so `#include "<name>.h"` works across C0/C++0. -/
meta def elabCpp0Header (name : String) (src : String) : CommandElabM Unit :=
  modifyEnv fun env => c0HeaderExt.addEntry env (name, src)

/-- Compile C++0 source with `compile` and display the desugared C0 source via `logInfo`. -/
meta def elabCpp0DesugarWith
    (compile : String → Std.HashMap String String → Except String TranslationUnit)
    (src : String) : CommandElabM Unit := do
  let hdrMap := getC0Headers (← getEnv)
  let tu ← match compile src hdrMap with
    | .ok tu => pure tu
    | .error err => throwError err
  logInfo (emitC0TU tu)

/-! ## PR-CPP-1 Core Commands (`cpp0_core_*!`) -/

syntax cpp0CoreOpt := ident " := " ident
syntax cpp0CoreOpts := "(" sepBy1(cpp0CoreOpt, ",") ")"

/-- Apply a single `(k := v)` option pair shared by `cpp0_core_*!` and `cpp0_*!`. -/
meta def applyCpp0DeclOpt (cfg : Cpp0DeclOptsCfg) (k v : Ident) :
    CommandElabM Cpp0DeclOptsCfg := do
  let b ← match v.getId with
    | `true => pure true
    | `false => pure false
    | _ => throwErrorAt v s!"expected 'true' or 'false', got '{v.getId}'"
  match k.getId with
  | `wf => pure { cfg with emitWf := b }
  | `prune_inline => pure { cfg with pruneInline := b }
  | `flattenElseIf => pure { cfg with flattenElseIf := b }
  | `balancedSwitch => pure { cfg with balancedSwitch := b }
  | `cyclic => pure { cfg with cyclic := b }
  | `compact => pure { cfg with forceCompact := b }
  | _ => throwErrorAt k s!"unknown cpp0 option '{k.getId}'"

meta def parseCpp0DeclOpts (opts? : Option (TSyntax ``cpp0CoreOpts)) :
    CommandElabM Cpp0DeclOptsCfg := do
  let some opts := opts? | return {}
  let mut cfg : Cpp0DeclOptsCfg := {}
  match opts with
  | `(cpp0CoreOpts| ($[$items],*)) =>
    for item in items do
      match item with
      | `(cpp0CoreOpt| $k:ident := $v:ident) =>
        cfg ← applyCpp0DeclOpt cfg k v
      | _ => throwErrorAt item "invalid cpp0 option"
  | _ => throwErrorAt opts "invalid cpp0 options"
  return cfg

syntax "cpp0_core_header! " ident str : command
syntax "cpp0_core_header! " str str : command
syntax "cpp0_core_decl! " (cpp0CoreOpts)? (ident)? str : command
syntax "cpp0_core_record_bytes! " ("[" ident,* "]")? str : command
syntax "cpp0_core_decl_and_record_bytes! " (cpp0CoreOpts)? (ident)? ("[" ident,* "]")? str : command
syntax "#cpp0_core_desugar " str : command

elab_rules : command
  | `(cpp0_core_header! $id:ident $src:str) =>
    elabCpp0Header id.getId.toString src.getString
  | `(cpp0_core_header! $id:str $src:str) =>
    elabCpp0Header id.getString src.getString
  | `(cpp0_core_decl! $[$opts:cpp0CoreOpts]? $[$pfx:ident]? $src:str) => do
    let cfg ← parseCpp0DeclOpts opts
    elabCpp0ModuleWith (fun s h => compileCpp0Core s h)
      (pfx.map (·.getId)) src.getString
      (emitWf := cfg.emitWf) (pruneInline := cfg.pruneInline)
      (flattenElseIf := cfg.flattenElseIf) (balancedSwitch := cfg.balancedSwitch)
      (cyclic := cfg.cyclic) (forceCompact := cfg.forceCompact)
  | `(cpp0_core_record_bytes! $[ [ $ss:ident,* ] ]? $src:str) =>
    elabCpp0RecordBytesWith (fun s h => compileCpp0Core s h)
      (ss.map fun xs => xs.getElems.toList.map (·.getId.toString)) src.getString
  | `(cpp0_core_decl_and_record_bytes! $[$opts:cpp0CoreOpts]? $[$pfx:ident]?
        $[ [ $ss:ident,* ] ]? $src:str) => do
    let cfg ← parseCpp0DeclOpts opts
    elabCpp0DeclAndRecordBytesWith (fun s h => compileCpp0Core s h)
      (pfx.map (·.getId))
      (ss.map fun xs => xs.getElems.toList.map (·.getId.toString)) src.getString
      (emitWf := cfg.emitWf) (pruneInline := cfg.pruneInline)
      (flattenElseIf := cfg.flattenElseIf) (balancedSwitch := cfg.balancedSwitch)
      (cyclic := cfg.cyclic) (forceCompact := cfg.forceCompact)
  | `(#cpp0_core_desugar $src:str) =>
    elabCpp0DesugarWith (fun s h => compileCpp0Core s h) src.getString

end LeanQbe.T.Frontend.C0.Cpp
