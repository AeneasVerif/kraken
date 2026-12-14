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
public import LeanQbe.T.Frontend.C0.Cpp.InlineAttr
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
public meta import LeanQbe.T.Frontend.C0.Cpp.InlineAttr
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

namespace LeanQbe.T.Frontend.C0.Cpp

open Lean Elab Command Term Meta
open LeanQbe.T
open LeanQbe.T.Notation
open LeanQbe.T.Frontend.C0

private meta def inlineHintToLeanExpr : InlineHint → Lean.Expr
  | .auto => Lean.mkConst ``LeanQbe.T.InlineHint.auto
  | .inline => Lean.mkConst ``LeanQbe.T.InlineHint.inline
  | .noinline => Lean.mkConst ``LeanQbe.T.InlineHint.noinline
  | .alwaysInline => Lean.mkConst ``LeanQbe.T.InlineHint.alwaysInline

private meta def fnInlineAttrToLeanExpr : FnInlineAttr → Lean.Expr
  | .auto => Lean.mkConst ``LeanQbe.T.FnInlineAttr.auto
  | .inline => Lean.mkConst ``LeanQbe.T.FnInlineAttr.inline
  | .noinline => Lean.mkConst ``LeanQbe.T.FnInlineAttr.noinline
  | .alwaysInline => Lean.mkConst ``LeanQbe.T.FnInlineAttr.alwaysInline
  | .cold => Lean.mkConst ``LeanQbe.T.FnInlineAttr.cold

private meta def fnInlineAttrsToLeanExpr (attrs : FnInlineAttrs) : Lean.Expr :=
  let symTy := Lean.mkConst ``LeanQbe.T.Sym
  let attrTy := Lean.mkConst ``LeanQbe.T.FnInlineAttr
  let pairTy := mkApp2 (Lean.mkConst ``Prod [Level.zero, Level.zero]) symTy attrTy
  let nilE := mkApp (Lean.mkConst ``List.nil [Level.zero]) pairTy
  attrs.foldr (fun (s, a) acc =>
    let pairE := mkApp4 (Lean.mkConst ``Prod.mk [Level.zero, Level.zero])
      symTy attrTy (mkStrLit s) (fnInlineAttrToLeanExpr a)
    mkApp3 (Lean.mkConst ``List.cons [Level.zero]) pairTy pairE acc) nilE

/-- Rewrite `.auto` `InlineHint` arguments on elaborated `LeanQbe.T.Expr.call` and
`LeanQbe.T.TFlat.call` terms according to `fnAttrs`, preserving definitional equality between
PHOAS `Func` bodies and `TFlat` reifications for `c0_wf_of_denote`. -/
private meta partial def applyInlineHintsToLeanExpr (attrs : FnInlineAttrs) (e : Lean.Expr) :
    Lean.Expr :=
  if attrs.isEmpty then e
  else
    let rec go (x : Lean.Expr) : Lean.Expr :=
      match x with
      | .lam n t b bi => .lam n t (go b) bi
      | .letE n t v b nd => .letE n t (go v) (go b) nd
      | .mdata d b => .mdata d (go b)
      | .app .. =>
        let fn := x.getAppFn
        let args := x.getAppArgs.map go
        let args' :=
          match fn with
          | .const nm _ =>
            if nm == ``LeanQbe.T.Expr.call && args.size == 9 then
              match args[3]!, args[8]! with
              | .lit (.strVal callee), .const hNm _ =>
                if hNm == ``LeanQbe.T.InlineHint.auto then
                  let hint := fnAttrToCallHint (lookupFnInlineAttr attrs callee)
                  if hint != .auto then args.set! 8 (inlineHintToLeanExpr hint) else args
                else args
              | _, _ => args
            else if nm == ``LeanQbe.T.TFlat.call && args.size == 7 then
              match args[1]!, args[6]! with
              | .lit (.strVal callee), .const hNm _ =>
                if hNm == ``LeanQbe.T.InlineHint.auto then
                  let hint := fnAttrToCallHint (lookupFnInlineAttr attrs callee)
                  if hint != .auto then args.set! 6 (inlineHintToLeanExpr hint) else args
                else args
              | _, _ => args
            else args
          | _ => args
        mkAppN fn args'
      | other => other
    go e

/-- Elaborate an already-lowered `C0.TranslationUnit` into kernel `Func`/`Fn`/`Module`
definitions, optionally emitting `O(|lfn|)` `Func.Wf` proofs via `C0.c0_wf_of_denote` and
applying C++0 surface `fnAttrs` (`FnInlineAttr` / `InlineHint`). -/
public meta def elabCpp0TU (modPrefix? : Option Name) (tu : TranslationUnit)
    (exits : List Sym := []) (forceExpose : Bool := false)
    (registerShapes : Bool := true) (emitModule : Bool := true)
    (emitWf : Bool := false) (pruneInline : Bool := false)
    (flattenElseIf : Bool := false) (balancedSwitch : Bool := true)
    (cyclic : Bool := false) (rodataTables : Bool := false)
    (forceCompact : Bool := false) (fnAttrs : FnInlineAttrs := []) :
    CommandElabM Unit := do
  let lmod ← elabC0LModPrelude tu exits forceExpose pruneInline flattenElseIf
    balancedSwitch cyclic rodataTables
  let env ← getEnv
  let ns ← getCurrNamespace
  let hasWp := env.contains `LeanQbe.T.wp_join_group
  if emitWf && !env.contains ``C0.c0_wf_of_denote then
    throwError
      "elabCpp0TU (emitWf := true): import LeanQbe.T.Frontend.C0.ProjectElab"
  let hasLocalWp := hasWp || env.contains `LeanQbe.T.FC.cell_i64_eq
  let useCompactDenote :=
    emitWf && !forceExpose && (forceCompact || !hasLocalWp) &&
      env.contains ``C0.c0_wf_decode_func
  let emitFnDecls (lfn : LFn) (funcTy funcExpr asExpr rsExpr : Lean.Expr) :
      CommandElabM (Name × Name) := do
    let leanName := ns ++ Name.mkSimple lfn.name
    let bodyName := ns ++ Name.mkSimple (lfn.name ++ "_body")
    let (funcTyS, funcExprS) ← c0ShareCommon (funcTy, funcExpr)
    liftCoreM <| addExposedDecl bodyName funcTyS funcExprS forceExpose
    modifyEnv fun env => c0LFnExt.modifyState env (·.insert bodyName lfn)
    let fnExpr := mkApp4 (Lean.mkConst ``LeanQbe.T.Fn.mk)
      (mkStrLit lfn.name) asExpr rsExpr (Lean.mkConst bodyName)
    let (fnTyS, fnExprS) ← c0ShareCommon (Lean.mkConst ``LeanQbe.T.Fn, fnExpr)
    liftCoreM <| addExposedDecl leanName fnTyS fnExprS forceExpose
    if registerShapes then
      modifyEnv fun env =>
        let env := c0ShapeExt.addEntry env (leanName, lfn.shape)
        c0ShapeExt.addEntry env (bodyName, lfn.shape)
    pure (leanName, bodyName)
  let addWfThm (lfn : LFn) (leanName bodyName : Name) (asExpr rsExpr wfVal : Lean.Expr) :
      CommandElabM (Name × Name) := do
    let wfName := ns ++ Name.mkSimple (lfn.name ++ "_wf")
    let wfTy := mkApp3 (Lean.mkConst ``LeanQbe.T.Func.Wf) asExpr rsExpr (Lean.mkConst bodyName)
    let (wfTyS, wfValS) ← c0ShareCommon (wfTy, wfVal)
    liftCoreM <| addDecl (.thmDecl {
      name := wfName, levelParams := [], type := wfTyS, value := wfValS
    })
    pure (leanName, wfName)
  let mut fnConstNames : Array Name := #[]
  let mut wfEntries : Array (Name × Name) := #[]
  for lfn in lmod.fns do
    if useCompactDenote && fnAttrs.isEmpty then
      let (rawAs, rawRs) := lFnSigExprs lfn
      match encodeLFnTFlat lfn with
      | .ok (fuel, blob) =>
        let (asExpr, rsExpr, fuelExpr, blobExpr) ←
          c0ShareCommon (rawAs, rawRs, mkNatLit fuel, mkStrLit blob)
        let tfApp := mkApp3 (Lean.mkConst ``C0.c0_decode_tflat) rsExpr fuelExpr blobExpr
        let funcTy := mkApp2 (Lean.mkConst ``LeanQbe.T.Func) asExpr rsExpr
        let funcExpr := mkApp3 (Lean.mkConst ``C0.c0_denote_func) asExpr rsExpr tfApp
        let (leanName, bodyName) ← emitFnDecls lfn funcTy funcExpr asExpr rsExpr
        let wfVal := mkApp4 (Lean.mkConst ``C0.c0_wf_decode_func) asExpr rsExpr fuelExpr blobExpr
        wfEntries := wfEntries.push (← addWfThm lfn leanName bodyName asExpr rsExpr wfVal)
        fnConstNames := fnConstNames.push leanName
      | .error _ =>
        let rawTf ← match lFnToTFlatExpr lfn with
          | .ok e => pure e
          | .error err => throwError "elabCpp0TU: {err}"
        let (asExpr, rsExpr, tfExpr) ← c0ShareCommon (rawAs, rawRs, rawTf)
        let funcTy := mkApp2 (Lean.mkConst ``LeanQbe.T.Func) asExpr rsExpr
        let funcExpr := mkApp3 (Lean.mkConst ``C0.c0_denote_func) asExpr rsExpr tfExpr
        let (leanName, bodyName) ← emitFnDecls lfn funcTy funcExpr asExpr rsExpr
        let wfVal := mkApp3 (Lean.mkConst ``C0.c0_wf_denote_func) asExpr rsExpr tfExpr
        wfEntries := wfEntries.push (← addWfThm lfn leanName bodyName asExpr rsExpr wfVal)
        fnConstNames := fnConstNames.push leanName
    else if useCompactDenote then
      let (rawAs, rawRs) := lFnSigExprs lfn
      let rawTf ← match lFnToTFlatExpr lfn with
        | .ok e => pure (applyInlineHintsToLeanExpr fnAttrs e)
        | .error err => throwError "elabCpp0TU: {err}"
      let (asExpr, rsExpr, tfExpr) ← c0ShareCommon (rawAs, rawRs, rawTf)
      let funcTy := mkApp2 (Lean.mkConst ``LeanQbe.T.Func) asExpr rsExpr
      let funcExpr := mkApp3 (Lean.mkConst ``C0.c0_denote_func) asExpr rsExpr tfExpr
      let (leanName, bodyName) ← emitFnDecls lfn funcTy funcExpr asExpr rsExpr
      let wfVal := mkApp3 (Lean.mkConst ``C0.c0_wf_denote_func) asExpr rsExpr tfExpr
      wfEntries := wfEntries.push (← addWfThm lfn leanName bodyName asExpr rsExpr wfVal)
      fnConstNames := fnConstNames.push leanName
    else
      let (funcExpr0, asExpr, rsExpr) ← liftTermElabM (lFnToLeanExprM lfn)
      let funcExpr := applyInlineHintsToLeanExpr fnAttrs funcExpr0
      let funcTy := mkApp2 (Lean.mkConst ``LeanQbe.T.Func) asExpr rsExpr
      let (leanName, bodyName) ← emitFnDecls lfn funcTy funcExpr asExpr rsExpr
      if emitWf then
        let tfExpr ← match lFnToTFlatExpr lfn with
          | .ok e => pure (applyInlineHintsToLeanExpr fnAttrs e)
          | .error err => throwError "elabCpp0TU: {err}"
        let (funcTyS, _) ← c0ShareCommon (funcTy, funcExpr)
        let funcUniv ← liftTermElabM (getLevel funcTyS)
        let reflPf := mkApp2 (Lean.mkConst ``Eq.refl [funcUniv]) funcTyS (Lean.mkConst bodyName)
        let wfVal := mkAppN (Lean.mkConst ``C0.c0_wf_of_denote)
          #[asExpr, rsExpr, Lean.mkConst bodyName, tfExpr, reflPf]
        wfEntries := wfEntries.push (← addWfThm lfn leanName bodyName asExpr rsExpr wfVal)
      fnConstNames := fnConstNames.push leanName
  if let some pfx := modPrefix? then
    let fnsName ← elabC0ModuleFooter ns pfx fnConstNames.toList lmod forceExpose emitModule false
    if !fnAttrs.isEmpty then
      let attrsName := ns ++ Name.mkSimple (pfx.toString ++ "_fn_attrs")
      let attrsTy := Lean.mkConst ``LeanQbe.T.FnInlineAttrs
      let attrsVal := fnInlineAttrsToLeanExpr fnAttrs
      liftCoreM <| addExposedDecl attrsName attrsTy attrsVal forceExpose
    if emitWf then
      let fnType := Lean.mkConst ``LeanQbe.T.Fn
      let fnsTy := mkApp (Lean.mkConst ``List [.one]) fnType
      let fnsWfName := ns ++ Name.mkSimple (pfx.toString ++ "_fns_wf")
      let fnsConst := Lean.mkConst fnsName
      let fnsWfTy ← liftTermElabM <| withLocalDeclD `f fnType fun f => do
        let memTy ← mkAppM ``Membership.mem #[fnsConst, f]
        let bodyTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Fn.Wf) f
        mkForallFVars #[f] (← mkArrow memTy bodyTy)
      let (_, fnsWfVal) := buildFnsWfTree fnType fnsTy wfEntries 0 wfEntries.size
      let (fnsWfTy, fnsWfVal) ← c0ShareCommon (fnsWfTy, fnsWfVal)
      liftCoreM <| addDecl (.thmDecl {
        name := fnsWfName, levelParams := [], type := fnsWfTy, value := fnsWfVal
      })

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

private meta partial def c0TypeContainsF64 (structs unions : Std.HashMap String (List FieldDecl))
    (typedefs : Std.HashMap String C0Type) (visited : Std.HashSet String) (ty : C0Type)
    (fuel : Nat := 32) : Bool :=
  if fuel == 0 then true
  else match ty with
  | .f32 | .f64 | .v4f64 | .v8f64 => true
  | .array elem _ => c0TypeContainsF64 structs unions typedefs visited elem (fuel - 1)
  | .anonAggregate _ flds =>
    flds.any fun f => c0TypeContainsF64 structs unions typedefs visited f.ty (fuel - 1)
  | .tuple elems =>
    elems.any fun t => c0TypeContainsF64 structs unions typedefs visited t (fuel - 1)
  | .structRef nm =>
    if visited.contains ("s:" ++ nm) then false
    else match structs.get? nm with
      | some flds =>
        let v' := visited.insert ("s:" ++ nm)
        flds.any fun f => c0TypeContainsF64 structs unions typedefs v' f.ty (fuel - 1)
      | none => false
  | .unionRef nm =>
    if visited.contains ("u:" ++ nm) then false
    else match unions.get? nm with
      | some flds =>
        let v' := visited.insert ("u:" ++ nm)
        flds.any fun f => c0TypeContainsF64 structs unions typedefs v' f.ty (fuel - 1)
      | none => false
  | .typedefRef nm =>
    if visited.contains ("t:" ++ nm) then false
    else match typedefs.get? nm with
      | some t =>
        c0TypeContainsF64 structs unions typedefs (visited.insert ("t:" ++ nm)) t (fuel - 1)
      | none => false
  | _ => false

/-- Emit `«S».hasF64 : Bool := true` markers for every elaborated `c0_record_bytes!` struct/union
in `tu` that transitively contains floating-point fields (`f64`/`v4f64`/`v8f64`) before `BitVec 64`
erasure, so `c0_rep_of_record!` never misclassifies FP-bearing aggregates as `.regHandle`/`.sroa`.
-/
public meta def emitCpp0RecordF64Markers (tu : TranslationUnit) (_filter? : Option (List String)) :
    CommandElabM Unit := do
  let mut structs : Std.HashMap String (List FieldDecl) := {}
  let mut unions : Std.HashMap String (List FieldDecl) := {}
  let mut typedefs : Std.HashMap String C0Type := {}
  let mut candNames : Array (String × C0Type) := #[]
  for d in tu.decls do
    match d with
    | .structDef sd =>
      if sd.isUnion then
        unions := unions.insert sd.name sd.fields
        candNames := candNames.push (sd.name, .unionRef sd.name)
      else
        structs := structs.insert sd.name sd.fields
        candNames := candNames.push (sd.name, .structRef sd.name)
    | .typedef nm ty =>
      typedefs := typedefs.insert nm ty
      candNames := candNames.push (nm, ty)
    | _ => pure ()
  let ns ← getCurrNamespace
  let mut seen : Std.HashSet String := {}
  for (nm, ty) in candNames do
    if seen.contains nm then continue
    seen := seen.insert nm
    if !c0TypeContainsF64 structs unions typedefs {} ty then continue
    let env ← getEnv
    let pubNm := ns ++ Name.mkSimple nm
    let privNm := mkPrivateName env pubNm
    let target? :=
      if env.contains pubNm && isStructure env pubNm then some (pubNm, true)
      else if env.contains privNm && isStructure env privNm then some (privNm, false)
      else none
    if let some (sName, isPub) := target? then
      let markerNm := sName ++ `hasF64
      if !env.contains markerNm then
        liftCoreM <| addExposedDecl markerNm (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true) isPub

/-- Compile C++0 source with `compile` and generate `c0_record_bytes!` views & `@[fc_bytes]`
lemmas for all structs/classes via `EmitC0.emitC0StructsOnly`. -/
public meta def elabCpp0RecordBytesWith
    (compile : String → Std.HashMap String String → Except String TranslationUnit)
    (filter? : Option (List String)) (src : String) : CommandElabM Unit := do
  let hdrMap := getC0Headers (← getEnv)
  let tu ← match compile src hdrMap with
    | .ok tu => pure tu
    | .error err => throwError err
  let structsSrc := emitC0StructsOnly tu
  elabC0RecordBytes filter? structsSrc
  emitCpp0RecordF64Markers tu filter?

/-- Compile C++0 source once with `compile` and elaborate BOTH `c0_record_bytes!` struct views
and all lowered functions/module definitions. -/
public meta def elabCpp0DeclAndRecordBytesWith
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
  emitCpp0RecordF64Markers tu filter?
  elabCpp0TU modPrefix? tu exits forceExpose registerShapes emitModule
    emitWf pruneInline flattenElseIf balancedSwitch cyclic (forceCompact := forceCompact)

/-- Register a C++0 header in `C0.c0HeaderExt` so `#include "<name>.h"` works across C0/C++0. -/
public meta def elabCpp0Header (name : String) (src : String) : CommandElabM Unit :=
  modifyEnv fun env => c0HeaderExt.addEntry env (name, src)

/-- Compile C++0 source with `compile` and display the desugared C0 source via `logInfo`. -/
public meta def elabCpp0DesugarWith
    (compile : String → Std.HashMap String String → Except String TranslationUnit)
    (src : String) : CommandElabM Unit := do
  let hdrMap := getC0Headers (← getEnv)
  let tu ← match compile src hdrMap with
    | .ok tu => pure tu
    | .error err => throwError err
  logInfo (emitC0TU tu)

/-! ## PR-CPP-1 Core Commands (`cpp0_core_*!`) -/

public section

syntax cpp0CoreOpt := ident " := " ident
syntax cpp0CoreOpts := "(" sepBy1(cpp0CoreOpt, ",") ")"

meta def parseCpp0OptsCfg (opts? : Option Syntax) : CommandElabM Cpp0DeclOptsCfg :=
  parseBoolDeclOptSyntax "cpp0" opts? {} fun cfg k b =>
    match k.getId with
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

meta def parseCpp0DeclOpts (opts? : Option (TSyntax ``cpp0CoreOpts)) :
    CommandElabM Cpp0DeclOptsCfg :=
  parseCpp0OptsCfg (opts?.map (·.raw))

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

end

end LeanQbe.T.Frontend.C0.Cpp
