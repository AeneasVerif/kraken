/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import LeanQbe.T.Frontend.C0.Cpp.InlineAttr
import LeanQbe.T.Frontend.C0.Cpp.AstMap
import LeanQbe.T.Frontend.C0.Cpp.StackAllocPrep
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# Multi-Translation-Unit Merging & Isolation (`Cpp.MultiTuMerge`)

Utilities for linking multiple separately-lowered C++0 → C0 translation units:
* `canonicalizeFnDef` / `fnDefAlphaEq`: lexical-scope alpha-canonicalization of `C0.FnDef`
  parameters, local bindings, and function-scoped labels for ODR-equivalent deduplication of
  shared `inline` / `static inline` helpers and virtual thunks.
* `isolateTuPrivateStatics`: TU-local isolation of non-`inline` `static` functions, their forward
  declarations, call sites, `call_table` targets, and `FnInlineAttrs` keys.
* `collectMultiTuOverloadedStems`: cross-TU union of non-`extern "C"` function overload sets so
  single-signature TUs mangle identically to multi-overload TUs while preserving clean unmangled
  names when a stem has only one signature across all TUs.
* `mergeC0TranslationUnits`: fail-closed linker merging `C0.TranslationUnit`s with alpha-equivalent
  inline/thunk deduplication and forward-declaration resolution.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T (FnInlineAttrs)
open LeanQbe.T.Frontend.C0

/-! ## Alpha-Canonicalization (`canonicalizeFnDef`, `fnDefAlphaEq`) -/

private structure CanonState where
  nextVar : Nat := 0
  nextLabel : Nat := 0
  labelMap : Std.HashMap String String := {}

private def freshVar (st : CanonState) (varMap : Std.HashMap String String) (orig : String) :
    String × CanonState × Std.HashMap String String :=
  let fresh := s!"__a{st.nextVar}"
  (fresh, { st with nextVar := st.nextVar + 1 }, varMap.insert orig fresh)

private def mapLabel (st : CanonState) (lbl : String) : String × CanonState :=
  match st.labelMap.get? lbl with
  | some mapped => (mapped, st)
  | none =>
    let fresh := s!"__L{st.nextLabel}"
    (fresh, { st with
      nextLabel := st.nextLabel + 1
      labelMap := st.labelMap.insert lbl fresh })

private def canonCallee (fn : String) : String :=
  if fn.startsWith "__extwrap__" then (fn.drop 11).toString else fn

private partial def canonExpr (varMap : Std.HashMap String String) : Expr → Expr
  | .intLit v suf isDec => .intLit v suf isDec
  | .floatLit bits => .floatLit bits
  | .boolLit b => .boolLit b
  | .null => .null
  | .var nm => .var (varMap.getD nm nm)
  | .cast ty e => .cast ty (canonExpr varMap e)
  | .sizeofTy ty => .sizeofTy ty
  | .sizeofExpr e => .sizeofExpr (canonExpr varMap e)
  | .offsetof ty fld => .offsetof ty fld
  | .unary op e => .unary op (canonExpr varMap e)
  | .binary op lhs rhs => .binary op (canonExpr varMap lhs) (canonExpr varMap rhs)
  | .ternary c t e => .ternary (canonExpr varMap c) (canonExpr varMap t) (canonExpr varMap e)
  | .field e fld => .field (canonExpr varMap e) fld
  | .arrow e fld => .arrow (canonExpr varMap e) fld
  | .index arr idx => .index (canonExpr varMap arr) (canonExpr varMap idx)
  | .call fn args => .call (canonCallee fn) (args.map (canonExpr varMap))
  | .callInd fn args => .callInd (canonExpr varMap fn) (args.map (canonExpr varMap))

private partial def canonLVal (varMap : Std.HashMap String String) : LVal → LVal
  | .var nm => .var (varMap.getD nm nm)
  | .deref ptr => .deref (canonExpr varMap ptr)
  | .arrow ptr fld => .arrow (canonExpr varMap ptr) fld
  | .index arr idx => .index (canonExpr varMap arr) (canonExpr varMap idx)
  | .dot base fld => .dot (canonLVal varMap base) fld

private def canonInitVal (varMap : Std.HashMap String String) : InitVal → InitVal
  | .expr e => .expr (canonExpr varMap e)
  | .zeroInit => .zeroInit

private def canonCallTargets (st : CanonState) (varMap : Std.HashMap String String)
    (tgts : List CallTarget) : List CallTarget × CanonState × Std.HashMap String String :=
  Id.run do
    let mut st := st
    let mut vm := varMap
    let mut out : Array CallTarget := #[]
    for t in tgts do
      match t with
      | .decl ty nm =>
        let (nm', st', vm') := freshVar st vm nm
        st := st'
        vm := vm'
        out := out.push (.decl ty nm')
      | .lval lv =>
        out := out.push (.lval (canonLVal vm lv))
      | .discard =>
        out := out.push .discard
    (out.toList, st, vm)

mutual
  private partial def canonStmt (st : CanonState) (varMap : Std.HashMap String String) :
      Stmt → Stmt × CanonState × Std.HashMap String String
    | .empty => (.empty, st, varMap)
    | .block stmts =>
      let (stmts', st', _) := canonStmts st varMap stmts
      (.block stmts', st', varMap)
    | .decl ty nm init =>
      let init' := canonInitVal varMap init
      let (nm', st', vm') := freshVar st varMap nm
      (.decl ty nm' init', st', vm')
    | .assign lhs op rhs =>
      (.assign (canonLVal varMap lhs) op (canonExpr varMap rhs), st, varMap)
    | .incDec lhs isInc =>
      (.incDec (canonLVal varMap lhs) isInc, st, varMap)
    | .callStmt lhs fn args =>
      let args' := args.map (canonExpr varMap)
      let (lhs', st', vm') := canonCallTargets st varMap lhs
      (.callStmt lhs' (canonCallee fn) args', st', vm')
    | .callIndStmt lhs fn args =>
      let fn' := canonExpr varMap fn
      let args' := args.map (canonExpr varMap)
      let (lhs', st', vm') := canonCallTargets st varMap lhs
      (.callIndStmt lhs' fn' args', st', vm')
    | .ifStmt cond thn els =>
      let cond' := canonExpr varMap cond
      let (thn', st1, _) := canonStmt st varMap thn
      let (els', st2) := match els with
        | some e =>
          let (e', st2, _) := canonStmt st1 varMap e
          (some e', st2)
        | none => (none, st1)
      (.ifStmt cond' thn' els', st2, varMap)
    | .whileStmt cond body =>
      let cond' := canonExpr varMap cond
      let (body', st', _) := canonStmt st varMap body
      (.whileStmt cond' body', st', varMap)
    | .doWhileStmt body cond =>
      let (body', st', _) := canonStmt st varMap body
      let cond' := canonExpr varMap cond
      (.doWhileStmt body' cond', st', varMap)
    | .forStmt init cond step body =>
      let (init', st1, vm1) := match init with
        | some i =>
          let (i', st1, vm1) := canonStmt st varMap i
          (some i', st1, vm1)
        | none => (none, st, varMap)
      let cond' := cond.map (canonExpr vm1)
      let (step', st2, vm2) := match step with
        | some sp =>
          let (sp', st2, vm2) := canonStmt st1 vm1 sp
          (some sp', st2, vm2)
        | none => (none, st1, vm1)
      let (body', st3, _) := canonStmt st2 vm2 body
      (.forStmt init' cond' step' body', st3, varMap)
    | .switchStmt scrut arms =>
      let scrut' := canonExpr varMap scrut
      let (arms', st') := Id.run do
        let mut stCur := st
        let mut out : Array SwitchArm := #[]
        for arm in arms do
          let (b', st1, _) := canonStmts stCur varMap arm.body
          stCur := st1
          out := out.push { arm with body := b' }
        (out.toList, stCur)
      (.switchStmt scrut' arms', st', varMap)
    | .breakStmt => (.breakStmt, st, varMap)
    | .continueStmt => (.continueStmt, st, varMap)
    | .retStmt vals => (.retStmt (vals.map (canonExpr varMap)), st, varMap)
    | .gotoStmt lbl =>
      let (lbl', st') := mapLabel st lbl
      (.gotoStmt lbl', st', varMap)
    | .labelStmt lbl inner =>
      let (lbl', st1) := mapLabel st lbl
      let (inner', st2, vm') := canonStmt st1 varMap inner
      (.labelStmt lbl' inner', st2, vm')
    | .assumeStmt cond => (.assumeStmt (canonExpr varMap cond), st, varMap)
    | .checkStmt cond line => (.checkStmt (canonExpr varMap cond) line, st, varMap)
    | .assertStmt cond line => (.assertStmt (canonExpr varMap cond) line, st, varMap)
    | .staticAssertStmt cond msg => (.staticAssertStmt (canonExpr varMap cond) msg, st, varMap)

  private partial def canonStmts (st : CanonState) (varMap : Std.HashMap String String)
      (stmts : List Stmt) : List Stmt × CanonState × Std.HashMap String String :=
    Id.run do
      let mut st := st
      let mut vm := varMap
      let mut out : Array Stmt := #[]
      for s in stmts do
        let (s', st', vm') := canonStmt st vm s
        st := st'
        vm := vm'
        out := out.push s'
      (out.toList, st, vm)
end

/-- Alpha-rename all parameter names, lexically-scoped local variable declarations, and
function-scoped labels in `fd` to deterministic `__a0, __a1, ...` and `__L0, __L1, ...` names.
Free identifiers (global const tables, enum constants, function callees) are preserved. -/
def canonicalizeFnDef (fd : FnDef) : FnDef := Id.run do
  let mut st : CanonState := {}
  let mut varMap : Std.HashMap String String := {}
  let mut params' : Array (C0Type × String) := #[]
  for (ty, nm) in fd.params do
    let (nm', st', vm') := freshVar st varMap nm
    st := st'
    varMap := vm'
    params' := params'.push (ty, nm')
  let (body', _, _) := canonStmts st varMap fd.body
  { fd with params := params'.toList, body := body' }

/-- Check alpha-equivalence of two `C0.FnDef`s, ignoring `upstreamLoc`, `upstreamFn`, `isStatic`,
and `isInline` (so `inline` and `static inline` shared-header helpers match even if one TU cleared
`isInline` for an address-taken function-pointer target). -/
def fnDefAlphaEq (a b : FnDef) : Bool :=
  if a.name != b.name || a.retTy != b.retTy || a.params.length != b.params.length then
    false
  else
    let ca := { canonicalizeFnDef a with
      upstreamLoc := none, upstreamFn := none, isStatic := false, isInline := false }
    let cb := { canonicalizeFnDef b with
      upstreamLoc := none, upstreamFn := none, isStatic := false, isInline := false }
    ca == cb

/-! ## TU-Private `static` Function Isolation (`isolateTuPrivateStatics`) -/

private partial def renameCallsExpr (renMap : Std.HashMap String String)
    (shadowed : Std.HashSet String) : Expr → Expr
  | .intLit v suf isDec => .intLit v suf isDec
  | .floatLit bits => .floatLit bits
  | .boolLit b => .boolLit b
  | .null => .null
  | .var nm =>
    if shadowed.contains nm then .var nm
    else .var (renMap.getD nm nm)
  | .cast ty e => .cast ty (renameCallsExpr renMap shadowed e)
  | .sizeofTy ty => .sizeofTy ty
  | .sizeofExpr e => .sizeofExpr (renameCallsExpr renMap shadowed e)
  | .offsetof ty fld => .offsetof ty fld
  | .unary .addrOf (.var nm) =>
    if shadowed.contains nm then .unary .addrOf (.var nm)
    else .unary .addrOf (.var (renMap.getD nm nm))
  | .unary op e => .unary op (renameCallsExpr renMap shadowed e)
  | .binary op lhs rhs =>
    .binary op (renameCallsExpr renMap shadowed lhs) (renameCallsExpr renMap shadowed rhs)
  | .ternary c t e =>
    .ternary (renameCallsExpr renMap shadowed c) (renameCallsExpr renMap shadowed t)
      (renameCallsExpr renMap shadowed e)
  | .field e fld => .field (renameCallsExpr renMap shadowed e) fld
  | .arrow e fld => .arrow (renameCallsExpr renMap shadowed e) fld
  | .index arr idx =>
    .index (renameCallsExpr renMap shadowed arr) (renameCallsExpr renMap shadowed idx)
  | .call fn args => .call (renMap.getD fn fn) (args.map (renameCallsExpr renMap shadowed))
  | .callInd fn args =>
    .callInd (renameCallsExpr renMap shadowed fn) (args.map (renameCallsExpr renMap shadowed))

private partial def renameCallsLVal (renMap : Std.HashMap String String)
    (shadowed : Std.HashSet String) : LVal → LVal
  | .var nm =>
    if shadowed.contains nm then .var nm
    else .var (renMap.getD nm nm)
  | .deref ptr => .deref (renameCallsExpr renMap shadowed ptr)
  | .arrow ptr fld => .arrow (renameCallsExpr renMap shadowed ptr) fld
  | .index arr idx =>
    .index (renameCallsExpr renMap shadowed arr) (renameCallsExpr renMap shadowed idx)
  | .dot base fld => .dot (renameCallsLVal renMap shadowed base) fld

private def renameCallsInitVal (renMap : Std.HashMap String String)
    (shadowed : Std.HashSet String) : InitVal → InitVal
  | .expr e => .expr (renameCallsExpr renMap shadowed e)
  | .zeroInit => .zeroInit

private def renameCallsTargets (renMap : Std.HashMap String String)
    (shadowed : Std.HashSet String) (lhs : List CallTarget) :
    List CallTarget × Std.HashSet String := Id.run do
  let mut sh := shadowed
  let mut out : Array CallTarget := #[]
  for t in lhs do
    match t with
    | .decl ty nm =>
      sh := sh.insert nm
      out := out.push (.decl ty nm)
    | .lval lv => out := out.push (.lval (renameCallsLVal renMap sh lv))
    | .discard => out := out.push .discard
  (out.toList, sh)

mutual
  private partial def renameCallsStmt (renMap : Std.HashMap String String)
      (shadowed : Std.HashSet String) : Stmt → Stmt × Std.HashSet String
    | .empty => (.empty, shadowed)
    | .block stmts =>
      let (stmts', _) := renameCallsStmts renMap shadowed stmts
      (.block stmts', shadowed)
    | .decl ty nm init =>
      (.decl ty nm (renameCallsInitVal renMap shadowed init), shadowed.insert nm)
    | .assign lhs op rhs =>
      (.assign (renameCallsLVal renMap shadowed lhs) op (renameCallsExpr renMap shadowed rhs),
        shadowed)
    | .incDec lhs isInc => (.incDec (renameCallsLVal renMap shadowed lhs) isInc, shadowed)
    | .callStmt lhs fn args =>
      let args' := args.map (renameCallsExpr renMap shadowed)
      let (lhs', sh') := renameCallsTargets renMap shadowed lhs
      (.callStmt lhs' (renMap.getD fn fn) args', sh')
    | .callIndStmt lhs fn args =>
      let fn' := renameCallsExpr renMap shadowed fn
      let args' := args.map (renameCallsExpr renMap shadowed)
      let (lhs', sh') := renameCallsTargets renMap shadowed lhs
      (.callIndStmt lhs' fn' args', sh')
    | .ifStmt cond thn els =>
      let cond' := renameCallsExpr renMap shadowed cond
      let (thn', _) := renameCallsStmt renMap shadowed thn
      let els' := els.map fun e => (renameCallsStmt renMap shadowed e).1
      (.ifStmt cond' thn' els', shadowed)
    | .whileStmt cond body =>
      (.whileStmt (renameCallsExpr renMap shadowed cond)
        (renameCallsStmt renMap shadowed body).1, shadowed)
    | .doWhileStmt body cond =>
      (.doWhileStmt (renameCallsStmt renMap shadowed body).1
        (renameCallsExpr renMap shadowed cond), shadowed)
    | .forStmt init cond step body =>
      let (init', sh1) := match init with
        | some (.block ss) =>
          let (ss', sh1) := renameCallsStmts renMap shadowed ss
          (some (Stmt.block ss'), sh1)
        | some i =>
          let (i', sh1) := renameCallsStmt renMap shadowed i
          (some i', sh1)
        | none => (none, shadowed)
      let cond' := cond.map (renameCallsExpr renMap sh1)
      let (step', sh2) := match step with
        | some sp =>
          let (sp', sh2) := renameCallsStmt renMap sh1 sp
          (some sp', sh2)
        | none => (none, sh1)
      let (body', _) := renameCallsStmt renMap sh2 body
      (.forStmt init' cond' step' body', shadowed)
    | .switchStmt scrut arms =>
      let scrut' := renameCallsExpr renMap shadowed scrut
      let arms' := arms.map fun arm =>
        { arm with body := (renameCallsStmts renMap shadowed arm.body).1 }
      (.switchStmt scrut' arms', shadowed)
    | .breakStmt => (.breakStmt, shadowed)
    | .continueStmt => (.continueStmt, shadowed)
    | .retStmt vals => (.retStmt (vals.map (renameCallsExpr renMap shadowed)), shadowed)
    | .gotoStmt lbl => (.gotoStmt lbl, shadowed)
    | .labelStmt lbl inner =>
      let (inner', sh') := renameCallsStmt renMap shadowed inner
      (.labelStmt lbl inner', sh')
    | .assumeStmt cond => (.assumeStmt (renameCallsExpr renMap shadowed cond), shadowed)
    | .checkStmt cond line => (.checkStmt (renameCallsExpr renMap shadowed cond) line, shadowed)
    | .assertStmt cond line => (.assertStmt (renameCallsExpr renMap shadowed cond) line, shadowed)
    | .staticAssertStmt cond msg =>
      (.staticAssertStmt (renameCallsExpr renMap shadowed cond) msg, shadowed)

  private partial def renameCallsStmts (renMap : Std.HashMap String String)
      (shadowed : Std.HashSet String) (stmts : List Stmt) : List Stmt × Std.HashSet String :=
    Id.run do
      let mut sh := shadowed
      let mut out : Array Stmt := #[]
      for s in stmts do
        let (s', sh') := renameCallsStmt renMap sh s
        sh := sh'
        out := out.push s'
      (out.toList, sh)
end

private partial def renameCallsConstInitVal (renMap : Std.HashMap String String) :
    ConstInitVal → ConstInitVal
  | .expr e => .expr (renameCallsExpr renMap {} e)
  | .strLit s => .strLit s
  | .brace items =>
    .brace (items.map fun (f?, v) => (f?, renameCallsConstInitVal renMap v))

/-- Prefix every TU-private `static` function in `tu` with `__tu{tuIdx}__`, rewriting its
definitions, forward prototypes, call sites, `call_table` targets, and `FnInlineAttrs` keys so
distinct TUs can define private `static` helpers with identical names without colliding.
Functions in `origInlineSet` are treated as originally-`inline` (skipped unless also listed in
`extraIsolate` due to a cross-TU conflict). -/
def isolateTuPrivateStatics (tuIdx : Nat) (tu : TranslationUnit) (attrs : FnInlineAttrs)
    (origInlineSet : Std.HashSet String := {})
    (extraIsolate : Std.HashSet String := {})
    (alreadyIsolated : Std.HashSet String := {}) : TranslationUnit × FnInlineAttrs := Id.run do
  let mut renMap : Std.HashMap String String := {}
  for d in tu.decls do
    if let .fnDef fd := d then
      if alreadyIsolated.contains fd.name then continue
      let isOrigInl := fd.isInline || origInlineSet.contains fd.name
      if (fd.isStatic && (!isOrigInl || extraIsolate.contains fd.name)) ||
          (origInlineSet.contains fd.name && extraIsolate.contains fd.name) then
        renMap := renMap.insert fd.name s!"__tu{tuIdx}__{fd.name}"
  if renMap.isEmpty then
    return (tu, attrs)
  let decls' := tu.decls.map fun d =>
    match d with
    | .fnDef fd =>
      let name' := renMap.getD fd.name fd.name
      let sh0 := fd.params.foldl (fun acc (_, nm) => acc.insert nm) ({} : Std.HashSet String)
      let (body', _) := renameCallsStmts renMap sh0 fd.body
      .fnDef { fd with name := name', body := body' }
    | .fnDecl sig =>
      if let some nm' := renMap.get? sig.name then
        .fnDecl { sig with name := nm' }
      else
        .fnDecl sig
    | .constTable td =>
      let init' := match td.init with
        | .exprs es => .exprs (es.map (renameCallsExpr renMap {}))
        | .strLit s => .strLit s
      .constTable { td with lenExpr := td.lenExpr.map (renameCallsExpr renMap {}), init := init' }
    | .constStruct cs =>
      .constStruct { cs with init := renameCallsConstInitVal renMap cs.init }
    | other => other
  let isGlobalDispatchTbl (nm : String) : Bool :=
    nm.startsWith "__cpp0_fnreftbl_" && !nm.startsWith s!"__cpp0_fnreftbl_tu{tuIdx}_"
  let callTables' := tu.callTables.map fun ct =>
    if isGlobalDispatchTbl ct.name then ct
    else { ct with targets := ct.targets.map fun t => renMap.getD t t }
  let attrs' := attrs.map fun (k, a) => (renMap.getD k k, a)
  ({ decls := decls', callTables := callTables' }, attrs')

/-! ## TU-Private `static const` Table Isolation (`isolateConflictingStaticConstTables`) -/

private partial def renameVarsExpr (renMap : Std.HashMap String String)
    (shadowed : Std.HashSet String) : Expr → Expr
  | .intLit v suf isDec => .intLit v suf isDec
  | .floatLit bits => .floatLit bits
  | .boolLit b => .boolLit b
  | .null => .null
  | .var nm => if shadowed.contains nm then .var nm else .var (renMap.getD nm nm)
  | .cast ty e => .cast ty (renameVarsExpr renMap shadowed e)
  | .sizeofTy ty => .sizeofTy ty
  | .sizeofExpr e => .sizeofExpr (renameVarsExpr renMap shadowed e)
  | .offsetof ty fld => .offsetof ty fld
  | .unary op e => .unary op (renameVarsExpr renMap shadowed e)
  | .binary op lhs rhs =>
    .binary op (renameVarsExpr renMap shadowed lhs) (renameVarsExpr renMap shadowed rhs)
  | .ternary c t e =>
    .ternary (renameVarsExpr renMap shadowed c) (renameVarsExpr renMap shadowed t)
      (renameVarsExpr renMap shadowed e)
  | .field e fld => .field (renameVarsExpr renMap shadowed e) fld
  | .arrow e fld => .arrow (renameVarsExpr renMap shadowed e) fld
  | .index arr idx =>
    .index (renameVarsExpr renMap shadowed arr) (renameVarsExpr renMap shadowed idx)
  | .call fn args => .call fn (args.map (renameVarsExpr renMap shadowed))
  | .callInd fn args =>
    .callInd (renameVarsExpr renMap shadowed fn) (args.map (renameVarsExpr renMap shadowed))

private partial def renameVarsLVal (renMap : Std.HashMap String String)
    (shadowed : Std.HashSet String) : LVal → LVal
  | .var nm => if shadowed.contains nm then .var nm else .var (renMap.getD nm nm)
  | .deref ptr => .deref (renameVarsExpr renMap shadowed ptr)
  | .arrow ptr fld => .arrow (renameVarsExpr renMap shadowed ptr) fld
  | .index arr idx =>
    .index (renameVarsExpr renMap shadowed arr) (renameVarsExpr renMap shadowed idx)
  | .dot base fld => .dot (renameVarsLVal renMap shadowed base) fld

private def renameVarsInitVal (renMap : Std.HashMap String String)
    (shadowed : Std.HashSet String) : InitVal → InitVal
  | .expr e => .expr (renameVarsExpr renMap shadowed e)
  | .zeroInit => .zeroInit

mutual
  private partial def renameVarsStmt (renMap : Std.HashMap String String)
      (shadowed : Std.HashSet String) : Stmt → Stmt × Std.HashSet String
    | .empty => (.empty, shadowed)
    | .block stmts =>
      let (stmts', _) := renameVarsStmts renMap shadowed stmts
      (.block stmts', shadowed)
    | .decl ty nm init =>
      (.decl ty nm (renameVarsInitVal renMap shadowed init), shadowed.insert nm)
    | .assign lhs op rhs =>
      (.assign (renameVarsLVal renMap shadowed lhs) op (renameVarsExpr renMap shadowed rhs),
        shadowed)
    | .incDec lhs isInc => (.incDec (renameVarsLVal renMap shadowed lhs) isInc, shadowed)
    | .callStmt lhs fn args =>
      let args' := args.map (renameVarsExpr renMap shadowed)
      let (lhs', sh') := Id.run do
        let mut sh := shadowed
        let mut out : Array CallTarget := #[]
        for t in lhs do
          match t with
          | .decl ty nm =>
            sh := sh.insert nm
            out := out.push (.decl ty nm)
          | .lval lv => out := out.push (.lval (renameVarsLVal renMap sh lv))
          | .discard => out := out.push .discard
        (out.toList, sh)
      (.callStmt lhs' fn args', sh')
    | .callIndStmt lhs fn args =>
      let fn' := renameVarsExpr renMap shadowed fn
      let args' := args.map (renameVarsExpr renMap shadowed)
      let (lhs', sh') := Id.run do
        let mut sh := shadowed
        let mut out : Array CallTarget := #[]
        for t in lhs do
          match t with
          | .decl ty nm =>
            sh := sh.insert nm
            out := out.push (.decl ty nm)
          | .lval lv => out := out.push (.lval (renameVarsLVal renMap sh lv))
          | .discard => out := out.push .discard
        (out.toList, sh)
      (.callIndStmt lhs' fn' args', sh')
    | .ifStmt cond thn els =>
      let cond' := renameVarsExpr renMap shadowed cond
      let (thn', _) := renameVarsStmt renMap shadowed thn
      let els' := els.map fun e => (renameVarsStmt renMap shadowed e).1
      (.ifStmt cond' thn' els', shadowed)
    | .whileStmt cond body =>
      (.whileStmt (renameVarsExpr renMap shadowed cond)
        (renameVarsStmt renMap shadowed body).1, shadowed)
    | .doWhileStmt body cond =>
      (.doWhileStmt (renameVarsStmt renMap shadowed body).1
        (renameVarsExpr renMap shadowed cond), shadowed)
    | .forStmt init cond step body =>
      let (init', sh1) := match init with
        | some (.block ss) =>
          let (ss', sh1) := renameVarsStmts renMap shadowed ss
          (some (Stmt.block ss'), sh1)
        | some i =>
          let (i', sh1) := renameVarsStmt renMap shadowed i
          (some i', sh1)
        | none => (none, shadowed)
      let cond' := cond.map (renameVarsExpr renMap sh1)
      let (step', sh2) := match step with
        | some sp =>
          let (sp', sh2) := renameVarsStmt renMap sh1 sp
          (some sp', sh2)
        | none => (none, sh1)
      let (body', _) := renameVarsStmt renMap sh2 body
      (.forStmt init' cond' step' body', shadowed)
    | .switchStmt scrut arms =>
      let scrut' := renameVarsExpr renMap shadowed scrut
      let arms' := arms.map fun arm =>
        { arm with body := (renameVarsStmts renMap shadowed arm.body).1 }
      (.switchStmt scrut' arms', shadowed)
    | .breakStmt => (.breakStmt, shadowed)
    | .continueStmt => (.continueStmt, shadowed)
    | .retStmt vals => (.retStmt (vals.map (renameVarsExpr renMap shadowed)), shadowed)
    | .gotoStmt lbl => (.gotoStmt lbl, shadowed)
    | .labelStmt lbl inner =>
      let (inner', sh') := renameVarsStmt renMap shadowed inner
      (.labelStmt lbl inner', sh')
    | .assumeStmt cond => (.assumeStmt (renameVarsExpr renMap shadowed cond), shadowed)
    | .checkStmt cond line => (.checkStmt (renameVarsExpr renMap shadowed cond) line, shadowed)
    | .assertStmt cond line => (.assertStmt (renameVarsExpr renMap shadowed cond) line, shadowed)
    | .staticAssertStmt cond msg =>
      (.staticAssertStmt (renameVarsExpr renMap shadowed cond) msg, shadowed)

  private partial def renameVarsStmts (renMap : Std.HashMap String String)
      (shadowed : Std.HashSet String) (stmts : List Stmt) : List Stmt × Std.HashSet String :=
    Id.run do
      let mut sh := shadowed
      let mut out : Array Stmt := #[]
      for s in stmts do
        let (s', sh') := renameVarsStmt renMap sh s
        sh := sh'
        out := out.push s'
      (out.toList, sh)
end

private partial def renameVarsConstInitVal (renMap : Std.HashMap String String) :
    ConstInitVal → ConstInitVal
  | .expr e => .expr (renameVarsExpr renMap {} e)
  | .strLit s => .strLit s
  | .brace items =>
    .brace (items.map fun (f?, v) => (f?, renameVarsConstInitVal renMap v))

private def renameConstTableVarsInTu (renMap : Std.HashMap String String)
    (tu : TranslationUnit) : TranslationUnit :=
  if renMap.isEmpty then tu
  else
    let decls' := tu.decls.map fun d =>
      match d with
      | .constTable td =>
        let init' := match td.init with
          | .exprs items => .exprs (items.map (renameVarsExpr renMap {}))
          | .strLit s => .strLit s
        .constTable {
          td with
          name := renMap.getD td.name td.name
          lenExpr := td.lenExpr.map (renameVarsExpr renMap {})
          init := init'
        }
      | .constStruct cs =>
        .constStruct {
          cs with
          name := renMap.getD cs.name cs.name
          init := renameVarsConstInitVal renMap cs.init
        }
      | .fnDef fd =>
        let sh0 := fd.params.foldl (fun acc (_, nm) => acc.insert nm) ({} : Std.HashSet String)
        let (body', _) := renameVarsStmts renMap sh0 fd.body
        .fnDef { fd with body := body' }
      | .staticAssert cond msg =>
        .staticAssert (renameVarsExpr renMap {} cond) msg
      | other => other
    { tu with decls := decls' }

/-- Transitively isolate conflicting TU-private `static const` tables and `static const` structs
(`isStatic == true` / `!isGlobal` whose definition differs in another TU, including objects
referencing already-isolated objects) to `__tu{i}__{name}`, rewriting `.var` references across
`FnDef`, `constTable`, `constStruct`, and `staticAssert` while preserving lexical shadowing and
byte-identical shared header deduplication. -/
private def isolateConflictingStaticConstTablesStep (tus : List TranslationUnit)
    (staticConstSets : List (Std.HashSet String)) : List TranslationUnit × Bool := Id.run do
  let nTus := tus.length
  let mut curTus : Array TranslationUnit := tus.toArray
  let mut isolatedTables : Array (Std.HashSet String) := Array.replicate nTus {}
  let mut anyRenamed := false
  let mut changed := true
  while changed do
    changed := false
    let mut byName :
        Std.HashMap String (List (Nat × Sum ConstTableDecl ConstStructDecl)) := {}
    for i in [:nTus] do
      for d in curTus[i]!.decls do
        match d with
        | .constTable td =>
          byName := byName.insert td.name ((i, .inl td) :: byName.getD td.name [])
        | .constStruct cs =>
          byName := byName.insert cs.name ((i, .inr cs) :: byName.getD cs.name [])
        | _ => pure ()
    for i in [:nTus] do
      let tu := curTus[i]!
      let statSet := staticConstSets[i]?.getD {}
      let already := isolatedTables[i]!
      let mut renMap : Std.HashMap String String := {}
      let mut newIso := already
      for d in tu.decls do
        match d with
        | .constTable td =>
          if statSet.contains td.name && !already.contains td.name then
            let conflicts := (byName.getD td.name []).any fun (j, other) =>
              j != i && other != .inl td
            if conflicts then
              let renamed := s!"__tu{i}__{td.name}"
              renMap := renMap.insert td.name renamed
              newIso := newIso.insert renamed
        | .constStruct cs =>
          if (!cs.isGlobal || statSet.contains cs.name) && !already.contains cs.name then
            let conflicts := (byName.getD cs.name []).any fun (j, other) =>
              j != i && other != .inr cs
            if conflicts then
              let renamed := s!"__tu{i}__{cs.name}"
              renMap := renMap.insert cs.name renamed
              newIso := newIso.insert renamed
        | _ => pure ()
      if !renMap.isEmpty then
        curTus := curTus.set! i (renameConstTableVarsInTu renMap tu)
        isolatedTables := isolatedTables.set! i newIso
        anyRenamed := true
        changed := true
  (curTus.toList, anyRenamed)

public def isolateConflictingStaticConstTables (tus : List TranslationUnit)
    (staticConstSets : List (Std.HashSet String)) : List TranslationUnit :=
  (isolateConflictingStaticConstTablesStep tus staticConstSets).1

/-- Cross-TU transitive isolation of (1) conflicting TU-private `static const` tables and (2)
TU-private non-inline `static` functions plus conflicting `static inline` functions and inline
public class methods across all TUs. Re-running isolation to a fixpoint guarantees `static inline`
helpers and class methods transitively referencing isolated tables or private helpers are
consistently isolated and agree with Pass 3.5 global `call_table` targets. -/
public def isolateMultiTuStatics (compiled : List (TranslationUnit × FnInlineAttrs))
    (staticConstSets : List (Std.HashSet String))
    (origInlineSets : List (Std.HashSet String))
    (preConflictStaticInlines : List (Std.HashSet String)) :
    List (TranslationUnit × FnInlineAttrs) := Id.run do
  let tus0 := compiled.map (·.1)
  let attrs0 := compiled.map (·.2)
  let tus1 := isolateConflictingStaticConstTables tus0 staticConstSets
  let nTus := tus1.length
  let mut seedExtra : Array (Std.HashSet String) := Array.replicate nTus {}
  for i in [:nTus] do
    let mut ex := preConflictStaticInlines[i]?.getD {}
    let tuPfx := s!"__tu{i}__"
    for anyTu in tus1 do
      for ct in anyTu.callTables do
        for t in ct.targets do
          if t.startsWith tuPfx then
            ex := ex.insert (t.drop tuPfx.length).toString
    seedExtra := seedExtra.set! i ex
  let mut curTus : Array TranslationUnit := tus1.toArray
  let mut curAttrs : Array FnInlineAttrs := attrs0.toArray
  let mut isolatedNames : Array (Std.HashSet String) := Array.replicate nTus {}
  let mut changed := true
  while changed do
    changed := false
    let mut defsByName : Std.HashMap String (List (Nat × FnDef)) := {}
    for i in [:nTus] do
      for d in curTus[i]!.decls do
        if let .fnDef fd := d then
          defsByName := defsByName.insert fd.name ((i, fd) :: defsByName.getD fd.name [])
    for i in [:nTus] do
      let tu := curTus[i]!
      let attrs := curAttrs[i]!
      let origInl := origInlineSets[i]?.getD {}
      let already := isolatedNames[i]!
      let mut extra := seedExtra[i]!
      for d in tu.decls do
        if let .fnDef fd := d then
          if already.contains fd.name then continue
          if (fd.isStatic && fd.isInline) || origInl.contains fd.name then
            let conflicts := (defsByName.getD fd.name []).any fun (j, otherFd) =>
              if j == i then false
              else
                let otherOrigInl := origInlineSets[j]?.getD {}
                let otherInl := otherFd.isInline || otherOrigInl.contains otherFd.name
                !otherInl || !fnDefAlphaEq fd otherFd
            if conflicts then
              extra := extra.insert fd.name
      let mut newIso := already
      let mut willRename := false
      for d in tu.decls do
        if let .fnDef fd := d then
          if already.contains fd.name then continue
          let isOrigInl := fd.isInline || origInl.contains fd.name
          if (fd.isStatic && (!isOrigInl || extra.contains fd.name)) ||
              (origInl.contains fd.name && extra.contains fd.name) then
            newIso := newIso.insert s!"__tu{i}__{fd.name}"
            willRename := true
      if willRename then
        let (tu', attrs') := isolateTuPrivateStatics i tu attrs origInl extra already
        curTus := curTus.set! i tu'
        curAttrs := curAttrs.set! i attrs'
        isolatedNames := isolatedNames.set! i newIso
        changed := true
    let (tusPostTbl, tblRenamed) :=
      isolateConflictingStaticConstTablesStep curTus.toList staticConstSets
    if tblRenamed then
      curTus := tusPostTbl.toArray
      changed := true
  (List.range nTus).map fun i => (curTus[i]!, curAttrs[i]!)

/-! ## Pre-Pass-3.5 Multi-TU Private/Conflicting Static & Class-Method Analysis -/

private def stripLoweredSuffixPre (nm : String) : String :=
  if nm.endsWith "__sroa" || nm.endsWith "__cval" then (nm.dropEnd 6).toString
  else if nm.endsWith "__val" || nm.endsWith "__mem" then (nm.dropEnd 5).toString
  else nm

private def insertWithLoweredVariants (s : Std.HashSet String) (nm : String) :
    Std.HashSet String :=
  let base := stripLoweredSuffixPre nm
  s.insert nm |>.insert base
    |>.insert s!"{base}__val"
    |>.insert s!"{base}__sroa"
    |>.insert s!"{base}__mem"
    |>.insert s!"{base}__cval"

private def insertPreCppCallIdent (fn : String) (acc : Std.HashSet String) : Std.HashSet String :=
  let acc1 := acc.insert fn |>.insert (stripLoweredSuffixPre fn)
  if fn.startsWith fnRefSentinelPfx then
    match ((fn.drop fnRefSentinelPfx.length).toString).splitOn ":" with
    | [_, tgt] => acc1.insert tgt |>.insert (stripLoweredSuffixPre tgt)
    | _ => acc1
  else if fn.startsWith fnRefBindStaticPfx then
    match ((fn.drop fnRefBindStaticPfx.length).toString).splitOn ":" with
    | [_, tgt] => acc1.insert tgt |>.insert (stripLoweredSuffixPre tgt)
    | _ => acc1
  else if fn.startsWith fnRefBindObjPfx then
    match ((fn.drop fnRefBindObjPfx.length).toString).splitOn ":" with
    | [_, _, opCallMangled, _] =>
      acc1.insert opCallMangled |>.insert (stripLoweredSuffixPre opCallMangled)
    | _ => acc1
  else if fn.startsWith fnRefBindTempPfx then
    match ((fn.drop fnRefBindTempPfx.length).toString).splitOn ":" with
    | [_, _, opCallMangled] =>
      acc1.insert opCallMangled |>.insert (stripLoweredSuffixPre opCallMangled)
    | _ => acc1
  else acc1

private partial def collectDtorIdentsOfQual (sym : SymbolTable) (qt : QualType)
    (acc : Std.HashSet String) (fuel : Nat := 16) (seen : List String := []) :
    Std.HashSet String :=
  if fuel == 0 then acc
  else match qt.ty with
  | .ptr _ | .ref _ | .rvalRef _ | .span _ | .fnPtr _ _ => acc
  | .array e _ | .arrayExpr e _ | .optional e | .uniquePtr e | .boringArray e
  | .inplaceVector e _ | .inplaceVectorExpr e _ =>
    collectDtorIdentsOfQual sym e acc (fuel - 1) seen
  | .expected ok err =>
    let a1 := collectDtorIdentsOfQual sym ok acc (fuel - 1) seen
    collectDtorIdentsOfQual sym err a1 (fuel - 1) seen
  | .tuple ts =>
    ts.foldl (fun a t => collectDtorIdentsOfQual sym t a (fuel - 1) seen) acc
  | .anonAggregate _ flds =>
    flds.foldl (fun a f => collectDtorIdentsOfQual sym f.ty a (fuel - 1) seen) acc
  | .structTag p _ | .unionTag p _ | .named p _ =>
    let nm := manglePath p
    if seen.contains nm then acc
    else match sym.classes.get? nm with
      | some ci =>
        let seen' := nm :: seen
        let a1 := match ci.dtorMangledName with
          | some dm => insertWithLoweredVariants acc dm
          | none => if ci.needsDtor then insertWithLoweredVariants acc s!"{nm}__dtor" else acc
        let a2 := ci.ancestors.foldl (fun a anc =>
          collectDtorIdentsOfQual sym (QualType.plain (.structTag [anc] false)) a (fuel - 1) seen')
          a1
        let a3 := ci.fields.foldl (fun a f =>
          if f.name == "__base" then a
          else collectDtorIdentsOfQual sym f.ty a (fuel - 1) seen') a2
        if !ci.isPolymorphic then a3
        else sym.classes.toList.foldl (fun a (subNm, subCi) =>
          if subCi.ancestors.contains nm && !seen'.contains subNm then
            collectDtorIdentsOfQual sym (QualType.plain (.structTag [subNm] false))
              a (fuel - 1) seen'
          else a) a3
      | none =>
        match sym.typedefs.get? nm with
        | some tgt => collectDtorIdentsOfQual sym tgt acc (fuel - 1) (nm :: seen)
        | none => acc
  | _ => acc

private def collectSubobjDtorIdents (sym : SymbolTable) (ci : ClassInfo)
    (acc : Std.HashSet String) : Std.HashSet String :=
  let a1 := ci.ancestors.foldl (fun a anc =>
    collectDtorIdentsOfQual sym (QualType.plain (.structTag [anc] false)) a 16 [ci.canonName]) acc
  ci.fields.foldl (fun a f =>
    if f.name == "__base" then a
    else collectDtorIdentsOfQual sym f.ty a 16 [ci.canonName]) a1

mutual
  private partial def collectPreCppIdentsExpr (sym : SymbolTable) (e : CppExpr)
      (acc : Std.HashSet String) : Std.HashSet String :=
    let acc1 := match e with
      | .var nm => acc.insert nm
      | .call [fn] _ _ =>
        let a1 := insertPreCppCallIdent fn acc
        match sym.fnByMangled.get? fn <|> sym.fnByMangled.get? (stripLoweredSuffixPre fn) with
        | some fi => collectDtorIdentsOfQual sym fi.retTy a1
        | none => a1
      | .methodCall _ meth _ | .arrowMethodCall _ meth _ =>
        acc.insert meth |>.insert (stripLoweredSuffixPre meth)
      | .ctorCall ty _ => collectDtorIdentsOfQual sym ty acc
      | .optSome (some ty) _ => collectDtorIdentsOfQual sym ty acc
      | .expOk (some ok) (some err) _ | .expErr (some ok) (some err) _ =>
        collectDtorIdentsOfQual sym err (collectDtorIdentsOfQual sym ok acc)
      | _ => acc
    AstMap.foldExprChildren (fun a sub => collectPreCppIdentsExpr sym sub a) acc1 e

  private partial def collectPreCppIdentsLVal (sym : SymbolTable) (lv : CppLVal)
      (acc : Std.HashSet String) : Std.HashSet String :=
    let acc1 := match lv with
      | .var nm => acc.insert nm
      | _ => acc
    AstMap.foldLValExprs (fun a sub => collectPreCppIdentsExpr sym sub a) acc1 lv

  private partial def collectPreCppIdentsStmt (sym : SymbolTable) (s : CppStmt)
      (acc : Std.HashSet String) : Std.HashSet String :=
    let acc1 := match s with
      | .callStmt tgts [fn] _ _ =>
        let a1 := insertPreCppCallIdent fn acc
        let a2 :=
          match sym.fnByMangled.get? fn <|> sym.fnByMangled.get? (stripLoweredSuffixPre fn) with
          | some fi => collectDtorIdentsOfQual sym fi.retTy a1
          | none => a1
        tgts.foldl (fun a t =>
          match t with | .decl dty _ => collectDtorIdentsOfQual sym dty a | _ => a) a2
      | .callStmt tgts _ _ _ =>
        tgts.foldl (fun a t =>
          match t with | .decl dty _ => collectDtorIdentsOfQual sym dty a | _ => a) acc
      | .decl ty _ _ | .ctorDecl ty _ _ | .rangeFor ty _ _ _ | .tryStmt ty _ _ =>
        collectDtorIdentsOfQual sym ty acc
      | _ => acc
    AstMap.foldStmtChildren
      (fun a sub => collectPreCppIdentsExpr sym sub a)
      (fun a lv => collectPreCppIdentsLVal sym lv a)
      (fun a st => collectPreCppIdentsStmt sym st a) acc1 s
end

private def findMethodMangledPre? (sym : SymbolTable) (clsNm : String) (md : MethodDecl) :
    Option String := do
  let ci ← sym.classes.get? clsNm
  let mis := ci.methods.getD md.name []
  let mi ← mis.find? fun mi =>
    mi.isConst == md.isConst && mi.isStatic == md.isStatic &&
      paramDeclsMatchPrep mi.params md.params
  some mi.mangledName

private def findCtorMangledPre? (sym : SymbolTable) (clsNm : String) (c : CtorDecl) :
    Option String := do
  let ci ← sym.classes.get? clsNm
  let ciC ← ci.ctors.find? fun ciC => paramDeclsMatchPrep ciC.params c.params
  some ciC.mangledName

/-- Augment `basePriv` with transitive TU-private/conflicting `static inline` functions and
inline `.classDecl` methods, constructors, destructors, and `function_ref` callable bindings so
Pass 3.5 `buildGlobalFnRefPlan` agrees 100% with Pass 6 `isolateMultiTuStatics`. -/
public def augmentPreMultiTuPrivStatics (tus : Array (SymbolTable × CppUnit))
    (basePriv : Array (Std.HashSet String)) : Array (Std.HashSet String) := Id.run do
  let mut constByName : Std.HashMap String (List (Nat × CppConstTableDecl)) := {}
  let mut fnsByName : Std.HashMap String (List (Nat × FnDecl)) := {}
  let mut methsByName : Std.HashMap String (List (Nat × MethodDecl)) := {}
  let mut ctorsByName : Std.HashMap String (List (Nat × CtorDecl × List (String × CppExpr))) := {}
  let mut dtorsByName : Std.HashMap String (List (Nat × DtorDecl)) := {}
  for i in [:tus.size] do
    let (sym_i, unit_i) := tus[i]!
    for d in unit_i.decls do
      match d with
      | .constTable td =>
        constByName := constByName.insert td.name ((i, td) :: constByName.getD td.name [])
      | .fnDecl fd =>
        if fd.body.isSome then
          fnsByName := fnsByName.insert fd.name ((i, fd) :: fnsByName.getD fd.name [])
      | .classDecl cd =>
        if !cd.isForwardDecl then
          for md in cd.methods do
            if md.body.isSome then
              if let some mn := findMethodMangledPre? sym_i cd.name md then
                methsByName := methsByName.insert mn ((i, md) :: methsByName.getD mn [])
          for c in cd.ctors do
            if c.body.isSome || c.isDefaulted then
              if let some cn := findCtorMangledPre? sym_i cd.name c then
                ctorsByName :=
                  ctorsByName.insert cn ((i, c, cd.fieldDefaults) :: ctorsByName.getD cn [])
          if cd.ctors.isEmpty && !cd.fieldDefaults.isEmpty then
            let defCn := s!"{cd.name}__ctor"
            let dummyC : CtorDecl :=
              { className := cd.name, params := [], isInline := true, isDefaulted := true }
            ctorsByName :=
              ctorsByName.insert defCn ((i, dummyC, cd.fieldDefaults) :: ctorsByName.getD defCn [])
          if let some dt := cd.dtor then
            if dt.body.isSome then
              if let some dm := (sym_i.classes.get? cd.name).bind (·.dtorMangledName) then
                dtorsByName := dtorsByName.insert dm ((i, dt) :: dtorsByName.getD dm [])
      | _ => pure ()
  let mut privOut : Array (Std.HashSet String) := #[]
  for i in [:tus.size] do
    let (sym_i, unit_i) := tus[i]!
    let mut conflictConsts : Std.HashSet String := {}
    let mut priv : Std.HashSet String := basePriv[i]?.getD {}
    let mut conflictInl : Std.HashSet String := {}
    let mut staticConsts : Array (String × Std.HashSet String) := #[]
    let mut staticInlFns : Array (String × Std.HashSet String) := #[]
    for d in unit_i.decls do
      match d with
      | .constTable td =>
        if td.isStatic then
          let conflicts := (constByName.getD td.name []).any fun (j, otherTd) =>
            j != i && { otherTd with isStatic := false } != { td with isStatic := false }
          if conflicts then
            conflictConsts := conflictConsts.insert td.name
          else
            let idents := td.init.foldl (fun a e => collectPreCppIdentsExpr sym_i e a) {}
            staticConsts := staticConsts.push (td.name, idents)
      | .fnDecl fd =>
        if let some body := fd.body then
          if fd.isStatic && !fd.isInline then
            priv := insertWithLoweredVariants priv fd.name
          else if fd.isStatic && fd.isInline then
            let directConflict := (fnsByName.getD fd.name []).any fun (j, otherFd) =>
              j != i &&
                (!otherFd.isInline || otherFd.retTy != fd.retTy ||
                  otherFd.params != fd.params || otherFd.body != fd.body)
            let sigIdents := fd.params.foldl (fun a p =>
              let a1 := collectDtorIdentsOfQual sym_i p.ty a
              match p.defaultVal with
              | some de => collectPreCppIdentsExpr sym_i de a1
              | none => a1) (collectDtorIdentsOfQual sym_i fd.retTy {})
            let idents := body.foldl (fun a s => collectPreCppIdentsStmt sym_i s a) sigIdents
            if directConflict then
              conflictInl := insertWithLoweredVariants conflictInl fd.name
              priv := insertWithLoweredVariants priv fd.name
            else
              staticInlFns := staticInlFns.push (fd.name, idents)
      | .classDecl cd =>
        if !cd.isForwardDecl then
          let ci? := sym_i.classes.get? cd.name
          let fieldDefIdents := cd.fieldDefaults.foldl (fun a (_, e) =>
            collectPreCppIdentsExpr sym_i e a) {}
          for md in cd.methods do
            if let some body := md.body then
              if let some mn := findMethodMangledPre? sym_i cd.name md then
                let directConflict := (methsByName.getD mn []).any fun (j, otherMd) =>
                  j != i &&
                    (!otherMd.isInline || otherMd.isStatic != md.isStatic ||
                      otherMd.isConst != md.isConst || otherMd.retTy != md.retTy ||
                      otherMd.params != md.params || otherMd.body != md.body)
                let pIdents := md.params.foldl (fun a p =>
                  let a1 := collectDtorIdentsOfQual sym_i p.ty a
                  match p.defaultVal with
                  | some de => collectPreCppIdentsExpr sym_i de a1
                  | none => a1) (collectDtorIdentsOfQual sym_i md.retTy {})
                let idents := body.foldl (fun a s => collectPreCppIdentsStmt sym_i s a) pIdents
                if md.isInline then
                  if directConflict then
                    conflictInl := insertWithLoweredVariants conflictInl mn
                    priv := insertWithLoweredVariants priv mn
                  else
                    staticInlFns := staticInlFns.push (mn, idents)
          for c in cd.ctors do
            if c.body.isSome || c.isDefaulted then
              if let some cn := findCtorMangledPre? sym_i cd.name c then
                let directConflict := (ctorsByName.getD cn []).any fun (j, otherC, otherFds) =>
                  j != i &&
                    (!otherC.isInline || otherC.params != c.params || otherC.inits != c.inits ||
                      otherC.body != c.body || otherFds != cd.fieldDefaults)
                let pIdents := c.params.foldl (fun a p =>
                  let a1 := collectDtorIdentsOfQual sym_i p.ty a
                  match p.defaultVal with
                  | some de => collectPreCppIdentsExpr sym_i de a1
                  | none => a1) fieldDefIdents
                let iIdents := c.inits.foldl (fun a mi =>
                  mi.args.foldl (fun a2 e => collectPreCppIdentsExpr sym_i e a2) a) pIdents
                let idents := (c.body.getD []).foldl
                  (fun a s => collectPreCppIdentsStmt sym_i s a) iIdents
                if c.isInline || c.isDefaulted then
                  if directConflict then
                    conflictInl := insertWithLoweredVariants conflictInl cn
                    priv := insertWithLoweredVariants priv cn
                  else
                    staticInlFns := staticInlFns.push (cn, idents)
          if cd.ctors.isEmpty then
            let subCtorIdents := match ci? with
              | some ci =>
                ci.fields.foldl (fun a f =>
                  match f.ty.ty with
                  | .structTag p _ | .unionTag p _ | .named p _ =>
                    let subNm := manglePath p
                    if sym_i.classes.contains subNm then
                      insertWithLoweredVariants a s!"{subNm}__ctor"
                    else a
                  | _ => a) fieldDefIdents
              | none => fieldDefIdents
            if !cd.fieldDefaults.isEmpty || !subCtorIdents.isEmpty then
              let defCn := s!"{cd.name}__ctor"
              let directConflict := (ctorsByName.getD defCn []).any fun (j, _, otherFds) =>
                j != i && otherFds != cd.fieldDefaults
              if directConflict then
                conflictInl := insertWithLoweredVariants conflictInl defCn
                priv := insertWithLoweredVariants priv defCn
              else
                staticInlFns := staticInlFns.push (defCn, subCtorIdents)
          let subDtorIdents := match ci? with
            | some ci => collectSubobjDtorIdents sym_i ci {}
            | none => {}
          if let some dt := cd.dtor then
            if let some body := dt.body then
              if let some dm := ci?.bind (·.dtorMangledName) then
                let directConflict := (dtorsByName.getD dm []).any fun (j, otherDt) =>
                  j != i && (!otherDt.isInline || otherDt.body != dt.body)
                let idents :=
                  body.foldl (fun a s => collectPreCppIdentsStmt sym_i s a) subDtorIdents
                if dt.isInline then
                  if directConflict then
                    conflictInl := insertWithLoweredVariants conflictInl dm
                    priv := insertWithLoweredVariants priv dm
                  else
                    staticInlFns := staticInlFns.push (dm, idents)
          else if let some ci := ci? then
            if ci.needsDtor then
              let dm := ci.dtorMangledName.getD s!"{cd.name}__dtor"
              staticInlFns := staticInlFns.push (dm, subDtorIdents)
      | _ => pure ()
    let mut changed := true
    while changed do
      changed := false
      for (nm, idents) in staticConsts do
        if !conflictConsts.contains nm then
          let tainted := idents.toList.any fun id =>
            conflictConsts.contains id || priv.contains id || conflictInl.contains id
          if tainted then
            conflictConsts := conflictConsts.insert nm
            changed := true
      for (nm, idents) in staticInlFns do
        if !conflictInl.contains nm then
          let tainted := idents.toList.any fun id =>
            conflictConsts.contains id || priv.contains id || conflictInl.contains id
          if tainted then
            conflictInl := insertWithLoweredVariants conflictInl nm
            priv := insertWithLoweredVariants priv nm
            changed := true
    privOut := privOut.push priv
  privOut

/-! ## Cross-TU Overload Stem Collection (`collectMultiTuOverloadedStems`) -/

private def fnParamsEq (a b : List ParamDecl) : Bool :=
  a.length == b.length &&
  (a.zip b).all fun (pa, pb) =>
    { pa.ty with isConst := false } == { pb.ty with isConst := false }

/-- Union all non-`extern "C"` `FnInfo` entries across per-TU `fnOverloads` maps by stem
(deduplicating signatures modulo top-level parameter `const`), returning the set of stems
whose cross-TU union contains more than one distinct parameter signature. -/
public def collectMultiTuOverloadedStems
    (fnOverloadMaps : List (Std.HashMap String (List FnInfo))) : Std.HashSet String := Id.run do
  let mut byStem : Std.HashMap String (List (List ParamDecl)) := {}
  for m in fnOverloadMaps do
    for (stem, infos) in m.toList do
      for info in infos do
        if info.isExternC then continue
        let prev := byStem.getD stem []
        if !prev.any (fnParamsEq · info.params) then
          byStem := byStem.insert stem (info.params :: prev)
  let mut overloaded : Std.HashSet String := {}
  for (stem, sigs) in byStem.toList do
    if sigs.length > 1 then
      overloaded := overloaded.insert stem
  overloaded

/-! ## Multi-Translation-Unit Linking (`mergeC0TranslationUnits`) -/

private def fnSigMatchesDef (sig : FnSig) (fd : FnDef) : Bool :=
  sig.retTy == fd.retTy &&
  sig.params.length == fd.params.length &&
  (sig.params.zip fd.params).all fun ((t1, _), (t2, _)) => t1 == t2

private def fnSigCompat (a b : FnSig) : Bool :=
  a.retTy == b.retTy &&
  a.params.length == b.params.length &&
  (a.params.zip b.params).all fun ((t1, _), (t2, _)) => t1 == t2

private partial def collectCallsExpr (acc : Array String) : Expr → Array String
  | .call fn args => args.foldl collectCallsExpr (acc.push fn)
  | .callInd fn args => args.foldl collectCallsExpr (collectCallsExpr acc fn)
  | .unary .addrOf (.var nm) => acc.push nm
  | .cast _ e | .sizeofExpr e | .unary _ e | .field e _ | .arrow e _ => collectCallsExpr acc e
  | .binary _ l r | .index l r => collectCallsExpr (collectCallsExpr acc l) r
  | .ternary c t e => collectCallsExpr (collectCallsExpr (collectCallsExpr acc c) t) e
  | _ => acc

private partial def collectCallsLVal (acc : Array String) : LVal → Array String
  | .var _ => acc
  | .deref p | .arrow p _ => collectCallsExpr acc p
  | .index a i => collectCallsExpr (collectCallsExpr acc a) i
  | .dot b _ => collectCallsLVal acc b

private partial def collectCallsStmt (acc : Array String) : Stmt → Array String
  | .block ss => ss.foldl collectCallsStmt acc
  | .decl _ _ (.expr e) => collectCallsExpr acc e
  | .assign lv _ rhs => collectCallsExpr (collectCallsLVal acc lv) rhs
  | .incDec lv _ => collectCallsLVal acc lv
  | .callStmt lhs fn args =>
    let a1 := lhs.foldl (fun a t => match t with | .lval lv => collectCallsLVal a lv | _ => a) acc
    args.foldl collectCallsExpr (a1.push fn)
  | .callIndStmt lhs fn args =>
    let a1 := lhs.foldl (fun a t => match t with | .lval lv => collectCallsLVal a lv | _ => a) acc
    args.foldl collectCallsExpr (collectCallsExpr a1 fn)
  | .ifStmt c t e? =>
    let a1 := collectCallsStmt (collectCallsExpr acc c) t
    match e? with | some e => collectCallsStmt a1 e | none => a1
  | .whileStmt c b | .doWhileStmt b c => collectCallsStmt (collectCallsExpr acc c) b
  | .forStmt i? c? st? b =>
    let a1 := match i? with | some i => collectCallsStmt acc i | none => acc
    let a2 := match c? with | some c => collectCallsExpr a1 c | none => a1
    let a3 := match st? with | some st => collectCallsStmt a2 st | none => a2
    collectCallsStmt a3 b
  | .switchStmt sc arms =>
    arms.foldl (fun a arm => arm.body.foldl collectCallsStmt a) (collectCallsExpr acc sc)
  | .retStmt es => es.foldl collectCallsExpr acc
  | .labelStmt _ inner => collectCallsStmt acc inner
  | .assumeStmt c | .checkStmt c _ | .assertStmt c _ | .staticAssertStmt c _ =>
    collectCallsExpr acc c
  | _ => acc

/-- Topologically order merged `FnDef`s callees-before-callers (preserving input order for
independent definitions and gracefully handling mutual recursion). -/
private def topoSortBodyDecls (callTables : Std.HashMap String CallTableDecl)
    (decls : List Decl) : List Decl := Id.run do
  let mut tblByCallee : Std.HashMap String (List String) := {}
  for (nm, ct) in callTables.toList do
    tblByCallee := tblByCallee.insert nm ct.targets
    tblByCallee := tblByCallee.insert (mkCallTableCallee nm) ct.targets
  let mut fnByName : Std.HashMap String FnDef := {}
  let mut fnOrder : Array String := #[]
  let mut nonFnDecls : Array Decl := #[]
  for d in decls do
    match d with
    | .fnDef fd =>
      fnByName := fnByName.insert fd.name fd
      fnOrder := fnOrder.push fd.name
    | other => nonFnDecls := nonFnDecls.push other
  let mut state : Std.HashMap String Nat := {}
  let mut sortedFns : Array Decl := #[]
  for root in fnOrder do
    if state.getD root 0 == 0 then
      let mut stack : List (String × Bool) := [(root, false)]
      while !stack.isEmpty do
        match stack with
        | [] => break
        | (cur, true) :: rest =>
          stack := rest
          if state.getD cur 0 != 2 then
            state := state.insert cur 2
            if let some fd := fnByName.get? cur then
              sortedFns := sortedFns.push (.fnDef fd)
        | (cur, false) :: rest =>
          stack := rest
          if state.getD cur 0 == 0 then
            state := state.insert cur 1
            if let some fd := fnByName.get? cur then
              let rawDeps := fd.body.foldl collectCallsStmt #[]
              let mut deps : List (String × Bool) := []
              let mut seenDep : Std.HashSet String := {}
              for rawDep in rawDeps do
                let expanded := match tblByCallee.get? rawDep with
                  | some tgts => tgts
                  | none => [rawDep]
                for dep in expanded do
                  if fnByName.contains dep && state.getD dep 0 == 0 && !seenDep.contains dep then
                    seenDep := seenDep.insert dep
                    deps := deps ++ [(dep, false)]
              stack := deps ++ [(cur, true)] ++ rest
  return sortedFns.toList ++ nonFnDecls.toList

/-- Link multiple separately-compiled `C0.TranslationUnit`s into a single `C0.TranslationUnit`:
* Deduplicates identical `structDef`, `typedef`, `enumConsts`, `constTable`, `staticAssert`, and
  `callTable` declarations (failing closed on conflicting layouts/definitions).
* Drops forward `fnDecl` prototypes superseded by a matching `fnDef` in the same or another TU
  (failing closed on signature mismatch), and deduplicates matching `extern` `fnDecl`s.
* Deduplicates alpha-equivalent `static inline` / `inline` helper definitions and `__vthunk` /
  `__vdtor` helpers while failing closed on duplicate non-inline definitions or conflicting
  function bodies. -/
public def mergeC0TranslationUnits (tus : List TranslationUnit)
    (origInlineSets : List (Std.HashSet String) := []) : Except String TranslationUnit := do
  let mut definedFns : Std.HashMap String (FnDef × Bool) := {}
  for (tu, tuIdx) in tus.zipIdx do
    let origInl := origInlineSets[tuIdx]?.getD {}
    for d in tu.decls do
      if let .fnDef fd := d then
        let fdInl := fd.isInline || origInl.contains fd.name
        if let some (prev, prevInl) := definedFns.get? fd.name then
          let canDedupe :=
            (fdInl && prevInl) ||
            fd.name.endsWith "__vthunk" || fd.name.endsWith "__vdtor" ||
            fd.name.startsWith "__cpp0_fnref_th_"
          if !(canDedupe && fnDefAlphaEq prev fd) then
            throw s!"duplicate definition of function '{fd.name}' across C++0 translation units"
          let mergedFd : FnDef := {
            prev with
            isStatic := prev.isStatic && fd.isStatic
            isInline := prev.isInline && fd.isInline
          }
          definedFns := definedFns.insert fd.name (mergedFd, prevInl && fdInl)
        else
          definedFns := definedFns.insert fd.name (fd, fdInl)
  let mut seenStructs : Std.HashMap String StructDecl := {}
  let mut seenTypedefs : Std.HashMap String C0Type := {}
  let mut seenEnums : Std.HashMap String Int := {}
  let mut seenTables : Std.HashMap String ConstTableDecl := {}
  let mut seenConstStructs : Std.HashMap String ConstStructDecl := {}
  let mut seenExterns : Std.HashMap String FnSig := {}
  let mut seenDefs : Std.HashSet String := {}
  let mut seenAsserts : List (Expr × String) := []
  let mut typeDecls : Array Decl := #[]
  let mut externDecls : Array Decl := #[]
  let mut bodyDecls : Array Decl := #[]
  for tu in tus do
    for d in tu.decls do
      match d with
      | .structDef sd =>
        if let some prev := seenStructs.get? sd.name then
          if prev != sd then
            throw s!"conflicting struct/class definition for '{sd.name}' across translation units"
        else
          seenStructs := seenStructs.insert sd.name sd
          typeDecls := typeDecls.push (.structDef sd)
      | .typedef nm ty =>
        if let some prev := seenTypedefs.get? nm then
          if prev != ty then
            throw s!"conflicting typedef '{nm}' across translation units"
        else
          seenTypedefs := seenTypedefs.insert nm ty
          typeDecls := typeDecls.push (.typedef nm ty)
      | .enumConsts items =>
        let mut fresh : Array (String × Int) := #[]
        for (k, v) in items do
          if let some prev := seenEnums.get? k then
            if prev != v then
              throw s!"conflicting enumerator '{k}' ({prev} vs {v}) across translation units"
          else
            seenEnums := seenEnums.insert k v
            fresh := fresh.push (k, v)
        if !fresh.isEmpty then
          typeDecls := typeDecls.push (.enumConsts fresh.toList)
      | .constTable td =>
        if let some prev := seenTables.get? td.name then
          if prev != td then
            throw s!"conflicting const table '{td.name}' across translation units"
        else
          seenTables := seenTables.insert td.name td
          typeDecls := typeDecls.push (.constTable td)
      | .constStruct cs =>
        if let some prev := seenConstStructs.get? cs.name then
          if prev != cs then
            throw s!"conflicting const struct '{cs.name}' across translation units"
        else
          seenConstStructs := seenConstStructs.insert cs.name cs
          typeDecls := typeDecls.push (.constStruct cs)
      | .fnDecl sig =>
        if let some (fd, _) := definedFns.get? sig.name then
          if !fnSigMatchesDef sig fd then
            throw s!"prototype for '{sig.name}' does not match definition across translation units"
        else if let some prev := seenExterns.get? sig.name then
          if !fnSigCompat prev sig then
            throw s!"conflicting extern prototype for '{sig.name}' across translation units"
        else
          seenExterns := seenExterns.insert sig.name sig
          externDecls := externDecls.push (.fnDecl sig)
      | .fnDef fd =>
        if !seenDefs.contains fd.name then
          seenDefs := seenDefs.insert fd.name
          let mergedFd := (definedFns.get? fd.name).map (·.1) |>.getD fd
          bodyDecls := bodyDecls.push (.fnDef mergedFd)
      | .staticAssert c msg =>
        if !seenAsserts.any (fun (c0, m0) => c0 == c && m0 == msg) then
          seenAsserts := seenAsserts ++ [(c, msg)]
          bodyDecls := bodyDecls.push (.staticAssert c msg)
      | .pragma p =>
        bodyDecls := bodyDecls.push (.pragma p)
  let mut seenCallTables : Std.HashMap String CallTableDecl := {}
  let mut mergedCallTables : Array CallTableDecl := #[]
  for tu in tus do
    for ct in tu.callTables do
      if let some prev := seenCallTables.get? ct.name then
        if prev != ct then
          throw s!"conflicting call_table '{ct.name}' across translation units"
      else
        seenCallTables := seenCallTables.insert ct.name ct
        mergedCallTables := mergedCallTables.push ct
  pure {
    decls := typeDecls.toList ++ externDecls.toList ++
      topoSortBodyDecls seenCallTables bodyDecls.toList
    callTables := mergedCallTables.toList
  }

/-! ## Cross-TU Out-of-Line Method/Ctor/Dtor Spill-and-Call Wrappers -/

private def ensureNamedWrapParams (ps : List ParamDecl) : List ParamDecl × List CppExpr :=
  let named := ps.zipIdx.map fun (p, i) =>
    { p with name := some s!"__cpp0_extwrap_p{i}" }
  let args := named.map fun p => CppExpr.var (p.name.getD "__cpp0_extwrap_p")
  (named, args)

private def sroaKeyToFieldExpr (base : CppExpr) (key : String) : CppExpr :=
  (key.splitOn "__f_").foldl (fun acc f => .field acc f) base

private def sroaKeyToFieldLVal (base : CppLVal) (key : String) : CppLVal :=
  (key.splitOn "__f_").foldl (fun acc f => .dot acc f) base

private def mkSroaPackStmts (clsCanon : String) (flat : List (String × QualType)) :
    List CppStmt :=
  let clsTy := QualType.plain (.structTag [clsCanon] false)
  let initDecls := [CppStmt.decl clsTy "__cpp0_extwrap_sp" .zeroInit]
  let copies := flat.map fun (sf, _) =>
    CppStmt.assign (sroaKeyToFieldLVal (.var "__cpp0_extwrap_sp") sf) none
      (.var s!"c0_this__f_{sf}")
  initDecls ++ copies

private def mkSroaUnpackExprs (flat : List (String × QualType)) : List CppExpr :=
  flat.map fun (sf, _) => sroaKeyToFieldExpr (.var "__cpp0_extwrap_sp") sf

/-- Build a `static inline` spill-and-call wrapper for a cross-TU `.ctorVal`. -/
public def mkExtCtorValWrap (fnName clsCanon memFn : String) (flatParams : List ParamDecl) : FnDecl
    :=
  let clsTy := QualType.plain (.structTag [clsCanon] false)
  let (ps, args) := ensureNamedWrapParams flatParams
  let body : List CppStmt := [
    .decl clsTy "__cpp0_extwrap_sp" .zeroInit,
    .callStmt [] [memFn] true (.unary .addrOf (.var "__cpp0_extwrap_sp") :: args),
    .retStmt [.var "__cpp0_extwrap_sp"]
  ]
  { name := fnName, isStatic := true, isInline := true, retTy := clsTy, params := ps,
    body := some body }

/-- Build a `static inline` spill-and-call wrapper for a cross-TU `.ctorSroa`. -/
public def mkExtCtorSroaWrap (fnName clsCanon memFn : String) (flat : List (String × QualType))
    (flatParams : List ParamDecl) : FnDecl :=
  let clsTy := QualType.plain (.structTag [clsCanon] false)
  let (ps, args) := ensureNamedWrapParams flatParams
  let retTy := match flat with
    | [(_, t0)] => t0
    | _ => QualType.plain (.tuple (flat.map (·.2)))
  let body : List CppStmt := [
    .decl clsTy "__cpp0_extwrap_sp" .zeroInit,
    .callStmt [] [memFn] true (.unary .addrOf (.var "__cpp0_extwrap_sp") :: args),
    .retStmt (mkSroaUnpackExprs flat)
  ]
  { name := fnName, isStatic := true, isInline := true, retTy, params := ps, body := some body }

/-- Build a `static inline` spill-and-call wrapper for a cross-TU `.dtorVal`. -/
public def mkExtDtorValWrap (fnName clsCanon memFn : String) : FnDecl :=
  let clsTy := QualType.plain (.structTag [clsCanon] false)
  let thisP : ParamDecl := { ty := clsTy, name := some "c0_this" }
  let body : List CppStmt := [
    .decl clsTy "__cpp0_extwrap_sp" (.expr (.var "c0_this")),
    .callStmt [] [memFn] true [.unary .addrOf (.var "__cpp0_extwrap_sp")],
    .retStmt []
  ]
  { name := fnName, isStatic := true, isInline := true, retTy := QualType.plain .void,
    params := [thisP], body := some body }

/-- Build a `static inline` spill-and-call wrapper for a cross-TU `.dtorSroa`. -/
public def mkExtDtorSroaWrap (fnName clsCanon memFn : String)
    (flat : List (String × QualType)) : FnDecl :=
  let thisPs := flat.map fun (sf, t) =>
    { ty := t, name := some s!"c0_this__f_{sf}" : ParamDecl }
  let body : List CppStmt :=
    mkSroaPackStmts clsCanon flat ++ [
      .callStmt [] [memFn] true [.unary .addrOf (.var "__cpp0_extwrap_sp")],
      .retStmt []
    ]
  { name := fnName, isStatic := true, isInline := true, retTy := QualType.plain .void,
    params := thisPs, body := some body }

/-- Build a `static inline` spill-and-call wrapper for a cross-TU `.methodVal`. -/
public def mkExtMethodValWrap (fnName clsCanon memFn : String) (flatParams : List ParamDecl)
    (retElems : List QualType) (retTy : QualType) : FnDecl :=
  let clsTy := QualType.plain (.structTag [clsCanon] false)
  let thisP : ParamDecl := { ty := clsTy, name := some "c0_this" }
  let (ps, args) := ensureNamedWrapParams flatParams
  let callArgs := CppExpr.unary .addrOf (.var "__cpp0_extwrap_sp") :: args
  let body : List CppStmt :=
    match retElems with
    | [] => [
        .decl clsTy "__cpp0_extwrap_sp" (.expr (.var "c0_this")),
        .callStmt [] [memFn] true callArgs,
        .retStmt [.var "__cpp0_extwrap_sp"]
      ]
    | [rt0] => [
        .decl clsTy "__cpp0_extwrap_sp" (.expr (.var "c0_this")),
        .decl rt0 "__cpp0_extwrap_r0" (.expr (.call [memFn] true callArgs)),
        .retStmt [.var "__cpp0_extwrap_sp", .var "__cpp0_extwrap_r0"]
      ]
    | rts =>
      let tgts := rts.zipIdx.map fun (t, i) => CppCallTarget.decl t s!"__cpp0_extwrap_r{i}"
      let rvs := rts.zipIdx.map fun (_, i) => CppExpr.var s!"__cpp0_extwrap_r{i}"
      [
        .decl clsTy "__cpp0_extwrap_sp" (.expr (.var "c0_this")),
        .callStmt tgts [memFn] true callArgs,
        .retStmt (.var "__cpp0_extwrap_sp" :: rvs)
      ]
  { name := fnName, isStatic := true, isInline := true, retTy, params := thisP :: ps,
    body := some body }

/-- Build a `static inline` spill-and-call wrapper for a cross-TU `.methodCVal`. -/
public def mkExtMethodCValWrap (fnName clsCanon memFn : String) (flatParams : List ParamDecl)
    (flatRet : QualType) : FnDecl :=
  let clsTy : QualType := { ty := .structTag [clsCanon] false, isConst := true }
  let clsValTy := QualType.plain (.structTag [clsCanon] false)
  let thisP : ParamDecl := { ty := clsTy, name := some "c0_this" }
  let (ps, args) := ensureNamedWrapParams flatParams
  let callArgs := CppExpr.unary .addrOf (.var "__cpp0_extwrap_sp") :: args
  let body : List CppStmt :=
    match flatRet.ty with
    | .void => [
        .decl clsValTy "__cpp0_extwrap_sp" (.expr (.var "c0_this")),
        .callStmt [] [memFn] true callArgs,
        .retStmt []
      ]
    | .tuple rts =>
      let tgts := rts.zipIdx.map fun (t, i) => CppCallTarget.decl t s!"__cpp0_extwrap_r{i}"
      let rvs := rts.zipIdx.map fun (_, i) => CppExpr.var s!"__cpp0_extwrap_r{i}"
      [
        .decl clsValTy "__cpp0_extwrap_sp" (.expr (.var "c0_this")),
        .callStmt tgts [memFn] true callArgs,
        .retStmt rvs
      ]
    | _ => [
        .decl clsValTy "__cpp0_extwrap_sp" (.expr (.var "c0_this")),
        .retStmt [.call [memFn] true callArgs]
      ]
  { name := fnName, isStatic := true, isInline := true, retTy := flatRet, params := thisP :: ps,
    body := some body }

/-- Build a `static inline` spill-and-call wrapper for a cross-TU `.methodSroa`. -/
public def mkExtMethodSroaWrap (fnName clsCanon memFn : String) (flat : List (String × QualType))
    (flatParams : List ParamDecl) (isConst : Bool) (retElems : List QualType)
    (retTy : QualType) : FnDecl :=
  let thisPs := flat.map fun (sf, t) =>
    { ty := { t with isConst := isConst || t.isConst }
      name := some s!"c0_this__f_{sf}" : ParamDecl }
  let (ps, args) := ensureNamedWrapParams flatParams
  let callArgs := CppExpr.unary .addrOf (.var "__cpp0_extwrap_sp") :: args
  let pack := mkSroaPackStmts clsCanon flat
  let body : List CppStmt :=
    if isConst then
      match retTy.ty with
      | .void =>
        pack ++ [.callStmt [] [memFn] true callArgs, .retStmt []]
      | .tuple rts =>
        let tgts := rts.zipIdx.map fun (t, i) => CppCallTarget.decl t s!"__cpp0_extwrap_r{i}"
        let rvs := rts.zipIdx.map fun (_, i) => CppExpr.var s!"__cpp0_extwrap_r{i}"
        pack ++ [.callStmt tgts [memFn] true callArgs, .retStmt rvs]
      | _ =>
        pack ++ [.retStmt [.call [memFn] true callArgs]]
    else match retElems with
      | [] =>
        pack ++ [.callStmt [] [memFn] true callArgs, .retStmt (mkSroaUnpackExprs flat)]
      | [rt0] =>
        pack ++ [
          .decl rt0 "__cpp0_extwrap_r0" (.expr (.call [memFn] true callArgs)),
          .retStmt (mkSroaUnpackExprs flat ++ [.var "__cpp0_extwrap_r0"])
        ]
      | rts =>
        let tgts := rts.zipIdx.map fun (t, i) => CppCallTarget.decl t s!"__cpp0_extwrap_r{i}"
        let rvs := rts.zipIdx.map fun (_, i) => CppExpr.var s!"__cpp0_extwrap_r{i}"
        pack ++ [
          .callStmt tgts [memFn] true callArgs,
          .retStmt (mkSroaUnpackExprs flat ++ rvs)
        ]
  { name := fnName, isStatic := true, isInline := true, retTy, params := thisPs ++ ps,
    body := some body }

private def extDtorPlaceholderStmt : CppStmt :=
  .exprStmt (.stdCall "__cpp_ext_dtor_placeholder" [] [])

/-- In multi-TU mode, temporarily shield bodyless out-of-line destructors so
`Obj.Hierarchy.buildClassHierarchies` does not reject cross-TU destructors declared in headers. -/
public def shieldExternDtorsForHierarchy (unit : CppUnit) : CppUnit :=
  let oolSet : Std.HashSet String := unit.decls.foldl (fun acc d =>
    match d with
    | .outOfLineDtor [cls] _ => acc.insert cls
    | _ => acc) {}
  let decls' := unit.decls.map fun d =>
    match d with
    | .classDecl cd =>
      if cd.isForwardDecl || oolSet.contains cd.name then d
      else match cd.dtor with
        | some dt =>
          if dt.body.isNone && !dt.isDefaulted && !dt.isPureVirtual then
            .classDecl { cd with dtor := some { dt with body := some [extDtorPlaceholderStmt] } }
          else d
        | none => d
    | _ => d
  { decls := decls' }

/-- Restore `body := none` on cross-TU destructors shielded by `shieldExternDtorsForHierarchy`. -/
public def unshieldExternDtorsAfterHierarchy (unit : CppUnit) : CppUnit :=
  let decls' := unit.decls.map fun d =>
    match d with
    | .classDecl cd =>
      match cd.dtor with
      | some dt =>
        if dt.body == some [extDtorPlaceholderStmt] then
          .classDecl { cd with dtor := some { dt with body := none } }
        else d
      | none => d
    | _ => d
  { decls := decls' }

end LeanQbe.T.Frontend.C0.Cpp
