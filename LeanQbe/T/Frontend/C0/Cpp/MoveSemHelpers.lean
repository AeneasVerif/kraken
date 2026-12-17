/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import LeanQbe.T.Frontend.C0.Cpp.ConstRef
public import LeanQbe.T.Frontend.C0.Cpp.ClassRaiiLower
public import LeanQbe.T.Frontend.C0.Cpp.OverloadStd
public import Std.Data.HashMap.Basic
public import Std.Data.HashSet.Basic

/-!
# Shared Move-Semantics Data Structures, Hygiene & Loop Helpers (`MoveSemHelpers`)

Shared helper definitions factored out of `MoveSem.lean`:
* Move constructor / move assignment signature predicates and `MoveTable` metadata.
* `MoveState` / `MoveEnv` dataflow lattice, shadowing-safe scope restoration, and label/goto
  helpers used by `pruneMovedDtors`.
* Complete AST shielding (`shieldSelfCmp` / `shieldAssignOpStmt`) for `this == &other`,
  `this != &other`, and `return *this;` in user `operator=(T &&)`.
* Hygienic move-body inliner (`inlineMoveBodyStmts`): alpha-renames all body-local declarations
  and labels, rewrites bare `this` / `*this`, handles `.callExpr` & `.structBindDecl`, redirects
  early `return;` / `return *this;` to a fresh outer exit label, and wraps in `.block`.
* Per-iteration hoisted loop-condition builders for `while`, `do-while`, and `for`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## 1. Signature Classification & `MoveTable` Metadata -/

/-- True iff `params` has move-constructor signature `C(C &&)` (non-const rvalue ref to `cls`). -/
def isMoveCtorSig (sym : SymbolTable) (clsCanon : String) (params : List ParamDecl) : Bool :=
  match params with
  | [p] =>
    match p.ty.ty with
    | .rvalRef inner => !inner.isConst && classNameOfQualType? sym inner == some clsCanon
    | _ => false
  | _ => false

/-- True iff `p` is a copy-assignment parameter `const C &`, `C &`, or `C`. -/
def isCopyAssignParam (sym : SymbolTable) (clsCanon : String) (p : ParamDecl) : Bool :=
  !p.ty.isRValRef && classNameOfQualType? sym p.ty.stripRef == some clsCanon

/-- True iff `p` is a move-assignment parameter `C &&` (non-const rvalue ref to `cls`). -/
def isMoveAssignParam (sym : SymbolTable) (clsCanon : String) (p : ParamDecl) : Bool :=
  match p.ty.ty with
  | .rvalRef inner => !inner.isConst && classNameOfQualType? sym inner == some clsCanon
  | _ => false

/-- True iff `ci` has an explicitly (or implicitly) deleted move constructor. -/
def hasDeletedMoveCtor (sym : SymbolTable) (clsCanon : String) (ci : ClassInfo) : Bool :=
  ci.ctors.any fun c => c.isDeleted && isMoveCtorSig sym clsCanon c.params

/-- Unwrap nested fixed/unsized array dimensions to reach the leaf element `QualType`. -/
partial def unwrapArrayElem (qt : QualType) : QualType :=
  match qt.ty with
  | .array elem _ => unwrapArrayElem elem
  | _ => qt

/-- Stored move constructor and move assignment implementation for a move-enabled class. -/
structure ClassMoveSpec : Type where
  clsCanon : String
  moveCtorMangled : Option String := none
  moveCtorDecl : Option CtorDecl := none
  moveAssignDecl : Option AssignOpDecl := none
  isDefaultMoveCtor : Bool := true
  isDefaultMoveAssign : Bool := true
  deriving Inhabited

/-- Per-TU table of move-enabled classes, deleted move ops, and typechecked field defaults. -/
structure MoveTable : Type where
  specs : Std.HashMap String ClassMoveSpec := {}
  deletedMoveCtor : Std.HashSet String := {}
  deletedMoveAssign : Std.HashSet String := {}
  fieldDefaults : Std.HashMap String (List (String × CppExpr)) := {}
  deriving Inhabited

/-! ## 2. Ownership Lattice, Shadowing Restoration & CFG Label Helpers -/

/-- Abstract ownership state of a local variable along control-flow paths. -/
inductive MoveState : Type
  | live
  | moved
  | maybeMoved
  deriving BEq, Repr, Inhabited

/-- Lattice join of `MoveState` at control-flow merge points. -/
def MoveState.join : MoveState → MoveState → MoveState
  | .live, .live => .live
  | .moved, .moved => .moved
  | _, _ => .maybeMoved

abbrev MoveEnv := Std.HashMap String MoveState

def mergeMoveEnvs (a b : MoveEnv) : MoveEnv := Id.run do
  let mut out : MoveEnv := a
  for (k, vb) in b.toList do
    match out.get? k with
    | some va => out := out.insert k (va.join vb)
    | none => out := out.insert k vb
  return out

def restoreShadowedEnv (cur : MoveEnv) (shadowedSnap : MoveEnv) : MoveEnv := Id.run do
  let mut out := cur
  for (k, vOuter) in shadowedSnap.toList do
    out := out.insert k vOuter
  return out

def restrictMoveEnv (dom : MoveEnv) (cur : MoveEnv) (shadowedSnap : MoveEnv := {}) :
    MoveEnv := Id.run do
  let mut out : MoveEnv := {}
  for (k, v0) in dom.toList do
    match shadowedSnap.get? k with
    | some vOuter => out := out.insert k vOuter
    | none => out := out.insert k (cur.getD k v0)
  return out

def moveEnvEq (a b : MoveEnv) : Bool :=
  a.size == b.size && a.toList.all fun (k, v) => b.get? k == some v

def labelEnvMapEq (a b : Std.HashMap String MoveEnv) : Bool :=
  a.size == b.size && a.toList.all fun (k, va) =>
    match b.get? k with
    | some vb => moveEnvEq va vb
    | none => false

def pushGotoLabelEnv (m : Std.HashMap String (List MoveEnv)) (lbl : String)
    (env : MoveEnv) : Std.HashMap String (List MoveEnv) :=
  m.insert lbl (env :: m.getD lbl [])

def restoreShadowedGotoMap (prev : Std.HashMap String (List MoveEnv))
    (after : Std.HashMap String (List MoveEnv)) (innerLabels : Std.HashSet String)
    (shadowedSnap : MoveEnv) : Std.HashMap String (List MoveEnv) := Id.run do
  if shadowedSnap.isEmpty then return after
  let mut out := after
  for (lbl, envs) in after.toList do
    if !innerLabels.contains lbl then
      let prevLen := (prev.getD lbl []).length
      if envs.length > prevLen then
        let added := envs.take (envs.length - prevLen)
        let old := envs.drop (envs.length - prevLen)
        let added' := added.map fun e => restoreShadowedEnv e shadowedSnap
        out := out.insert lbl (added' ++ old)
  return out

def collapseGotoLabelEnvs (prev : Std.HashMap String MoveEnv)
    (gotos : Std.HashMap String (List MoveEnv)) : Std.HashMap String MoveEnv := Id.run do
  let mut out := prev
  for (lbl, envs) in gotos.toList do
    match envs with
    | [] => pure ()
    | h :: tl =>
      let merged := tl.foldl mergeMoveEnvs h
      let next := match out.get? lbl with
        | some old => mergeMoveEnvs old merged
        | none => merged
      out := out.insert lbl next
  return out

partial def stmtHasAnyLabelCpp : CppStmt → Bool
  | .labelStmt _ _ => true
  | .block ss => ss.any stmtHasAnyLabelCpp
  | .ifStmt _ t e? => stmtHasAnyLabelCpp t || (e?.any stmtHasAnyLabelCpp)
  | .whileStmt _ b | .doWhileStmt b _ => stmtHasAnyLabelCpp b
  | .forStmt i? _ st? b =>
    (i?.any stmtHasAnyLabelCpp) || (st?.any stmtHasAnyLabelCpp) || stmtHasAnyLabelCpp b
  | .switchStmt _ arms => arms.any fun a => a.body.any stmtHasAnyLabelCpp
  | _ => false

partial def stmtHasAnyGotoInMove : CppStmt → Bool
  | .gotoStmt _ => true
  | .block ss => ss.any stmtHasAnyGotoInMove
  | .ifStmt _ t e? => stmtHasAnyGotoInMove t || (e?.any stmtHasAnyGotoInMove)
  | .whileStmt _ b | .doWhileStmt b _ => stmtHasAnyGotoInMove b
  | .forStmt i? _ st? b =>
    (i?.any stmtHasAnyGotoInMove) || (st?.any stmtHasAnyGotoInMove) || stmtHasAnyGotoInMove b
  | .switchStmt _ arms => arms.any fun a => a.body.any stmtHasAnyGotoInMove
  | .labelStmt _ inner => stmtHasAnyGotoInMove inner
  | _ => false

partial def countLabelsInMoveStmt : CppStmt → Nat
  | .labelStmt _ inner => 1 + countLabelsInMoveStmt inner
  | .block ss => ss.foldl (fun n s => n + countLabelsInMoveStmt s) 0
  | .ifStmt _ t e? =>
    countLabelsInMoveStmt t + (e?.map countLabelsInMoveStmt |>.getD 0)
  | .whileStmt _ b | .doWhileStmt b _ => countLabelsInMoveStmt b
  | .forStmt i? _ st? b =>
    (i?.map countLabelsInMoveStmt |>.getD 0) +
    (st?.map countLabelsInMoveStmt |>.getD 0) + countLabelsInMoveStmt b
  | .switchStmt _ arms =>
    arms.foldl (fun n a => n + a.body.foldl (fun m s => m + countLabelsInMoveStmt s) 0) 0
  | _ => 0

partial def collectLabelsInMoveStmt (acc : Std.HashSet String) : CppStmt → Std.HashSet String
  | .labelStmt l inner => collectLabelsInMoveStmt (acc.insert l) inner
  | .block ss => ss.foldl collectLabelsInMoveStmt acc
  | .ifStmt _ t e? =>
    let a1 := collectLabelsInMoveStmt acc t
    match e? with | some el => collectLabelsInMoveStmt a1 el | none => a1
  | .whileStmt _ b | .doWhileStmt b _ => collectLabelsInMoveStmt acc b
  | .forStmt i? _ st? b =>
    let a1 := match i? with | some i => collectLabelsInMoveStmt acc i | none => acc
    let a2 := match st? with | some st => collectLabelsInMoveStmt a1 st | none => a1
    collectLabelsInMoveStmt a2 b
  | .switchStmt _ arms =>
    arms.foldl (fun a arm => arm.body.foldl collectLabelsInMoveStmt a) acc
  | _ => acc

partial def stmtHasEmptyRet : CppStmt → Bool
  | .retStmt [] => true
  | .block ss => ss.any stmtHasEmptyRet
  | .ifStmt _ t e? => stmtHasEmptyRet t || (e?.any stmtHasEmptyRet)
  | .whileStmt _ b | .doWhileStmt b _ => stmtHasEmptyRet b
  | .forStmt i? _ st? b =>
    (i?.any stmtHasEmptyRet) || (st?.any stmtHasEmptyRet) || stmtHasEmptyRet b
  | .switchStmt _ arms => arms.any fun a => a.body.any stmtHasEmptyRet
  | .labelStmt _ inner => stmtHasEmptyRet inner
  | _ => false

def stripTrailingEmptyRet (stmts : List CppStmt) : List CppStmt :=
  match stmts.reverse with
  | .retStmt [] :: rest => rest.reverse
  | _ => stmts

/-! ## 3. Complete Self-Comparison & `return *this;` Shielding for `operator=(T &&)` -/

mutual
  partial def shieldSelfCmpExpr (pNm : String) (e : CppExpr) : CppExpr :=
    let go := shieldSelfCmpExpr pNm
    match e with
    | .binary .ne .thisExpr (.unary .addrOf (.var v)) =>
      if v == pNm then .stdCall "__cpp_self_ne" [] []
      else .binary .ne .thisExpr (.unary .addrOf (.var v))
    | .binary .ne (.unary .addrOf (.var v)) .thisExpr =>
      if v == pNm then .stdCall "__cpp_self_ne" [] []
      else .binary .ne (.unary .addrOf (.var v)) .thisExpr
    | .binary .eq .thisExpr (.unary .addrOf (.var v)) =>
      if v == pNm then .unary .lognot (.stdCall "__cpp_self_ne" [] [])
      else .binary .eq .thisExpr (.unary .addrOf (.var v))
    | .binary .eq (.unary .addrOf (.var v)) .thisExpr =>
      if v == pNm then .unary .lognot (.stdCall "__cpp_self_ne" [] [])
      else .binary .eq (.unary .addrOf (.var v)) .thisExpr
    | .cast t s => .cast t (go s)
    | .staticCast t s => .staticCast t (go s)
    | .reinterpretCast t s => .reinterpretCast t (go s)
    | .sizeofExpr s => .sizeofExpr (go s)
    | .unary op s => .unary op (go s)
    | .binary op l r => .binary op (go l) (go r)
    | .ternary c t f => .ternary (go c) (go t) (go f)
    | .field b f => .field (go b) f
    | .arrow p f => .arrow (go p) f
    | .index a i => .index (go a) (go i)
    | .call fn isG as => .call fn isG (as.map go)
    | .callExpr c as => .callExpr (go c) (as.map go)
    | .methodCall o m as => .methodCall (go o) m (as.map go)
    | .arrowMethodCall p m as => .arrowMethodCall (go p) m (as.map go)
    | .ctorCall t as => .ctorCall t (as.map go)
    | .stdMove s => .stdMove (go s)
    | .stdCall fn ts as => .stdCall fn ts (as.map go)
    | .optSome t? v => .optSome t? (go v)
    | .expOk o? e? v? => .expOk o? e? (v?.map go)
    | .expErr o? e? v => .expErr o? e? (go v)
    | .spanMake t? p n => .spanMake t? (go p) (go n)
    | .tupleLit es => .tupleLit (es.map go)
    | other => other

  partial def shieldSelfCmpLVal (pNm : String) (lv : CppLVal) : CppLVal :=
    let ge := shieldSelfCmpExpr pNm
    let gl := shieldSelfCmpLVal pNm
    match lv with
    | .var nm => .var nm
    | .deref p => .deref (ge p)
    | .arrow p f => .arrow (ge p) f
    | .index a i => .index (ge a) (ge i)
    | .dot b f => .dot (gl b) f
    | .exprDot b f => .exprDot (ge b) f

  partial def shieldAssignOpStmt (pNm : String) (s : CppStmt) : CppStmt :=
    let ge := shieldSelfCmpExpr pNm
    let gl := shieldSelfCmpLVal pNm
    let gs := shieldAssignOpStmt pNm
    match s with
    | .block ss => .block (ss.map gs)
    | .decl ty nm (.expr e) => .decl ty nm (.expr (ge e))
    | .decl ty nm (.ctorArgs as) => .decl ty nm (.ctorArgs (as.map ge))
    | .autoDecl ty nm e => .autoDecl ty nm (ge e)
    | .structBindDecl isC isR vars e => .structBindDecl isC isR vars (ge e)
    | .ctorDecl ty nm as => .ctorDecl ty nm (as.map ge)
    | .assign lv op? rhs => .assign (gl lv) op? (ge rhs)
    | .incDec lv isInc => .incDec (gl lv) isInc
    | .exprStmt e => .exprStmt (ge e)
    | .callStmt tgts fn isG args =>
      let tgts' := tgts.map fun
        | .lval lv => CppCallTarget.lval (gl lv)
        | other => other
      .callStmt tgts' fn isG (args.map ge)
    | .ifStmt c t e? => .ifStmt (ge c) (gs t) (e?.map gs)
    | .whileStmt c b => .whileStmt (ge c) (gs b)
    | .doWhileStmt b c => .doWhileStmt (gs b) (ge c)
    | .forStmt i? c? st? b => .forStmt (i?.map gs) (c?.map ge) (st?.map gs) (gs b)
    | .switchStmt sc arms =>
      .switchStmt (ge sc)
        (arms.map fun a => { a with vals := a.vals.map ge, body := a.body.map gs })
    | .retStmt [.unary .deref .thisExpr] => .retStmt []
    | .retStmt vs => .retStmt (vs.map ge)
    | .labelStmt l inner => .labelStmt l (gs inner)
    | .assumeStmt c => .assumeStmt (ge c)
    | .checkStmt c ln => .checkStmt (ge c) ln
    | .assertStmt c ln => .assertStmt (ge c) ln
    | other => other
end

/-! ## 4. Lowering Monad, Markers, Field Helpers & Type Inference -/

/-- Internal marker statements preserved across `ClassRaii.insertRaiiDtors` (and automatically
alpha-renamed by `ClassRaii.renameExpr` on shadowed RAII locals!). -/
def mkMarkDead (varNm : String) : CppStmt :=
  .exprStmt (.stdCall "__cpp_mv_dead" [] [.var varNm])

def mkMarkLive (varNm : String) : CppStmt :=
  .exprStmt (.stdCall "__cpp_mv_live" [] [.var varNm])

/-- Peel arbitrary nested `.stdMove` wrappers to reach the underlying operand expression. -/
partial def peelStdMove : CppExpr → CppExpr
  | .stdMove sub => peelStdMove sub
  | e => e

/-- True iff `e` is a compile-time constant false condition (`false` or `0`). -/
def isConstFalseCpp : CppExpr → Bool
  | .boolLit false => true
  | .intLit 0 _ _ => true
  | _ => false

structure MoveLowerState where
  sym : SymbolTable
  mt : MoveTable
  enclosingClass? : Option String := none
  thisIsConst : Bool := false
  retTy : QualType := QualType.plain .void
  freshId : Nat := 0
  localTys : Std.HashMap String QualType := {}
  addrTakenLocals : Std.HashSet String := {}
  preStmts : List CppStmt := []
  liveXferTemps : List (String × String) := []

abbrev MoveLowerM := StateT MoveLowerState (Except String)

def registerMoveLocal (nm : String) (ty : QualType) : MoveLowerM Unit :=
  modify fun st => { st with localTys := st.localTys.insert nm ty }

def freshMoveTmp (pfx : String) : MoveLowerM String := do
  let st ← get
  set { st with freshId := st.freshId + 1 }
  pure s!"__cpp_mv_{pfx}_{st.freshId}"

def emitMovePre (s : CppStmt) : MoveLowerM Unit :=
  modify fun st => { st with preStmts := st.preStmts ++ [s] }

def recordLiveXferTemp (tmpNm : String) (dtorMangled : String) : MoveLowerM Unit :=
  modify fun st => { st with liveXferTemps := st.liveXferTemps ++ [(tmpNm, dtorMangled)] }

def withIsolatedMovePre {α : Type} (act : MoveLowerM α) :
    MoveLowerM (List CppStmt × List (String × String) × α) := do
  let st0 ← get
  set { st0 with preStmts := [], liveXferTemps := [] }
  let res ← act
  let st1 ← get
  set { st1 with preStmts := st0.preStmts, liveXferTemps := st0.liveXferTemps }
  pure (st1.preStmts, st1.liveXferTemps, res)

def emitLiveTempCleanups (temps : List (String × String)) : List CppStmt :=
  temps.reverse.flatMap fun (tmp, dm) =>
    [.exprStmt (.methodCall (.var tmp) dm []), mkMarkDead tmp]

private def peelBaseProjVar? : CppExpr → Option String
  | .var nm => some nm
  | .field inner "__base" => peelBaseProjVar? inner
  | _ => none

/-- Filter out ONLY a transfer temp directly lifetime-extended by `const T & r = tmp;`
(including transparent `.__base` upcasts, or all temps on `return`), so non-const `T &` decls
and subexpression temps still destroy at full-expression exit. -/
def filterNonExtendedTemps (s : CppStmt) (ss : List CppStmt)
    (temps : List (String × String)) : List (String × String) :=
  if s matches .retStmt _ then []
  else match ss with
    | [.decl ty _ (.expr initE)] =>
      match ty.ty, peelBaseProjVar? initE with
      | .ref inner, some tmpNm => if inner.isConst then temps.filter (·.1 != tmpNm) else temps
      | _, _ => temps
    | _ => temps

partial def stripRValRefType (qt : QualType) : QualType :=
  match qt.ty with
  | .rvalRef inner => { stripRValRefType inner with isConst := false }
  | .ptr inner => { qt with ty := .ptr (stripRValRefType inner) }
  | .ref inner => { qt with ty := .ref (stripRValRefType inner) }
  | .tuple ts => { qt with ty := .tuple (ts.map stripRValRefType) }
  | .fnPtr ret ps => { qt with ty := .fnPtr (stripRValRefType ret) (ps.map stripRValRefType) }
  | _ => qt

partial def moveLValToExpr : CppLVal → CppExpr
  | .var nm => .var nm
  | .deref p => .unary .deref p
  | .arrow p f => .arrow p f
  | .index a i => .index a i
  | .dot b f => .field (moveLValToExpr b) f
  | .exprDot b f => .field b f

/-- True iff `e` is a `span<T>` element lvalue (`__cpp_span_idx` / `__cpp_span_at`). -/
def isSpanElemExpr : CppExpr → Bool
  | .stdCall "__cpp_span_idx" _ _ | .stdCall "__cpp_span_at" _ _ => true
  | _ => false

/-- Return the element `QualType` (preserving `const`) if `e` is a `span<T>` element lvalue. -/
def spanElemQual? : CppExpr → Option QualType
  | .stdCall "__cpp_span_idx" [elem] _ | .stdCall "__cpp_span_at" [elem] _ => some elem
  | _ => none

/-- Split nested `.field` projections into `(rootExpr, [f1, f2, ...])`. -/
partial def splitCppFieldChain (e : CppExpr) : CppExpr × List String :=
  let rec go (cur : CppExpr) (acc : List String) : CppExpr × List String :=
    match cur with
    | .field b f => go b (f :: acc)
    | _ => (cur, acc)
  go e []

partial def exprToMoveLVal? : CppExpr → Option CppLVal
  | .var nm => some (.var nm)
  | .unary .deref p => some (.deref p)
  | .arrow p f => some (.arrow p f)
  | .index a i => some (.index a i)
  | .field b f => (exprToMoveLVal? b).map fun blv => .dot blv f
  | _ => none

/-- Look up `(retTy, paramTys)` for a `cpp0::function_ref` call sentinel
`__cpp0_fnref_call__:<cls>`. -/
def lookupFnRefCallSig? (sym : SymbolTable) (fn : String) :
    Option (QualType × List QualType) :=
  if fn.startsWith fnRefCallSentinelPfx then
    let cls := (fn.drop fnRefCallSentinelPfx.length).toString
    (lookupFnRefSig? sym (QualType.plain (.structTag [cls] false))).map fun (_, rt, pts) =>
      (rt, pts)
  else none

/-- Extract the callable class name from a
`__cpp0_fnref_bind_temp__:<cls>:<callable>:<op>` sentinel. -/
def parseFnRefBindTempCls? (fn : String) : Option String :=
  if fn.startsWith fnRefBindTempPfx then
    match ((fn.drop fnRefBindTempPfx.length).toString).splitOn ":" with
    | [_, callableCls, _] => some callableCls
    | _ => none
  else none

/-- Strip `.rvalRef` while preserving `inner.isConst` so `inferMoveExprTy` never drops `const`. -/
partial def stripRValRefKeepConst (qt : QualType) : QualType :=
  match qt.ty with
  | .rvalRef inner =>
    let r := stripRValRefKeepConst inner
    { r with isConst := qt.isConst || inner.isConst || r.isConst }
  | .ref inner =>
    let r := stripRValRefKeepConst inner
    { r with isConst := inner.isConst || r.isConst }
  | _ => qt

/-- Resolve class type for synthesized `*__sroa` / `*__val` constructor helpers before falling back
to `sym.fnByMangled` (whose `__sroa` entry stores flattened `.tuple` `retTy`). -/
private def ctorHelperClassTy? (sym : SymbolTable) (fn : String) : Option QualType :=
  let stem? : Option String :=
    if fn.endsWith "__sroa" then some (fn.dropEnd 6).toString
    else if fn.endsWith "__val" then some (fn.dropEnd 5).toString
    else none
  stem?.bind fun stem =>
    match findCtorByMangled sym stem with
    | some (cls, _) => some (QualType.plain (.structTag [cls] false))
    | none =>
      if stem.endsWith "__ctor" then
        let cls := (stem.dropEnd 6).toString
        if sym.classes.contains cls then some (QualType.plain (.structTag [cls] false)) else none
      else none

mutual
  partial def inferMoveExprTyIn (sym : SymbolTable) (enclosingClass? : Option String)
      (thisIsConst : Bool) (localTys : Std.HashMap String QualType) : CppExpr → Option QualType
    | .var nm =>
      match localTys.get? nm with
      | some qt => some (stripRValRefKeepConst qt)
      | none =>
        (sym.constTables.get? nm).map fun (elemTy, n) =>
          QualType.plain (.array { elemTy with isConst := true } (some n))
    | .thisExpr =>
      enclosingClass?.map fun cls =>
        QualType.plain (.ptr { ty := .structTag [cls] false, isConst := thisIsConst })
    | .cast t _ | .staticCast t _ | .reinterpretCast t _ | .ctorCall t _ =>
      some (stripRValRefKeepConst t)
    | .unary .deref p =>
      (inferMoveExprTyIn sym enclosingClass? thisIsConst localTys p).bind fun pt =>
        match pt.stripRef.ty with
        | .ptr elem => some (stripRValRefKeepConst elem)
        | .fnPtr ret ps => some (QualType.plain (.fnPtr ret ps))
        | _ => none
    | .unary .pos sub =>
      inferMoveExprTyIn sym enclosingClass? thisIsConst localTys sub
    | .unary .addrOf sub =>
      (inferMoveExprTyIn sym enclosingClass? thisIsConst localTys sub).map fun et =>
        QualType.plain (.ptr et.stripRef)
    | .binary .add a b =>
      match inferMoveExprTyIn sym enclosingClass? thisIsConst localTys a,
            inferMoveExprTyIn sym enclosingClass? thisIsConst localTys b with
      | some ta, _ =>
        if ta.stripRef.isPtr then some ta.stripRef
        else inferMoveExprTyIn sym enclosingClass? thisIsConst localTys b
      | none, some tb => if tb.stripRef.isPtr then some tb.stripRef else none
      | _, _ => none
    | .binary .sub a _ =>
      (inferMoveExprTyIn sym enclosingClass? thisIsConst localTys a).bind fun ta =>
        if ta.stripRef.isPtr then some ta.stripRef else none
    | .ternary _ t f =>
      match inferMoveExprTyIn sym enclosingClass? thisIsConst localTys t,
            inferMoveExprTyIn sym enclosingClass? thisIsConst localTys f with
      | some tt, some tf => some { tt with isConst := tt.isConst || tf.isConst }
      | some tt, none => some tt
      | none, some tf => some tf
      | none, none => none
    | .index a _ =>
      (inferMoveExprTyIn sym enclosingClass? thisIsConst localTys a).bind fun aty =>
        match aty.stripRef.ty with
        | .ptr elem | .span elem => some (stripRValRefKeepConst elem)
        | .array elem _ =>
          let e := stripRValRefKeepConst elem
          some { e with isConst := aty.stripRef.isConst || e.isConst }
        | _ => none
    | .arrow p fld =>
      (inferMoveExprTyIn sym enclosingClass? thisIsConst localTys p).bind fun pt =>
        match pt.stripRef.ty with
        | .ptr inner =>
          match inner.ty with
          | .anonAggregate _ flds =>
            (flds.find? (·.name == some fld)).map fun fi =>
              let f := stripRValRefKeepConst fi.ty
              { f with isConst := (if fi.isMutable then false else inner.isConst) || f.isConst }
          | _ =>
            (classNameOfQualType? sym inner).bind fun cls =>
              (sym.classes.get? cls).bind fun ci =>
                (ci.fields.find? (·.name == fld)).map fun fi =>
                  let f := stripRValRefKeepConst fi.ty
                  { f with isConst := (if fi.isMutable then false else inner.isConst) || f.isConst }
        | _ => none
    | .field b fld =>
      (inferMoveExprTyIn sym enclosingClass? thisIsConst localTys b).bind fun bt =>
        match bt.stripRef.ty with
        | .anonAggregate _ flds =>
          (flds.find? (·.name == some fld)).map fun fi =>
            let f := stripRValRefKeepConst fi.ty
            { f with isConst := (if fi.isMutable then false else bt.stripRef.isConst) || f.isConst }
        | _ =>
          (classNameOfQualType? sym bt.stripRef).bind fun cls =>
            (sym.classes.get? cls).bind fun ci =>
              (ci.fields.find? (·.name == fld)).map fun fi =>
                let f := stripRValRefKeepConst fi.ty
                { f with isConst := (if fi.isMutable then false else bt.stripRef.isConst) ||
                    f.isConst }
    | .call [fn] _ args =>
      if fn.startsWith fnRefSentinelPfx then
        let rest := (fn.drop fnRefSentinelPfx.length).toString
        match rest.splitOn ":" with
        | [_, tgt] =>
          match sym.fnByMangled.get? tgt with
          | some fi => some (QualType.plain (.fnPtr fi.retTy (fi.params.map (·.ty))))
          | none => (findMethodByMangled sym tgt).map fun (_, mi) =>
              QualType.plain (.fnPtr mi.retTy (mi.params.map (·.ty)))
        | _ => none
      else if fn.startsWith fnCallSentinelPfx then
        args.head?.bind fun callee =>
          (inferMoveExprTyIn sym enclosingClass? thisIsConst localTys callee).bind fun ct =>
            match ct.stripRef.ty with
            | .fnPtr retTy _ => some (stripRValRefKeepConst retTy)
            | _ => none
      else if let some (retTy, _) := lookupFnRefCallSig? sym fn then
        some (stripRValRefKeepConst retTy)
      else if let some ctorTy := ctorHelperClassTy? sym fn then
        some ctorTy
      else
        (sym.fnByMangled.get? fn).map fun fi => stripRValRefKeepConst fi.retTy
    | .methodCall _ m _ | .arrowMethodCall _ m _ =>
      let realM := (parseVirtDispatchTag? m).map (·.2) |>.getD m
      (findMethodByMangled sym realM).map fun (_, mi) => stripRValRefKeepConst mi.retTy
    | .stdCall "__cpp_span_data" [elem] _ =>
      some (QualType.plain (.ptr (stripRValRefKeepConst elem)))
    | .stdCall "__cpp_span_idx" [elem] _ | .stdCall "__cpp_span_at" [elem] _ =>
      some (stripRValRefKeepConst elem)
    | .stdCall "__cpp_std_copy" [qt] _ =>
      some { stripRValRefKeepConst qt with isConst := false }
    | .stdCall "__cpp_opt_val" [elem] _ | .stdCall "__cpp_opt_unchk" [elem] _
    | .stdCall "__cpp_opt_take" [elem] _ | .stdCall "__cpp_opt_take_chk" [elem] _
    | .stdCall "__cpp_opt_valor" [elem] _ =>
      some { stripRValRefKeepConst elem with isConst := false }
    | .stdCall "__cpp_exp_val" [okTy, _] _ | .stdCall "__cpp_exp_unchk" [okTy, _] _
    | .stdCall "__cpp_exp_take" [okTy, _] _ | .stdCall "__cpp_exp_take_chk" [okTy, _] _
    | .stdCall "__cpp_exp_valor" [okTy, _] _ =>
      some { stripRValRefKeepConst okTy with isConst := false }
    | .optSome (some elem) _ | .optNone (some elem) =>
      some (QualType.plain (.optional (stripRValRefKeepConst elem)))
    | .expOk (some okTy) (some errTy) _ | .expErr (some okTy) (some errTy) _ =>
      some (QualType.plain (.expected (stripRValRefKeepConst okTy) (stripRValRefKeepConst errTy)))
    | .stdMove sub => inferMoveExprTyIn sym enclosingClass? thisIsConst localTys sub
    | _ => none

  partial def inferMoveLValTyIn (sym : SymbolTable) (enclosingClass? : Option String)
      (thisIsConst : Bool) (localTys : Std.HashMap String QualType) : CppLVal → Option QualType
    | .var nm => (localTys.get? nm).map stripRValRefKeepConst
    | .deref p =>
      (inferMoveExprTyIn sym enclosingClass? thisIsConst localTys p).bind fun pt =>
        match pt.stripRef.ty with
        | .ptr elem => some (stripRValRefKeepConst elem)
        | _ => none
    | .arrow p fld =>
      (inferMoveExprTyIn sym enclosingClass? thisIsConst localTys p).bind fun pt =>
        match pt.stripRef.ty with
        | .ptr inner =>
          (classNameOfQualType? sym inner).bind fun cls =>
            (sym.classes.get? cls).bind fun ci =>
              (ci.fields.find? (·.name == fld)).map fun fi =>
                let f := stripRValRefKeepConst fi.ty
                { f with isConst := inner.isConst || f.isConst }
        | _ => none
    | .index a _ =>
      (inferMoveExprTyIn sym enclosingClass? thisIsConst localTys a).bind fun aty =>
        match aty.stripRef.ty with
        | .ptr elem | .span elem => some (stripRValRefKeepConst elem)
        | .array elem _ =>
          let e := stripRValRefKeepConst elem
          some { e with isConst := aty.stripRef.isConst || e.isConst }
        | _ => none
    | .dot b fld =>
      (inferMoveLValTyIn sym enclosingClass? thisIsConst localTys b).bind fun bt =>
        (classNameOfQualType? sym bt.stripRef).bind fun cls =>
          (sym.classes.get? cls).bind fun ci =>
            (ci.fields.find? (·.name == fld)).map fun fi =>
              let f := stripRValRefKeepConst fi.ty
              { f with isConst := bt.stripRef.isConst || f.isConst }
    | .exprDot b fld =>
      (inferMoveExprTyIn sym enclosingClass? thisIsConst localTys b).bind fun bt =>
        (classNameOfQualType? sym bt.stripRef).bind fun cls =>
          (sym.classes.get? cls).bind fun ci =>
            (ci.fields.find? (·.name == fld)).map fun fi =>
              let f := stripRValRefKeepConst fi.ty
              { f with isConst := bt.stripRef.isConst || f.isConst }
end

def inferMoveExprTy (st : MoveLowerState) (e : CppExpr) : Option QualType :=
  inferMoveExprTyIn st.sym st.enclosingClass? st.thisIsConst st.localTys e

def inferMoveLValTy (st : MoveLowerState) (lv : CppLVal) : Option QualType :=
  inferMoveLValTyIn st.sym st.enclosingClass? st.thisIsConst st.localTys lv

/-- If `e` is a direct, indirect, or method call returning an lvalue reference `T &` / `const T &`,
return that reference `QualType` (preserving inner `const`). -/
def exprRetRefTyIn? (sym : SymbolTable) (enclosingClass? : Option String)
    (thisIsConst : Bool) (localTys : Std.HashMap String QualType) : CppExpr → Option QualType
  | .call [fn] _ args =>
    if fn.startsWith fnCallSentinelPfx then
      args.head?.bind fun callee =>
        (inferMoveExprTyIn sym enclosingClass? thisIsConst localTys callee).bind fun ct =>
          match ct.stripRef.ty with
          | .fnPtr retTy _ => if retTy.isRef then some retTy else none
          | _ => none
    else if let some (retTy, _) := lookupFnRefCallSig? sym fn then
      if retTy.isRef then some retTy else none
    else
      (sym.fnByMangled.get? fn).bind fun fi => if fi.retTy.isRef then some fi.retTy else none
  | .methodCall _ m _ | .arrowMethodCall _ m _ =>
    let realM := (parseVirtDispatchTag? m).map (·.2) |>.getD m
    (findMethodByMangled sym realM).bind fun (_, mi) =>
      if mi.retTy.isRef then some mi.retTy else none
  | _ => none

def exprRetRefTy? (st : MoveLowerState) (e : CppExpr) : Option QualType :=
  exprRetRefTyIn? st.sym st.enclosingClass? st.thisIsConst st.localTys e

/-- Convert an lvalue expression into a `CppLVal`, allowing `.exprDot b f` ONLY when `b` is
an lvalue (ref-returning call or `span<T>` element), never on a prvalue temporary base. -/
partial def exprToMoveLValIn? (sym : SymbolTable) (enclosingClass? : Option String)
    (thisIsConst : Bool) (localTys : Std.HashMap String QualType) : CppExpr → Option CppLVal
  | .var nm => some (.var nm)
  | .unary .deref p => some (.deref p)
  | .arrow p f => some (.arrow p f)
  | .index a i => some (.index a i)
  | .field b f =>
    match exprToMoveLValIn? sym enclosingClass? thisIsConst localTys b with
    | some blv => some (.dot blv f)
    | none =>
      if (exprRetRefTyIn? sym enclosingClass? thisIsConst localTys b).isSome || isSpanElemExpr b
      then some (.exprDot b f)
      else none
  | _ => none

/-- True iff `e` denotes a syntactic lvalue (variable, lvalue member, deref, subscript, `span<T>`
element, or call/method returning an lvalue reference `T &` / `const T &`). -/
partial def isSyntacticLValIn (sym : SymbolTable) (enclosingClass? : Option String)
    (thisIsConst : Bool) (localTys : Std.HashMap String QualType) (e : CppExpr) : Bool :=
  match e with
  | .var _ | .arrow _ _ | .index _ _ | .unary .deref _ => true
  | .field b _ => isSyntacticLValIn sym enclosingClass? thisIsConst localTys b
  | .stdCall "__cpp_span_idx" _ _ | .stdCall "__cpp_span_at" _ _ => true
  | _ => (exprRetRefTyIn? sym enclosingClass? thisIsConst localTys e).isSome

partial def isMoveLValMemBacked (st : MoveLowerState) : CppLVal → Bool
  | .var nm =>
    match st.localTys.get? nm with
    | some ty =>
      if ty.isAnyRef then true
      else match classNameOfQualType? st.sym ty with
        | some cls =>
          st.addrTakenLocals.contains nm ||
          (st.sym.classes.get? cls).any fun ci => ci.kind == .memOnly
        | none => (ty.ty matches .array _ _)
    | none => false
  | .deref _ | .index _ _ => true
  | .arrow .thisExpr _ =>
    match st.enclosingClass?.bind st.sym.classes.get? with
    | some ci => ci.kind == .memOnly
    | none => true
  | .arrow _ _ => true
  | .dot b _ => isMoveLValMemBacked st b
  | .exprDot b _ => (exprRetRefTy? st b).isSome || isSpanElemExpr b

/-- If `fn` is a synthesized `__val` or `__sroa` helper for a class move constructor, return that
class's canonical name. -/
def isMoveCtorHelper? (sym : SymbolTable) (fn : String) : Option String :=
  if fn.endsWith "__val" then
    let stem := (fn.dropEnd 5).toString
    (findCtorByMangled sym stem).bind fun (cls, cinfo) =>
      if isMoveCtorSig sym cls cinfo.params then some cls else none
  else if fn.endsWith "__sroa" then
    let stem := (fn.dropEnd 6).toString
    (findCtorByMangled sym stem).bind fun (cls, cinfo) =>
      if isMoveCtorSig sym cls cinfo.params then some cls else none
  else none

/-- Resolve the parameter list for a `.call [fn] _ args` expression (returns `(skipFirst, params)`
where `skipFirst = true` for `__mem` ctor calls and `fnCallSentinelPfx` indirect calls). -/
def lookupCallTargetParams (sym : SymbolTable) (enclosingClass? : Option String)
    (thisIsConst : Bool) (localTys : Std.HashMap String QualType) (fn : String)
    (args : List CppExpr) : Option (Bool × List ParamDecl) :=
  if fn.startsWith fnCallSentinelPfx then
    args.head?.bind fun callee =>
      (inferMoveExprTyIn sym enclosingClass? thisIsConst localTys callee).bind fun ct =>
        match ct.stripRef.ty with
        | .fnPtr _ paramTys => some (true, paramTys.map fun pt => { ty := pt })
        | _ => none
  else if let some (_, paramTys) := lookupFnRefCallSig? sym fn then
    some (true, paramTys.map fun pt => { ty := pt })
  else if let some callableCls := parseFnRefBindTempCls? fn then
    some (false, [{ ty := QualType.plain (.structTag [callableCls] false) }])
  else if let some fi := sym.fnByMangled.get? fn then
    some (false, fi.params)
  else if let some (_, ciCtor) := findCtorByMangled sym fn then
    some (false, ciCtor.params)
  else if fn.endsWith "__val" then
    let stem := (fn.dropEnd 5).toString
    (findCtorByMangled sym stem).map fun (_, ciCtor) => (false, ciCtor.params)
  else if fn.endsWith "__mem" then
    let stem := (fn.dropEnd 5).toString
    (findCtorByMangled sym stem).map fun (_, ciCtor) => (true, ciCtor.params)
  else if fn.endsWith "__sroa" then
    let stem := (fn.dropEnd 6).toString
    (findCtorByMangled sym stem).map fun (_, ciCtor) => (false, ciCtor.params)
  else none

/-- Determine per-argument consume flags (`true` for by-value and `T &&` params; `false` for
lvalue references `const T &` / `T &`). -/
def callArgConsumeFlags (sym : SymbolTable) (enclosingClass? : Option String)
    (thisIsConst : Bool) (localTys : Std.HashMap String QualType) (fn : String)
    (args : List CppExpr) : List Bool :=
  match lookupCallTargetParams sym enclosingClass? thisIsConst localTys fn args with
  | some (skipFirst, params) =>
    let pFlags := params.map fun p => !p.ty.isRef
    let full := if skipFirst then false :: pFlags else pFlags
    (List.range args.length).map fun i => full[i]?.getD false
  | none => List.replicate args.length false

def methodArgConsumeFlags (sym : SymbolTable) (meth : String) (nArgs : Nat) : List Bool :=
  let realM := (parseVirtDispatchTag? meth).map (·.2) |>.getD meth
  match findMethodByMangled sym realM with
  | some (_, mi) =>
    (List.range nArgs).map fun i =>
      match mi.params[i]? with
      | some p => !p.ty.isRef
      | none => false
  | none => List.replicate nArgs false

/-! ## 4b. Move Safety Rules, Sequencing Conflict Detection (`P0-3`), & AST Scans -/

def isMoveSensitiveClass (sym : SymbolTable) (cls : String) : Bool :=
  match sym.classes.get? cls with
  | some ci => ci.isMoveSensitive
  | none => false

def checkMoveDtorAccessible (ctx : CheckCtx) (clsCanon : String) : Except String Unit := do
  if let some ci := ctx.sym.classes.get? clsCanon then
    for anc in clsCanon :: ci.ancestors do
      if let some ancCi := ctx.sym.classes.get? anc then
        if let some [dInfo] := ancCi.methods.get? "~dtor" then
          checkMemberAccess ctx.sym ctx.enclosingClass anc dInfo.access s!"destructor '~{anc}'"

def checkCastMoveSafety (sym : SymbolTable) (enclosingClass? : Option String)
    (thisIsConst : Bool) (localTys : Std.HashMap String QualType)
    (tgt : QualType) (sub : CppExpr) : Except String Unit := do
  if tgt.isAnyRef then
    throw s!"cannot cast to reference type '{ppQualType tgt}' (use std::move(...) instead)"
  if let some cls := classNameOfQualType? sym tgt then
    if isMoveSensitiveClass sym cls then
      throw (s!"cannot cast to move-only/RAII class '{cls}' " ++
        "(use constructor syntax or std::move(...))")
  if tgt.ty != .void then
    if let some sTy := inferMoveExprTyIn sym enclosingClass? thisIsConst localTys sub then
      if let some sCls := classNameOfQualType? sym sTy then
        if isMoveSensitiveClass sym sCls then
          throw s!"cannot cast move-only/RAII class '{sCls}' to '{ppQualType tgt}'"

def checkTernaryMoveSafety (sym : SymbolTable) (enclosingClass? : Option String)
    (thisIsConst : Bool) (localTys : Std.HashMap String QualType)
    (thn els : CppExpr) : Except String Unit := do
  for br in [thn, els] do
    if let some bTy := inferMoveExprTyIn sym enclosingClass? thisIsConst localTys br then
      if stdTyIsMoveOnlyRaii sym bTy then
        throw ("ternary '?:' on move-only optional/expected is unsupported " ++
          "(use an if/else statement)")
      if let some cls := classNameOfQualType? sym bTy then
        let copyReg := (sym.classes.get? cls).any fun ci =>
          (ci.kind matches .regHandle _) && ci.needsDtor && ci.hasCopyCtor
        if !copyReg && isMoveSensitiveClass sym cls then
          throw (s!"ternary '?:' on move-only/RAII class '{cls}' is unsupported " ++
            "(use an if/else statement)")

def checkClassCanMoveConstruct (sym : SymbolTable) (qt : QualType)
    (ctxDesc : String) : Except String Unit := do
  if let some cls := classNameOfQualType? sym qt.stripRef then
    if let some ci := sym.classes.get? cls then
      if hasDeletedMoveCtor sym cls ci || ((ci.isMoveOnly || ci.needsDtor) && !ci.hasMoveCtor) then
        throw (s!"{ctxDesc}: cannot move class '{cls}' " ++
          "(move constructor is deleted or unavailable)")

mutual
  partial def checkQualTypeMoveRules (sym : SymbolTable) (desc : String) (qt : QualType) :
      Except String Unit := do
    match qt.ty with
    | .fnPtr ret ps =>
      checkFnSigMoveRules sym s!"function pointer in {desc}" ret
        (ps.map fun t => { ty := t }) false
    | .ptr e | .ref e | .rvalRef e | .array e _ | .optional e | .span e
    | .uniquePtr e | .boringArray e | .inplaceVector e _ =>
      checkQualTypeMoveRules sym desc e
    | .expected ok er =>
      checkQualTypeMoveRules sym desc ok
      checkQualTypeMoveRules sym desc er
    | .tuple ts =>
      for t in ts do checkQualTypeMoveRules sym desc t
    | .anonAggregate _ fs =>
      for f in fs do checkQualTypeMoveRules sym desc f.ty
    | _ => pure ()

  partial def checkFnSigMoveRules (sym : SymbolTable) (fnDesc : String)
      (retTy : QualType) (params : List ParamDecl := []) (allowMemOnlyRValParam : Bool := false) :
      Except String Unit := do
    checkQualTypeMoveRules sym s!"return type of '{fnDesc}'" retTy
    for p in params do
      checkQualTypeMoveRules sym s!"parameter of '{fnDesc}'" p.ty
    if retTy.isRValRef then
      checkClassCanMoveConstruct sym retTy s!"return type '{ppQualType retTy}' of '{fnDesc}'"
      let inner := retTy.stripRef
      if let some cls := classNameOfQualType? sym inner then
        if let some ci := sym.classes.get? cls then
          if ci.kind == .memOnly then
            throw s!"function '{fnDesc}' cannot return non-SROA class '{cls}' as rvalue reference"
          if inner.isConst && isMoveSensitiveClass sym cls then
            throw s!"function '{fnDesc}' cannot return 'const {cls} &&' for move-only/RAII class"
    for p in params do
      if p.ty.isRValRef then
        let inner := p.ty.stripRef
        if let some cls := classNameOfQualType? sym inner then
          if inner.isConst && isMoveSensitiveClass sym cls then
            throw (s!"parameter of '{fnDesc}' cannot have type 'const {cls} &&' " ++
              "for move-only/RAII class")
          if !allowMemOnlyRValParam then
            if (sym.classes.get? cls).any (fun ci => ci.kind == .memOnly) then
              throw (s!"parameter of '{fnDesc}' cannot pass non-SROA class '{cls}' " ++
                "as rvalue reference")
    if let .tuple ts := retTy.ty then
      for t in ts do
        if t.isRValRef then
          throw (s!"function '{fnDesc}' multi-return tuple cannot contain rvalue reference " ++
            s!"'{ppQualType t}'")
        if !t.isAnyRef then
          if let some cls := classNameOfQualType? sym t then
            if let some ci := sym.classes.get? cls then
              if isMoveSensitiveClass sym cls || ci.kind == .memOnly then
                throw (s!"function '{fnDesc}' multi-return tuple cannot return move-only/RAII " ++
                  s!"class '{cls}' by value (return a struct or use output parameters)")
end

/-- Validate move/rvalue-reference signature and type rules on a local variable declaration. -/
def checkLocalVarMoveRules (sym : SymbolTable) (nm : String) (ty : QualType) :
    Except String Unit := do
  checkQualTypeMoveRules sym s!"variable '{nm}'" ty
  if ty.isRValRef then
    checkClassCanMoveConstruct sym ty s!"rvalue-reference variable '{nm}'"
    let inner := ty.stripRef
    if let some cls := classNameOfQualType? sym inner then
      if inner.isConst && isMoveSensitiveClass sym cls then
        throw s!"variable '{nm}' cannot have type 'const {cls} &&' for move-only/RAII class"

/-- Validate move/rvalue-reference signature and type rules across all declarations in `unit`. -/
def checkUnitSigMoveRules (sym : SymbolTable) (unit : CppUnit) : Except String Unit := do
  for d in unit.decls do
    match d with
    | .fnDecl fd =>
      checkFnSigMoveRules sym fd.name fd.retTy fd.params false
    | .classDecl cd =>
      if !cd.isForwardDecl then
        for f in cd.fields do
          checkQualTypeMoveRules sym s!"field '{cd.name}::{f.name}'" f.ty
        for m in cd.methods do
          checkFnSigMoveRules sym s!"{cd.name}::{m.name}" m.retTy m.params false
        for c in cd.ctors do
          if !c.isDeleted then
            checkFnSigMoveRules sym s!"{cd.name}::{cd.name}" (QualType.plain .void) c.params
              (isMoveCtorSig sym cd.name c.params)
    | _ => pure ()

/-- Synchronize `__cpp0_fnref__:<sigKey>:<tgt>` and `__cpp0_fncall__:<sigKey>` sentinel names
after `stripRValRefType` strips `.rvalRef` from function-pointer types. -/
def rewriteFnPtrSentinelAfterStrip (sym : SymbolTable) (enclosingClass? : Option String)
    (thisIsConst : Bool) (localTys : Std.HashMap String QualType)
    (fn : String) (args : List CppExpr) : String :=
  if fn.startsWith fnRefSentinelPfx then
    let rest := (fn.drop fnRefSentinelPfx.length).toString
    match rest.splitOn ":" with
    | [_, tgt] =>
      let sig? : Option (QualType × List QualType) :=
        match sym.fnByMangled.get? tgt with
        | some fi => some (fi.retTy, fi.params.map (·.ty))
        | none => (findMethodByMangled sym tgt).map fun (_, mi) =>
            (mi.retTy, mi.params.map (·.ty))
      match sig? with
      | some (rt, ps) =>
        let newKey := fnPtrSigKey (stripRValRefType rt) (ps.map stripRValRefType)
        s!"{fnRefSentinelPfx}{newKey}:{tgt}"
      | none => fn
    | _ => fn
  else if fn.startsWith fnCallSentinelPfx then
    match args.head? with
    | some callee =>
      match inferMoveExprTyIn sym enclosingClass? thisIsConst localTys callee with
      | some ct =>
        match ct.stripRef.ty with
        | .fnPtr rt ps =>
          let newKey := fnPtrSigKey (stripRValRefType rt) (ps.map stripRValRefType)
          s!"{fnCallSentinelPfx}{newKey}"
        | _ => fn
      | none => fn
    | none => fn
  else fn

/-- Rewrite `__cpp0_fnref__:` sentinels in standalone initializer expressions (`fieldDefaults`,
`constTable` initializers) after `stripRValRefType`. -/
partial def rewriteFnRefSentinelsInExpr (sym : SymbolTable) (e : CppExpr) : CppExpr :=
  let go := rewriteFnRefSentinelsInExpr sym
  match e with
  | .call [fn] isG args =>
    let fn' := rewriteFnPtrSentinelAfterStrip sym none false {} fn args
    .call [fn'] isG (args.map go)
  | .call fn isG as => .call fn isG (as.map go)
  | .callExpr c as => .callExpr (go c) (as.map go)
  | .methodCall o m as => .methodCall (go o) m (as.map go)
  | .arrowMethodCall p m as => .arrowMethodCall (go p) m (as.map go)
  | .ctorCall t as => .ctorCall (stripRValRefType t) (as.map go)
  | .stdCall fn ts as => .stdCall fn (ts.map stripRValRefType) (as.map go)
  | .cast t s => .cast (stripRValRefType t) (go s)
  | .staticCast t s => .staticCast (stripRValRefType t) (go s)
  | .reinterpretCast t s => .reinterpretCast (stripRValRefType t) (go s)
  | .unary op s => .unary op (go s)
  | .binary op l r => .binary op (go l) (go r)
  | .ternary c t f => .ternary (go c) (go t) (go f)
  | .field b f => .field (go b) f
  | .arrow p f => .arrow (go p) f
  | .index a i => .index (go a) (go i)
  | .optSome t? v => .optSome (t?.map stripRValRefType) (go v)
  | .expOk o? e? v? => .expOk (o?.map stripRValRefType) (e?.map stripRValRefType) (v?.map go)
  | .expErr o? e? v => .expErr (o?.map stripRValRefType) (e?.map stripRValRefType) (go v)
  | .spanMake t? p n => .spanMake (t?.map stripRValRefType) (go p) (go n)
  | .tupleLit es => .tupleLit (es.map go)
  | other => other

def checkCallByValMoveOnly (sym : SymbolTable) (enclosingClass? : Option String)
    (thisIsConst : Bool) (localTys : Std.HashMap String QualType)
    (params : List ParamDecl) (args : List CppExpr) : Except String Unit := do
  for (p, a) in params.zip args do
    if !p.ty.isAnyRef then
      if stdTyIsMoveOnlyRaii sym p.ty &&
          isSyntacticLValIn sym enclosingClass? thisIsConst localTys a then
        throw (s!"cannot copy lvalue argument into move-only parameter of type " ++
          s!"'{ppQualType p.ty}' (use std::move(...))")
      if let some cls := classNameOfQualType? sym p.ty then
        if let some ci := sym.classes.get? cls then
          let isLv := isSyntacticLValIn sym enclosingClass? thisIsConst localTys a
          let isCopyableReg := (ci.kind matches .regHandle _) && ci.needsDtor && ci.hasCopyCtor
          if ci.isMoveOnly && !isCopyableReg && isLv then
            throw (s!"cannot copy lvalue argument into move-only parameter of type " ++
              s!"'{ppQualType p.ty}' (copy constructor is deleted; use std::move(...))")
          if !isCopyableReg && (hasDeletedMoveCtor sym cls ci ||
             ((ci.isMoveOnly || ci.needsDtor) && !ci.hasMoveCtor)) then
            if a matches .stdMove _ then
              throw (s!"cannot move class '{cls}' into parameter of type " ++
                s!"'{ppQualType p.ty}' (move constructor is deleted or unavailable)")
    else if p.ty.isRValRef then
      checkClassCanMoveConstruct sym p.ty s!"rvalue-reference parameter '{ppQualType p.ty}'"

partial def collectReadVarsInExpr (e : CppExpr) : Std.HashSet String :=
  match e with
  | .intLit _ _ _ | .floatLit _ | .boolLit _ | .nullptr
  | .qualVar _ _ | .sizeofTy _ | .sizeofExpr _ | .alignofTy _ | .offsetof _ _ => {}
  | .var nm => ({} : Std.HashSet String).insert nm
  | .thisExpr => ({} : Std.HashSet String).insert "__this__"
  | .cast _ s | .staticCast _ s | .reinterpretCast _ s | .unary _ s | .field s _ | .arrow s _
  | .stdMove s | .optSome _ s | .expErr _ _ s => collectReadVarsInExpr s
  | .expOk _ _ (some s) => collectReadVarsInExpr s
  | .expOk _ _ none | .optNone _ => {}
  | .binary _ l r | .index l r | .spanMake _ l r =>
    let a := collectReadVarsInExpr l
    (collectReadVarsInExpr r).fold (·.insert ·) a
  | .ternary c t f =>
    let a := collectReadVarsInExpr c
    let b := (collectReadVarsInExpr t).fold (·.insert ·) a
    (collectReadVarsInExpr f).fold (·.insert ·) b
  | .call _ _ as | .stdCall _ _ as | .ctorCall _ as | .tupleLit as =>
    as.foldl (fun acc x => (collectReadVarsInExpr x).fold (·.insert ·) acc) {}
  | .callExpr c as | .methodCall c _ as | .arrowMethodCall c _ as =>
    let a := collectReadVarsInExpr c
    as.foldl (fun acc x => (collectReadVarsInExpr x).fold (·.insert ·) acc) a
  | _ => {}

/-- Check if `expr` has any `.stdMove`, move-ctor call, or reference to a variable in `watch`. -/
partial def exprNeedsCtorInitLowering (sym : SymbolTable)
    (watchVars : Std.HashSet String) (e : CppExpr) : Bool :=
  match e with
  | .stdMove _ => true
  | .var nm => watchVars.contains nm
  | .call [fn] _ args =>
    let isMoveC :=
      (isMoveCtorHelper? sym fn).isSome ||
      (findCtorByMangled sym fn).any fun (cls, cinfo) => isMoveCtorSig sym cls cinfo.params
    isMoveC || args.any (exprNeedsCtorInitLowering sym watchVars)
  | .call _ _ as | .ctorCall _ as | .stdCall _ _ as | .tupleLit as =>
    as.any (exprNeedsCtorInitLowering sym watchVars)
  | .callExpr c as | .methodCall c _ as | .arrowMethodCall c _ as =>
    exprNeedsCtorInitLowering sym watchVars c || as.any (exprNeedsCtorInitLowering sym watchVars)
  | .cast _ s | .staticCast _ s | .reinterpretCast _ s | .sizeofExpr s
  | .unary _ s | .field s _ | .arrow s _ | .optSome _ s | .expErr _ _ s =>
    exprNeedsCtorInitLowering sym watchVars s
  | .expOk _ _ (some s) => exprNeedsCtorInitLowering sym watchVars s
  | .binary _ l r | .index l r | .spanMake _ l r =>
    exprNeedsCtorInitLowering sym watchVars l || exprNeedsCtorInitLowering sym watchVars r
  | .ternary c t f =>
    exprNeedsCtorInitLowering sym watchVars c || exprNeedsCtorInitLowering sym watchVars t ||
    exprNeedsCtorInitLowering sym watchVars f
  | _ => false

private def qualReturnsRaiiObj (sym : SymbolTable) (qt : QualType) : Bool :=
  !qt.isAnyRef &&
  (stdTyNeedsRaiiDtor sym qt ||
    (classNameOfQualType? sym qt).any fun c => (sym.classes.get? c).any (·.needsDtor))

/-- Check whether `e` contains any RAII temporary expression (returning a `needsDtor` class or
RAII `optional`/`expected`) that requires Pass-4 temp materialization inside a ctor init-list. -/
partial def exprHasRaiiTemp (sym : SymbolTable) (e : CppExpr) : Bool :=
  match e with
  | .call [fn] _ args =>
    let retIsRaii := (sym.fnByMangled.get? fn).any fun fi => qualReturnsRaiiObj sym fi.retTy
    let ctorIsRaii :=
      let stem :=
        if fn.endsWith "__val" then (fn.dropEnd 5).toString
        else if fn.endsWith "__sroa" then (fn.dropEnd 6).toString
        else fn
      match findCtorByMangled sym stem with
      | some (cls, _) => (sym.classes.get? cls).any (·.needsDtor)
      | none =>
        if stem.endsWith "__copy_ctor" then
          (sym.classes.get? (stem.dropEnd 11).toString).any (·.needsDtor)
        else false
    retIsRaii || ctorIsRaii || args.any (exprHasRaiiTemp sym)
  | .methodCall o meth as | .arrowMethodCall o meth as =>
    let retIsRaii :=
      (sym.fnByMangled.get? meth).any (fun fi => qualReturnsRaiiObj sym fi.retTy) ||
      (findMethodByMangled sym meth).any fun (_, mi) => qualReturnsRaiiObj sym mi.retTy
    retIsRaii || exprHasRaiiTemp sym o || as.any (exprHasRaiiTemp sym)
  | .optSome (some el) v =>
    stdTyNeedsRaiiDtor sym (QualType.plain (.optional el)) || exprHasRaiiTemp sym v
  | .expOk (some okT) (some errT) v? =>
    stdTyNeedsRaiiDtor sym (QualType.plain (.expected okT errT)) || v?.any (exprHasRaiiTemp sym)
  | .stdCall fn ts as =>
    let isTake := fn == "__cpp_opt_take" || fn == "__cpp_opt_take_chk" ||
      fn == "__cpp_exp_take" || fn == "__cpp_exp_take_chk" ||
      fn == "__cpp_opt_valor" || fn == "__cpp_exp_valor" || fn == "__cpp_std_copy"
    (isTake && ts.head?.any (qualReturnsRaiiObj sym)) || as.any (exprHasRaiiTemp sym)
  | .call _ _ as | .ctorCall _ as | .tupleLit as => as.any (exprHasRaiiTemp sym)
  | .callExpr c as => exprHasRaiiTemp sym c || as.any (exprHasRaiiTemp sym)
  | .cast _ s | .staticCast _ s | .reinterpretCast _ s | .unary _ s
  | .field s _ | .arrow s _ | .stdMove s | .optSome none s | .expErr _ _ s =>
    exprHasRaiiTemp sym s
  | .expOk _ _ (some s) => exprHasRaiiTemp sym s
  | .binary _ l r | .index l r | .spanMake _ l r =>
    exprHasRaiiTemp sym l || exprHasRaiiTemp sym r
  | .ternary c t f =>
    exprHasRaiiTemp sym c || exprHasRaiiTemp sym t || exprHasRaiiTemp sym f
  | _ => false

/-- Check whether a constructor member-initializer expression needs declaration-order hoisting into
the constructor body (for `std::move`, owned RAII params, move-ctors, or nested RAII temps). -/
def ctorInitNeedsLowering (sym : SymbolTable) (watchVars : Std.HashSet String)
    (e : CppExpr) : Bool :=
  if exprNeedsCtorInitLowering sym watchVars e then true
  else match e with
    | .call [fn] _ args =>
      if (findCtorByMangled sym fn).isSome then args.any (exprHasRaiiTemp sym)
      else exprHasRaiiTemp sym e
    | _ => exprHasRaiiTemp sym e

/-- Check if `e` invokes any method on `this` (`this->m()` or `(*this).m()`) or `other`. -/
partial def exprHasMethodOnThisOrParam (pNm : String) : CppExpr → Bool
  | .arrowMethodCall .thisExpr _ _ | .methodCall (.unary .deref .thisExpr) _ _ => true
  | .methodCall (.var nm) _ _ => nm == pNm
  | .methodCall o _ as | .arrowMethodCall o _ as | .callExpr o as =>
    exprHasMethodOnThisOrParam pNm o || as.any (exprHasMethodOnThisOrParam pNm)
  | .cast _ e | .staticCast _ e | .reinterpretCast _ e | .sizeofExpr e
  | .unary _ e | .field e _ | .arrow e _ | .stdMove e | .optSome _ e | .expErr _ _ e =>
    exprHasMethodOnThisOrParam pNm e
  | .expOk _ _ (some e) => exprHasMethodOnThisOrParam pNm e
  | .binary _ l r | .index l r | .spanMake _ l r =>
    exprHasMethodOnThisOrParam pNm l || exprHasMethodOnThisOrParam pNm r
  | .ternary c t f =>
    exprHasMethodOnThisOrParam pNm c || exprHasMethodOnThisOrParam pNm t ||
    exprHasMethodOnThisOrParam pNm f
  | .call _ _ as | .ctorCall _ as | .stdCall _ _ as | .tupleLit as =>
    as.any (exprHasMethodOnThisOrParam pNm)
  | _ => false

/-- Check if `s` invokes any method on `this` or `other`. -/
partial def stmtHasMethodOnThisOrParam (pNm : String) (s : CppStmt) : Bool :=
  let goE := exprHasMethodOnThisOrParam pNm
  match s with
  | .block ss => ss.any (stmtHasMethodOnThisOrParam pNm)
  | .decl _ _ (.expr e) | .autoDecl _ _ e | .structBindDecl _ _ _ e
  | .assign _ _ e | .exprStmt e | .assumeStmt e | .checkStmt e _ | .assertStmt e _ => goE e
  | .decl _ _ (.ctorArgs es) | .ctorDecl _ _ es | .callStmt _ _ _ es | .retStmt es => es.any goE
  | .ifStmt c t e? =>
    goE c || stmtHasMethodOnThisOrParam pNm t || (e?.any (stmtHasMethodOnThisOrParam pNm))
  | .whileStmt c b | .doWhileStmt b c => goE c || stmtHasMethodOnThisOrParam pNm b
  | .forStmt i? c? st? b =>
    (i?.any (stmtHasMethodOnThisOrParam pNm)) || (c?.any goE) ||
    (st?.any (stmtHasMethodOnThisOrParam pNm)) || stmtHasMethodOnThisOrParam pNm b
  | .switchStmt sc arms =>
    goE sc || arms.any fun a => a.body.any (stmtHasMethodOnThisOrParam pNm)
  | .labelStmt _ inner => stmtHasMethodOnThisOrParam pNm inner
  | _ => false

partial def emitTransferQualField (sym : SymbolTable) (dstLv : CppLVal)
    (srcExpr : CppExpr) (qt : QualType) (fuel : Nat := 16) : List CppStmt :=
  if fuel == 0 then []
  else match nonUnionClassOfQualType? sym qt with
    | some subCls =>
      match sym.classes.get? subCls with
      | none => []
      | some ci =>
        ci.fields.flatMap fun fi =>
          emitTransferQualField sym (.dot dstLv fi.name) (.field srcExpr fi.name) fi.ty (fuel - 1)
    | none =>
      match qt.ty with
      | .array elem (some n) =>
        (List.range n).flatMap fun i =>
          let idxE := CppExpr.intLit (Int.ofNat i) .ull true
          emitTransferQualField sym (.index (moveLValToExpr dstLv) idxE) (.index srcExpr idxE)
            elem (fuel - 1)
      | .array _ none => []
      | _ => [CppStmt.assign dstLv none srcExpr]

partial def emitMemberwiseTransfer (sym : SymbolTable) (dstLv : CppLVal)
    (srcExpr : CppExpr) (clsCanon : String) (fuel : Nat := 16) : List CppStmt :=
  emitTransferQualField sym dstLv srcExpr (QualType.plain (.structTag [clsCanon] false)) fuel

/-! ## 5. Hygienic Move-Body Substitution, Alpha-Renaming & Early-Return Labels -/

structure MoveSubstCfg where
  dstExpr : CppExpr
  dstLv : CppLVal
  dstIsMem : Bool
  srcExpr : CppExpr
  srcLv : CppLVal
  otherParam : String
  selfNeVal : Bool
  retLbl? : Option String := none
  lblRen : Std.HashMap String String := {}

mutual
  partial def substMoveExprM (cfg : MoveSubstCfg) (ren : Std.HashMap String String)
      (e : CppExpr) : MoveLowerM CppExpr := do
    let ge := substMoveExprM cfg ren
    match e with
    | .stdCall "__cpp_self_ne" [] [] => pure (.boolLit cfg.selfNeVal)
    | .var nm =>
      match ren.get? nm with
      | some fresh => pure (.var fresh)
      | none =>
        if nm == cfg.otherParam then pure cfg.srcExpr
        else pure (.var nm)
    | .unary .deref .thisExpr => pure cfg.dstExpr
    | .arrow .thisExpr fld => pure (.field cfg.dstExpr fld)
    | .arrowMethodCall .thisExpr m args =>
      pure (.methodCall cfg.dstExpr m (← args.mapM ge))
    | .thisExpr =>
      if cfg.dstIsMem then pure (.unary .addrOf cfg.dstExpr)
      else
        throw ("cannot use bare 'this' pointer inside inlined move constructor/assignment " ++
          "of non-memory class")
    | .cast t s => pure (.cast t (← ge s))
    | .staticCast t s => pure (.staticCast t (← ge s))
    | .reinterpretCast t s => pure (.reinterpretCast t (← ge s))
    | .sizeofExpr s => pure (.sizeofExpr (← ge s))
    | .unary op s => pure (.unary op (← ge s))
    | .binary op l r => pure (.binary op (← ge l) (← ge r))
    | .ternary c t f => pure (.ternary (← ge c) (← ge t) (← ge f))
    | .field b fld => pure (.field (← ge b) fld)
    | .arrow p fld => pure (.arrow (← ge p) fld)
    | .index a i => pure (.index (← ge a) (← ge i))
    | .call fn isG as => pure (.call fn isG (← as.mapM ge))
    | .callExpr c as => pure (.callExpr (← ge c) (← as.mapM ge))
    | .methodCall o m as => pure (.methodCall (← ge o) m (← as.mapM ge))
    | .arrowMethodCall p m as => pure (.arrowMethodCall (← ge p) m (← as.mapM ge))
    | .ctorCall ty as => pure (.ctorCall ty (← as.mapM ge))
    | .stdMove s => pure (.stdMove (← ge s))
    | .stdCall fn ts as => pure (.stdCall fn ts (← as.mapM ge))
    | .optSome t? v => pure (.optSome t? (← ge v))
    | .expOk o? e? v? => pure (.expOk o? e? (← v?.mapM ge))
    | .expErr o? e? v => pure (.expErr o? e? (← ge v))
    | .spanMake t? p n => pure (.spanMake t? (← ge p) (← ge n))
    | .tupleLit es => pure (.tupleLit (← es.mapM ge))
    | other => pure other

  partial def substMoveLValM (cfg : MoveSubstCfg) (ren : Std.HashMap String String)
      (lv : CppLVal) : MoveLowerM CppLVal := do
    let ge := substMoveExprM cfg ren
    let gl := substMoveLValM cfg ren
    match lv with
    | .var nm =>
      match ren.get? nm with
      | some fresh => pure (.var fresh)
      | none =>
        if nm == cfg.otherParam then pure cfg.srcLv
        else pure (.var nm)
    | .deref .thisExpr => pure cfg.dstLv
    | .arrow .thisExpr fld => pure (.dot cfg.dstLv fld)
    | .deref p => pure (.deref (← ge p))
    | .arrow p fld => pure (.arrow (← ge p) fld)
    | .index a i => pure (.index (← ge a) (← ge i))
    | .dot b fld => pure (.dot (← gl b) fld)
    | .exprDot b fld => pure (.exprDot (← ge b) fld)

  partial def substMoveStmtListM (cfg : MoveSubstCfg) (ren0 : Std.HashMap String String)
      (ss : List CppStmt) : MoveLowerM (List CppStmt × Std.HashMap String String) := do
    let mut ren := ren0
    let mut out : List CppStmt := []
    for s in ss do
      let (s', ren') ← substMoveStmtM cfg ren s
      ren := ren'
      out := out ++ [s']
    pure (out, ren)

  partial def substMoveStmtM (cfg : MoveSubstCfg) (ren : Std.HashMap String String)
      (s : CppStmt) : MoveLowerM (CppStmt × Std.HashMap String String) := do
    let ge := substMoveExprM cfg ren
    let gl := substMoveLValM cfg ren
    match s with
    | .block ss =>
      let (ss', _) ← substMoveStmtListM cfg ren ss
      pure (.block ss', ren)
    | .decl ty nm init =>
      let init' ← match init with
        | .zeroInit => pure CppInitVal.zeroInit
        | .expr e => pure (.expr (← ge e))
        | .ctorArgs as => pure (.ctorArgs (← as.mapM ge))
      let fresh ← freshMoveTmp s!"loc_{nm}"
      pure (.decl ty fresh init', ren.insert nm fresh)
    | .autoDecl ty nm e =>
      let e' ← ge e
      let fresh ← freshMoveTmp s!"loc_{nm}"
      pure (.autoDecl ty fresh e', ren.insert nm fresh)
    | .structBindDecl isC isR vars e =>
      let e' ← ge e
      let mut ren' := ren
      let mut vars' : List StructBindVar := []
      for v in vars do
        if v.isDiscard then
          vars' := vars' ++ [v]
        else
          let fresh ← freshMoveTmp s!"loc_{v.name}"
          ren' := ren'.insert v.name fresh
          vars' := vars' ++ [{ v with name := fresh }]
      pure (.structBindDecl isC isR vars' e', ren')
    | .ctorDecl ty nm as =>
      let as' ← as.mapM ge
      let fresh ← freshMoveTmp s!"loc_{nm}"
      pure (.ctorDecl ty fresh as', ren.insert nm fresh)
    | .assign lv op? rhs => pure (.assign (← gl lv) op? (← ge rhs), ren)
    | .incDec lv isInc => pure (.incDec (← gl lv) isInc, ren)
    | .exprStmt e => pure (.exprStmt (← ge e), ren)
    | .callStmt tgts fn isG args =>
      let args' ← args.mapM ge
      let mut ren' := ren
      let mut tgts' : List CppCallTarget := []
      for t in tgts do
        match t with
        | .discard => tgts' := tgts' ++ [.discard]
        | .lval lv => tgts' := tgts' ++ [.lval (← gl lv)]
        | .decl dty nm =>
          let fresh ← freshMoveTmp s!"loc_{nm}"
          ren' := ren'.insert nm fresh
          tgts' := tgts' ++ [.decl dty fresh]
      pure (.callStmt tgts' fn isG args', ren')
    | .ifStmt c t e? =>
      let c' ← ge c
      let (t', _) ← substMoveStmtM cfg ren t
      let e'? ← match e? with
        | some el => let (el', _) ← substMoveStmtM cfg ren el; pure (some el')
        | none => pure none
      pure (.ifStmt c' t' e'?, ren)
    | .whileStmt c b =>
      let c' ← ge c
      let (b', _) ← substMoveStmtM cfg ren b
      pure (.whileStmt c' b', ren)
    | .doWhileStmt b c =>
      let (b', _) ← substMoveStmtM cfg ren b
      let c' ← ge c
      pure (.doWhileStmt b' c', ren)
    | .forStmt i? c? st? b =>
      let (i'?, forRen) ← match i? with
        | none => pure (none, ren)
        | some (.block ss) =>
          let (ss', r') ← substMoveStmtListM cfg ren ss
          pure (some (.block ss'), r')
        | some i =>
          let (i', r') ← substMoveStmtM cfg ren i
          pure (some i', r')
      let c'? ← c?.mapM (substMoveExprM cfg forRen)
      let st'? ← match st? with
        | some stS => let (st', _) ← substMoveStmtM cfg forRen stS; pure (some st')
        | none => pure none
      let (b', _) ← substMoveStmtM cfg forRen b
      pure (.forStmt i'? c'? st'? b', ren)
    | .switchStmt sc arms =>
      let sc' ← ge sc
      let arms' ← arms.mapM fun a => do
        let vals' ← a.vals.mapM ge
        let (body', _) ← substMoveStmtListM cfg ren a.body
        pure { a with vals := vals', body := body' }
      pure (.switchStmt sc' arms', ren)
    | .retStmt [] =>
      match cfg.retLbl? with
      | some lbl => pure (.gotoStmt lbl, ren)
      | none => pure (.empty, ren)
    | .retStmt vs => pure (.retStmt (← vs.mapM ge), ren)
    | .gotoStmt lbl => pure (.gotoStmt (cfg.lblRen.getD lbl lbl), ren)
    | .labelStmt l inner =>
      let (inner', ren') ← substMoveStmtM cfg ren inner
      pure (.labelStmt (cfg.lblRen.getD l l) inner', ren')
    | .assumeStmt c => pure (.assumeStmt (← ge c), ren)
    | .checkStmt c ln => pure (.checkStmt (← ge c) ln, ren)
    | .assertStmt c ln => pure (.assertStmt (← ge c) ln, ren)
    | other => pure (other, ren)
end

/-- Hygienically instantiate a user move-ctor or move-assign body:
* Strips redundant trailing `.retStmt []` (emitting zero labels when no early return exists).
* Allocates a fresh exit label `retLbl` when any early `.retStmt []` exists and wraps the body in
  `{ { body' } retLbl: ; }` so `ClassRaii` destroys body-local RAII variables on early return
  without ever triggering "goto bypasses initialization of RAII variable".
* Alpha-renames all body-local declarations and labels to fresh `__cpp_mv_loc_*`/`__cpp_mv_lbl_*`
  names so caller locals, `srcVar`, `dstVar`, and repeated inlinings can never collide. -/
def inlineMoveBodyRaw (dstExpr : CppExpr) (dstLv : CppLVal) (dstIsMem : Bool)
    (srcExpr : CppExpr) (srcLv : CppLVal) (otherParam : String) (selfNeVal : Bool)
    (rawBody : List CppStmt) : MoveLowerM (List CppStmt) := do
  let body0 := stripTrailingEmptyRet rawBody
  if body0.isEmpty then return []
  let hasEarlyRet := body0.any stmtHasEmptyRet
  let retLbl? ← if hasEarlyRet then some <$> freshMoveTmp "ret" else pure none
  let localLbls := body0.foldl collectLabelsInMoveStmt {}
  let mut lblRen : Std.HashMap String String := {}
  for l in localLbls.toList do
    let fl ← freshMoveTmp s!"lbl_{l}"
    lblRen := lblRen.insert l fl
  let cfg : MoveSubstCfg := {
    dstExpr, dstLv, dstIsMem, srcExpr, srcLv, otherParam, selfNeVal, retLbl?, lblRen
  }
  let (body', _) ← substMoveStmtListM cfg {} body0
  match retLbl? with
  | some lbl => pure [.block [.block body', .labelStmt lbl .empty]]
  | none => pure [.block body']

/-- Materialize the prvalue base of a field access `make_box().m_p` ONCE into a fresh temporary
`bTmp` (recording its destructor for statement-end cleanup) so move-construction zeroes `bTmp.m_p`
without multi-evaluating `make_box()` or double-freeing `m_p`. -/
def materializePrvalFieldSrc? (sub' : CppExpr) :
    MoveLowerM (Option (List CppStmt × CppExpr × CppLVal)) := do
  match sub' with
  | .field _ _ =>
    let (root, chain) := splitCppFieldChain sub'
    let stNow ← get
    match inferMoveExprTy stNow root with
    | some rootTy =>
      let plainRoot := { stripRValRefType rootTy.stripRef with isConst := false }
      if let some rootCls := classNameOfQualType? stNow.sym plainRoot then
        if (stNow.sym.classes.get? rootCls).any (·.kind == .memOnly) then
          throw s!"cannot std::move field of non-SROA prvalue class '{rootCls}'"
        let bTmp ← freshMoveTmp "prvb"
        registerMoveLocal bTmp plainRoot
        if let some dm := (stNow.sym.classes.get? rootCls).bind (·.dtorMangledName) then
          recordLiveXferTemp bTmp dm
        let baseE := chain.foldl (fun acc f => CppExpr.field acc f) (CppExpr.var bTmp)
        let baseLv := chain.foldl (fun acc f => CppLVal.dot acc f) (CppLVal.var bTmp)
        pure (some ([.decl plainRoot bTmp (.expr root)], baseE, baseLv))
      else pure none
    | none =>
      throw "cannot std::move field of prvalue expression with unknown base type"
  | _ => pure none

def mergeAddrTakenForInlined (rawInlined : List CppStmt) : MoveLowerM Unit := do
  if !rawInlined.isEmpty then
    let st ← get
    let sc :=
      (st.enclosingClass?.bind st.sym.classes.get?).map (prepScopeForClass st.sym) |>.getD {}
    let extra := collectAddrTakenInStmts st.sym rawInlined true sc st.localTys
    modify fun s => { s with addrTakenLocals := extra.fold (·.insert ·) s.addrTakenLocals }

/-- Unwrap a single outer `.block` produced by `inlineMoveBodyRaw` when it has no labels and every
top-level RAII declaration inside it is unconditionally marked dead (preserving identical dtor
timing while avoiding spurious inner-scope depth mismatches in `StackAllocPrep`). -/
def unwrapDeadOnlyMoveBlock (sym : SymbolTable) (ss : List CppStmt) : List CppStmt :=
  match ss with
  | [.block inner] =>
    if inner.any stmtHasAnyLabelCpp then ss
    else
      let deadSet : Std.HashSet String := inner.foldl (fun acc s =>
        match s with
        | .exprStmt (.stdCall "__cpp_mv_dead" [] [.var nm]) => acc.insert nm
        | _ => acc) {}
      let hasLiveRaii := inner.any fun
        | .decl ty nm _ =>
          !ty.isAnyRef && !(deadSet.contains nm) && qualTypeHasDtor sym ty
        | .callStmt tgts _ _ _ =>
          tgts.any fun
            | .decl ty nm => !ty.isAnyRef && !(deadSet.contains nm) && qualTypeHasDtor sym ty
            | _ => false
        | _ => false
      if hasLiveRaii then ss else inner
  | _ => ss

/-! ## 6. Per-Iteration Loop-Condition Hoisting Builders (`[P0-5]`) -/

def buildMoveHoistedWhileStmt (cPre : List CppStmt) (c' : CppExpr) (b' : CppStmt) :
    MoveLowerM CppStmt := do
  if cPre.isEmpty then
    pure (.whileStmt c' b')
  else
    let condVar ← freshMoveTmp "wc"
    let declC := CppStmt.decl (QualType.plain .bool) condVar (.expr (.boolLit false))
    let evalBlk := CppStmt.block (cPre ++ [.assign (.var condVar) none c'])
    let guard := CppStmt.ifStmt (.unary .lognot (.var condVar)) (.block [.breakStmt]) none
    let bodyBlk := match b' with | .block _ => b' | one => .block [one]
    pure (.whileStmt (.boolLit true) (.block [declC, evalBlk, guard, bodyBlk]))

def buildMoveHoistedDoWhileStmt (b' : CppStmt) (cPre : List CppStmt) (c' : CppExpr) :
    MoveLowerM CppStmt := do
  if cPre.isEmpty then
    pure (.doWhileStmt b' c')
  else
    let condVar ← freshMoveTmp "dwc"
    let declC := CppStmt.decl (QualType.plain .bool) condVar (.expr (.boolLit false))
    let evalBlk := CppStmt.block (cPre ++ [.assign (.var condVar) none c'])
    let bodyBlk := match b' with | .block _ => b' | one => .block [one]
    if stmtHasUnnestedContinue b' then
      let lbl ← freshMoveTmp "dwl"
      let b2 := rewriteUnnestedContinue lbl bodyBlk
      pure (.block [declC, .doWhileStmt (.block [b2, .labelStmt lbl .empty, evalBlk])
        (.var condVar)])
    else
      pure (.block [declC, .doWhileStmt (.block [bodyBlk, evalBlk]) (.var condVar)])

def buildMoveHoistedForStmt (i'? : Option CppStmt) (cPre : List CppStmt)
    (c'? : Option CppExpr) (st'? : Option CppStmt) (b' : CppStmt) : MoveLowerM CppStmt := do
  let stepHasLabel := st'?.any stmtHasAnyLabelCpp
  if cPre.isEmpty && !stepHasLabel then
    pure (.forStmt i'? c'? st'? b')
  else if !stepHasLabel then
    let condStmts ← match c'? with
      | some ce =>
        let condVar ← freshMoveTmp "fc"
        let declC := CppStmt.decl (QualType.plain .bool) condVar (.expr (.boolLit false))
        let evalBlk := CppStmt.block (cPre ++ [.assign (.var condVar) none ce])
        let guard := CppStmt.ifStmt (.unary .lognot (.var condVar)) (.block [.breakStmt]) none
        pure [declC, evalBlk, guard]
      | none => pure []
    let bodyBlk := match b' with | .block _ => b' | one => .block [one]
    pure (.forStmt i'? none st'? (.block (condStmts ++ [bodyBlk])))
  else
    -- `st'?` contains a label (e.g. early-return move-assign in `for` step): desugar `for` into
    -- `{ init; while (true) { cond; body(continue -> goto stepLbl); stepLbl: ; step; } }` so
    -- `ClassRaii.scanLabelsStmt` (which scans loop bodies, not `for` step) sees every label!
    let condStmts ← match c'? with
      | some ce =>
        if cPre.isEmpty then
          pure [CppStmt.ifStmt (.unary .lognot ce) (.block [.breakStmt]) none]
        else
          let condVar ← freshMoveTmp "fc"
          let declC := CppStmt.decl (QualType.plain .bool) condVar (.expr (.boolLit false))
          let evalBlk := CppStmt.block (cPre ++ [.assign (.var condVar) none ce])
          let guard := CppStmt.ifStmt (.unary .lognot (.var condVar)) (.block [.breakStmt]) none
          pure [declC, evalBlk, guard]
      | none => pure []
    let bodyBlk := match b' with | .block _ => b' | one => .block [one]
    let stepStmts := match st'? with | some stS => [stS] | none => []
    let loopBody ←
      if stmtHasUnnestedContinue b' then
        let stepLbl ← freshMoveTmp "fst"
        let b2 := rewriteUnnestedContinue stepLbl bodyBlk
        pure (condStmts ++ [b2, .labelStmt stepLbl .empty] ++ stepStmts)
      else
        pure (condStmts ++ [bodyBlk] ++ stepStmts)
    let initStmts := match i'? with | some iS => [iS] | none => []
    pure (.block (initStmts ++ [.whileStmt (.boolLit true) (.block loopBody)]))

/-! ## 7. Post-RAII Destructor Suppression & Conditional Guarding (`pruneBodyDtors`) -/

def restoreNewExitEnvs (prevLen : Nat) (after : List MoveEnv) (snap : MoveEnv) :
    List MoveEnv :=
  if snap.isEmpty || after.length ≤ prevLen then after
  else
    let nNew := after.length - prevLen
    (after.take nNew).map (fun e => restoreShadowedEnv e snap) ++ after.drop nNew

private structure PruneDtorState where
  sym : SymbolTable
  needsAliveVar : Std.HashSet String := {}
  scopeShadowed : MoveEnv := {}
  breakEnvs : List MoveEnv := []
  contEnvs : List MoveEnv := []
  inLabelEnvs : Std.HashMap String MoveEnv := {}
  outGotoEnvs : Std.HashMap String (List MoveEnv) := {}
  forceAllMaybe : Bool := false

private abbrev PruneM := StateM PruneDtorState

private def forceAllMaybeMoved (env : MoveEnv) : MoveEnv :=
  env.toList.foldl (fun m (k, _) => m.insert k .maybeMoved) {}

private def aliveFlagName (v : String) : String := s!"__cpp_alive_{v}"

private def recordShadowPrune (env : MoveEnv) (nm : String) : PruneM Unit :=
  modify fun st =>
    if st.scopeShadowed.contains nm then st
    else match env.get? nm with
      | some vOuter => { st with scopeShadowed := st.scopeShadowed.insert nm vOuter }
      | none => st

mutual
  private partial def pruneDtorList (env : MoveEnv) (reach0 : Bool) (stmts : List CppStmt) :
      PruneM (List CppStmt × MoveEnv × Bool) := do
    let mut cur := env
    let mut reach := reach0
    let mut out : List CppStmt := []
    for s in stmts do
      let (s', next, ft) ← pruneDtorStmt cur reach s
      cur := next
      reach := ft
      match s' with
      | .empty => pure ()
      | _ => out := out ++ [s']
    pure (out, cur, reach)

  private partial def pruneScopedDtorStmt (env : MoveEnv) (reach : Bool) (s : CppStmt) :
      PruneM (CppStmt × MoveEnv × Bool) := do
    let st0 ← get
    let savedShad := st0.scopeShadowed
    let prevBrkLen := st0.breakEnvs.length
    let prevCntLen := st0.contEnvs.length
    let prevGotos := st0.outGotoEnvs
    modify fun s0 => { s0 with scopeShadowed := {} }
    let (s', envAfter, ft) ← match s with
      | .block ss =>
        let (ss', ea, f) ← pruneDtorList env reach ss
        pure (.block ss', ea, f)
      | _ => pruneDtorStmt env reach s
    let st1 ← get
    let snap := st1.scopeShadowed
    let lbls := collectLabelsInMoveStmt {} s
    let brk' := restoreNewExitEnvs prevBrkLen st1.breakEnvs snap
    let cnt' := restoreNewExitEnvs prevCntLen st1.contEnvs snap
    let goto' := restoreShadowedGotoMap prevGotos st1.outGotoEnvs lbls snap
    modify fun s0 => {
      s0 with scopeShadowed := savedShad, breakEnvs := brk', contEnvs := cnt', outGotoEnvs := goto'
    }
    pure (s', restrictMoveEnv env envAfter snap, ft)

  private partial def pruneLoopHeaderFixpoint (env0 : MoveEnv) (reach0 : Bool)
      (runBack : MoveEnv → Bool → PruneM (List MoveEnv)) : PruneM (MoveEnv × Bool × Bool) := do
    let st0 ← get
    let savedGotos := st0.outGotoEnvs
    let savedAlive := st0.needsAliveVar
    let mut curEnv := env0
    let mut curReach := reach0
    let maxIters := env0.size * 2 + 8
    let mut converged := false
    for _ in [:maxIters] do
      modify fun s0 => {
        s0 with
        breakEnvs := [], contEnvs := [], outGotoEnvs := savedGotos, needsAliveVar := savedAlive
      }
      let backEnvs ← runBack curEnv curReach
      let nextReach := reach0 || curReach || !backEnvs.isEmpty
      let nextEnv := match backEnvs with
        | [] => curEnv
        | h :: tl =>
          let bJoin := restrictMoveEnv env0 (tl.foldl mergeMoveEnvs h)
          if reach0 || curReach then mergeMoveEnvs curEnv bJoin else bJoin
      if nextReach == curReach && moveEnvEq curEnv nextEnv then
        converged := true
        break
      curEnv := nextEnv
      curReach := nextReach
    if !converged then
      curEnv := forceAllMaybeMoved env0
      curReach := true
    modify fun s0 => {
      s0 with
      breakEnvs := [], contEnvs := [], outGotoEnvs := savedGotos, needsAliveVar := savedAlive
    }
    pure (curEnv, curReach, converged)

  private partial def pruneDtorStmt (env : MoveEnv) (reach : Bool) (s : CppStmt) :
      PruneM (CppStmt × MoveEnv × Bool) := do
    let st ← get
    match s with
    | .decl ty nm _ =>
      recordShadowPrune env nm
      let isRaii := !ty.isAnyRef && !(nm.endsWith "__mvin") && !(nm.endsWith "__cpin") &&
        (stdTyNeedsRaiiDtor st.sym ty ||
         (classNameOfQualType? st.sym ty).any fun cls =>
           (st.sym.classes.get? cls).any (·.needsDtor))
      let env' := if isRaii then env.insert nm .live else env.erase nm
      pure (s, env', reach)
    | .callStmt tgts _ _ _ =>
      let mut env' := env
      for t in tgts do
        if let .decl dty nm := t then
          recordShadowPrune env' nm
          let isRaii := !dty.isAnyRef && !(nm.endsWith "__mvin") && !(nm.endsWith "__cpin") &&
            (stdTyNeedsRaiiDtor st.sym dty ||
             (classNameOfQualType? st.sym dty).any fun cls =>
               (st.sym.classes.get? cls).any (·.needsDtor))
          env' := if isRaii then env'.insert nm .live else env'.erase nm
      pure (s, env', reach)
    | .exprStmt (.stdCall "__cpp_mv_dead" [] [.var nm]) =>
      pure (s, if reach then env.insert nm .moved else env, reach)
    | .exprStmt (.stdCall "__cpp_mv_live" [] [.var nm]) =>
      pure (s, if reach then env.insert nm .live else env, reach)
    | .exprStmt (.stdCall "__cpp_std_dtor" [dtorTy] [.var nm]) =>
      if st.forceAllMaybe then
        modify fun s0 => { s0 with needsAliveVar := s0.needsAliveVar.insert nm }
        let guarded := CppStmt.ifStmt (.var (aliveFlagName nm))
          (.block [.exprStmt (.stdCall "__cpp_std_dtor" [dtorTy] [.var nm])]) none
        return (guarded, env, reach)
      if !reach then return (.empty, env, false)
      match env.get? nm with
      | some .moved => return (.empty, env, true)
      | some .maybeMoved =>
        modify fun s0 => { s0 with needsAliveVar := s0.needsAliveVar.insert nm }
        let guarded := CppStmt.ifStmt (.var (aliveFlagName nm))
          (.block [.exprStmt (.stdCall "__cpp_std_dtor" [dtorTy] [.var nm])]) none
        return (guarded, env, true)
      | _ => return (s, env, true)
    | .exprStmt (.methodCall (.var nm) dm []) =>
      if (findClassByDtorMangled st.sym dm).isSome then
        if st.forceAllMaybe then
          modify fun s0 => { s0 with needsAliveVar := s0.needsAliveVar.insert nm }
          let guarded := CppStmt.ifStmt (.var (aliveFlagName nm))
            (.block [.exprStmt (.methodCall (.var nm) dm [])]) none
          return (guarded, env, reach)
        if !reach then return (.empty, env, false)
        match env.get? nm with
        | some .moved => return (.empty, env, true)
        | some .maybeMoved =>
          modify fun s0 => { s0 with needsAliveVar := s0.needsAliveVar.insert nm }
          let guarded := CppStmt.ifStmt (.var (aliveFlagName nm))
            (.block [.exprStmt (.methodCall (.var nm) dm [])]) none
          return (guarded, env, true)
        | _ => return (s, env, true)
      pure (s, env, reach)
    | .block ss => pruneScopedDtorStmt env reach (.block ss)
    | .ifStmt c t e? =>
      let (t', envT, ftT) ← pruneScopedDtorStmt env reach t
      let (e'?, envE, ftE) ← match e? with
        | some e =>
          let (ep, ee, fe) ← pruneScopedDtorStmt env reach e
          pure (some ep, ee, fe)
        | none => pure (none, env, reach)
      let outEnv := match ftT, ftE with
        | true, true => mergeMoveEnvs envT envE
        | true, false => envT
        | false, true => envE
        | false, false => env
      pure (.ifStmt c t' e'?, outEnv, ftT || ftE)
    | .whileStmt c b =>
      let savedBrk := st.breakEnvs
      let savedCnt := st.contEnvs
      let (headerEnv, headerReach, conv) ← pruneLoopHeaderFixpoint env reach fun hEnv hReach => do
        let (_, envB, ftB) ← pruneScopedDtorStmt hEnv (hReach && !isConstFalseCpp c) b
        let stB ← get
        pure ((if ftB then [envB] else []) ++ stB.contEnvs)
      let (b', _, _) ← pruneScopedDtorStmt headerEnv (headerReach && !isConstFalseCpp c) b
      let st2 ← get
      let exitEnvs :=
        (if headerReach && !isConstTrueCpp c then [headerEnv] else []) ++ st2.breakEnvs
      let outEnv :=
        if !conv then forceAllMaybeMoved env
        else match exitEnvs with
          | [] => env
          | h :: tl => restrictMoveEnv env (tl.foldl mergeMoveEnvs h)
      modify fun s0 => { s0 with breakEnvs := savedBrk, contEnvs := savedCnt }
      pure (.whileStmt c b', outEnv, !conv || !exitEnvs.isEmpty)
    | .doWhileStmt b c =>
      let savedBrk := st.breakEnvs
      let savedCnt := st.contEnvs
      let (headerEnv, headerReach, conv) ← pruneLoopHeaderFixpoint env reach fun hEnv hReach => do
        let (_, envB, ftB) ← pruneScopedDtorStmt hEnv hReach b
        let stB ← get
        pure (if isConstFalseCpp c then [] else (if ftB then [envB] else []) ++ stB.contEnvs)
      let (b', envB2, ftB2) ← pruneScopedDtorStmt headerEnv headerReach b
      let st2 ← get
      let condExits :=
        if isConstTrueCpp c then [] else (if ftB2 then [envB2] else []) ++ st2.contEnvs
      let exitEnvs := condExits ++ st2.breakEnvs
      let outEnv :=
        if !conv then forceAllMaybeMoved env
        else match exitEnvs with
          | [] => env
          | h :: tl => restrictMoveEnv env (tl.foldl mergeMoveEnvs h)
      modify fun s0 => { s0 with breakEnvs := savedBrk, contEnvs := savedCnt }
      pure (.doWhileStmt b' c, outEnv, !conv || !exitEnvs.isEmpty)
    | .forStmt i? c? st? b =>
      let savedShad := st.scopeShadowed
      let savedGotosOuter := st.outGotoEnvs
      modify fun s0 => { s0 with scopeShadowed := {} }
      let (i'?, envInit, ftI) ← match i? with
        | none => pure (none, env, reach)
        | some (.block ss) =>
          let (ss', ei, fi) ← pruneDtorList env reach ss
          pure (some (.block ss'), ei, fi)
        | some i =>
          let (ip, ei, fi) ← pruneDtorStmt env reach i
          pure (some ip, ei, fi)
      let stPre ← get
      let forSnap := stPre.scopeShadowed
      let savedBrk := stPre.breakEnvs
      let savedCnt := stPre.contEnvs
      let (headerEnv, headerReach, conv) ← pruneLoopHeaderFixpoint envInit ftI fun hEnv hReach => do
        let bodyR := hReach && !(c?.any isConstFalseCpp)
        let (_, envB, ftB) ← pruneScopedDtorStmt hEnv bodyR b
        let stB ← get
        let preStep := (if ftB then [envB] else []) ++ stB.contEnvs
        match preStep, st? with
        | [], _ => pure []
        | h :: tl, some stS =>
          let (_, es, ftS) ← pruneScopedDtorStmt (tl.foldl mergeMoveEnvs h) true stS
          pure (if ftS then [es] else [])
        | h :: tl, none => pure [tl.foldl mergeMoveEnvs h]
      let (b', envB2, ftB2) ←
        pruneScopedDtorStmt headerEnv (headerReach && !(c?.any isConstFalseCpp)) b
      let st2 ← get
      let st'? ← match st? with
        | none => pure none
        | some stS =>
          let preStep2 := (if ftB2 then [envB2] else []) ++ st2.contEnvs
          let (stepEnv, stepReach) := match preStep2 with
            | [] => (headerEnv, false)
            | h :: tl => (tl.foldl mergeMoveEnvs h, true)
          let (stp, _, _) ← pruneScopedDtorStmt stepEnv stepReach stS
          pure (some stp)
      let exitEnvs :=
        (if headerReach && c?.isSome && !(c?.any isConstTrueCpp) then [headerEnv] else []) ++
          st2.breakEnvs
      let outEnv :=
        if !conv then forceAllMaybeMoved env
        else match exitEnvs with
          | [] => env
          | h :: tl => restrictMoveEnv env (tl.foldl mergeMoveEnvs h) forSnap
      let lbls := collectLabelsInMoveStmt {} (.forStmt i? c? st? b)
      let st3 ← get
      let goto' := restoreShadowedGotoMap savedGotosOuter st3.outGotoEnvs lbls forSnap
      modify fun s0 => {
        s0 with
        scopeShadowed := savedShad, breakEnvs := savedBrk, contEnvs := savedCnt
        outGotoEnvs := goto'
      }
      pure (.forStmt i'? c? st'? b', outEnv, !conv || !exitEnvs.isEmpty)
    | .switchStmt sc arms =>
      let savedBrk := st.breakEnvs
      let savedShad := st.scopeShadowed
      let mut brkExits : List MoveEnv := []
      let mut fallEnv? : Option MoveEnv := none
      let mut arms' : List CppSwitchArm := []
      for arm in arms do
        let hasDirect := reach && (!arm.vals.isEmpty || arm.hasDefault)
        let (armEnv, armReach) := match hasDirect, fallEnv? with
          | true, some fe => (mergeMoveEnvs env fe, true)
          | true, none => (env, true)
          | false, some fe => (fe, true)
          | false, none => (env, false)
        let stPreA ← get
        let prevCntLen := stPreA.contEnvs.length
        let prevGotos := stPreA.outGotoEnvs
        modify fun s0 => { s0 with breakEnvs := [], scopeShadowed := {} }
        let (b', envA, ftA) ← pruneDtorList armEnv armReach arm.body
        let stA ← get
        let snap := stA.scopeShadowed
        let armLbls := arm.body.foldl collectLabelsInMoveStmt {}
        let cnt' := restoreNewExitEnvs prevCntLen stA.contEnvs snap
        let goto' := restoreShadowedGotoMap prevGotos stA.outGotoEnvs armLbls snap
        modify fun s0 => { s0 with contEnvs := cnt', outGotoEnvs := goto' }
        brkExits := brkExits ++ (stA.breakEnvs.map fun e => restoreShadowedEnv e snap)
        fallEnv? := if ftA then some (restrictMoveEnv env envA snap) else none
        arms' := arms' ++ [{ arm with body := b' }]
      modify fun s0 => { s0 with breakEnvs := savedBrk, scopeShadowed := savedShad }
      let armExits : List MoveEnv :=
        (if reach && !(arms.any (·.hasDefault)) then [env] else []) ++
        brkExits ++ fallEnv?.toList
      let outEnv := match armExits with
        | [] => env
        | h :: tl => restrictMoveEnv env (tl.foldl mergeMoveEnvs h)
      pure (.switchStmt sc arms', outEnv, !armExits.isEmpty)
    | .breakStmt =>
      if reach then
        modify fun s0 => { s0 with breakEnvs := env :: s0.breakEnvs }
      pure (.breakStmt, env, false)
    | .continueStmt =>
      if reach then
        modify fun s0 => { s0 with contEnvs := env :: s0.contEnvs }
      pure (.continueStmt, env, false)
    | .retStmt _ => pure (s, env, false)
    | .gotoStmt lbl =>
      if reach then
        modify fun s0 => { s0 with outGotoEnvs := pushGotoLabelEnv s0.outGotoEnvs lbl env }
      pure (s, env, false)
    | .labelStmt l inner =>
      let incoming : List MoveEnv :=
        (if reach then [env] else []) ++ (st.inLabelEnvs.get? l).toList
      match incoming with
      | [] =>
        let (inner', env', ft) ← pruneDtorStmt env false inner
        pure (.labelStmt l inner', env', ft)
      | h :: tl =>
        let lblEnv := restrictMoveEnv env (tl.foldl mergeMoveEnvs h)
        let (inner', env', ft) ← pruneDtorStmt lblEnv true inner
        pure (.labelStmt l inner', env', ft)
    | other => pure (other, env, reach)
end

/-- Materialize `bool __cpp_alive_<v>` ONLY for conditionally moved locals in `needsAlive`,
and erase all `__cpp_mv_dead` / `__cpp_mv_live` markers otherwise. -/
private partial def finalizeAliveMarkers (needsAlive : Std.HashSet String)
    (stmts : List CppStmt) : List CppStmt :=
  stmts.flatMap finalizeOne
where
  finalizeSingle (s : CppStmt) : CppStmt :=
    match finalizeOne s with
    | [] => .empty
    | [one] => one
    | many => .block many

  finalizeOne (s : CppStmt) : List CppStmt :=
    match s with
    | .decl _ nm _ =>
      if needsAlive.contains nm then
        [s,
         .decl (QualType.plain .bool) (aliveFlagName nm) (.expr (.boolLit true))]
      else [s]
    | .callStmt tgts _ _ _ =>
      let aliveDecls : List CppStmt := tgts.filterMap fun
        | .decl _ nm =>
          if needsAlive.contains nm then
            some (.decl (QualType.plain .bool) (aliveFlagName nm) (.expr (.boolLit true)))
          else none
        | _ => none
      s :: aliveDecls
    | .exprStmt (.stdCall "__cpp_mv_dead" [] [.var nm]) =>
      if needsAlive.contains nm then
        [.assign (.var (aliveFlagName nm)) none (.boolLit false)]
      else []
    | .exprStmt (.stdCall "__cpp_mv_live" [] [.var nm]) =>
      if needsAlive.contains nm then
        [.assign (.var (aliveFlagName nm)) none (.boolLit true)]
      else []
    | .block ss => [.block (finalizeAliveMarkers needsAlive ss)]
    | .ifStmt c t e? =>
      [.ifStmt c (finalizeSingle t) (e?.map finalizeSingle)]
    | .whileStmt c b =>
      [.whileStmt c (finalizeSingle b)]
    | .doWhileStmt b c =>
      [.doWhileStmt (finalizeSingle b) c]
    | .forStmt i? c? st? b =>
      [.forStmt (i?.map finalizeSingle) c? (st?.map finalizeSingle) (finalizeSingle b)]
    | .switchStmt sc arms =>
      [.switchStmt sc (arms.map fun a => { a with body := finalizeAliveMarkers needsAlive a.body })]
    | .labelStmt l inner =>
      match finalizeOne inner with
      | [] => [.labelStmt l .empty]
      | h :: tl => .labelStmt l h :: tl
    | other => [other]

def pruneBodyDtors (sym : SymbolTable) (params : List ParamDecl)
    (body : List CppStmt) (maxGotoRounds? : Option Nat := none) : List CppStmt := Id.run do
  let initEnv : MoveEnv := params.foldl (fun m p =>
    match p.name with
    | some pnm =>
      let isRaii := !p.ty.isAnyRef && !(pnm.endsWith "__mvin") && !(pnm.endsWith "__cpin") &&
        (stdTyNeedsRaiiDtor sym p.ty ||
         (classNameOfQualType? sym p.ty).any fun cls =>
           (sym.classes.get? cls).any (·.needsDtor))
      if isRaii then m.insert pnm .live else m
    | none => m) {}
  let mut curLblEnvs : Std.HashMap String MoveEnv := {}
  let mut gotoConverged := true
  if body.any stmtHasAnyGotoInMove then
    gotoConverged := false
    let nLbls := body.foldl (fun n s => n + countLabelsInMoveStmt s) 0
    let maxRounds := maxGotoRounds?.getD (nLbls * 6 + 4)
    for _ in [:maxRounds] do
      let (_, stIter) := (pruneDtorList initEnv true body).run
        { sym, inLabelEnvs := curLblEnvs, outGotoEnvs := {} }
      let nextLblEnvs := collapseGotoLabelEnvs curLblEnvs stIter.outGotoEnvs
      if labelEnvMapEq curLblEnvs nextLblEnvs then
        gotoConverged := true
        break
      curLblEnvs := nextLblEnvs
  let finalInitEnv := if gotoConverged then initEnv else forceAllMaybeMoved initEnv
  let ((body1, _, _), st) := (pruneDtorList finalInitEnv true body).run
    { sym, inLabelEnvs := curLblEnvs, outGotoEnvs := {}, forceAllMaybe := !gotoConverged }
  let paramAliveDecls : List CppStmt := params.filterMap fun p =>
    match p.name with
    | some pnm =>
      if !(pnm.endsWith "__mvin") && !(pnm.endsWith "__cpin") && st.needsAliveVar.contains pnm then
        some (.decl (QualType.plain .bool) (aliveFlagName pnm) (.expr (.boolLit true)))
      else none
    | none => none
  return paramAliveDecls ++ finalizeAliveMarkers st.needsAliveVar body1

/-- Resolve parameter/return types on in-class `operator=` declarations in `cd`. -/
def resolveAssignOpsInCls (sym : SymbolTable) (cd : ClassDecl) :
    Except String ClassDecl := do
  let some ci := sym.classes.get? cd.name | return cd
  let us := (sym.activeUsings ci.nsPath).merge { typeAliases := ci.typeAliases }
  let aops' ← cd.assignOps.mapM fun aop => do
    let rRet ← resolveTypeInScope sym ci.nsPath us aop.retTy
    let rParamTy ← resolveTypeInScope sym ci.nsPath us aop.param.ty
    pure { aop with retTy := rRet, param := { aop.param with ty := rParamTy } }
  pure { cd with assignOps := aops' }

/-- Emit polymorphic `__vtag` assignment for derived class `ci` after `__base` initialization. -/
def emitDerivedVtagStmt (sym : SymbolTable) (ci : ClassInfo) (dstExpr : CppExpr)
    (dstIsMem : Bool) : List CppStmt :=
  if !ci.isPolymorphic || !dstIsMem then []
  else match ci.vtag, ci.polyRoot with
    | some vt, some root =>
      let depth := (baseChainDepth sym ci.canonName root).getD 1
      let rec mkVtagLv (d : Nat) : CppLVal :=
        match dstExpr with
        | .thisExpr =>
          if d == 0 then .arrow .thisExpr "__vtag"
          else
            let b0 := CppLVal.arrow .thisExpr "__base"
            let bk := (List.range (d - 1)).foldl (fun acc _ => .dot acc "__base") b0
            .dot bk "__vtag"
        | _ =>
          match exprToMoveLVal? dstExpr with
          | some baseLv =>
            let bk := (List.range d).foldl (fun acc _ => .dot acc "__base") baseLv
            .dot bk "__vtag"
          | none => .arrow .thisExpr "__vtag"
      [.assign (mkVtagLv depth) none (.intLit (Int.ofNat vt) .u true)]
    | _, _ => []

/-- Post-RAII pass: suppresses RAII destructor calls on statically moved-from locals (`0` overhead)
and guards destructor calls on conditionally moved-from locals (`if (__cpp_alive_x)`). -/
def pruneMovedDtors (sym : SymbolTable) (unit : CppUnit) : CppUnit :=
  let decls' := unit.decls.map fun
    | .fnDecl fd =>
      .fnDecl { fd with body := fd.body.map (pruneBodyDtors sym fd.params) }
    | .classDecl cd =>
      if cd.isForwardDecl then .classDecl cd
      else
        let meths' := cd.methods.map fun m =>
          { m with body := m.body.map (pruneBodyDtors sym m.params) }
        let ctors' := cd.ctors.map fun c =>
          { c with body := c.body.map (pruneBodyDtors sym c.params) }
        let dtor' := cd.dtor.map fun dt =>
          { dt with body := dt.body.map (pruneBodyDtors sym []) }
        .classDecl { cd with methods := meths', ctors := ctors', dtor := dtor' }
    | other => other
  { decls := decls' }

end LeanQbe.T.Frontend.C0.Cpp
