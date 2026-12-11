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
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# Shared Move-Semantics Data Structures, Hygiene & Loop Helpers (`MoveSemHelpers`)

Shared helper definitions factored out of `MoveSem.lean`:
* Move constructor / move assignment signature predicates and `MoveTable` metadata.
* `MoveState` / `MoveEnv` dataflow lattice, shadowing-safe scope restoration, and label/goto
  helpers shared between `checkMoveUseAfterMove` and `pruneMovedDtors`.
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

/-- Filter out ONLY a transfer temp directly lifetime-extended by `const T & r = tmp;`
(or all temps on `return`), so non-const `T &` decls and subexpression temps still destroy at
full-expression exit. -/
def filterNonExtendedTemps (s : CppStmt) (ss : List CppStmt)
    (temps : List (String × String)) : List (String × String) :=
  if s matches .retStmt _ then []
  else match ss with
    | [.decl ty _ (.expr (.var tmpNm))] =>
      match ty.ty with
      | .ref inner => if inner.isConst then temps.filter (·.1 != tmpNm) else temps
      | _ => temps
    | _ => temps

partial def stripRValRefType (qt : QualType) : QualType :=
  match qt.ty with
  | .rvalRef inner => { stripRValRefType inner with isConst := false }
  | .ptr inner => { qt with ty := .ptr (stripRValRefType inner) }
  | .ref inner => { qt with ty := .ref (stripRValRefType inner) }
  | .tuple ts => { qt with ty := .tuple (ts.map stripRValRefType) }
  | _ => qt

partial def moveLValToExpr : CppLVal → CppExpr
  | .var nm => .var nm
  | .deref p => .unary .deref p
  | .arrow p f => .arrow p f
  | .index a i => .index a i
  | .dot b f => .field (moveLValToExpr b) f
  | .exprDot b f => .field b f

partial def exprToMoveLVal? : CppExpr → Option CppLVal
  | .var nm => some (.var nm)
  | .unary .deref p => some (.deref p)
  | .arrow p f => some (.arrow p f)
  | .index a i => some (.index a i)
  | .field b f =>
    match exprToMoveLVal? b with
    | some blv => some (.dot blv f)
    | none => some (.exprDot b f)
  | _ => none

/-- Strip `.rvalRef` while preserving `inner.isConst` so `inferMoveExprTy` never drops `const`. -/
private partial def stripRValRefKeepConst (qt : QualType) : QualType :=
  match qt.ty with
  | .rvalRef inner =>
    let r := stripRValRefKeepConst inner
    { r with isConst := qt.isConst || inner.isConst || r.isConst }
  | .ref inner =>
    let r := stripRValRefKeepConst inner
    { r with isConst := inner.isConst || r.isConst }
  | _ => qt

mutual
  partial def inferMoveExprTyIn (sym : SymbolTable) (enclosingClass? : Option String)
      (thisIsConst : Bool) (localTys : Std.HashMap String QualType) : CppExpr → Option QualType
    | .var nm => (localTys.get? nm).map stripRValRefKeepConst
    | .thisExpr =>
      enclosingClass?.map fun cls =>
        QualType.plain (.ptr { ty := .structTag [cls] false, isConst := thisIsConst })
    | .cast t _ | .staticCast t _ | .reinterpretCast t _ | .ctorCall t _ =>
      some (stripRValRefKeepConst t)
    | .unary .deref p =>
      (inferMoveExprTyIn sym enclosingClass? thisIsConst localTys p).bind fun pt =>
        match pt.stripRef.ty with
        | .ptr elem => some (stripRValRefKeepConst elem)
        | _ => none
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
          (classNameOfQualType? sym inner).bind fun cls =>
            (sym.classes.get? cls).bind fun ci =>
              (ci.fields.find? (·.name == fld)).map fun fi =>
                let f := stripRValRefKeepConst fi.ty
                { f with isConst := inner.isConst || f.isConst }
        | _ => none
    | .field b fld =>
      (inferMoveExprTyIn sym enclosingClass? thisIsConst localTys b).bind fun bt =>
        (classNameOfQualType? sym bt.stripRef).bind fun cls =>
          (sym.classes.get? cls).bind fun ci =>
            (ci.fields.find? (·.name == fld)).map fun fi =>
              let f := stripRValRefKeepConst fi.ty
              { f with isConst := bt.stripRef.isConst || f.isConst }
    | .call [fn] _ args =>
      if fn.startsWith fnCallSentinelPfx then
        args.head?.bind fun callee =>
          (inferMoveExprTyIn sym enclosingClass? thisIsConst localTys callee).bind fun ct =>
            match ct.stripRef.ty with
            | .fnPtr retTy _ => some (stripRValRefKeepConst retTy)
            | _ => none
      else
        (sym.fnByMangled.get? fn).map fun fi => stripRValRefKeepConst fi.retTy
    | .methodCall _ m _ | .arrowMethodCall _ m _ =>
      let realM := (parseVirtDispatchTag? m).map (·.2) |>.getD m
      (findMethodByMangled sym realM).map fun (_, mi) => stripRValRefKeepConst mi.retTy
    | .stdCall "__cpp_span_data" [elem] _ =>
      some (QualType.plain (.ptr (stripRValRefKeepConst elem)))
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
    else
      (sym.fnByMangled.get? fn).bind fun fi => if fi.retTy.isRef then some fi.retTy else none
  | .methodCall _ m _ | .arrowMethodCall _ m _ =>
    let realM := (parseVirtDispatchTag? m).map (·.2) |>.getD m
    (findMethodByMangled sym realM).bind fun (_, mi) =>
      if mi.retTy.isRef then some mi.retTy else none
  | _ => none

def exprRetRefTy? (st : MoveLowerState) (e : CppExpr) : Option QualType :=
  exprRetRefTyIn? st.sym st.enclosingClass? st.thisIsConst st.localTys e

/-- True iff `e` denotes a syntactic lvalue (variable, member, deref, subscript, or call/method
returning an lvalue reference `T &` / `const T &`). -/
def isSyntacticLValIn (sym : SymbolTable) (enclosingClass? : Option String)
    (thisIsConst : Bool) (localTys : Std.HashMap String QualType) (e : CppExpr) : Bool :=
  match e with
  | .var _ | .field _ _ | .arrow _ _ | .index _ _ | .unary .deref _ => true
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
  | .exprDot b _ => (exprRetRefTy? st b).isSome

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

partial def emitZeroQualField (sym : SymbolTable) (lv : CppLVal) (qt : QualType)
    (fuel : Nat := 16) : List CppStmt :=
  if fuel == 0 then []
  else match nonUnionClassOfQualType? sym qt with
    | some subCls =>
      match sym.classes.get? subCls with
      | some ci =>
        if ci.isUnion then []
        else ci.fields.flatMap fun fi =>
          emitZeroQualField sym (.dot lv fi.name) fi.ty (fuel - 1)
      | none => []
    | none =>
      match qt.ty with
      | .array elem (some n) =>
        (List.range n).flatMap fun i =>
          emitZeroQualField sym (.index (moveLValToExpr lv) (.intLit (Int.ofNat i) .ull true))
            elem (fuel - 1)
      | .array _ none => []
      | _ =>
        if qt.isConst then []
        else [CppStmt.assign lv none (zeroExprForQualType sym qt)]

partial def emitZeroClassFields (sym : SymbolTable) (baseLVal : CppLVal)
    (clsCanon : String) (fuel : Nat := 16) : List CppStmt :=
  emitZeroQualField sym baseLVal (QualType.plain (.structTag [clsCanon] false)) fuel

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

private abbrev PruneM := StateM PruneDtorState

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

  private partial def pruneDtorStmt (env : MoveEnv) (reach : Bool) (s : CppStmt) :
      PruneM (CppStmt × MoveEnv × Bool) := do
    let st ← get
    match s with
    | .decl ty nm _ =>
      recordShadowPrune env nm
      let isRaii := !ty.isAnyRef && !(nm.endsWith "__mvin") &&
        (classNameOfQualType? st.sym ty).any fun cls =>
          (st.sym.classes.get? cls).any (·.needsDtor)
      let env' := if isRaii then env.insert nm .live else env.erase nm
      pure (s, env', reach)
    | .exprStmt (.stdCall "__cpp_mv_dead" [] [.var nm]) =>
      pure (s, if reach then env.insert nm .moved else env, reach)
    | .exprStmt (.stdCall "__cpp_mv_live" [] [.var nm]) =>
      pure (s, if reach then env.insert nm .live else env, reach)
    | .exprStmt (.methodCall (.var nm) dm []) =>
      if (findClassByDtorMangled st.sym dm).isSome then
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
      let savedGotos := st.outGotoEnvs
      let savedAlive := st.needsAliveVar
      modify fun s0 => { s0 with breakEnvs := [], contEnvs := [] }
      let (_, envB1, ftB1) ← pruneScopedDtorStmt env reach b
      let st1 ← get
      let backEnvs := (if ftB1 then [envB1] else []) ++ st1.contEnvs
      let headerEnv := match backEnvs with
        | [] => env
        | h :: tl =>
          if reach then mergeMoveEnvs env (restrictMoveEnv env (tl.foldl mergeMoveEnvs h))
          else restrictMoveEnv env (tl.foldl mergeMoveEnvs h)
      modify fun s0 => {
        s0 with
        breakEnvs := [], contEnvs := [], outGotoEnvs := savedGotos, needsAliveVar := savedAlive
      }
      let (b', _, _) ← pruneScopedDtorStmt headerEnv reach b
      let st2 ← get
      let exitEnvs := (if reach && !isConstTrueCpp c then [headerEnv] else []) ++ st2.breakEnvs
      let outEnv := match exitEnvs with
        | [] => env
        | h :: tl => restrictMoveEnv env (tl.foldl mergeMoveEnvs h)
      modify fun s0 => { s0 with breakEnvs := savedBrk, contEnvs := savedCnt }
      pure (.whileStmt c b', outEnv, !exitEnvs.isEmpty)
    | .doWhileStmt b c =>
      let savedBrk := st.breakEnvs
      let savedCnt := st.contEnvs
      let savedGotos := st.outGotoEnvs
      let savedAlive := st.needsAliveVar
      modify fun s0 => { s0 with breakEnvs := [], contEnvs := [] }
      let (_, envB1, ftB1) ← pruneScopedDtorStmt env reach b
      let st1 ← get
      let backEnvs :=
        if isConstFalseCpp c then [] else (if ftB1 then [envB1] else []) ++ st1.contEnvs
      let headerEnv := match backEnvs with
        | [] => env
        | h :: tl =>
          if reach then mergeMoveEnvs env (restrictMoveEnv env (tl.foldl mergeMoveEnvs h))
          else restrictMoveEnv env (tl.foldl mergeMoveEnvs h)
      modify fun s0 => {
        s0 with
        breakEnvs := [], contEnvs := [], outGotoEnvs := savedGotos, needsAliveVar := savedAlive
      }
      let (b', envB2, ftB2) ← pruneScopedDtorStmt headerEnv reach b
      let st2 ← get
      let condExits :=
        if isConstTrueCpp c then [] else (if ftB2 then [envB2] else []) ++ st2.contEnvs
      let exitEnvs := condExits ++ st2.breakEnvs
      let outEnv := match exitEnvs with
        | [] => env
        | h :: tl => restrictMoveEnv env (tl.foldl mergeMoveEnvs h)
      modify fun s0 => { s0 with breakEnvs := savedBrk, contEnvs := savedCnt }
      pure (.doWhileStmt b' c, outEnv, !exitEnvs.isEmpty)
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
      let savedGotos := stPre.outGotoEnvs
      let savedAlive := stPre.needsAliveVar
      modify fun s0 => { s0 with breakEnvs := [], contEnvs := [] }
      let (_, envB1, ftB1) ← pruneScopedDtorStmt envInit ftI b
      let st1 ← get
      let preStep1 := (if ftB1 then [envB1] else []) ++ st1.contEnvs
      let back1 ← match preStep1, st? with
        | [], _ => pure envInit
        | h :: tl, some stS =>
          let (_, es, _) ← pruneScopedDtorStmt (tl.foldl mergeMoveEnvs h) true stS
          pure es
        | h :: tl, none => pure (tl.foldl mergeMoveEnvs h)
      let headerEnv :=
        if ftI then mergeMoveEnvs envInit (restrictMoveEnv envInit back1) else envInit
      modify fun s0 => {
        s0 with
        breakEnvs := [], contEnvs := [], outGotoEnvs := savedGotos, needsAliveVar := savedAlive
      }
      let (b', envB2, ftB2) ← pruneScopedDtorStmt headerEnv ftI b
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
        (if ftI && c?.isSome && !(c?.any isConstTrueCpp) then [headerEnv] else []) ++ st2.breakEnvs
      let outEnv := match exitEnvs with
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
      pure (.forStmt i'? c? st'? b', outEnv, !exitEnvs.isEmpty)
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
    (body : List CppStmt) : List CppStmt := Id.run do
  let initEnv : MoveEnv := params.foldl (fun m p =>
    match p.name with
    | some pnm =>
      let isRaii := !p.ty.isAnyRef && !(pnm.endsWith "__mvin") &&
        (classNameOfQualType? sym p.ty).any fun cls =>
          (sym.classes.get? cls).any (·.needsDtor)
      if isRaii then m.insert pnm .live else m
    | none => m) {}
  let mut curLblEnvs : Std.HashMap String MoveEnv := {}
  if body.any stmtHasAnyGotoInMove then
    let nLbls := body.foldl (fun n s => n + countLabelsInMoveStmt s) 0
    let maxRounds := nLbls * 6 + 4
    for _ in [:maxRounds] do
      let (_, stIter) := (pruneDtorList initEnv true body).run
        { sym, inLabelEnvs := curLblEnvs, outGotoEnvs := {} }
      let nextLblEnvs := collapseGotoLabelEnvs curLblEnvs stIter.outGotoEnvs
      if labelEnvMapEq curLblEnvs nextLblEnvs then break
      curLblEnvs := nextLblEnvs
  let ((body1, _, _), st) := (pruneDtorList initEnv true body).run
    { sym, inLabelEnvs := curLblEnvs, outGotoEnvs := {} }
  let paramAliveDecls : List CppStmt := params.filterMap fun p =>
    match p.name with
    | some pnm =>
      if !(pnm.endsWith "__mvin") && st.needsAliveVar.contains pnm then
        some (.decl (QualType.plain .bool) (aliveFlagName pnm) (.expr (.boolLit true)))
      else none
    | none => none
  return paramAliveDecls ++ finalizeAliveMarkers st.needsAliveVar body1

end LeanQbe.T.Frontend.C0.Cpp
