/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Layout
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import LeanQbe.T.Frontend.C0.Cpp.Abi16B
public import LeanQbe.T.Frontend.C0.Cpp.MultiTuMerge
public import LeanQbe.T.Frontend.C0.Cpp.ConstRef
public import LeanQbe.T.Frontend.C0.Cpp.StdTypesRaii
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# Shared Helpers for C++0 Class, RAII & SROA Lowering (`ClassRaiiLowerHelpers`)

Pure classification, lookup, context/state, AST-rewriting, and helper-ordering utilities shared
between `ClassRaiiLower` and `ClassRaii`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## Shared Class & SROA Classification Helpers -/

/-- Internal marker prefix encoding dynamic virtual method dispatch `recvCls:methMangled`. -/
def virtDispatchPrefix : String := "__cpp0_virt__:"

/-- Internal marker prefix encoding dynamic virtual destructor dispatch `recvCls`. -/
def virtDtorDispatchPrefix : String := "__cpp0_vdtor__:"

def mkVirtDispatchTag (recvCls methMangled : String) : String :=
  s!"{virtDispatchPrefix}{recvCls}:{methMangled}"

def parseVirtDispatchTag? (tag : String) : Option (String × String) :=
  if tag.startsWith virtDispatchPrefix then
    let rest := (tag.drop virtDispatchPrefix.length).toString
    match rest.splitOn ":" with
    | [rCls, mMang] => some (rCls, mMang)
    | _ => none
  else none

def mkVirtDtorDispatchTag (recvCls : String) : String :=
  s!"{virtDtorDispatchPrefix}{recvCls}"

def parseVirtDtorDispatchTag? (tag : String) : Option String :=
  if tag.startsWith virtDtorDispatchPrefix then
    some (tag.drop virtDtorDispatchPrefix.length).toString
  else none

def isRegOrAbi16B (sym : SymbolTable) (ci : ClassInfo) : Bool :=
  (ci.kind matches .regHandle _) || isTwoRegIntStruct16B sym ci

/-- Look up `(clsCanon, MethodInfo)` across all classes in `sym` by unique `mangledName`. -/
def findMethodByMangled (sym : SymbolTable) (mangled : String) : Option (String × MethodInfo) :=
  sym.classes.toList.findSome? fun (clsNm, ci) =>
    ci.methods.toList.findSome? fun (_, mis) =>
      (mis.find? (·.mangledName == mangled)).map fun mi => (clsNm, mi)

/-- Look up `(clsCanon, CtorInfo)` across all classes in `sym` by unique `mangledName`. -/
def findCtorByMangled (sym : SymbolTable) (mangled : String) : Option (String × CtorInfo) :=
  sym.classes.toList.findSome? fun (clsNm, ci) =>
    (ci.ctors.find? (·.mangledName == mangled)).map fun c => (clsNm, c)

/-- Look up class canonical name owning a destructor mangled name `<cls>__dtor`. -/
def findClassByDtorMangled (sym : SymbolTable) (dtorMangled : String) : Option String :=
  sym.classes.toList.findSome? fun (clsNm, ci) =>
    if ci.dtorMangledName == some dtorMangled then some clsNm else none

/-- Default zero-value expression for a scalar `QualType`. -/
partial def zeroExprForQualType (sym : SymbolTable) (qt : QualType) : CppExpr :=
  match qt.ty with
  | .bool => .boolLit false
  | .ptr _ => .nullptr
  | .fnPtr _ _ => if sym.realFnPtr then .nullptr else .intLit 0 .u true
  | .f64 => .floatLit 0
  | .int false 64 => .intLit 0 .ull true
  | .int true 64 => .intLit 0 .ll true
  | .int false 32 => .intLit 0 .u true
  | .int _ _ => .intLit 0 .none true
  | .enumTag [nm] _ =>
    match sym.enums.get? nm with
    | some ei => zeroExprForQualType sym ei.baseTy
    | none => .intLit 0 .none true
  | _ => .intLit 0 .none true

/-- Check whether `e` is a compile-time constant true expression (mirrors `C0.Layout`). -/
def isConstTrueCpp : CppExpr → Bool
  | .boolLit true => true
  | .intLit v _ _ => v != 0
  | _ => false

/-- Check whether a statement contains an unnested `break` (mirrors `C0.Layout.stmtHasBreak`). -/
partial def cppStmtHasBreak : CppStmt → Bool
  | .breakStmt => true
  | .block ss => ss.any cppStmtHasBreak
  | .ifStmt _ t e? => cppStmtHasBreak t || (e?.map cppStmtHasBreak |>.getD false)
  | .labelStmt _ s => cppStmtHasBreak s
  | _ => false

mutual
  /-- Whether a statement block may fall through to the end (mirrors `C0.Layout`). -/
  partial def cppBlockMayFallThrough (ss : List CppStmt) : Bool :=
    ss.foldl (fun reach st =>
      match st with
      | .labelStmt _ inner => cppStmtMayFallThrough inner
      | _ => reach && cppStmtMayFallThrough st) true

  /-- Whether a statement may fall through normally (mirrors `C0.Layout.stmtMayFallThrough`). -/
  partial def cppStmtMayFallThrough : CppStmt → Bool
    | .retStmt _ | .breakStmt | .continueStmt | .gotoStmt _ => false
    | .ifStmt _ t (some e) => cppStmtMayFallThrough t || cppStmtMayFallThrough e
    | .ifStmt _ _ none => true
    | .whileStmt cond b => !(isConstTrueCpp cond && !cppStmtHasBreak b)
    | .doWhileStmt b cond => !(isConstTrueCpp cond && !cppStmtHasBreak b)
    | .forStmt _ none _ b => cppStmtHasBreak b
    | .forStmt _ (some cond) _ b => !(isConstTrueCpp cond && !cppStmtHasBreak b)
    | .switchStmt _ arms =>
      if !(arms.any (·.hasDefault)) || arms.any (fun a => a.body.any cppStmtHasBreak) then true
      else match arms.getLast? with
        | some last => cppBlockMayFallThrough last.body
        | none => true
    | .block ss => cppBlockMayFallThrough ss
    | .labelStmt _ s => cppStmtMayFallThrough s
    | _ => true
end

/-! ## Shared AST Rewriting & Inspection Helpers (Used by `ClassRaii`) -/

partial def stmtHasThisExpr : CppStmt → Bool
  | .empty | .breakStmt | .continueStmt | .gotoStmt _ | .usingStmt _ => false
  | .block ss => ss.any stmtHasThisExpr
  | .decl _ _ (.expr e) | .autoDecl _ _ e | .structBindDecl _ _ _ e => exprHasThis e
  | .decl _ _ .zeroInit => false
  | .decl _ _ (.ctorArgs es) | .ctorDecl _ _ es | .retStmt es => es.any exprHasThis
  | .assign lv _ e => lvalHasThis lv || exprHasThis e
  | .incDec lv _ => lvalHasThis lv
  | .exprStmt e | .assumeStmt e | .checkStmt e _ | .assertStmt e _
  | .staticAssertStmt e _ | .tryStmt _ _ e | .tryVoidStmt e => exprHasThis e
  | .callStmt tgts _ _ args =>
    args.any exprHasThis || tgts.any fun | .lval lv => lvalHasThis lv | _ => false
  | .ifStmt c t e? | .ifConstexprStmt c t e? =>
    exprHasThis c || stmtHasThisExpr t || (e?.map stmtHasThisExpr |>.getD false)
  | .whileStmt c b | .doWhileStmt b c => exprHasThis c || stmtHasThisExpr b
  | .forStmt i? c? st? b =>
    (i?.map stmtHasThisExpr |>.getD false) || (c?.map exprHasThis |>.getD false) ||
    (st?.map stmtHasThisExpr |>.getD false) || stmtHasThisExpr b
  | .rangeFor _ _ r b => exprHasThis r || stmtHasThisExpr b
  | .switchStmt sc arms =>
    exprHasThis sc || arms.any fun a => a.vals.any exprHasThis || a.body.any stmtHasThisExpr
  | .labelStmt _ s => stmtHasThisExpr s
where
  exprHasThis : CppExpr → Bool
    | .thisExpr => true
    | .cast _ e | .staticCast _ e | .reinterpretCast _ e | .sizeofExpr e
    | .unary _ e | .field e _ | .arrow e _ | .optSome _ e | .stdMove e => exprHasThis e
    | .binary _ l r | .index l r | .spanMake _ l r => exprHasThis l || exprHasThis r
    | .ternary c t f => exprHasThis c || exprHasThis t || exprHasThis f
    | .call _ _ as | .ctorCall _ as | .stdCall _ _ as | .tupleLit as => as.any exprHasThis
    | .methodCall o _ as | .arrowMethodCall o _ as | .callExpr o as =>
      exprHasThis o || as.any exprHasThis
    | .expOk _ _ (some e) | .expErr _ _ e => exprHasThis e
    | _ => false
  lvalHasThis : CppLVal → Bool
    | .var _ => false
    | .deref p | .arrow p _ | .exprDot p _ => exprHasThis p
    | .index a i => exprHasThis a || exprHasThis i
    | .dot b _ => lvalHasThis b

/-- Alpha-rename local variable references using `ren`. -/
partial def renameExpr (ren : Std.HashMap String String) (e : CppExpr) : CppExpr :=
  if ren.isEmpty then e
  else match e with
  | .var nm => .var (ren.getD nm nm)
  | .cast ty s => .cast ty (renameExpr ren s)
  | .staticCast ty s => .staticCast ty (renameExpr ren s)
  | .reinterpretCast ty s => .reinterpretCast ty (renameExpr ren s)
  | .sizeofExpr s => .sizeofExpr (renameExpr ren s)
  | .unary op s => .unary op (renameExpr ren s)
  | .binary op l r => .binary op (renameExpr ren l) (renameExpr ren r)
  | .ternary c t f => .ternary (renameExpr ren c) (renameExpr ren t) (renameExpr ren f)
  | .field b f => .field (renameExpr ren b) f
  | .arrow p f => .arrow (renameExpr ren p) f
  | .index a i => .index (renameExpr ren a) (renameExpr ren i)
  | .call fn isG as => .call fn isG (as.map (renameExpr ren))
  | .methodCall o m as => .methodCall (renameExpr ren o) m (as.map (renameExpr ren))
  | .arrowMethodCall p m as => .arrowMethodCall (renameExpr ren p) m (as.map (renameExpr ren))
  | .ctorCall ty as => .ctorCall ty (as.map (renameExpr ren))
  | .stdMove s => .stdMove (renameExpr ren s)
  | .stdCall fn ts as => .stdCall fn ts (as.map (renameExpr ren))
  | .optSome t v => .optSome t (renameExpr ren v)
  | .expOk t1 t2 v? => .expOk t1 t2 (v?.map (renameExpr ren))
  | .expErr t1 t2 v => .expErr t1 t2 (renameExpr ren v)
  | .spanMake t p l => .spanMake t (renameExpr ren p) (renameExpr ren l)
  | .tupleLit es => .tupleLit (es.map (renameExpr ren))
  | other => other

partial def renameLVal (ren : Std.HashMap String String) (lv : CppLVal) : CppLVal :=
  if ren.isEmpty then lv
  else match lv with
  | .var nm => .var (ren.getD nm nm)
  | .deref p => .deref (renameExpr ren p)
  | .arrow p f => .arrow (renameExpr ren p) f
  | .index a i => .index (renameExpr ren a) (renameExpr ren i)
  | .dot b f => .dot (renameLVal ren b) f
  | .exprDot b f => .exprDot (renameExpr ren b) f

/-- Check whether `target` appears as a local `.var target` reference inside `e`. -/
partial def exprMentionsVar (target : String) : CppExpr → Bool
  | .var nm => nm == target
  | .cast _ s | .staticCast _ s | .reinterpretCast _ s | .sizeofExpr s
  | .unary _ s | .field s _ | .arrow s _ | .stdMove s | .optSome _ s
  | .expErr _ _ s => exprMentionsVar target s
  | .binary _ l r | .index l r | .spanMake _ l r =>
    exprMentionsVar target l || exprMentionsVar target r
  | .ternary c t f =>
    exprMentionsVar target c || exprMentionsVar target t || exprMentionsVar target f
  | .call _ _ as | .ctorCall _ as | .stdCall _ _ as | .tupleLit as =>
    as.any (exprMentionsVar target)
  | .methodCall o _ as | .arrowMethodCall o _ as | .callExpr o as =>
    exprMentionsVar target o || as.any (exprMentionsVar target)
  | .expOk _ _ (some v) => exprMentionsVar target v
  | _ => false

def initMentionsVar (target : String) : CppInitVal → Bool
  | .expr e => exprMentionsVar target e
  | .ctorArgs es => es.any (exprMentionsVar target)
  | .zeroInit => false

def isRaiiDecl (sym : SymbolTable) (ty : QualType) :
    Option (String × String × Option Nat) :=
  if ty.isAnyRef then none
  else match classNameOfQualType? sym ty with
  | some cls =>
    match sym.classes.get? cls with
    | some ci => ci.dtorMangledName.map fun dm => (cls, dm, none)
    | none => none
  | none =>
    match ty.ty with
    | .array elem (some n) =>
      match classNameOfQualType? sym elem with
      | some cls =>
        match sym.classes.get? cls with
        | some ci => ci.dtorMangledName.map fun dm => (cls, dm, some n)
        | none => none
      | none => none
    | _ => none

def isManagedRaiiDecl (sym : SymbolTable) (ty : QualType) (nm : String) :
    Option (String × String × Option Nat) :=
  if nm.startsWith "__cpp_rtmp_" || nm.startsWith "__cpp_rrv_" ||
     nm.endsWith "__mvin" || nm.endsWith "__cpin" then none
  else isRaiiDecl sym ty

/-- Return `some plainTy` iff `(ty, nm)` is a managed local/parameter of an `optional`/`expected`
carrying an 8-byte `.regHandle` RAII payload requiring Pass-4 `__cpp_std_dtor` insertion. -/
def stdDtorTyOfDecl? (sym : SymbolTable) (ty : QualType) (nm : String) : Option QualType :=
  if nm.startsWith "__cpp_rtmp_" || nm.startsWith "__cpp_rrv_" ||
     nm.endsWith "__mvin" || nm.endsWith "__cpin" then none
  else if stdTyNeedsRaiiDtor sym ty then some { ty with isConst := false }
  else none

/-- True iff `ty` requires Pass-4 RAII destruction (class, array of classes, or RAII std type). -/
def isAnyRaiiDecl (sym : SymbolTable) (ty : QualType) : Bool :=
  (isRaiiDecl sym ty).isSome || stdTyNeedsRaiiDtor sym ty

/-- True iff `(ty, nm)` is a managed RAII declaration (class, array, or RAII std type). -/
def isAnyManagedRaiiDecl (sym : SymbolTable) (ty : QualType) (nm : String) : Bool :=
  (isManagedRaiiDecl sym ty nm).isSome || (stdDtorTyOfDecl? sym ty nm).isSome

def isPrefixList (pfx xs : List Nat) : Bool :=
  pfx.length ≤ xs.length && xs.take pfx.length == pfx

/-! ## Pass 5 Core State, Context & SROA Helper Utilities -/

inductive HelperKind : Type
  | ctorVal (clsCanon : String) (ctorMangled : String) (isExt : Bool := false)
  | ctorSroa (clsCanon : String) (ctorMangled : String) (isExt : Bool := false)
  | ctorMem (clsCanon : String) (ctorMangled : String)
  | dtorVal (clsCanon : String) (isExt : Bool := false)
  | dtorSroa (clsCanon : String) (isExt : Bool := false)
  | dtorMem (clsCanon : String)
  | methodVal (clsCanon : String) (methMangled : String) (isExt : Bool := false)
  | methodCVal (clsCanon : String) (methMangled : String) (isExt : Bool := false)
  | methodSroa (clsCanon : String) (methMangled : String) (isExt : Bool := false)
  deriving Repr, BEq, Inhabited

def extWrapNm (isExt : Bool) (base : String) : String :=
  if isExt then s!"__extwrap__{base}" else base

def HelperKind.fnName : HelperKind → String
  | .ctorVal _ m e => extWrapNm e s!"{m}__val"
  | .ctorSroa _ m e => extWrapNm e s!"{m}__sroa"
  | .ctorMem _ m => s!"{m}__mem"
  | .dtorVal c e => extWrapNm e s!"{c}__dtor__val"
  | .dtorSroa c e => extWrapNm e s!"{c}__dtor__sroa"
  | .dtorMem c => s!"{c}__dtor__mem"
  | .methodVal _ m e => extWrapNm e s!"{m}__val"
  | .methodCVal _ m e => extWrapNm e s!"{m}__cval"
  | .methodSroa _ m e => extWrapNm e s!"{m}__sroa"

inductive ThisRep : Type
  | none
  | memThis (clsCanon : String)
  | regThis (clsCanon : String)
  | sroaThis (clsCanon : String) (fields : List (String × QualType))
  deriving Repr, BEq, Inhabited

inductive LocalRep : Type
  | scalar (ty : QualType) (isMemRef : Bool)
  | sroaLocal (clsCanon : String) (fields : List (String × QualType))
  | memLocal (clsCanon : String) (ty : QualType)
  deriving Repr, BEq, Inhabited

structure SroaCtx : Type where
  sym : SymbolTable
  thisRep : ThisRep := .none
  locals : List (String × LocalRep) := []
  /-- Expected pre-Pass-5 return type of the enclosing function/method (when not `retRewrite`). -/
  retTy : Option QualType := none
  /-- Return rewriting mode for synthesized `__val` / `__sroa` ctors and mutating methods. -/
  retRewrite : Option (List CppExpr) := none
  /-- Forbid hoisting mutating calls (inside short-circuit RHS, loop conditions, or `sizeof`). -/
  forbidHoist : Bool := false
  /-- Local class/struct variables forced onto `.memLocal` (`Expr.stackalloc`) due to `&local`. -/
  forceMemLocals : Std.HashSet String := {}
  deriving Inhabited

def SroaCtx.lookupLocal (ctx : SroaCtx) (nm : String) : Option LocalRep :=
  (ctx.locals.find? (·.1 == nm)).map (·.2)

def SroaCtx.pushLocal (ctx : SroaCtx) (nm : String) (rep : LocalRep) : SroaCtx :=
  { ctx with locals := (nm, rep) :: ctx.locals }

structure SroaLowerState : Type where
  freshId : Nat := 0
  seenHelpers : Std.HashSet String := {}
  pendingHelpers : List HelperKind := []
  deriving Inhabited

abbrev SroaM := StateT SroaLowerState (Except String)

def freshTmp (pfx : String) : SroaM String := do
  let st ← get
  set { st with freshId := st.freshId + 1 }
  pure s!"__cpp_{pfx}_{st.freshId}"

def requestHelper (hk : HelperKind) : SroaM Unit := do
  let nm := hk.fnName
  modify fun st =>
    if st.seenHelpers.contains nm then st
    else {
      st with
      seenHelpers := st.seenHelpers.insert nm
      pendingHelpers := st.pendingHelpers ++ [hk]
    }

/-- Collect field access chain `root.f1.f2...` from a `CppExpr`. -/
def collectCppFieldChain : CppExpr → List String → CppExpr × List String
  | .field base fld, acc => collectCppFieldChain base (fld :: acc)
  | root, acc => (root, acc)

/-- Collect field access chain from a `CppLVal`. -/
def collectCppLValChain : CppLVal → List String → CppLVal × List String
  | .dot base fld, acc => collectCppLValChain base (fld :: acc)
  | root, acc => (root, acc)

/-- Resolve a field chain against flattened SROA scalar fields `fields` prefixed by `varPfx`. -/
def resolveSroaFieldChain (varPfx : String) (fields : List (String × QualType))
    (chain : List String) : Option (CppExpr × CppLVal) :=
  let rec go (pre : List String) (rem : List String) : Option (CppExpr × CppLVal) :=
    let key := String.intercalate "__f_" pre
    if fields.any (·.1 == key) then
      let baseE : CppExpr := .var s!"{varPfx}__f_{key}"
      let baseLv : CppLVal := .var s!"{varPfx}__f_{key}"
      let finalE := rem.foldl (fun acc f => .field acc f) baseE
      let finalLv := rem.foldl (fun acc f => .dot acc f) baseLv
      some (finalE, finalLv)
    else
      match rem with
      | [] => none
      | r :: rs => go (pre ++ [r]) rs
  match chain with
  | [] => none
  | c :: cs => go [c] cs

/-- Whether `fn` is a shielded element-reference call (`__cpp0_sh_ref_*`) or a ref-returning fn. -/
def isRefReturningCallFn (sym : SymbolTable) (fn : String) : Bool :=
  if fn.startsWith "__cpp0_sh_ref_" then true
  else match sym.fnByMangled.get? fn with
    | some fi => fi.retTy.isRef
    | none => false

/-- Check whether `e` is a memory-backed lvalue in Pass 5 (safe for `&e` pointer passing). -/
partial def isMemBackedExpr (ctx : SroaCtx) : CppExpr → Bool
  | .var nm =>
    match ctx.lookupLocal nm with
    | some (.scalar ty isMemRef) => isMemRef || (ty.ty matches .array _ _)
    | some (.memLocal _ _) => true
    | _ => false
  | .unary .deref _ | .arrow _ _ | .index _ _ => true
  | .field base _ => isMemBackedExpr ctx base
  | .call [fn] _ _ => isRefReturningCallFn ctx.sym fn
  | _ => false

/-- Check whether an lvalue is rooted at a local `.regHandle` register variable (including
`c0_this` inside a `.regThis` method), where C0 forbids compound `op=` / `++` on `.dot`. -/
def isRegLocalDotLVal (ctx : SroaCtx) (lv : CppLVal) : Bool :=
  match lv with
  | .dot _ _ =>
    let (root, _) := collectCppLValChain lv []
    match root with
    | .var nm =>
      if nm == "c0_this" then
        match ctx.thisRep with | .regThis _ => true | _ => false
      else
        match ctx.lookupLocal nm with
        | some (.scalar ty false) =>
          match classNameOfQualType? ctx.sym ty with
          | some cls =>
            match ctx.sym.classes.get? cls with
            | some ci => isRegOrAbi16B ctx.sym ci
            | none => false
          | none => false
        | _ => false
    | _ => false
  | _ => false

/-- Convert a lowered `CppLVal` (`.dot` chain on a local register var) to `CppExpr`. -/
partial def regDotLValToExpr : CppLVal → CppExpr
  | .var nm => .var nm
  | .dot b f => .field (regDotLValToExpr b) f
  | .arrow p f => .arrow p f
  | .deref p => .unary .deref p
  | .index a i => .index a i
  | .exprDot b f => .field b f

/-- Build a field-access expression `base.f1.f2` from an SROA flattened key `"f1__f_f2"`. -/
def fieldAccessFromSroaKey (base : CppExpr) (key : String) : CppExpr :=
  let parts := key.splitOn "__f_"
  parts.foldl (fun acc f => .field acc f) base

/-- Build an assignable field lvalue `base.f1.f2` from an SROA flattened key `"f1__f_f2"`. -/
def lvalFromSroaKey (base : CppLVal) (key : String) : CppLVal :=
  (key.splitOn "__f_").foldl (fun acc f => .dot acc f) base

/-- Check whether `obj` refers to an SROA local or an SROA subobject of `sroaThis` / SROA local,
returning `(varPfx, clsCanon, subFlatFields)` if so. -/
def findSroaReceiver (ctx : SroaCtx) (obj : CppExpr) :
    Option (String × String × List (String × QualType)) :=
  match obj with
  | .var nm =>
    match ctx.lookupLocal nm with
    | some (.sroaLocal cls flat) => some (nm, cls, flat)
    | _ => none
  | .arrow .thisExpr fld =>
    match ctx.thisRep with
    | .sroaThis clsCanon _ =>
      match ctx.sym.classes.get? clsCanon with
      | some ci =>
        match ci.fields.find? (·.name == fld) with
        | some fi =>
          match classNameOfQualType? ctx.sym fi.ty with
          | some subCls =>
            match ctx.sym.classes.get? subCls with
            | some subCi =>
              match subCi.kind with
              | .sroa subFlat => some (s!"c0_this__f_{fld}", subCls, subFlat)
              | _ => none
            | none => none
          | none => none
        | none => none
      | none => none
    | _ => none
  | .field _ _ =>
    let (root, chain) := collectCppFieldChain obj []
    let walkFieldType (startCls : String) : Option (String × List (String × QualType)) :=
      let rec go (curCls : String) (rem : List String) : Option String :=
        match rem with
        | [] => some curCls
        | f :: rs =>
          match ctx.sym.classes.get? curCls with
          | some ci =>
            match ci.fields.find? (·.name == f) with
            | some fi =>
              match classNameOfQualType? ctx.sym fi.ty with
              | some nextCls => go nextCls rs
              | none => none
            | none => none
          | none => none
      match go startCls chain with
      | some leafCls =>
        match ctx.sym.classes.get? leafCls with
        | some leafCi =>
          match leafCi.kind with
          | .sroa leafFlat => some (leafCls, leafFlat)
          | _ => none
        | none => none
      | none => none
    match root with
    | .var nm =>
      match ctx.lookupLocal nm with
      | some (.sroaLocal startCls _) =>
        (walkFieldType startCls).map fun (leafCls, leafFlat) =>
          (s!"{nm}__f_{String.intercalate "__f_" chain}", leafCls, leafFlat)
      | _ => none
    | .arrow .thisExpr fld0 =>
      match ctx.thisRep with
      | .sroaThis startCls _ =>
        match ctx.sym.classes.get? startCls with
        | some ci =>
          match ci.fields.find? (·.name == fld0) with
          | some fi =>
            match classNameOfQualType? ctx.sym fi.ty with
            | some sub0 =>
              (walkFieldType sub0).map fun (leafCls, leafFlat) =>
                (s!"c0_this__f_{fld0}__f_{String.intercalate "__f_" chain}", leafCls, leafFlat)
            | none => none
          | none => none
        | none => none
      | _ => none
    | _ => none
  | _ => none

/-- Request any helper referenced by a pre-resolved `.call [fn] true args` (e.g. `Cls::init`,
`Cls::destroy`, or temporary `Cls(args)`). -/
def registerDirectCallHelper (sym : SymbolTable) (fn : String) : SroaM Unit := do
  if fn.endsWith "__mem" then
    let stem := (fn.dropEnd 5).toString
    if let some cls := findClassByDtorMangled sym stem then
      requestHelper (.dtorMem cls)
    else if let some (cls, _) := findCtorByMangled sym stem then
      requestHelper (.ctorMem cls stem)
    else if stem.endsWith "__ctor" then
      let cls := (stem.dropEnd 6).toString
      if sym.classes.contains cls then requestHelper (.ctorMem cls stem)
  else if fn.endsWith "__val" then
    let stem := (fn.dropEnd 5).toString
    if let some (cls, ci) := findCtorByMangled sym stem then
      requestHelper (.ctorVal cls stem (!ci.hasBody))
    else if stem.endsWith "__ctor" then
      let cls := (stem.dropEnd 6).toString
      if sym.classes.contains cls then requestHelper (.ctorVal cls stem)
  else if fn.endsWith "__sroa" then
    let stem := (fn.dropEnd 6).toString
    if let some (cls, ci) := findCtorByMangled sym stem then
      requestHelper (.ctorSroa cls stem (!ci.hasBody))
    else if stem.endsWith "__ctor" then
      let cls := (stem.dropEnd 6).toString
      if sym.classes.contains cls then requestHelper (.ctorSroa cls stem)

/-- Access `(ptr->__base...).__vtag` across `depth` inheritance hops (`0` = `ptr->__vtag`). -/
def projectPtrVtagExpr (ptr : CppExpr) (depth : Nat) : CppExpr :=
  if depth == 0 then
    .arrow ptr "__vtag"
  else
    let b0 := CppExpr.arrow ptr "__base"
    let bk := (List.range (depth - 1)).foldl (fun acc _ => .field acc "__base") b0
    .field bk "__vtag"

def resolveDirectCallSroaRet? (sym : SymbolTable) (fn : String) :
    SroaM (Option (List (String × QualType))) := do
  if fn.endsWith "__sroa" then
    let stem := (fn.dropEnd 6).toString
    let cls? :=
      if let some (cls, _) := findCtorByMangled sym stem then some cls
      else if stem.endsWith "__ctor" then some ((stem.dropEnd 6).toString)
      else none
    match cls? with
    | some cls =>
      let isExt := (findCtorByMangled sym stem).any fun (_, c) => !c.hasBody
      requestHelper (.ctorSroa cls stem isExt)
      pure ((sym.classes.get? cls).bind fun ci =>
        if isTwoRegIntStruct16B sym ci then none
        else match ci.kind with | .sroa fl => some fl | _ => none)
    | none => pure none
  else
    pure ((sym.fnByMangled.get? fn).bind fun fi =>
      (sroaFieldsOfValueQual? sym fi.retTy).map (·.2))

def allocSroaTargets (pfx : String) (flat : List (String × QualType)) :
    SroaM (List CppCallTarget × List CppExpr) := do
  let mut tgts : List CppCallTarget := []
  let mut vars : List CppExpr := []
  for (_, t) in flat do
    let tmp ← freshTmp pfx
    tgts := tgts ++ [.decl t tmp]
    vars := vars ++ [.var tmp]
  pure (tgts, vars)

def methodCallSroaRet? (sym : SymbolTable) (meth : String) :
    Option (List (String × QualType)) :=
  (findMethodByMangled sym meth).bind fun (_, mi) =>
    (sroaFieldsOfValueQual? sym mi.retTy).map (·.2)

/-- Look up pre-Pass-5 parameter types for a direct or helper callee `fn`, used to distinguish
by-value `.sroa` parameters from `T&` / `const T&` reference parameters. -/
def expectedParamTysForCallee (sym : SymbolTable) (fn : String) :
    Option (List QualType) :=
  if let some fi := sym.fnByMangled.get? fn then
    some (fi.params.map (·.ty))
  else
    let stem? :=
      if fn.endsWith "__sroa" then some (fn.dropEnd 6).toString
      else if fn.endsWith "__val" then some (fn.dropEnd 5).toString
      else if fn.endsWith "__cval" then some (fn.dropEnd 6).toString
      else none
    match stem? with
    | some stem =>
      if let some (_, ci) := findCtorByMangled sym stem then
        some (ci.params.map (·.ty))
      else if let some (cls, mi) := findMethodByMangled sym stem then
        let thisQt := QualType.plain (.structTag [cls] false)
        some (if mi.isStatic then mi.params.map (·.ty) else thisQt :: mi.params.map (·.ty))
      else none
    | none =>
      if fn.endsWith "__mem" then
        let stem := (fn.dropEnd 5).toString
        if let some (cls, ci) := findCtorByMangled sym stem then
          let ptrQt := QualType.plain (.ptr (QualType.plain (.structTag [cls] false)))
          some (ptrQt :: ci.params.map (·.ty))
        else none
      else none

/-- Expand a local `.sroaLocal`, promoted `.memLocal` (of `.sroa` class), memory-backed `.sroa`
reference, or SROA subobject receiver into its flattened scalar expressions when passed by value. -/
def sroaArgExprsForValue (ctx : SroaCtx) (e : CppExpr) : Option (List CppExpr) :=
  match e with
  | .var nm =>
    match ctx.lookupLocal nm with
    | some (.sroaLocal _ flat) =>
      some (flat.map fun (sf, _) => CppExpr.var s!"{nm}__f_{sf}")
    | some (.memLocal cls _) =>
      match ctx.sym.classes.get? cls with
      | some ci =>
        match ci.kind with
        | .sroa flat => some (flat.map fun (sf, _) => fieldAccessFromSroaKey (.var nm) sf)
        | _ => none
      | none => none
    | some (.scalar qt true) =>
      match sroaFieldsOfValueQual? ctx.sym qt.stripRef with
      | some (_, flat) => some (flat.map fun (sf, _) => fieldAccessFromSroaKey (.var nm) sf)
      | none => none
    | _ => none
  | _ =>
    (findSroaReceiver ctx e).map fun (pfx, _, flat) =>
      flat.map fun (sf, _) => CppExpr.var s!"{pfx}__f_{sf}"

partial def isSroaAddrRoot (sym : SymbolTable) : CppExpr → Bool
  | .unary .deref _ | .arrow _ _ | .index _ _ => true
  | .call [fn] _ _ => isRefReturningCallFn sym fn
  | .field b _ => isSroaAddrRoot sym b
  | _ => false

partial def isSroaVarRoot : CppExpr → Bool
  | .var _ => true
  | .field b _ => isSroaVarRoot b
  | _ => false

def hoistSroaSourceOnce (ctx : SroaCtx) (clsCanon : String) (e : CppExpr) :
    SroaM (List CppStmt × CppExpr) := do
  if isSroaVarRoot e then
    pure ([], e)
  else if isSroaAddrRoot ctx.sym e then
    if ctx.forbidHoist then
      throw (s!"cannot hoist SROA source address of '{clsCanon}' inside short-circuit, " ++
        "loop condition, or 'sizeof' (bind to a local first)")
    let pTmp ← freshTmp "srp"
    let ptrTy := QualType.plain (.ptr { ty := .structTag [clsCanon] false, isConst := true })
    pure ([.decl ptrTy pTmp (.expr (.unary .addrOf e))], .unary .deref (.var pTmp))
  else
    let isSmallReg := match ctx.sym.classes.get? clsCanon with
      | some ci => ci.sizeBytes == 1 || ci.sizeBytes == 2 || ci.sizeBytes == 4 || ci.sizeBytes == 8
      | none => false
    if isSmallReg then
      if ctx.forbidHoist then
        throw (s!"cannot hoist SROA temporary value of '{clsCanon}' inside short-circuit, " ++
          "loop condition, or 'sizeof' (bind to a local first)")
      let vTmp ← freshTmp "srv"
      let clsTy := QualType.plain (.structTag [clsCanon] false)
      pure ([.decl clsTy vTmp (.expr e)], .var vTmp)
    else
      pure ([], e)

/-- Assignable lvalue `(ptr->__base...).__vtag` across `depth` hops. -/
def projectPtrVtagLVal (ptr : CppExpr) (depth : Nat) : CppLVal :=
  if depth == 0 then
    .arrow ptr "__vtag"
  else
    let b0 := CppLVal.arrow ptr "__base"
    let bk := (List.range (depth - 1)).foldl (fun acc _ => .dot acc "__base") b0
    .dot bk "__vtag"

/-- Project a pointer `ptr` of static class `subCls` to `&(ptr->__base...)` of `baseCls`. -/
def projectPtrToBase (sym : SymbolTable) (ptr : CppExpr) (subCls baseCls : String) :
    CppExpr :=
  match baseChainDepth sym subCls baseCls with
  | some (d + 1) =>
    let b0 := CppExpr.arrow ptr "__base"
    let bk := (List.range d).foldl (fun acc _ => .field acc "__base") b0
    .unary .addrOf bk
  | _ => ptr

def isDuplicablePtrExpr : CppExpr → Bool
  | .var _ | .unary .addrOf (.var _) => true
  | _ => false

def flattenSroaParamList (sym : SymbolTable) (params : List ParamDecl) : List ParamDecl :=
  params.flatMap fun p =>
    match sroaFieldsOfValueQual? sym p.ty with
    | some (_, flat) =>
      flat.map fun (sf, t) =>
        { ty := t, name := p.name.map fun nm => s!"{nm}__f_{sf}" }
    | none => [p]

def flattenSroaRetQual (sym : SymbolTable) (retTy : QualType) : QualType :=
  match sroaFieldsOfValueQual? sym retTy with
  | some (_, flat) =>
    match flat with
    | [(_, t0)] => t0
    | _ => QualType.plain (.tuple (flat.map (·.2)))
  | none => retTy

def flattenRetElemTys (sym : SymbolTable) (retTy : QualType) : List QualType :=
  if retTy.ty == .void then []
  else match sroaFieldsOfValueQual? sym retTy with
    | some (_, flat) => flat.map (·.2)
    | none => [retTy]

def initLocalsFromParams (sym : SymbolTable) (fnName? : Option String)
    (params : List ParamDecl) (paramIdxOff : Nat := 0)
    (forceMemLocals : Std.HashSet String := {}) : List (String × LocalRep) :=
  ((List.range params.length).zip params).foldr (fun (idx, p) acc =>
    match p.name with
    | some nm =>
      match sroaFieldsOfValueQual? sym p.ty with
      | some (cls, flat) => (nm, .sroaLocal cls flat) :: acc
      | none =>
        let isMem := match p.ty.ty with
          | .ref inner =>
            match fnName? with
            | some fnName => fnParamRefAbiAt sym fnName (idx + paramIdxOff) inner == .memPtr
            | none => refAbiOf sym inner.isConst false inner.ty == .memPtr
          | _ => isPromotableLocalQualTy sym p.ty && forceMemLocals.contains nm
        (nm, .scalar p.ty isMem) :: acc
    | none => acc) []

/-- Find the `CtorDecl` corresponding to `ctorMangled` (or synthesize implicit default ctor). -/
def lookupCtorDecl (cd : ClassDecl) (ci : ClassInfo) (ctorMangled : String) :
    Except String CtorDecl :=
  match (ci.ctors.zip cd.ctors).find? (fun (info, _) => info.mangledName == ctorMangled) with
  | some (_, decl) => pure decl
  | none =>
    if ci.ctors.isEmpty && ctorMangled == s!"{ci.canonName}__ctor" then
      pure { className := ci.canonName, params := [], inits := [], body := some [] }
    else
      throw s!"constructor '{ctorMangled}' not found in class '{ci.canonName}'"

/-- Find the `MethodDecl` corresponding to `methMangled` inside `cd`. -/
def lookupMethodDecl (cd : ClassDecl) (ci : ClassInfo) (methMangled : String) :
    Except String (MethodInfo × MethodDecl) := do
  let allInfos : List MethodInfo := ci.methods.toList.foldl (fun acc (_, xs) => acc ++ xs) []
  let some mi := allInfos.find? (·.mangledName == methMangled)
    | throw s!"method '{methMangled}' not found in ClassInfo '{ci.canonName}'"
  let sameParamTys (ps1 ps2 : List ParamDecl) : Bool :=
    ps1.length == ps2.length && (ps1.zip ps2).all fun (a, b) => a.ty == b.ty
  let sameMis := (ci.methods.getD mi.methodName []).filter fun m =>
    m.isConst == mi.isConst && m.isStatic == mi.isStatic && sameParamTys m.params mi.params
  let occIdx := (sameMis.findIdx? (·.mangledName == methMangled)).getD 0
  let sameMds := cd.methods.filter fun m =>
    m.name == mi.methodName && m.isConst == mi.isConst &&
    m.isStatic == mi.isStatic && sameParamTys m.params mi.params
  let some md := sameMds[occIdx]?
    | throw s!"method declaration '{methMangled}' not found in ClassDecl '{ci.canonName}'"
  pure (mi, md)

/-- Ensure a void `static inline` function ends with a single tail `return;` (when no internal
returns exist) so `C0.Lower.inlineFunction` takes its zero-group fast path. -/
def ensureFastInlineVoidRet (stmts : List CppStmt) : List CppStmt :=
  match stmts.getLast? with
  | some (.retStmt _) => stmts
  | _ => if cppBlockMayFallThrough stmts then stmts ++ [.retStmt []] else stmts

def helperInlineFlags (attr : CppInlineAttr) : Bool × CppInlineAttr :=
  let isForbidInl := attr == .noinline || attr == .cold
  (!isForbidInl, attr)

partial def collectFnCallsInExpr : CppExpr → List String
  | .cast _ s | .staticCast _ s | .reinterpretCast _ s | .sizeofExpr s
  | .unary _ s | .stdMove s | .field s _ | .arrow s _ => collectFnCallsInExpr s
  | .binary _ a b | .index a b | .spanMake _ a b =>
    collectFnCallsInExpr a ++ collectFnCallsInExpr b
  | .ternary c t f =>
    collectFnCallsInExpr c ++ collectFnCallsInExpr t ++ collectFnCallsInExpr f
  | .call [fn] _ as => fn :: as.flatMap collectFnCallsInExpr
  | .call _ _ as | .ctorCall _ as | .stdCall _ _ as | .tupleLit as =>
    as.flatMap collectFnCallsInExpr
  | .methodCall o _ as | .arrowMethodCall o _ as =>
    collectFnCallsInExpr o ++ as.flatMap collectFnCallsInExpr
  | .optSome _ v | .expErr _ _ v => collectFnCallsInExpr v
  | .expOk _ _ v? => match v? with | some v => collectFnCallsInExpr v | none => []
  | _ => []

partial def collectFnCallsInStmts (ss : List CppStmt) : List String :=
  ss.flatMap fun s => match s with
    | .block xs => collectFnCallsInStmts xs
    | .decl _ _ (.expr e) | .autoDecl _ _ e | .structBindDecl _ _ _ e => collectFnCallsInExpr e
    | .decl _ _ (.ctorArgs es) | .ctorDecl _ _ es | .retStmt es =>
      es.flatMap collectFnCallsInExpr
    | .assign _ _ e | .exprStmt e | .assumeStmt e | .checkStmt e _ | .assertStmt e _
    | .staticAssertStmt e _ => collectFnCallsInExpr e
    | .callStmt _ [fn] _ as => fn :: as.flatMap collectFnCallsInExpr
    | .callStmt _ _ _ as => as.flatMap collectFnCallsInExpr
    | .ifStmt c t e? =>
      collectFnCallsInExpr c ++ collectFnCallsInStmts [t] ++
      (match e? with | some e => collectFnCallsInStmts [e] | none => [])
    | .whileStmt c b | .doWhileStmt b c =>
      collectFnCallsInExpr c ++ collectFnCallsInStmts [b]
    | .forStmt i? c? st? b =>
      (match i? with | some i => collectFnCallsInStmts [i] | none => []) ++
      (match c? with | some c => collectFnCallsInExpr c | none => []) ++
      (match st? with | some st => collectFnCallsInStmts [st] | none => []) ++
      collectFnCallsInStmts [b]
    | .switchStmt sc arms =>
      collectFnCallsInExpr sc ++ arms.flatMap fun a => collectFnCallsInStmts a.body
    | .labelStmt _ inner => collectFnCallsInStmts [inner]
    | _ => []

/-- Emit synthesized helpers in strict dependency post-order (callees before callers). -/
def topoOrderHelperDecls (helpers : List FnDecl) : List CppDecl := Id.run do
  let mut byName : Std.HashMap String FnDecl := {}
  for fn in helpers do
    byName := byName.insert fn.name fn
  let mut state : Std.HashMap String Nat := {} -- 1 = visiting, 2 = done
  let mut out : List CppDecl := []
  for fn in helpers do
    if state.getD fn.name 0 == 0 then
      let mut stack : List (String × Bool) := [(fn.name, false)]
      while !stack.isEmpty do
        match stack with
        | [] => break
        | (cur, true) :: rest =>
          stack := rest
          if state.getD cur 0 != 2 then
            state := state.insert cur 2
            if let some f := byName.get? cur then
              out := out ++ [.fnDecl f]
        | (cur, false) :: rest =>
          stack := rest
          let st := state.getD cur 0
          if st == 0 then
            state := state.insert cur 1
            if let some f := byName.get? cur then
              let callees := collectFnCallsInStmts (f.body.getD [])
              let deps := callees.filter (fun c => byName.contains c && state.getD c 0 == 0)
              stack := (deps.map (·, false)) ++ [(cur, true)] ++ rest
  return out

end LeanQbe.T.Frontend.C0.Cpp
