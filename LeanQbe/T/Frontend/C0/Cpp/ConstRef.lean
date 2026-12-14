/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Layout
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Parser
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import LeanQbe.T.Frontend.C0.Cpp.Abi16B
public import LeanQbe.T.Frontend.C0.Cpp.StackAllocPrep
public import LeanQbe.T.Frontend.C0.Cpp.ConstRefAlias
public import LeanQbe.T.Frontend.C0.Cpp.ConstRefCompat
import LeanQbe.T.Frontend.C0.Cpp.AstMap
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# C++0 Type Inference (`auto`), `const` Checking, `ResolveHooks` & Two-Tier `T&` Lowering

Implements Passes 3 and 6 of the C++0 compilation pipeline:
* `ResolveHooks`: clean extension record allowing PR-CPP-2 (`ClassRaii`) and PR-CPP-3
  (`OverloadStd`) to plug class member lookup, visibility, constructors, overloads,
  operators, and builtin value templates into Pass 3 with zero edits to `ConstRef.lean`.
* `checkAndResolveBodies` (Pass 3): single-pass bottom-up `auto` / `const auto` / `auto &` /
  `auto *` / `auto [a, b]` deduction, East+West `const` enforcement, `nullptr`,
  `static_cast` / `reinterpret_cast`, `enum class` strong typing, and dangling-ref lint.
* `lowerRefsAndEmitC0` (Pass 6): exact two-tier reference ABI lowering (`≤ 8B` `const T &`
  → register value; `> 8B` `const T &`, mutable `T &`, and `T &` returns → `T *`) emitting
  a pure `C0.TranslationUnit`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

private def c0F64BuiltinRetTy? : String → Option QualType
  | "c0_f64_abs" | "c0_f64_sqrt" | "c0_f64_fma"
  | "c0_f64_min" | "c0_f64_max" => some (QualType.plain .f64)
  | _ => none

private partial def isLocalNonMemRef (ctx : CheckCtx) : CppExpr → Option String
  | .var nm =>
    match ctx.lookupLocal nm with
    | some lv =>
      if (!lv.isParam || !lv.ty.isRef) && (!lv.ty.isRef || !lv.isMemBacked || lv.pointsToLocal) then
        some nm
      else none
    | none => none
  | .field base _ => isLocalNonMemRef ctx base
  | .ternary _ t f => isLocalNonMemRef ctx t <|> isLocalNonMemRef ctx f
  | .unary .deref (.unary .addrOf sub) => isLocalNonMemRef ctx sub
  | .index arr _ =>
    match arr with
    | .var nm =>
      match ctx.lookupLocal nm with
      | some lv =>
        if !lv.isParam && (lv.ty.stripRef.ty matches .array _ _) then some nm else none
      | none => none
    | _ => isLocalNonMemRef ctx arr
  | _ => none

partial def isConstTableRootedExpr (ctx : CheckCtx) : CppExpr → Bool
  | .var nm =>
    ctx.sym.constTables.contains nm ||
    (ctx.lookupLocal nm).map (·.pointsToConstTable) == some true
  | .cast _ s | .staticCast _ s | .reinterpretCast _ s | .stdMove s
  | .unary .addrOf s | .unary .deref s | .unary .neg s | .unary .pos s | .unary .bitnot s
  | .field s _ | .arrow s _ =>
    isConstTableRootedExpr ctx s
  | .index a _ => isConstTableRootedExpr ctx a
  | .spanMake _ p _ => isConstTableRootedExpr ctx p
  | .optSome _ v => isConstTableRootedExpr ctx v
  | .expOk _ _ (some v) | .expErr _ _ v => isConstTableRootedExpr ctx v
  | .binary op l r =>
    match op with
    | .eq | .ne | .lt | .le | .gt | .ge | .logand | .logor => false
    | _ => isConstTableRootedExpr ctx l || isConstTableRootedExpr ctx r
  | .ternary _ t f => isConstTableRootedExpr ctx t || isConstTableRootedExpr ctx f
  | .stdCall fn _ args =>
    (fn == "min" || fn == "max" || fn == "clamp" ||
     fn == "__cpp_min" || fn == "__cpp_max" || fn == "__cpp_clamp" ||
     fn.startsWith "__cpp_span_" || fn.startsWith "__cpp_opt_" ||
     fn.startsWith "__cpp_exp_") &&
    args.any (isConstTableRootedExpr ctx)
  | .call [fn] _ args =>
    fn.startsWith "__cpp0_dyncast__:" && args.any (isConstTableRootedExpr ctx)
  | _ => false

private partial def isConstTableRootedLVal (ctx : CheckCtx) : CppLVal → Bool
  | .var nm =>
    ctx.sym.constTables.contains nm ||
    (ctx.lookupLocal nm).map (·.pointsToConstTable) == some true
  | .deref p | .arrow p _ | .exprDot p _ => isConstTableRootedExpr ctx p
  | .index a _ => isConstTableRootedExpr ctx a
  | .dot b _ => isConstTableRootedLVal ctx b

private def isConstPtrOrArrVal (sym : SymbolTable) (qt : QualType) : Bool :=
  match unwrapUnscopedEnum sym qt.ty with
  | .ptr inner => inner.isConst || qualTypeHasConstPointee sym inner
  | .array elem _ => qt.isConst || elem.isConst || qualTypeHasConstPointee sym elem
  | _ => qualTypeHasConstPointee sym qt

private partial def ptrTargetHasNonConstLevel (qt : QualType) : Bool :=
  if !qt.isConst then true
  else match qt.ty with
    | .ptr inner => ptrTargetHasNonConstLevel inner
    | _ => false

public def checkNoMutableConstTableCast (ctx : CheckCtx) (rty : QualType)
    (ts : TypedExpr) : Except String Unit := do
  let srcVal := ts.ty.stripRef
  let srcTy := unwrapUnscopedEnum ctx.sym srcVal.ty
  let tgtTy := unwrapUnscopedEnum ctx.sym rty.ty
  if isConstTableRootedExpr ctx ts.expr then
    let srcHasConst := (srcTy matches .ptr _ | .array _ _) ||
      qualTypeHasConstPointee ctx.sym srcVal
    if srcHasConst then
      match tgtTy with
      | .int _ _ | .enumTag _ _ =>
        throw ("cannot cast read-only constant table pointer/handle to integer/enum " ++
          "(breaks immutable rodata safety)")
      | _ =>
        if srcTy != tgtTy && !(rty.ty matches .ptr _ | .ref _ | .rvalRef _) &&
            qualTypeHasWritableOrInt ctx.sym rty then
          throw ("cannot cast read-only constant table handle to writable/integer value " ++
            "(breaks immutable rodata safety)")
    match rty.ty with
    | .ptr inner | .ref inner | .rvalRef inner =>
      if ptrTargetHasNonConstLevel inner then
        throw (s!"cannot cast read-only constant table to non-const pointer/reference " ++
          s!"{repr rty} (breaks immutable rodata safety)")
      if qualTypeHasMutableOrPtrToMutable ctx.sym inner then
        throw (s!"cannot cast read-only constant table to pointer/reference to " ++
          s!"{repr inner} containing a 'mutable' or writable field")
    | _ => pure ()
  if ts.fromConstPtrInt then
    match rty.ty with
    | .ptr _ | .ref _ | .rvalRef _ =>
      throw ("cannot cast integer derived from 'const' pointer back to pointer/reference " ++
        "(breaks immutable safety)")
    | _ => pure ()

private def canCarryConstTablePtr (qt : QualType) : Bool :=
  match qt.ty with
  | .ptr _ | .ref _ | .rvalRef _ | .span _ | .int _ 64 | .enumTag _ _ => true
  | _ => false

private def markLocalConstTable (ctx : CheckCtx) (nm : String) : CheckCtx :=
  let rec go : List LocalVarInfo → List LocalVarInfo
    | [] => []
    | lv :: rest =>
      if lv.name == nm then { lv with pointsToConstTable := true } :: rest
      else lv :: go rest
  { ctx with locals := go ctx.locals }

private def markLocalFromConstPtrInt (ctx : CheckCtx) (nm : String) : CheckCtx :=
  let rec go : List LocalVarInfo → List LocalVarInfo
    | [] => []
    | lv :: rest =>
      if lv.name == nm then { lv with fromConstPtrInt := true } :: rest
      else lv :: go rest
  { ctx with locals := go ctx.locals }

private def mergeOuterTaintCtx (outer inner : CheckCtx) : CheckCtx :=
  let dropN := inner.locals.length - outer.locals.length
  let outerSnap := inner.locals.drop dropN
  if outerSnap.length != outer.locals.length then outer
  else
    { outer with
      locals := (outer.locals.zip outerSnap).map fun (o, i) =>
        { o with
          pointsToConstTable := o.pointsToConstTable || i.pointsToConstTable
          fromConstPtrInt := o.fromConstPtrInt || i.fromConstPtrInt } }

private def checkNoConstPunUnionFields (sym : SymbolTable) (desc : String)
    (flds : List CppFieldDecl) : Except String Unit := do
  let indexed := flds.zipIdx
  let bad := indexed.any fun (f1, i) =>
    qualTypeHasConstPointee sym f1.ty &&
    indexed.any fun (f2, j) => i != j && qualTypeHasWritableOrInt sym f2.ty
  if bad then
    throw (s!"union '{desc}' cannot mix const-pointee pointer/span/ref member with " ++
      "writable pointer/span or integer member (breaks const safety)")

private partial def checkNoConstPunUnionInQual (sym : SymbolTable) (desc : String)
    (qt : QualType) : Except String Unit := do
  match qt.ty with
  | .anonAggregate isU flds =>
    if isU then checkNoConstPunUnionFields sym desc flds
    for f in flds do
      checkNoConstPunUnionInQual sym desc f.ty
  | .array e _ | .optional e | .span e | .uniquePtr e | .boringArray e
  | .inplaceVector e _ | .ptr e | .ref e | .rvalRef e =>
    checkNoConstPunUnionInQual sym desc e
  | .expected ok err =>
    checkNoConstPunUnionInQual sym desc ok
    checkNoConstPunUnionInQual sym desc err
  | .tuple ts =>
    for t in ts do
      checkNoConstPunUnionInQual sym desc t
  | _ => pure ()

private def resolveFnOrTableRef? (ctx : CheckCtx) (canon label : String) :
    Except String (Option TypedExpr) := do
  if let some (elemTy, len) := ctx.sym.constTables.get? canon then
    return some {
      expr := .var canon
      ty := QualType.mkConst (.array { elemTy with isConst := true } (some len))
      isLVal := true, isMemBacked := true
    }
  let cands := ctx.sym.fnOverloads.getD canon []
  match cands with
  | [fi] =>
    let ps := fi.params.map fun p => normFnPtrParamTy p.ty
    let rt := normFnPtrRetTy fi.retTy
    validateFnTargetForSig ctx.sym fi.mangledName rt ps s!"function reference '{label}'"
    return some {
      expr := mkFnRefExpr (fnPtrSigKey rt ps) fi.mangledName
      ty := QualType.plain (.fnPtr rt ps)
    }
  | _ :: _ :: _ =>
    return some {
      expr := .var canon
      ty := QualType.plain (.named [fnOvSetTag, canon] false)
    }
  | [] => pure none

private def resolveQualStaticMethodRef? (ctx : CheckCtx) (path : List String) (isG : Bool) :
    Except String (Option TypedExpr) := do
  if path.length < 2 then return none
  let clsPath := path.dropLast
  let methNm := path.getLast!
  let some clsCanon ← resolveClassInScope ctx.sym ctx.curNs ctx.curUsings clsPath isG
    | return none
  let some ci := ctx.sym.classes.get? clsCanon | return none
  let cands := ci.methods.getD methNm []
  if cands.isEmpty then return none
  let statics := cands.filter (·.isStatic)
  match statics with
  | [] =>
    throw (s!"cannot form function pointer to non-static member function " ++
      s!"'{clsCanon}::{methNm}' (pointer-to-member functions are unsupported)")
  | [mi] =>
    checkMemberAccess ctx.sym ctx.enclosingClass clsCanon mi.access
      s!"static method '{clsCanon}::{methNm}'"
    let ps := mi.params.map fun p => normFnPtrParamTy p.ty
    let rt := normFnPtrRetTy mi.retTy
    validateFnTargetForSig ctx.sym mi.mangledName rt ps s!"static method '{clsCanon}::{methNm}'"
    pure (some {
      expr := mkFnRefExpr (fnPtrSigKey rt ps) mi.mangledName
      ty := QualType.plain (.fnPtr rt ps)
    })
  | _ =>
    pure (some {
      expr := .qualVar [clsCanon, methNm] false
      ty := QualType.plain (.named [methodOvSetTag, clsCanon, methNm] false)
    })

private def isMemOnlyStackQualTy (sym : SymbolTable) (qt : QualType) : Bool :=
  if qt.isAnyRef then false
  else match qt.ty with
  | .array _ _ => true
  | .structTag [nm] _ | .unionTag [nm] _ | .named [nm] _ =>
    match sym.classes.get? nm with
    | some ci => ci.kind == .memOnly
    | none => false
  | _ => false

private partial def validateCppLocalArrayDims (nm : String) (qt : QualType) :
    Except String Unit := do
  match qt.ty with
  | .array elem (some n) =>
    if n == 0 then throw s!"local array '{nm}' length must be positive"
    validateCppLocalArrayDims nm elem
  | .array _ none =>
    throw s!"local array '{nm}' requires an explicit constant length"
  | _ => pure ()

private partial def ternaryBranchHasMemAccess (ctx : CheckCtx) : CppExpr → Bool
  | .unary .deref _ | .arrow _ _ | .index _ _ => true
  | .var nm => (ctx.lookupLocal nm).map (·.isMemBacked) == some true
  | .field b _ => ternaryBranchHasMemAccess ctx b
  | .ternary _ t f => ternaryBranchHasMemAccess ctx t || ternaryBranchHasMemAccess ctx f
  | _ => false

/-! ## Pass 3: Bottom-Up Expression & Statement Checker -/

mutual
  /-- Type-check and rewrite a single expression bottom-up using `hooks`. -/
  public partial def checkExpr (hooks : ResolveHooks) (ctx : CheckCtx) (e : CppExpr) :
      Except String TypedExpr := do
    match e with
    | .intLit v suf isDec =>
      let ct := cppTypeOfC0Int (intLitType v suf isDec)
      pure { expr := e, ty := QualType.plain ct }
    | .floatLit _ => pure { expr := e, ty := QualType.plain .f64 }
    | .boolLit _ => pure { expr := e, ty := QualType.plain .bool }
    | .nullptr => pure { expr := .nullptr, ty := QualType.plain .nullptrTy }
    | .thisExpr =>
      match ctx.enclosingClass with
      | some cls =>
        let inner : QualType := { ty := .structTag [cls] false, isConst := ctx.thisIsConst }
        let ptrTy := QualType.plain (.ptr inner)
        pure { expr := .thisExpr, ty := ptrTy, isLVal := false, isMemBacked := false }
      | none => throw "'this' is only valid inside a non-static member function"
    | .var nm =>
      if let some lv := ctx.lookupLocal nm then
        return {
          expr := .var nm, ty := lv.ty, isLVal := lv.isLVal, isMemBacked := lv.isMemBacked
          fromConstPtrInt := lv.fromConstPtrInt
        }
      if let some hooked ← hooks.resolveUnqualIdent ctx nm then
        return hooked
      if let some (cty, val) ← resolveConstInScope ctx.sym ctx.curNs ctx.curUsings [nm] false then
        return { expr := mkConstLiteralExpr ctx.sym cty val, ty := cty, isLVal := false }
      if let some canon ← resolveFnStemInScope ctx.sym ctx.curNs ctx.curUsings [nm] false then
        if let some hit ← resolveFnOrTableRef? ctx canon nm then
          return hit
      throw s!"unbound identifier '{nm}'"
    | .qualVar path isG =>
      if let some (cty, val) ← resolveConstInScope ctx.sym ctx.curNs ctx.curUsings path isG then
        return { expr := mkConstLiteralExpr ctx.sym cty val, ty := cty, isLVal := false }
      if let some canon ← resolveFnStemInScope ctx.sym ctx.curNs ctx.curUsings path isG then
        if let some hit ← resolveFnOrTableRef? ctx canon (String.intercalate "::" path) then
          return hit
      if let some hit ← resolveQualStaticMethodRef? ctx path isG then
        return hit
      throw s!"unbound qualified identifier '{String.intercalate "::" path}'"
    | .cast ty sub =>
      let rty ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings ty
      let ts ← checkExpr hooks ctx sub
      checkCastCompat ctx.sym "C-style cast" false rty ts ctx.enclosingClass
      checkNoMutableConstTableCast ctx rty ts
      if let .fnPtr retTy paramTys := rty.ty then
        let ce ← tryCoerceToFnPtr ctx.sym retTy paramTys ts "C-style cast" ctx.enclosingClass
        return { expr := ce, ty := rty }
      let cpi := ts.fromConstPtrInt ||
        (isConstPtrOrArrVal ctx.sym ts.ty.stripRef &&
          (unwrapUnscopedEnum ctx.sym rty.ty matches .int _ _ | .enumTag _ _))
      pure { expr := .cast rty ts.expr, ty := rty, fromConstPtrInt := cpi }
    | .staticCast ty sub =>
      let rty ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings ty
      let ts ← checkExpr hooks ctx sub
      checkCastCompat ctx.sym "static_cast" false rty ts ctx.enclosingClass
      checkNoMutableConstTableCast ctx rty ts
      if let .fnPtr retTy paramTys := rty.ty then
        let ce ← tryCoerceToFnPtr ctx.sym retTy paramTys ts "static_cast" ctx.enclosingClass
        return { expr := ce, ty := rty }
      let cpi := ts.fromConstPtrInt ||
        (isConstPtrOrArrVal ctx.sym ts.ty.stripRef &&
          (unwrapUnscopedEnum ctx.sym rty.ty matches .int _ _ | .enumTag _ _))
      pure { expr := .cast rty ts.expr, ty := rty, fromConstPtrInt := cpi }
    | .reinterpretCast ty sub =>
      let rty ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings ty
      let ts ← checkExpr hooks ctx sub
      checkCastCompat ctx.sym "reinterpret_cast" true rty ts ctx.enclosingClass
      checkNoMutableConstTableCast ctx rty ts
      let cpi := ts.fromConstPtrInt ||
        (isConstPtrOrArrVal ctx.sym ts.ty.stripRef &&
          (unwrapUnscopedEnum ctx.sym rty.ty matches .int _ _ | .enumTag _ _))
      pure { expr := .cast rty ts.expr, ty := rty, fromConstPtrInt := cpi }
    | .sizeofTy ty =>
      let rty ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings ty
      pure { expr := .sizeofTy rty, ty := QualType.plain CppType.u64 }
    | .alignofTy ty =>
      let rty ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings ty
      let c0ty ← qualTypeToLayoutC0Type ctx.sym rty
      let (_, al) ← typeSizeAlign (buildCppLayoutEnv ctx.sym) c0ty
      pure { expr := .intLit (Int.ofNat al) .ull true, ty := QualType.plain CppType.u64 }
    | .sizeofExpr sub =>
      let ts ← checkExpr hooks { ctx with inUnevaluated := true } sub
      let innerTy := ts.ty.stripRef
      let expr' := match innerTy.ty with
        | .nullptrTy => .sizeofTy (QualType.plain (.ptr (QualType.plain .void)))
        | .bool | .int _ _ | .f64 | .ptr _ | .fnPtr _ _ | .enumTag _ _
        | .structTag [_] _ | .unionTag [_] _ | .named [_] _ | .array _ (some _) =>
          .sizeofTy innerTy
        | _ => .sizeofExpr ts.expr
      pure { expr := expr', ty := QualType.plain CppType.u64 }
    | .offsetof ty fld =>
      let rty ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings ty
      pure { expr := .offsetof rty fld, ty := QualType.plain CppType.u64 }
    | .unary op sub =>
      let ts ← checkExpr hooks ctx sub
      if let some hooked ← hooks.resolveUnaryOp ctx op ts then
        return hooked
      let sVal := ts.ty.stripRef
      let sTy := unwrapUnscopedEnum ctx.sym sVal.ty
      match op with
      | .deref =>
        match sTy with
        | .ptr inner =>
          pure { expr := .unary .deref ts.expr, ty := inner, isLVal := true, isMemBacked := true }
        | _ => throw s!"cannot dereference non-pointer type {repr sTy}"
      | .addrOf =>
        if ts.fromConstPtrInt && !ctx.inUnevaluated then
          throw ("cannot take address of integer derived from 'const' pointer " ++
            "(breaks immutable safety)")
        if ts.ty.isRef then
          let inner := ts.ty.stripRef
          if !ts.isMemBacked && !ctx.inUnevaluated then
            throw "cannot take address of register-ABI 'const T &' (<=8B value reference)"
          else
            pure { expr := .unary .addrOf ts.expr, ty := QualType.plain (.ptr inner) }
        else if !ts.isLVal then
          throw "cannot take address of rvalue"
        else if !ts.isMemBacked && !ctx.inUnevaluated then
          throw "cannot take address of local variable in C++0 (C0 has no stack alloca)"
        else
          pure { expr := .unary .addrOf ts.expr, ty := QualType.plain (.ptr sVal) }
      | .lognot =>
        if let some condConv ← hooks.resolveCondConv ctx ts then
          return { expr := .unary .lognot condConv.expr, ty := QualType.plain .bool }
        if (scopedEnumInfo? ctx.sym sTy).isSome then
          throw "cannot apply '!' to scoped enum; compare explicitly or use static_cast"
        pure { expr := .unary .lognot ts.expr, ty := QualType.plain .bool }
      | .neg | .pos | .bitnot =>
        if (scopedEnumInfo? ctx.sym sTy).isSome then
          throw "cannot apply arithmetic/bitwise unary operator to scoped enum"
        let rty := if sTy == .f64 then .f64 else intPromoteExact sTy
        pure { expr := .unary op ts.expr, ty := QualType.plain rty,
               fromConstPtrInt := ts.fromConstPtrInt }
    | .binary op lhs rhs =>
      let tl ← checkExpr hooks ctx lhs
      let tr ← checkExpr hooks ctx rhs
      if let some hooked ← hooks.resolveBinaryOp ctx op tl tr then
        return hooked
      let lt := unwrapUnscopedEnum ctx.sym tl.ty.stripRef.ty
      let rt := unwrapUnscopedEnum ctx.sym tr.ty.stripRef.ty
      -- Scoped enum comparison only between identical scoped enum types
      if (scopedEnumInfo? ctx.sym lt).isSome || (scopedEnumInfo? ctx.sym rt).isSome then
        if lt != rt then
          throw s!"incompatible operands involving scoped enum: {repr lt} vs {repr rt}"
        match op with
        | .eq | .ne | .lt | .le | .gt | .ge =>
          return { expr := .binary op tl.expr tr.expr, ty := QualType.plain .bool }
        | _ =>
          throw ("arithmetic/bitwise operators are disallowed on scoped " ++
            "'enum class' (use static_cast)")
      -- `nullptr` only compares with pointers or `nullptr` via `==` / `!=`
      if lt == .nullptrTy || rt == .nullptrTy then
        match op with
        | .eq | .ne =>
          let ok := (lt == .nullptrTy && (rt == .nullptrTy || (rt matches .ptr _))) ||
                    (rt == .nullptrTy && (lt == .nullptrTy || (lt matches .ptr _)))
          if !ok then throw "can only compare 'nullptr' with a pointer type"
          return { expr := .binary op tl.expr tr.expr, ty := QualType.plain .bool }
        | _ => throw "invalid operator applied to 'nullptr'"
      match op with
      | .eq | .ne | .lt | .le | .gt | .ge =>
        pure { expr := .binary op tl.expr tr.expr, ty := QualType.plain .bool }
      | .logand | .logor =>
        let l' ← (hooks.resolveCondConv ctx tl).map (·.getD tl)
        let r' ← (hooks.resolveCondConv ctx tr).map (·.getD tr)
        pure { expr := .binary op l'.expr r'.expr, ty := QualType.plain .bool }
      | .shl | .shr =>
        pure { expr := .binary op tl.expr tr.expr, ty := QualType.plain (intPromoteExact lt),
               fromConstPtrInt := tl.fromConstPtrInt || tr.fromConstPtrInt }
      | .add =>
        match lt, rt with
        | .ptr _, _ =>
          if tl.fromConstPtrInt || tr.fromConstPtrInt then
            throw ("cannot use integer derived from 'const' pointer in pointer arithmetic " ++
              "(breaks immutable safety)")
          pure { expr := .binary .add tl.expr tr.expr, ty := QualType.plain lt }
        | _, .ptr _ =>
          if tl.fromConstPtrInt || tr.fromConstPtrInt then
            throw ("cannot use integer derived from 'const' pointer in pointer arithmetic " ++
              "(breaks immutable safety)")
          pure { expr := .binary .add tl.expr tr.expr, ty := QualType.plain rt }
        | _, _ =>
          let ut ← usualArithCpp lt rt
          pure { expr := .binary .add tl.expr tr.expr, ty := QualType.plain ut,
                 fromConstPtrInt := tl.fromConstPtrInt || tr.fromConstPtrInt }
      | .sub =>
        match lt, rt with
        | .ptr sIn, .ptr tIn =>
          if sIn.isConst != tIn.isConst then
            throw ("cannot subtract pointers with mixed constness (breaks immutable safety)")
          if isConstTableRootedExpr ctx tl.expr || isConstTableRootedExpr ctx tr.expr then
            throw ("cannot subtract read-only constant table pointers (breaks immutable safety)")
          pure {
            expr := .binary .sub tl.expr tr.expr, ty := QualType.plain CppType.i64
            fromConstPtrInt := sIn.isConst || tIn.isConst
          }
        | .ptr _, _ =>
          if tl.fromConstPtrInt || tr.fromConstPtrInt then
            throw ("cannot use integer derived from 'const' pointer in pointer arithmetic " ++
              "(breaks immutable safety)")
          pure { expr := .binary .sub tl.expr tr.expr, ty := QualType.plain lt }
        | _, _ =>
          let ut ← usualArithCpp lt rt
          pure { expr := .binary .sub tl.expr tr.expr, ty := QualType.plain ut,
                 fromConstPtrInt := tl.fromConstPtrInt || tr.fromConstPtrInt }
      | _ =>
        let ut ← usualArithCpp lt rt
        pure { expr := .binary op tl.expr tr.expr, ty := QualType.plain ut,
               fromConstPtrInt := tl.fromConstPtrInt || tr.fromConstPtrInt }
    | .ternary cond thn els =>
      let tc0 ← checkExpr hooks ctx cond
      let tc ← (hooks.resolveCondConv ctx tc0).map (·.getD tc0)
      let tt ← checkExpr hooks ctx thn
      let te ← checkExpr hooks ctx els
      let b1 := tt.ty.stripRef
      let b2 := te.ty.stripRef
      let branchCpi := tt.fromConstPtrInt || te.fromConstPtrInt
      if tt.isLVal && te.isLVal && b1.ty == b2.ty then
        let resTy : QualType := { ty := b1.ty, isConst := b1.isConst || b2.isConst }
        return {
          expr := .ternary tc.expr tt.expr te.expr
          ty := resTy, isLVal := true, isMemBacked := tt.isMemBacked && te.isMemBacked
          fromConstPtrInt := branchCpi
        }
      let t1 := unwrapUnscopedEnum ctx.sym b1.ty
      let t2 := unwrapUnscopedEnum ctx.sym b2.ty
      let (resTy, thnE, elsE) : QualType × CppExpr × CppExpr ←
        if isArithCppTy t1 && isArithCppTy t2 then
          pure (QualType.plain (← usualArithCpp t1 t2), tt.expr, te.expr)
        else match t1, t2 with
          | .ptr p1, .ptr p2 =>
            let mergedC := p1.isConst || p2.isConst
            if p1.ty == .void || p2.ty == .void then
              let rty := QualType.plain (.ptr { ty := .void, isConst := mergedC })
              pure (rty, tt.expr, te.expr)
            else if p1.ty == p2.ty then
              let rty := QualType.plain (.ptr { ty := p1.ty, isConst := mergedC })
              pure (rty, tt.expr, te.expr)
            else
              match cppClassOfType? ctx.sym p1.ty, cppClassOfType? ctx.sym p2.ty with
              | some c1, some c2 =>
                if let some anc := commonAncestor? ctx.sym c1 c2 then
                  let rty :=
                    QualType.plain (.ptr { ty := .structTag [anc] false, isConst := mergedC })
                  let tCast := if c1 == anc then tt.expr else .cast rty tt.expr
                  let eCast := if c2 == anc then te.expr else .cast rty te.expr
                  pure (rty, tCast, eCast)
                else
                  throw s!"incompatible '?:' pointer branch types: {repr t1} vs {repr t2}"
              | _, _ =>
                throw s!"incompatible '?:' pointer branch types: {repr t1} vs {repr t2}"
          | .ptr _, .nullptrTy => pure (QualType.plain t1, tt.expr, te.expr)
          | .nullptrTy, .ptr _ => pure (QualType.plain t2, tt.expr, te.expr)
          | .fnPtr ret1 ps1, _ =>
            let e2 ← tryCoerceToFnPtr ctx.sym ret1 ps1 te "'?:' branch" ctx.enclosingClass
            pure (QualType.plain t1, tt.expr, e2)
          | _, .fnPtr ret2 ps2 =>
            let e1 ← tryCoerceToFnPtr ctx.sym ret2 ps2 tt "'?:' branch" ctx.enclosingClass
            pure (QualType.plain t2, e1, te.expr)
          | _, _ =>
            if t1 == t2 then pure (QualType.plain t1, tt.expr, te.expr)
            else
              -- ISO C++ [expr.cond]/7: two distinct stateless lambdas of matching signature
              -- in `?:` both decay to their common function-pointer type!
              if let (some c1, some c2) :=
                  (cppClassOfType? ctx.sym t1, cppClassOfType? ctx.sym t2) then
                if let (some ci1, some ci2) :=
                    (ctx.sym.classes.get? c1, ctx.sym.classes.get? c2) then
                  if let (some [inv1], some [_]) :=
                      (ci1.methods.get? "__invoke", ci2.methods.get? "__invoke") then
                    let rt := normFnPtrRetTy inv1.retTy
                    let ps := inv1.params.map fun p => normFnPtrParamTy p.ty
                    let fpQt := QualType.plain (.fnPtr rt ps)
                    let e1 ← tryCoerceToFnPtr ctx.sym rt ps tt "'?:' branch" ctx.enclosingClass
                    let e2 ← tryCoerceToFnPtr ctx.sym rt ps te "'?:' branch" ctx.enclosingClass
                    pure (fpQt, e1, e2)
                  else throw s!"incompatible '?:' branch types: {repr t1} vs {repr t2}"
                else throw s!"incompatible '?:' branch types: {repr t1} vs {repr t2}"
              else throw s!"incompatible '?:' branch types: {repr t1} vs {repr t2}"
      pure { expr := .ternary tc.expr thnE elsE, ty := resTy, fromConstPtrInt := branchCpi }
    | .field base fld =>
      let tb ← checkExpr hooks ctx base
      if let some hooked ← hooks.checkFieldAccess ctx tb fld false then
        return hooked
      let bVal := tb.ty.stripRef
      let (fi, depth) ← lookupClassFieldChain ctx.sym ctx.enclosingClass bVal.ty fld
      let fty := fieldQualType bVal.isConst fi
      let isMem := tb.isMemBacked ||
        (tb.ty.isRef && refAbiOf ctx.sym bVal.isConst false bVal.ty == .memPtr)
      pure {
        expr := projectBaseExpr tb.expr depth fld false
        ty := fty, isLVal := tb.isLVal, isMemBacked := isMem
      }
    | .arrow ptr fld =>
      let tp ← checkExpr hooks ctx ptr
      if let some hooked ← hooks.checkFieldAccess ctx tp fld true then
        return hooked
      let pVal := tp.ty.stripRef
      match pVal.ty with
      | .ptr inner =>
        let (fi, depth) ← lookupClassFieldChain ctx.sym ctx.enclosingClass inner.ty fld
        let fty := fieldQualType inner.isConst fi
        pure {
          expr := projectBaseExpr tp.expr depth fld true
          ty := fty, isLVal := true, isMemBacked := true
        }
      | other => throw s!"'->' requires pointer type, got {repr other}"
    | .index arr idx =>
      let ta ← checkExpr hooks ctx arr
      let ti ← checkExpr hooks ctx idx
      if ta.fromConstPtrInt || ti.fromConstPtrInt then
        throw ("cannot index pointer/array with integer derived from 'const' pointer " ++
          "(breaks immutable safety)")
      if let some hooked ← hooks.resolveIndex ctx ta ti then
        return hooked
      let aVal := ta.ty.stripRef
      match aVal.ty with
      | .ptr elem =>
        pure { expr := .index ta.expr ti.expr, ty := elem, isLVal := true, isMemBacked := true }
      | .array _ _ =>
        match arrayElemQualWithConst aVal with
        | some (elemTy, _) =>
          pure { expr := .index ta.expr ti.expr, ty := elemTy, isLVal := true, isMemBacked := true }
        | none => throw s!"subscript '[]' on non-pointer/array type {repr aVal.ty}"
      | other => throw s!"subscript '[]' on non-pointer/array type {repr other}"
    | .call fnPath isG args =>
      let targs ← args.mapM (checkExpr hooks ctx)
      if let some hooked ← hooks.resolveCall ctx fnPath isG targs then
        return hooked
      if !isG && fnPath.length == 1 then
        if let some bt := c0BuiltinRetTy? fnPath.head! <|> c0F64BuiltinRetTy? fnPath.head! then
          if targs.any (·.fromConstPtrInt) then
            throw ("cannot pass integer derived from 'const' pointer to builtin " ++
              "(breaks immutable safety)")
          return { expr := .call fnPath true (targs.map (·.expr)), ty := bt }
      let some stem ← resolveFnStemInScope ctx.sym ctx.curNs ctx.curUsings fnPath isG
        | throw s!"unknown function '{String.intercalate "::" fnPath}'"
      let cands := ctx.sym.fnOverloads.getD stem []
      match cands with
      | [] =>
        match ctx.sym.fnByMangled.get? stem with
        | some fi => checkDirectCall hooks ctx fi targs
        | none => throw s!"unknown function '{stem}'"
      | [fi] => checkDirectCall hooks ctx fi targs
      | _ =>
        throw (s!"overloaded function '{stem}' has {cands.length} candidates " ++
          "(requires OverloadStd resolution)")
    | .callExpr callee args =>
      if let some hooked ← hooks.resolveSpecialExpr ctx (checkExpr hooks) e then
        return hooked
      let tc ← checkExpr hooks ctx callee
      let targs ← args.mapM (checkExpr hooks ctx)
      if let .fnPtr retTy paramTys := tc.ty.stripRef.ty then
        checkIndirectFnPtrCall hooks ctx tc.expr retTy paramTys targs
      else
        match ← hooks.resolveMethodCall ctx tc "__op_call" false targs with
        | some r => pure r
        | none =>
          throw ("expression is not callable " ++
            "(requires function pointer or class with 'operator()')")
    | .methodCall obj meth args =>
      let to ← checkExpr hooks ctx obj
      let targs ← args.mapM (checkExpr hooks ctx)
      match ← hooks.resolveMethodCall ctx to meth false targs with
      | some r => pure r
      | none =>
        throw s!"method call '.{meth}(...)' is not resolved (requires ClassRaii/OverloadStd)"
    | .arrowMethodCall ptr meth args =>
      let tp ← checkExpr hooks ctx ptr
      let targs ← args.mapM (checkExpr hooks ctx)
      match ← hooks.resolveMethodCall ctx tp meth true targs with
      | some r => pure r
      | none =>
        throw s!"method call '->{meth}(...)' is not resolved (requires ClassRaii/OverloadStd)"
    | .tupleLit es =>
      let tes ← es.mapM (checkExpr hooks ctx)
      if tes.any (·.fromConstPtrInt) then
        throw ("cannot pack integer derived from 'const' pointer into tuple " ++
          "(breaks immutable safety)")
      pure { expr := .tupleLit (tes.map (·.expr)), ty := QualType.plain (.tuple (tes.map (·.ty))) }
    | .lambda _ _ _ _ _ _ =>
      throw "lambda expressions require the full C++0 pipeline (compileCpp0ToC0)"
    | .templateCall _ _ _ _ _ | .templateQualVar _ _ _ _ | .methodTemplateCall _ _ _ _ _
    | .sizeofPack _ | .packExpand _ | .foldExpr _ _ _ _ =>
      throw "internal error: uninstantiated template expression reached Pass 3"
    | .ctorCall _ _ | .stdMove _ | .stdCall _ _ _ | .optSome _ _ | .optNone _
    | .expOk _ _ _ | .expErr _ _ _ | .spanMake _ _ _ =>
      if let .stdMove sub := e then
        ctx.checkNotFrozenExpr sub
      match ← hooks.resolveSpecialExpr ctx (checkExpr hooks) e with
      | some r => pure r
      | none => throw s!"unsupported Tier 1 expression in core pipeline: {repr e}"

  private partial def checkDirectCall (hooks : ResolveHooks) (ctx : CheckCtx)
      (fi : FnInfo) (targs : List TypedExpr) : Except String TypedExpr := do
    if targs.length > fi.params.length then
      throw (s!"too many arguments in call to '{fi.mangledName}': " ++
        s!"expected {fi.params.length}, got {targs.length}")
    let mut finalArgs : List TypedExpr := targs
    if targs.length < fi.params.length then
      for p in fi.params.drop targs.length do
        match p.defaultVal with
        | some defE =>
          let td ← checkExpr hooks ctx defE
          finalArgs := finalArgs ++ [td]
        | none =>
          throw (s!"too few arguments in call to '{fi.mangledName}': " ++
            s!"expected {fi.params.length}, got {targs.length}")
    let allowFreeCpi :=
      fi.mangledName == "c0_free" &&
        (ctx.enclosingClass.map (fun c =>
          c.startsWith "bssl_UniquePtr_" || c.startsWith "bssl_Array_") == some true)
    let mut finalExprs : List CppExpr := []
    for idx in [:fi.params.length] do
      let p := fi.params[idx]!
      let a := finalArgs[idx]!
      let abi? := match p.ty.ty with
        | .ref inner => some (fnParamRefAbiAt ctx.sym fi.mangledName idx inner)
        | _ => none
      let ce ← coerceAssignCompat ctx.sym p.ty a s!"argument to '{fi.mangledName}'" abi?
        ctx.enclosingClass allowFreeCpi
      if !p.ty.isAnyRef then
        checkValueInitMoveCopy ctx.sym p.ty a s!"argument to '{fi.mangledName}'"
        hooks.checkCopyable ctx p.ty
      finalExprs := finalExprs ++ [ce]
    pure {
      expr := .call [fi.mangledName] true finalExprs
      ty := fi.retTy
      isLVal := fi.retTy.isRef
      isMemBacked := fi.retTy.isRef
    }

  public partial def checkIndirectFnPtrCallWith
      (coerceArg : SymbolTable → QualType → TypedExpr → String → Option RefAbi →
        Except String CppExpr)
      (hooks : ResolveHooks) (ctx : CheckCtx)
      (calleeExpr : CppExpr) (retTy : QualType) (paramTys : List QualType)
      (targs : List TypedExpr) : Except String TypedExpr := do
    if targs.length != paramTys.length then
      throw (s!"function-pointer call arity mismatch: " ++
        s!"expected {paramTys.length}, got {targs.length}")
    let sigPs : List ParamDecl := paramTys.zipIdx.map fun (pt, k) =>
      { ty := normFnPtrParamTy pt, name := some s!"__fp_{k}" }
    let mut finalExprs : List CppExpr := []
    for idx in [:paramTys.length] do
      let pt := sigPs[idx]!.ty
      let a := targs[idx]!
      let abi? := match pt.ty with
        | .ref inner => some (fnParamRefAbiForSig ctx.sym false retTy sigPs idx inner)
        | _ => none
      let ce ← coerceArg ctx.sym pt a "argument to function-pointer call" abi?
      if !pt.isAnyRef then
        checkValueInitMoveCopy ctx.sym pt a "argument to function-pointer call"
        hooks.checkCopyable ctx pt
      finalExprs := finalExprs ++ [ce]
    let sigKey := fnPtrSigKey retTy paramTys
    pure {
      expr := mkFnCallExpr sigKey calleeExpr finalExprs
      ty := retTy
      isLVal := retTy.isRef
      isMemBacked := retTy.isRef
    }

  public partial def checkIndirectFnPtrCall (hooks : ResolveHooks) (ctx : CheckCtx)
      (calleeExpr : CppExpr) (retTy : QualType) (paramTys : List QualType)
      (targs : List TypedExpr) : Except String TypedExpr :=
    checkIndirectFnPtrCallWith
      (fun sym pt a desc abi? => coerceAssignCompat sym pt a desc abi? ctx.enclosingClass)
      hooks ctx calleeExpr retTy paramTys targs

  /-- Resolve an lvalue path, returning `(rewrittenLVal, fieldTy, constErr?)` where traversing
  any `mutable` field clears `constErr?` so writes to `mutable` fields through `const` objects,
  `const` references, or `const` methods succeed while non-mutable writes preserve exact errors. -/
  private partial def checkLValPath (hooks : ResolveHooks) (ctx : CheckCtx) (lv : CppLVal) :
      Except String (CppLVal × QualType × Option String) := do
    match lv with
    | .var nm =>
      ctx.checkNotFrozenVar nm
      match ctx.lookupLocal nm with
      | some loc =>
        if loc.ty.isConst then
          pure (.var nm, loc.ty, some s!"cannot modify const variable '{nm}'")
        else match loc.ty.ty with
        | .ref inner | .rvalRef inner =>
          if inner.isConst then
            pure (.var nm, inner, some s!"cannot modify object through const reference '{nm}'")
          else
            pure (.var nm, inner, none)
        | _ => pure (.var nm, loc.ty, none)
      | none =>
        match ← hooks.resolveUnqualIdent ctx nm with
        | some te =>
          ctx.checkNotFrozenExpr te.expr
          let err? :=
            if te.ty.stripRef.isConst then some s!"cannot modify const member '{nm}'" else none
          match exprToLVal? te.expr with
          | some lv' => pure (lv', te.ty.stripRef, err?)
          | none => throw s!"cannot assign to non-lvalue member '{nm}'"
        | none => throw s!"unbound variable '{nm}' in assignment"
    | .deref p =>
      let tp ← checkExpr hooks ctx p
      match tp.ty.stripRef.ty with
      | .ptr inner =>
        let isRo := isConstTableRootedExpr ctx tp.expr
        let err? :=
          if isRo then some "cannot write through pointer to read-only constant table"
          else if inner.isConst then some "cannot write through pointer to const ('const T *')"
          else none
        pure (.deref tp.expr, inner, err?)
      | other => throw s!"cannot dereference non-pointer {repr other} in assignment"
    | .arrow p fld =>
      let tp ← checkExpr hooks ctx p
      ctx.checkNotFrozenExpr (.arrow tp.expr fld)
      match tp.ty.stripRef.ty with
      | .ptr inner =>
        let (fi, depth) ← lookupClassFieldChain ctx.sym ctx.enclosingClass inner.ty fld
        let isRo := isConstTableRootedExpr ctx tp.expr
        let err? :=
          if fi.ty.isConst then some s!"cannot modify const field '{fld}'"
          else if isRo then
            some s!"cannot modify field '{fld}' of read-only constant table"
          else if inner.isConst && !fi.isMutable then
            some s!"cannot modify field '{fld}' through pointer to const"
          else none
        pure (projectArrowBaseLVal tp.expr depth fld, fieldQualType inner.isConst fi, err?)
      | other =>
        if let some te ← hooks.checkFieldAccess ctx tp fld true then
          let fty := te.ty.stripRef
          let isRo := isConstTableRootedExpr ctx tp.expr
          let err? :=
            if isRo then some s!"cannot modify field '{fld}' of read-only constant table"
            else if fty.isConst then some s!"cannot modify field '{fld}' through pointer to const"
            else none
          match exprToLVal? te.expr with
          | some lv' => pure (lv', fty, err?)
          | none => throw s!"cannot assign to non-lvalue field '{fld}' via 'operator->'"
        else
          throw s!"'->' on non-pointer {repr other} in assignment"
    | .index a i =>
      let ta ← checkExpr hooks ctx a
      let ti ← checkExpr hooks ctx i
      if ta.fromConstPtrInt || ti.fromConstPtrInt then
        throw ("cannot index pointer/array with integer derived from 'const' pointer " ++
          "(breaks immutable safety)")
      let isRo := isConstTableRootedExpr ctx ta.expr
      let aVal := ta.ty.stripRef
      match aVal.ty with
      | .ptr elem =>
        let err? :=
          if isRo then some "cannot write to element of read-only constant table"
          else if elem.isConst then some "cannot write to element of const pointer/array"
          else none
        pure (.index ta.expr ti.expr, elem, err?)
      | .array _ _ =>
        match arrayElemQualWithConst aVal with
        | some (elemTy, _) =>
          let err? :=
            if isRo then some "cannot write to element of read-only constant table"
            else if aVal.isConst || elemTy.isConst then
              some "cannot write to element of const pointer/array"
            else none
          pure (.index ta.expr ti.expr, elemTy, err?)
        | none => throw s!"subscript assignment on non-pointer/array {repr aVal.ty}"
      | other => throw s!"subscript assignment on non-pointer/array {repr other}"
    | .dot base fld =>
      if let .index a i := base then
        let ta ← checkExpr hooks ctx a
        if !(ta.ty.stripRef.ty matches .ptr _ | .array _ _) then
          return ← checkLValPath hooks ctx (.exprDot (.index a i) fld)
      if let .deref p := base then
        let tp ← checkExpr hooks ctx p
        if !(tp.ty.stripRef.ty matches .ptr _) then
          return ← checkLValPath hooks ctx (.exprDot (.unary .deref p) fld)
      if let some rootNm := rootLValVarOfLVal lv then
        ctx.checkNotFrozenVar rootNm
      let (base', baseTy, baseErr?) ← checkLValPath hooks ctx base
      let (fi, depth) ← lookupClassFieldChain ctx.sym ctx.enclosingClass baseTy.ty fld
      let isRo := isConstTableRootedLVal ctx base'
      let err? :=
        if fi.ty.isConst then some s!"cannot modify const field '{fld}'"
        else if isRo then some s!"cannot modify field '{fld}' of read-only constant table"
        else if fi.isMutable then none
        else baseErr?
      pure (projectBaseLVal base' depth fld, fieldQualType baseTy.isConst fi, err?)
    | .exprDot base fld =>
      let tb ← checkExpr hooks ctx base
      if !tb.isLVal then
        throw s!"cannot modify field '{fld}' of non-lvalue expression"
      let (fi, depth) ← lookupClassFieldChain ctx.sym ctx.enclosingClass tb.ty.stripRef.ty fld
      let isRo := isConstTableRootedExpr ctx tb.expr
      let err? :=
        if fi.ty.isConst then some s!"cannot modify const field '{fld}'"
        else if isRo then some s!"cannot modify field '{fld}' of read-only constant table"
        else if tb.ty.stripRef.isConst && !fi.isMutable then
          some s!"cannot modify field '{fld}' of const object"
        else none
      let bExpr := (List.range depth).foldl (fun acc _ => CppExpr.field acc "__base") tb.expr
      pure (.exprDot bExpr fld, fieldQualType tb.ty.stripRef.isConst fi, err?)

  /-- Validate mutability and type of an assignable `CppLVal`. -/
  public partial def checkLValMutable (hooks : ResolveHooks) (ctx : CheckCtx) (lv : CppLVal) :
      Except String (CppLVal × QualType) := do
    let (lv', ty, err?) ← checkLValPath hooks ctx lv
    if let some msg := err? then
      throw msg
    pure (lv', ty)

  private partial def applyUsingToCtx (ctx : CheckCtx) (u : UsingDecl) :
      Except String CheckCtx := do
    let curU := ctx.curUsings
    match u with
    | .namespaceDirective path isG =>
      let tgt :=
        if isG then path
        else
          let cand? := (enclosingNsPrefixes ctx.curNs).findSome? fun pfx =>
            let full := pfx ++ path
            let k := manglePath full
            if ctx.sym.nsFns.contains k || ctx.sym.nsTypes.contains k ||
               ctx.sym.nsClasses.contains k || ctx.sym.nsEnums.contains k ||
               ctx.sym.nsConsts.contains k then some full
            else none
          cand?.getD path
      let nsList := if curU.usingNamespaces.contains tgt then curU.usingNamespaces
        else curU.usingNamespaces ++ [tgt]
      pure { ctx with curUsings := { curU with usingNamespaces := nsList } }
    | .symbolImport path isG =>
      let some shortNm := path.getLast? | throw "empty 'using' symbol import"
      let resolved := resolveSymbolImportPath ctx.sym ctx.curNs path isG
      pure {
        ctx with
        curUsings := {
          curU with
          symbolImports := curU.symbolImports.insert shortNm resolved
          localSymbolImports := curU.localSymbolImports.insert shortNm resolved
        }
      }
    | .typeAlias alias target =>
      let rty ← resolveTypeInScope ctx.sym ctx.curNs curU target
      pure {
        ctx with
        curUsings := { curU with typeAliases := curU.typeAliases.insert alias rty }
      }

  private partial def deduceAutoType (ctx : CheckCtx) (declTy : QualType) (ti : TypedExpr) :
      Except String QualType := do
    if ti.ty.ty == .nullptrTy then
      throw "cannot deduce 'auto' from 'nullptr': ambiguous pointer type"
    if ti.ty.ty == .void then
      throw "cannot deduce 'auto' from 'void' expression"
    if let .named [tag, stem] false := ti.ty.ty then
      if tag == fnOvSetTag then
        throw (s!"cannot deduce 'auto' from overloaded function '{stem}' " ++
          "(specify explicit function-pointer type)")
    if let .named [tag, cls, mth] false := ti.ty.ty then
      if tag == methodOvSetTag then
        throw (s!"cannot deduce 'auto' from overloaded static method '{cls}::{mth}' " ++
          "(specify explicit function-pointer type)")
    let iv := ti.ty.stripRef
    match declTy.ty with
    | .auto =>
      pure { ty := iv.ty, isConst := declTy.isConst }
    | .ref inner =>
      if inner.ty == .auto then
        let c := inner.isConst || iv.isConst
        let refTy := QualType.plain (.ref { ty := iv.ty, isConst := c })
        let abi? :=
          if !c then some .memPtr
          else if localConstRefIsMemBacked ctx.sym ti.expr ti.isMemBacked then some .memPtr
          else some (refAbiOf ctx.sym true false iv.ty)
        checkAssignCompat ctx.sym refTy ti "auto reference deduction" abi? ctx.enclosingClass
        pure refTy
      else throw s!"unsupported auto reference pattern {repr declTy}"
    | .ptr inner =>
      if inner.ty == .auto then
        match iv.ty with
        | .ptr pElem =>
          let elem' := { pElem with isConst := inner.isConst || pElem.isConst }
          pure { ty := .ptr elem', isConst := declTy.isConst }
        | .array aElem _ =>
          let elem' := qualTypePropagateConst (inner.isConst || iv.isConst) aElem
          pure { ty := .ptr elem', isConst := declTy.isConst }
        | other => throw s!"cannot deduce 'auto *' from non-pointer type {repr other}"
      else throw s!"unsupported auto pointer pattern {repr declTy}"
    | _ => pure declTy

  /-- Check and rewrite a sequence of statements, returning `(checkedStmts, updatedCtx)`. -/
  public partial def checkStmtList (hooks : ResolveHooks) (ctx : CheckCtx) (stmts : List CppStmt) :
      Except String (List CppStmt × CheckCtx) := do
    let mut curCtx := ctx
    let mut out : List CppStmt := []
    for s in stmts do
      let (s', nextCtx) ← checkStmt hooks curCtx s
      curCtx := nextCtx
      match s' with
      | .empty => pure ()
      | _ => out := out ++ [s']
    pure (out, curCtx)

  /-- Check and rewrite a single statement, returning `(checkedStmt, updatedCtx)`. -/
  public partial def checkStmt (hooks : ResolveHooks) (ctx : CheckCtx) (s : CppStmt) :
      Except String (CppStmt × CheckCtx) := do
    if let some (s', newLocs) ← hooks.resolveSpecialStmt ctx (checkExpr hooks) s then
      let mut ctx' := newLocs.foldl CheckCtx.pushLocal ctx
      if let .decl rty nm (.expr initE) := s' then
        if let .ref inner := rty.ty then
          if inner.isConst then
            if let some lv := newLocs.find? (·.name == nm) then
              for rootNm in rootLValVarNames initE do
                if !lv.isMemBacked then
                  if let some srcLv := ctx.lookupLocal rootNm then
                    if !srcLv.isMemBacked && !srcLv.ty.stripRef.isConst then
                      ctx' := ctx'.freezeLocalAlias nm rootNm
                if rootNm.startsWith "this->" && !ctx.thisIsConst &&
                    ctx.enclosingThisMayBeNonMem then
                  ctx' := ctx'.freezeLocalAlias nm rootNm
      return (s', ctx')
    match s with
    | .empty => pure (.empty, ctx)
    | .usingStmt u =>
      let ctx' ← applyUsingToCtx ctx u
      pure (.empty, ctx')
    | .block ss =>
      let (ss', innerCtx) ← checkStmtList hooks ctx ss
      pure (.block ss', mergeOuterTaintCtx ctx innerCtx)
    | .autoDecl declTy nm init =>
      let ti ← checkExpr hooks ctx init
      let deduced ← deduceAutoType ctx declTy ti
      if ti.fromConstPtrInt && (deduced.isAnyRef || !isIntCppTy deduced.ty) then
        throw (s!"initialization of '{nm}': cannot bind integer derived from 'const' pointer " ++
          "to reference or non-integer (breaks immutable safety)")
      if !deduced.isAnyRef then
        checkValueInitMoveCopy ctx.sym deduced ti s!"initialization of '{nm}'"
        hooks.checkCopyable ctx deduced
      let isMem := match deduced.ty with
        | .ref inner =>
          if !inner.isConst then true
          else if localConstRefIsMemBacked ctx.sym ti.expr ti.isMemBacked then true
          else refAbiOf ctx.sym true false inner.ty == .memPtr
        | _ =>
          let canProm := if ctx.promoteScalarAddr then isPromotableLocalQualTy ctx.sym deduced
            else (cppClassOfType? ctx.sym deduced.ty).isSome
          isMemOnlyStackQualTy ctx.sym deduced || (canProm && ctx.addrTakenLocals.contains nm)
      let cval? :=
        if deduced.isConst && !deduced.isRef && (isIntCppTy deduced.ty ||
            (scopedEnumInfo? ctx.sym deduced.ty).isSome) then
          (evalCppConstInt ctx.sym ctx.curNs ctx.curUsings ctx.localConstMap ti.expr).toOption.map
            (normalizeIntConstForTy ctx.sym deduced)
        else none
      let ptsLoc := deduced.isRef && (isLocalNonMemRef ctx ti.expr).isSome
      let ptsRo := canCarryConstTablePtr deduced && isConstTableRootedExpr ctx ti.expr
      let lv : LocalVarInfo := {
        name := nm, ty := deduced, isLVal := true, isMemBacked := isMem
        pointsToLocal := ptsLoc, pointsToConstTable := ptsRo
        fromConstPtrInt := ti.fromConstPtrInt, constexprVal := cval?
      }
      let mut nextCtx := ctx.pushLocal lv
      if let .ref inner := deduced.ty then
        if inner.isConst && ti.isLVal then
          if let .ternary _ t f := ti.expr then
            if !isMem && (ternaryBranchHasMemAccess ctx t || ternaryBranchHasMemAccess ctx f) then
              throw ("cannot bind register-ABI const reference to mixed memory/register '?:' " ++
                "expression (bind branches to locals first)")
          for rootNm in rootLValVarNames ti.expr do
            let srcNonConst := match ctx.lookupLocal rootNm with
              | some slv => !slv.ty.stripRef.isConst
              | none => !ti.ty.stripRef.isConst
            if srcNonConst &&
                (!isMem || (rootNm.startsWith "this->" && ctx.enclosingThisMayBeNonMem)) then
              nextCtx := nextCtx.freezeLocalAlias nm rootNm
      pure (.decl deduced nm (.expr ti.expr), nextCtx)
    | .structBindDecl isConst isRef vars init =>
      let ti ← checkExpr hooks ctx init
      let elemTys ← match ← hooks.resolveStructBindTypes ctx ti with
        | some ts => pure ts
        | none => match ti.ty.ty with
          | .tuple ts => pure ts
          | other =>
            throw s!"structured binding 'auto [...]' requires multi-return tuple, got {repr other}"
      if elemTys.length != vars.length then
        throw (s!"structured binding arity mismatch: {vars.length} names for " ++
          s!"{elemTys.length}-element return tuple")
      if isRef then
        throw "reference structured binding 'auto & [...]' is not supported on multi-return tuples"
      match ti.expr with
      | .call fn isG args =>
        let mut targets : List CppCallTarget := []
        let mut nextCtx := ctx
        for (idx, (v, ety)) in (List.range vars.length).zip (vars.zip elemTys) do
          let bty := { ety with isConst := isConst || ety.isConst }
          if v.isDiscard then
            if qualTypeHasDtor ctx.sym bty then
              let freshNm := s!"__cpp0_sb_disc_{nextCtx.locals.length}_{idx}"
              targets := targets ++ [.decl bty freshNm]
              nextCtx := nextCtx.pushLocal { name := freshNm, ty := bty }
            else
              targets := targets ++ [.discard]
          else
            targets := targets ++ [.decl bty v.name]
            nextCtx := nextCtx.pushLocal { name := v.name, ty := bty }
        pure (.callStmt targets fn isG args, nextCtx)
      | _ => throw "structured binding initializer must be a multi-return function call"
    | .decl ty nm init =>
      let rty ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings ty
      checkNoConstPunUnionInQual ctx.sym nm rty
      if !rty.isRef && (rty.ty matches .array _ _) then
        validateCppLocalArrayDims nm rty
      let (init', cval?, teOpt) ← match init with
        | .expr e =>
          let te ← checkExpr hooks ctx e
          let abi? := match rty.ty with
            | .ref inner =>
              if !inner.isConst then some .memPtr
              else if localConstRefIsMemBacked ctx.sym te.expr te.isMemBacked then some .memPtr
              else some (refAbiOf ctx.sym true false inner.ty)
            | _ => none
          let allowLocalCpi := !rty.isAnyRef && isIntCppTy (unwrapUnscopedEnum ctx.sym rty.ty)
          let ce ← coerceAssignCompat ctx.sym rty te s!"initialization of '{nm}'" abi?
            ctx.enclosingClass allowLocalCpi
          if !rty.isAnyRef then
            checkValueInitMoveCopy ctx.sym rty te s!"initialization of '{nm}'"
            hooks.checkCopyable ctx rty
          let cv? :=
            if rty.isConst && !rty.isRef && (isIntCppTy rty.ty ||
                (scopedEnumInfo? ctx.sym rty.ty).isSome) then
              (evalCppConstInt ctx.sym ctx.curNs ctx.curUsings
                ctx.localConstMap ce).toOption.map (normalizeIntConstForTy ctx.sym rty)
            else none
          pure (CppInitVal.expr ce, cv?, some { te with expr := ce })
        | .zeroInit =>
          if rty.isRef then
            throw s!"reference variable '{nm}' must be initialized"
          if rty.ty matches .fnPtr _ _ then
            pure (CppInitVal.expr mkFnNullExpr, none, none)
          else
            pure (CppInitVal.zeroInit, none, none)
        | .ctorArgs _ =>
          throw s!"constructor initialization of '{nm}' requires ClassRaii resolution"
      let isMem := match rty.ty with
        | .ref inner =>
          if !inner.isConst then true
          else match teOpt with
            | some te => localConstRefIsMemBacked ctx.sym te.expr te.isMemBacked ||
                refAbiOf ctx.sym true false inner.ty == .memPtr
            | none => refAbiOf ctx.sym inner.isConst false inner.ty == .memPtr
        | _ =>
          let canProm := if ctx.promoteScalarAddr then isPromotableLocalQualTy ctx.sym rty
            else (cppClassOfType? ctx.sym rty.ty).isSome
          isMemOnlyStackQualTy ctx.sym rty || (canProm && ctx.addrTakenLocals.contains nm)
      let ptsLoc := rty.isRef && (teOpt.bind fun te => isLocalNonMemRef ctx te.expr).isSome
      let ptsRo := canCarryConstTablePtr rty &&
        (teOpt.map (fun te => isConstTableRootedExpr ctx te.expr) == some true)
      let fromCpi := teOpt.map (·.fromConstPtrInt) == some true
      let lv : LocalVarInfo := {
        name := nm, ty := rty, isLVal := true, isMemBacked := isMem
        pointsToLocal := ptsLoc, pointsToConstTable := ptsRo
        fromConstPtrInt := fromCpi, constexprVal := cval?
      }
      let mut nextCtx := ctx.pushLocal lv
      if let (.ref inner, some te) := (rty.ty, teOpt) then
        if inner.isConst && te.isLVal then
          if let .ternary _ t f := te.expr then
            if !isMem && (ternaryBranchHasMemAccess ctx t || ternaryBranchHasMemAccess ctx f) then
              throw ("cannot bind register-ABI const reference to mixed memory/register '?:' " ++
                "expression (bind branches to locals first)")
          for rootNm in rootLValVarNames te.expr do
            let srcNonConst := match ctx.lookupLocal rootNm with
              | some slv => !slv.ty.stripRef.isConst
              | none => !te.ty.stripRef.isConst
            if srcNonConst &&
                (!isMem || (rootNm.startsWith "this->" && ctx.enclosingThisMayBeNonMem)) then
              nextCtx := nextCtx.freezeLocalAlias nm rootNm
      pure (.decl rty nm init', nextCtx)
    | .ctorDecl _ nm _ =>
      throw s!"constructor declaration '{nm}(...)' requires ClassRaii resolution"
    | .assign lv op? rhs =>
      let (lv', lvTy) ← checkLValMutable hooks ctx lv
      let tr ← checkExpr hooks ctx rhs
      if op?.isSome && (scopedEnumInfo? ctx.sym lvTy.ty).isSome then
        throw "compound assignment is disallowed on scoped 'enum class'"
      let ce ← coerceAssignCompat ctx.sym lvTy tr "assignment" none ctx.enclosingClass
      checkValueAssignMoveCopy ctx.sym lvTy op? tr "assignment"
      hooks.checkCopyable ctx lvTy
      let nextCtx := match lv' with
        | .var nm =>
          let c1 :=
            if canCarryConstTablePtr lvTy && isConstTableRootedExpr ctx ce then
              markLocalConstTable ctx nm
            else ctx
          if tr.fromConstPtrInt then markLocalFromConstPtrInt c1 nm else c1
        | _ => ctx
      pure (.assign lv' op? ce, nextCtx)
    | .incDec lv isInc =>
      let (lv', lvTy) ← checkLValMutable hooks ctx lv
      if (scopedEnumInfo? ctx.sym lvTy.ty).isSome then
        throw "'++'/'--' is disallowed on scoped 'enum class'"
      pure (.incDec lv' isInc, ctx)
    | .exprStmt e =>
      let te ← checkExpr hooks ctx e
      let rec stripVoidCast : CppExpr → CppExpr
        | .cast ty sub => if ty.ty == .void then stripVoidCast sub else .cast ty sub
        | .staticCast ty sub => if ty.ty == .void then stripVoidCast sub else .staticCast ty sub
        | other => other
      match stripVoidCast te.expr with
      | .call fn isG args => pure (.callStmt [] fn isG args, ctx)
      | other => pure (.exprStmt other, ctx)
    | .callStmt tgts fnPath isG args =>
      let te ← checkExpr hooks ctx (.call fnPath isG args)
      let retTys : List QualType := match te.ty.ty with
        | .void => []
        | .tuple ts => ts
        | _ => [te.ty]
      if !tgts.isEmpty && tgts.length != retTys.length then
        throw (s!"multi-return call arity mismatch: " ++
          s!"{tgts.length} targets for {retTys.length} returns")
      let mut tgts' : List CppCallTarget := []
      let mut nextCtx := ctx
      for (t, rty) in tgts.zip retTys do
        match t with
        | .discard => tgts' := tgts' ++ [.discard]
        | .decl dty nm =>
          let rdty ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings dty
          checkAssignCompat ctx.sym rdty { expr := .var nm, ty := rty } s!"multi-return '{nm}'"
          tgts' := tgts' ++ [.decl rdty nm]
          nextCtx := nextCtx.pushLocal { name := nm, ty := rdty }
        | .lval lv =>
          let (lv', lvTy) ← checkLValMutable hooks ctx lv
          checkAssignCompat ctx.sym lvTy { expr := .var "_", ty := rty } "multi-return assignment"
          tgts' := tgts' ++ [.lval lv']
      match te.expr with
      | .call fn' isG' args' => pure (.callStmt tgts' fn' isG' args', nextCtx)
      | _ => throw "internal error: call statement did not resolve to call"
    | .ifStmt cond thn els? =>
      let tc0 ← checkExpr hooks ctx cond
      let tc ← (hooks.resolveCondConv ctx tc0).map (·.getD tc0)
      let (thn', thnCtx) ← checkStmt hooks ctx thn
      let (els', outCtx) ← match els? with
        | some e =>
          let (e', elsCtx) ← checkStmt hooks ctx e
          pure (some e', mergeOuterTaintCtx (mergeOuterTaintCtx ctx thnCtx) elsCtx)
        | none => pure (none, mergeOuterTaintCtx ctx thnCtx)
      pure (.ifStmt tc.expr thn' els', outCtx)
    | .whileStmt cond body =>
      let tc0 ← checkExpr hooks ctx cond
      let tc ← (hooks.resolveCondConv ctx tc0).map (·.getD tc0)
      let (body', bodyCtx) ← checkStmt hooks ctx body
      pure (.whileStmt tc.expr body', mergeOuterTaintCtx ctx bodyCtx)
    | .doWhileStmt body cond =>
      let (body', bodyCtx) ← checkStmt hooks ctx body
      let mergedCtx := mergeOuterTaintCtx ctx bodyCtx
      let tc0 ← checkExpr hooks mergedCtx cond
      let tc ← (hooks.resolveCondConv mergedCtx tc0).map (·.getD tc0)
      pure (.doWhileStmt body' tc.expr, mergedCtx)
    | .forStmt init? cond? step? body =>
      let (init', forCtx) ← match init? with
        | some i =>
          match i with
          | .block ss =>
            let (ss', c') ← checkStmtList hooks ctx ss
            pure (some (.block ss'), c')
          | _ =>
            let (i', c') ← checkStmt hooks ctx i
            pure (some i', c')
        | none => pure (none, ctx)
      let cond' ← match cond? with
        | some c =>
          let tc0 ← checkExpr hooks forCtx c
          let tc ← (hooks.resolveCondConv forCtx tc0).map (·.getD tc0)
          pure (some tc.expr)
        | none => pure none
      let (step', stepCtx) ← match step? with
        | some st =>
          let (st', c') ← checkStmt hooks forCtx st
          pure (some st', c')
        | none => pure (none, forCtx)
      let (body', bodyCtx) ← checkStmt hooks forCtx body
      let outCtx := mergeOuterTaintCtx (mergeOuterTaintCtx (mergeOuterTaintCtx ctx forCtx)
        stepCtx) bodyCtx
      pure (.forStmt init' cond' step' body', outCtx)
    | .switchStmt scrut arms =>
      let ts ← checkExpr hooks ctx scrut
      let scrutTy := unwrapUnscopedEnum ctx.sym ts.ty.stripRef.ty
      let mut outCtx := ctx
      let mut armsOut : List CppSwitchArm := []
      for arm in arms do
        let vals' ← arm.vals.mapM fun ce => do
          let tce ← checkExpr hooks ctx ce
          if (scopedEnumInfo? ctx.sym scrutTy).isSome then
            if unwrapUnscopedEnum ctx.sym tce.ty.stripRef.ty != scrutTy then
              throw "switch case label type does not match scoped enum scrutinee"
          let v ← evalCppConstInt ctx.sym ctx.curNs ctx.curUsings ctx.localConstMap tce.expr
          pure (CppExpr.intLit v .none true)
        let (body', armCtx) ← checkStmtList hooks ctx arm.body
        outCtx := mergeOuterTaintCtx outCtx armCtx
        armsOut := armsOut ++ [{ arm with vals := vals', body := body' }]
      pure (.switchStmt ts.expr armsOut, outCtx)
    | .breakStmt => pure (.breakStmt, ctx)
    | .continueStmt => pure (.continueStmt, ctx)
    | .retStmt vals =>
      match ctx.retTy.ty with
      | .void =>
        if !vals.isEmpty then throw "void function cannot return a value"
        pure (.retStmt [], ctx)
      | .tuple ts =>
        if vals.length != ts.length then
          throw s!"return tuple arity mismatch: expected {ts.length}, got {vals.length}"
        let tvs ← (vals.zip ts).mapM fun (v, t) => do
          let tv ← checkExpr hooks ctx v
          coerceAssignCompat ctx.sym t tv "return value" none ctx.enclosingClass
        pure (.retStmt tvs, ctx)
      | _ =>
        match vals with
        | [v] =>
          let tv ← checkExpr hooks ctx v
          if ctx.retTy.isRef then
            if let some badNm := isLocalNonMemRef ctx tv.expr then
              throw (s!"returning reference to local variable '{badNm}' " ++
                "would create a dangling reference")
            if isConstTableExpr ctx.sym tv.expr then
              throw "cannot return reference to inline constant table entry"
          let abi? := if ctx.retTy.isRef then some .memPtr else none
          let ce ← coerceAssignCompat ctx.sym ctx.retTy tv "return value" abi? ctx.enclosingClass
          if !ctx.retTy.isAnyRef then
            checkValueInitMoveCopy ctx.sym ctx.retTy tv "return value"
            hooks.checkCopyable ctx ctx.retTy
          pure (.retStmt [ce], ctx)
        | _ => throw s!"expected 1 return value, got {vals.length}"
    | .gotoStmt lbl => pure (.gotoStmt lbl, ctx)
    | .labelStmt lbl inner =>
      let (inner', nextCtx) ← checkStmt hooks ctx inner
      pure (.labelStmt lbl inner', nextCtx)
    | .assumeStmt c =>
      let tc ← checkExpr hooks ctx c
      pure (.assumeStmt tc.expr, ctx)
    | .checkStmt c ln =>
      let tc ← checkExpr hooks ctx c
      pure (.checkStmt tc.expr ln, ctx)
    | .assertStmt c ln =>
      let tc ← checkExpr hooks ctx c
      pure (.assertStmt tc.expr ln, ctx)
    | .staticAssertStmt c msg =>
      let v ← evalCppConstInt ctx.sym ctx.curNs ctx.curUsings ctx.localConstMap c
      if v == 0 then throw s!"static assertion failed: \"{msg}\""
      pure (.staticAssertStmt (.intLit 1 .none true) msg, ctx)
    | .rangeFor _ _ _ _ =>
      throw "range-based 'for' requires OverloadStd.expandSugar (Pass 2)"
    | .tryStmt _ _ _ | .tryVoidStmt _ =>
      throw "'TRY'/'TRY_VOID' requires OverloadStd.expandSugar (Pass 2)"
    | .ifConstexprStmt _ _ _ =>
      throw "'if constexpr' requires Cxx17Sugar pruning before Pass 3"
end

/-- True iff `fd` has C linkage (`extern "C"` directly, via `externCNames`, or in `fnByMangled`). -/
public def isExternCFn (sym : SymbolTable) (fd : FnDecl) : Bool :=
  fd.isExternC || sym.externCNames.contains fd.name ||
    (sym.fnByMangled.get? fd.name).any (·.isExternC)

/-- Pass 3 entry point: type-check and resolve all function bodies in `unit` bottom-up. -/
public def checkAndResolveBodies (hooks : ResolveHooks := {}) (sym : SymbolTable) (unit : CppUnit)
    (promoteScalarAddr : Bool := true) : Except String CppUnit := do
  for (tdNm, tdTy) in sym.typedefs.toList do
    checkNoConstPunUnionInQual sym tdNm tdTy
  let decls' ← unit.decls.mapM fun d =>
    match d with
    | .classDecl cd => do
      if !cd.isForwardDecl then
        if cd.isUnion then
          checkNoConstPunUnionFields sym cd.name cd.fields
        for f in cd.fields do
          checkNoConstPunUnionInQual sym cd.name f.ty
      pure d
    | .fnDecl fd => do
      match fd.body with
      | none => pure d
      | some body =>
        let sc := prepScopeForFn sym fd.name
        let curNs := sc.curNs
        let curUsings := sc.curUsings
        let allowCtx := !isExternCFn sym fd
        if allowCtx then
          if let some (ctxNm, _) := sym.contextParam then
            if fd.params.any (fun p => p.name == some ctxNm) then
              throw (s!"non-extern \"C\" function '{fd.name}' cannot explicitly declare " ++
                s!"parameter '{ctxNm}' when contextParam is enabled")
        let addrTaken := collectAddrTakenInStmts sym body true sc (prepParamTysMap fd.params)
        let mut initLocals : List LocalVarInfo := []
        for idx in [:fd.params.length] do
          let p := fd.params[idx]!
          let some pnm := p.name
            | throw s!"function '{fd.name}' definition requires named parameters"
          let isMem := match p.ty.ty with
            | .ref inner => fnParamRefAbiAt sym fd.name idx inner == .memPtr
            | _ =>
              promoteScalarAddr && isPromotableLocalQualTy sym p.ty && addrTaken.contains pnm
          initLocals := {
            name := pnm, ty := p.ty, isLVal := true, isMemBacked := isMem, isParam := true
          } :: initLocals
        let ctx : CheckCtx := {
          sym, curNs, curUsings, retTy := fd.retTy, locals := initLocals
          addrTakenLocals := addrTaken, promoteScalarAddr, allowContextParam := allowCtx
        }
        let (body', _) ← checkStmtList hooks ctx body
        pure (.fnDecl { fd with body := some body' })
    | .constTable td => do
      if qualTypeHasMutableField sym td.elemTy then
        throw (s!"constant table '{td.name}' cannot have element type " ++
          s!"{repr td.elemTy} containing a 'mutable' field")
      let ctx : CheckCtx := { sym, allowContextParam := false }
      let len'? ← td.lenExpr.mapM fun e => do
        pure (← checkExpr hooks ctx e).expr
      let init' ← td.init.mapM fun e => do
        pure (← checkExpr hooks ctx e).expr
      pure (.constTable { td with lenExpr := len'?, init := init' })
    | other => pure other
  pure { decls := decls' }

/-! ## Pass 6: Two-Tier Reference Lowering & Pure `C0.TranslationUnit` Emission -/

mutual
  private partial def flattenStdLeafOrNested (sym : SymbolTable) (qt : QualType) :
      Except String (List C0Type) := do
    if qt.ty matches .optional _ | .expected _ _ | .span _ then
      flattenFnPtrQualToC0 sym false qt
    else
      pure [← lowerQualTypeToC0 sym false qt]

  /-- Flatten a single C++0 parameter/return `QualType` inside a real 8-byte function pointer
  signature into its lowered C0 scalar/16B-struct components (matching Passes 5a/5b). -/
  private partial def flattenFnPtrQualToC0 (sym : SymbolTable) (isReturn : Bool) (qt : QualType) :
      Except String (List C0Type) := do
    if let .rvalRef inner := qt.ty then
      return ← flattenFnPtrQualToC0 sym isReturn inner
    if let .ref inner := qt.ty then
      if inner.isConst &&
          (inner.ty matches .optional _ | .expected _ _ | .span _) then
        return ← flattenFnPtrQualToC0 sym isReturn inner
    match qt.ty with
    | .span elem =>
      pure [.ptr (← lowerQualTypeToC0 sym false elem), .u64]
    | .optional elem =>
      pure (.bool :: (← flattenStdLeafOrNested sym elem))
    | .expected ok err =>
      let okCs ← if ok.ty == .void then pure [] else flattenStdLeafOrNested sym ok
      let errCs ← flattenStdLeafOrNested sym err
      pure (.bool :: okCs ++ errCs)
    | .tuple ts =>
      let mut out : List C0Type := []
      for t in ts do
        out := out ++ (← flattenFnPtrQualToC0 sym false t)
      pure out
    | _ =>
      if let some (_, sFlat) := sroaFieldsOfValueQual? sym qt then
        let mut out : List C0Type := []
        for (_, ft) in sFlat do
          out := out ++ [← lowerQualTypeToC0 sym false ft]
        pure out
      else
        pure [← lowerQualTypeToC0 sym isReturn qt]

  /-- Lower a resolved `QualType` to its C0 representation (`T&` → `T*`, `const T&` → `T` or `T*`).
  When `sym.realFnPtr = true`, `.fnPtr` lowers to a real 8-byte `C0Type.fnPtr`. -/
  public partial def lowerQualTypeToC0 (sym : SymbolTable) (isReturn : Bool) (qt : QualType) :
      Except String C0Type := do
    match qt.ty with
    | .void => pure .void
    | .bool => pure .bool
    | .int s w => pure (.int s w)
    | .f64 => pure .f64
    | .ptr e => pure (.ptr (← lowerQualTypeToC0 sym false e))
    | .ref inner =>
      let base ← lowerQualTypeToC0 sym false inner
      match refAbiOf sym inner.isConst isReturn inner.ty with
      | .valueReg => pure base
      | .memPtr => pure (.ptr base)
    | .rvalRef _ =>
      throw "rvalue reference 'T &&' requires MoveSem lowering"
    | .array e len? => pure (.array (← lowerQualTypeToC0 sym false e) len?)
    | .structTag [nm] _ | .named [nm] _ =>
      if let some ci := sym.classes.get? nm then
        pure (if ci.isUnion then .unionRef nm else .structRef nm)
      else if let some ei := sym.enums.get? nm then
        lowerQualTypeToC0 sym false ei.baseTy
      else pure (.structRef nm)
    | .unionTag [nm] _ => pure (.unionRef nm)
    | .enumTag [nm] _ =>
      match sym.enums.get? nm with
      | some ei => lowerQualTypeToC0 sym false ei.baseTy
      | none => pure .i32
    | .anonAggregate isU flds =>
      let c0Flds ← flds.mapM fun f => do
        pure { name := f.name, ty := ← lowerQualTypeToC0 sym false f.ty, bitWidth := f.bitWidth }
      pure (.anonAggregate isU c0Flds)
    | .tuple ts => pure (.tuple (← ts.mapM (lowerQualTypeToC0 sym false)))
    | .fnPtr ret ps =>
      let c0Ret ←
        if ret.ty == .void then pure C0Type.void
        else
          match ← flattenFnPtrQualToC0 sym true ret with
          | [] => pure C0Type.void
          | [r0] => pure r0
          | many => pure (.tuple many)
      let mut c0Ps : List C0Type := []
      for p in ps do
        c0Ps := c0Ps ++ (← flattenFnPtrQualToC0 sym false p)
      pure (.fnPtr c0Ret c0Ps)
    | other => throw s!"cannot lower unlowered C++0 type to C0: {repr other}"
end

private structure LowerRefCtx where
  sym : SymbolTable
  varAbis : List (String × Option RefAbi) := []
  varMemLocals : List (String × Bool) := []
  varRenames : List (String × String) := []
  addrTakenLocals : Std.HashSet String := {}
  retIsMemRef : Bool := false
  retC0Ty : C0Type := .void

private def LowerRefCtx.lookupAbi (c : LowerRefCtx) (nm : String) : Option RefAbi :=
  (c.varAbis.find? (·.1 == nm)).bind (·.2)

private def LowerRefCtx.isMemLocal (c : LowerRefCtx) (nm : String) : Bool :=
  ((c.varMemLocals.find? (·.1 == nm)).map (·.2)).getD false

private def LowerRefCtx.resolveName (c : LowerRefCtx) (nm : String) : String :=
  ((c.varRenames.find? (·.1 == nm)).map (·.2)).getD nm

private def LowerRefCtx.hasVar (c : LowerRefCtx) (nm : String) : Bool :=
  c.varAbis.any (·.1 == nm)

private def LowerRefCtx.pushVar (c : LowerRefCtx) (nm : String) (abi? : Option RefAbi)
    (isMemLoc : Bool := false) (emittedNm : String := nm) : LowerRefCtx :=
  { c with
    varAbis := (nm, abi?) :: c.varAbis
    varMemLocals := (nm, isMemLoc) :: c.varMemLocals
    varRenames := (nm, emittedNm) :: c.varRenames }

private partial def exprRefsVar (nm : String) : CppExpr → Bool
  | .var v => v == nm
  | e => AstMap.anyExprChildren (exprRefsVar nm) e

private def fnRetIsRef (sym : SymbolTable) (fnName : String) : Bool :=
  match sym.fnByMangled.get? fnName with
  | some fi => fi.retTy.isRef
  | none => false

/-- Lower a `QualType` to C0 when parameter `paramIdx` of function `fnName` uses
alias-aware `fnParamRefAbiAt`. -/
public def lowerQualTypeToC0Param (sym : SymbolTable) (fnName : String) (paramIdx : Nat)
    (qt : QualType) : Except String C0Type := do
  match qt.ty with
  | .ref inner =>
    let base ← lowerQualTypeToC0 sym false inner
    match fnParamRefAbiAt sym fnName paramIdx inner with
    | .valueReg => pure base
    | .memPtr => pure (.ptr base)
  | _ => lowerQualTypeToC0 sym false qt

private def fnParamRefAbis (sym : SymbolTable) (fnName : String) : List (Option RefAbi) :=
  match sym.fnByMangled.get? fnName with
  | some fi =>
    (List.range fi.params.length).zip fi.params |>.map fun (idx, p) =>
      match p.ty.ty with
      | .ref inner => some (fnParamRefAbiAt sym fnName idx inner)
      | _ => none
  | none => []

mutual
  private partial def lowerCallRaw (ctx : LowerRefCtx) (fnName : String)
      (args : List CppExpr) : Except String Expr := do
    let abis := fnParamRefAbis ctx.sym fnName
    let mut c0Args : List Expr := []
    for i in [:args.length] do
      let a := args[i]!
      let abi? := abis[i]?.join
      let ca ← match abi? with
        | some .memPtr => lowerRefArg ctx a
        | _ => lowerExprToC0 ctx a
      c0Args := c0Args ++ [ca]
    if (parseIndCallCallee? fnName).isSome then
      match c0Args with
      | fpArg :: restArgs => pure (.callInd fpArg restArgs)
      | [] => throw "internal error: malformed indirect function-pointer call"
    else
      pure (.call fnName c0Args)

  private partial def lowerRefArg (ctx : LowerRefCtx) (e : CppExpr) : Except String Expr := do
    match e with
    | .var nm =>
      let rnm := ctx.resolveName nm
      match ctx.lookupAbi nm with
      | some .memPtr => pure (.var rnm)
      | _ =>
        if ctx.isMemLocal nm then pure (.unary .addrOf (.var rnm))
        else throw s!"cannot pass non-memory variable '{nm}' by pointer reference"
    | .unary .deref p => lowerExprToC0 ctx p
    | .field (.var nm) fld =>
      let rnm := ctx.resolveName nm
      match ctx.lookupAbi nm with
      | some .memPtr => pure (.unary .addrOf (.arrow (.var rnm) fld))
      | _ => pure (.unary .addrOf (.field (← lowerExprToC0 ctx (.var nm)) fld))
    | .field base fld =>
      match base with
      | .unary .deref p =>
        pure (.unary .addrOf (.arrow (← lowerExprToC0 ctx p) fld))
      | .call [fn] _ args =>
        if fnRetIsRef ctx.sym fn then
          pure (.unary .addrOf (.arrow (← lowerCallRaw ctx fn args) fld))
        else pure (.unary .addrOf (.field (← lowerExprToC0 ctx base) fld))
      | _ => pure (.unary .addrOf (.field (← lowerExprToC0 ctx base) fld))
    | .arrow p fld =>
      pure (.unary .addrOf (.arrow (← lowerExprToC0 ctx p) fld))
    | .index a i =>
      pure (.unary .addrOf (.index (← lowerExprToC0 ctx a) (← lowerExprToC0 ctx i)))
    | .ternary c t f =>
      pure (.ternary (← lowerExprToC0 ctx c) (← lowerRefArg ctx t) (← lowerRefArg ctx f))
    | .call [fn] _ args =>
      if fnRetIsRef ctx.sym fn then lowerCallRaw ctx fn args
      else throw s!"cannot bind memory reference to non-reference call '{fn}'"
    | other =>
      throw s!"cannot form memory address for reference argument {repr other}"

  private partial def lowerExprToC0 (ctx : LowerRefCtx) (e : CppExpr) : Except String Expr := do
    match e with
    | .intLit v suf isDec => pure (.intLit v suf isDec)
    | .floatLit bits => pure (.floatLit bits)
    | .boolLit b => pure (.boolLit b)
    | .nullptr => pure .null
    | .var nm =>
      let rnm := ctx.resolveName nm
      match ctx.lookupAbi nm with
      | some .memPtr => pure (.unary .deref (.var rnm))
      | _ => pure (.var rnm)
    | .cast ty sub =>
      let c0ty ← lowerQualTypeToC0 ctx.sym false ty
      pure (.cast c0ty (← lowerExprToC0 ctx sub))
    | .staticCast ty sub | .reinterpretCast ty sub =>
      let c0ty ← lowerQualTypeToC0 ctx.sym false ty
      pure (.cast c0ty (← lowerExprToC0 ctx sub))
    | .sizeofTy ty => pure (.sizeofTy (← lowerQualTypeToC0 ctx.sym false ty))
    | .alignofTy ty =>
      let c0ty ← lowerQualTypeToC0 ctx.sym false ty
      let (_, al) ← typeSizeAlign (buildCppLayoutEnv ctx.sym) c0ty
      pure (.intLit (Int.ofNat al) .ull true)
    | .sizeofExpr sub => pure (.sizeofExpr (← lowerExprToC0 ctx sub))
    | .offsetof ty fld => pure (.offsetof (← lowerQualTypeToC0 ctx.sym false ty) fld)
    | .unary .addrOf (.var nm) =>
      let rnm := ctx.resolveName nm
      match ctx.lookupAbi nm with
      | some .memPtr => pure (.var rnm)
      | _ => pure (.unary .addrOf (.var rnm))
    | .unary op sub => pure (.unary op (← lowerExprToC0 ctx sub))
    | .binary op l r => pure (.binary op (← lowerExprToC0 ctx l) (← lowerExprToC0 ctx r))
    | .ternary c t f =>
      pure (.ternary (← lowerExprToC0 ctx c) (← lowerExprToC0 ctx t) (← lowerExprToC0 ctx f))
    | .field (.var nm) fld =>
      let rnm := ctx.resolveName nm
      match ctx.lookupAbi nm with
      | some .memPtr => pure (.arrow (.var rnm) fld)
      | _ => pure (.field (.var rnm) fld)
    | .field (.call [fn] _ args) fld =>
      if fnRetIsRef ctx.sym fn then
        pure (.arrow (← lowerCallRaw ctx fn args) fld)
      else
        pure (.field (← lowerCallRaw ctx fn args) fld)
    | .field base fld => pure (.field (← lowerExprToC0 ctx base) fld)
    | .arrow p fld => pure (.arrow (← lowerExprToC0 ctx p) fld)
    | .index a i => pure (.index (← lowerExprToC0 ctx a) (← lowerExprToC0 ctx i))
    | .call [fn] _ args =>
      let raw ← lowerCallRaw ctx fn args
      if fnRetIsRef ctx.sym fn then pure (.unary .deref raw)
      else pure raw
    | other => throw s!"cannot lower unlowered C++0 expression to C0: {repr other}"

  private partial def lowerLValToC0 (ctx : LowerRefCtx) (lv : CppLVal) : Except String LVal := do
    match lv with
    | .var nm =>
      let rnm := ctx.resolveName nm
      match ctx.lookupAbi nm with
      | some .memPtr => pure (.deref (.var rnm))
      | _ => pure (.var rnm)
    | .deref p => pure (.deref (← lowerExprToC0 ctx p))
    | .arrow p fld => pure (.arrow (← lowerExprToC0 ctx p) fld)
    | .index a i => pure (.index (← lowerExprToC0 ctx a) (← lowerExprToC0 ctx i))
    | .dot (.var nm) fld =>
      let rnm := ctx.resolveName nm
      match ctx.lookupAbi nm with
      | some .memPtr => pure (.arrow (.var rnm) fld)
      | _ => pure (.dot (.var rnm) fld)
    | .dot base fld => pure (.dot (← lowerLValToC0 ctx base) fld)
    | .exprDot (.call [fn] _ args) fld =>
      if fnRetIsRef ctx.sym fn then
        pure (.arrow (← lowerCallRaw ctx fn args) fld)
      else throw s!"cannot assign through field '{fld}' of non-reference call '{fn}'"
    | .exprDot (.unary .deref p) fld =>
      pure (.arrow (← lowerExprToC0 ctx p) fld)
    | .exprDot (.index a i) fld =>
      pure (.dot (.index (← lowerExprToC0 ctx a) (← lowerExprToC0 ctx i)) fld)
    | .exprDot _ fld =>
      throw s!"cannot lower assignment to field '{fld}' of arbitrary expression"

  private partial def stmtHasGotoC0 : Stmt → Bool
    | .gotoStmt _ => true
    | .block ss => ss.any stmtHasGotoC0
    | .ifStmt _ t e? => stmtHasGotoC0 t || (e?.map stmtHasGotoC0 |>.getD false)
    | .whileStmt _ b | .doWhileStmt b _ | .labelStmt _ b => stmtHasGotoC0 b
    | .forStmt i? _ st? b =>
      (i?.map stmtHasGotoC0 |>.getD false) || (st?.map stmtHasGotoC0 |>.getD false) ||
        stmtHasGotoC0 b
    | .switchStmt _ arms => arms.any fun a => a.body.any stmtHasGotoC0
    | _ => false

  private partial def hoistDeclsOutOfLabeledBlock : List Stmt → List Stmt
    | [] => []
    | s :: rest =>
      if stmtHasGotoC0 s then s :: rest
      else
        let hasDirectLabel := rest.any fun | .labelStmt _ _ => true | _ => false
        match s with
        | .decl _ _ _ =>
          if hasDirectLabel then [s, .block (hoistDeclsOutOfLabeledBlock rest)]
          else s :: hoistDeclsOutOfLabeledBlock rest
        | other => other :: hoistDeclsOutOfLabeledBlock rest

  private partial def lowerStmtListToC0 (ctx : LowerRefCtx) (ss : List CppStmt) :
      Except String (List Stmt × LowerRefCtx) := do
    let mut cur := ctx
    let mut out : List Stmt := []
    for s in ss do
      let (cs, next) ← lowerStmtToC0 cur s
      cur := next
      out := out ++ [cs]
    pure (hoistDeclsOutOfLabeledBlock out, cur)

  private partial def isMemBackedExprPass6 (ctx : LowerRefCtx) (e : CppExpr) : Bool :=
    if isConstTableExpr ctx.sym e then false
    else match e with
      | .var nm => ctx.lookupAbi nm == some .memPtr || ctx.isMemLocal nm
      | .unary .deref _ | .arrow _ _ | .index _ _ => true
      | .field b _ => isMemBackedExprPass6 ctx b
      | .ternary _ t f => isMemBackedExprPass6 ctx t && isMemBackedExprPass6 ctx f
      | .call [fn] _ _ => fnRetIsRef ctx.sym fn
      | _ => false

  private partial def lowerStmtToC0 (ctx : LowerRefCtx) (s : CppStmt) :
      Except String (Stmt × LowerRefCtx) := do
    match s with
    | .empty | .usingStmt _ => pure (.empty, ctx)
    | .block ss =>
      let (cs, _) ← lowerStmtListToC0 ctx ss
      pure (.block cs, ctx)
    | .decl ty nm init =>
      let abi? : Option RefAbi := match ty.ty with
        | .ref inner =>
          if !inner.isConst then some .memPtr
          else match init with
            | .expr e =>
              if isMemBackedExprPass6 ctx e then some .memPtr
              else some (refAbiOf ctx.sym true false inner.ty)
            | _ => some (refAbiOf ctx.sym inner.isConst false inner.ty)
        | _ => none
      let c0ty ← match ty.ty, abi? with
        | .ref inner, some .memPtr => pure (.ptr (← lowerQualTypeToC0 ctx.sym false inner))
        | .ref inner, some .valueReg => lowerQualTypeToC0 ctx.sym false inner
        | _, _ => lowerQualTypeToC0 ctx.sym false ty
      let c0Init ← match init with
        | .zeroInit => pure InitVal.zeroInit
        | .expr e =>
          match abi? with
          | some .memPtr => pure (InitVal.expr (← lowerRefArg ctx e))
          | _ => pure (InitVal.expr (← lowerExprToC0 ctx e))
        | .ctorArgs _ => throw s!"unlowered constructor init for '{nm}'"
      let selfShadowInit := ctx.hasVar nm && match init with
        | .expr e => exprRefsVar nm e
        | _ => false
      let emittedNm := if selfShadowInit then s!"{nm}__c0s{ctx.varAbis.length}" else nm
      let isMemLoc := abi?.isNone &&
        (isMemOnlyStackQualTy ctx.sym ty ||
          (isPromotableLocalQualTy ctx.sym ty && ctx.addrTakenLocals.contains nm))
      pure (.decl c0ty emittedNm c0Init, ctx.pushVar nm abi? isMemLoc emittedNm)
    | .assign lv op? rhs =>
      pure (.assign (← lowerLValToC0 ctx lv) op? (← lowerExprToC0 ctx rhs), ctx)
    | .incDec lv isInc =>
      pure (.incDec (← lowerLValToC0 ctx lv) isInc, ctx)
    | .exprStmt (.call [fn] _ args) =>
      match ← lowerCallRaw ctx fn args with
      | .call f c0Args => pure (.callStmt [] f c0Args, ctx)
      | .callInd fp c0Args => pure (.callIndStmt [] fp c0Args, ctx)
      | _ => throw "internal error lowering call expression statement"
    | .callStmt tgts [fn] _ args =>
      let mut c0Tgts : List CallTarget := []
      let mut next := ctx
      for t in tgts do
        match t with
        | .discard => c0Tgts := c0Tgts ++ [.discard]
        | .decl dty nm =>
          let c0ty ← lowerQualTypeToC0 ctx.sym false dty
          c0Tgts := c0Tgts ++ [.decl c0ty nm]
          next := next.pushVar nm none
        | .lval lv => c0Tgts := c0Tgts ++ [.lval (← lowerLValToC0 ctx lv)]
      match ← lowerCallRaw ctx fn args with
      | .call f c0Args => pure (.callStmt c0Tgts f c0Args, next)
      | .callInd fp c0Args => pure (.callIndStmt c0Tgts fp c0Args, next)
      | _ => throw "internal error lowering call statement"
    | .ifStmt c t e? =>
      let cc ← lowerExprToC0 ctx c
      let (ct, _) ← lowerStmtToC0 ctx t
      let ce? ← match e? with
        | some e => let (ce, _) ← lowerStmtToC0 ctx e; pure (some ce)
        | none => pure none
      pure (.ifStmt cc ct ce?, ctx)
    | .whileStmt c b =>
      let (cb, _) ← lowerStmtToC0 ctx b
      pure (.whileStmt (← lowerExprToC0 ctx c) cb, ctx)
    | .doWhileStmt b c =>
      let (cb, _) ← lowerStmtToC0 ctx b
      pure (.doWhileStmt cb (← lowerExprToC0 ctx c), ctx)
    | .forStmt i? c? st? b =>
      let (ci?, forCtx) ← match i? with
        | some (.block ss) =>
          let (css, fc) ← lowerStmtListToC0 ctx ss
          pure (some (.block css), fc)
        | some i =>
          let (ci, fc) ← lowerStmtToC0 ctx i
          pure (some ci, fc)
        | none => pure (none, ctx)
      let cc? ← c?.mapM (lowerExprToC0 forCtx)
      let cst? ← match st? with
        | some st => let (cst, _) ← lowerStmtToC0 forCtx st; pure (some cst)
        | none => pure none
      let (cb, _) ← lowerStmtToC0 forCtx b
      pure (.forStmt ci? cc? cst? cb, ctx)
    | .switchStmt scrut arms =>
      let cs ← lowerExprToC0 ctx scrut
      let cArms ← arms.mapM fun arm => do
        let vals ← arm.vals.mapM fun
          | .intLit v _ _ => pure v
          | other => throw s!"unevaluated switch case expression {repr other}"
        let (cBody, _) ← lowerStmtListToC0 ctx arm.body
        pure { vals, hasDefault := arm.hasDefault, body := cBody : SwitchArm }
      pure (.switchStmt cs cArms, ctx)
    | .breakStmt => pure (.breakStmt, ctx)
    | .continueStmt => pure (.continueStmt, ctx)
    | .retStmt vals =>
      if ctx.retIsMemRef then
        match vals with
        | [v] =>
          let refE ← lowerRefArg ctx v
          pure (.retStmt [.cast ctx.retC0Ty refE], ctx)
        | _ => throw "reference-returning function must return exactly 1 expression"
      else
        pure (.retStmt (← vals.mapM (lowerExprToC0 ctx)), ctx)
    | .gotoStmt lbl => pure (.gotoStmt lbl, ctx)
    | .labelStmt lbl inner =>
      let (ci, next) ← lowerStmtToC0 ctx inner
      pure (.labelStmt lbl ci, next)
    | .assumeStmt c => pure (.assumeStmt (← lowerExprToC0 ctx c), ctx)
    | .checkStmt c ln => pure (.checkStmt (← lowerExprToC0 ctx c) ln, ctx)
    | .assertStmt c ln => pure (.assertStmt (← lowerExprToC0 ctx c) ln, ctx)
    | .staticAssertStmt c msg => pure (.staticAssertStmt (← lowerExprToC0 ctx c) msg, ctx)
    | other => throw s!"cannot lower unlowered C++0 statement to C0: {repr other}"
end

/-- Pass 6 entry point: lower two-tier references and emit a pure `C0.TranslationUnit`. -/
public def lowerRefsAndEmitC0 (sym : SymbolTable) (unit : CppUnit) : Except String TranslationUnit
    := do
  let mut out : List Decl := []
  for d in unit.decls do
    match d with
    | .pragma p => out := out ++ [.pragma p]
    | .staticAssert c msg =>
      let ce ← lowerExprToC0 { sym } c
      out := out ++ [.staticAssert ce msg]
    | .classDecl cd =>
      if cd.isForwardDecl then continue
      if cd.methods.any (fun m => m.isVirtual || m.isOverride || m.isFinal || m.isPureVirtual) ||
         (cd.dtor.map (fun d => d.isVirtual || d.isOverride || d.isFinal) |>.getD false) ||
         !cd.bases.isEmpty then
        throw (s!"unlowered virtual or inheritance declaration on '{cd.name}' " ++
          "(compileCpp0Core does not run Tier-2 object lowering)")
      let c0Fields ←
        if cd.fields.isEmpty then
          pure [{ name := some "__cpp_empty", ty := C0Type.u8 : FieldDecl }]
        else
          cd.fields.mapM fun f => do
            pure {
              name := f.name, ty := ← lowerQualTypeToC0 sym false f.ty, bitWidth := f.bitWidth
            }
      out := out ++ [.structDef { name := cd.name, isUnion := cd.isUnion, fields := c0Fields }]
    | .fnDecl fd =>
      if fd.qualClass.isSome then
        throw s!"unlowered out-of-line method '{fd.name}' (requires ClassRaii)"
      let retC0 ← lowerQualTypeToC0 sym true fd.retTy
      let mut c0Params : List (C0Type × Option String) := []
      let mut varAbis : List (String × Option RefAbi) := []
      for idx in [:fd.params.length] do
        let p := fd.params[idx]!
        let pt ← lowerQualTypeToC0Param sym fd.name idx p.ty
        c0Params := c0Params ++ [(pt, p.name)]
        if let some nm := p.name then
          let abi? : Option RefAbi := match p.ty.ty with
            | .ref inner => some (fnParamRefAbiAt sym fd.name idx inner)
            | _ => none
          varAbis := (nm, abi?) :: varAbis
      match fd.body with
      | none =>
        out := out ++ [.fnDecl { retTy := retC0, name := fd.name, params := c0Params }]
      | some body =>
        let namedParams ← c0Params.mapM fun (t, nm?) => do
          match nm? with
          | some nm => pure (t, nm)
          | none => throw s!"function '{fd.name}' definition requires named parameters"
        let addrTaken := collectAddrTakenInStmts sym body false
          (prepScopeForFn sym fd.name) (prepParamTysMap fd.params)
        let varMemLocals := fd.params.filterMap fun p =>
          p.name.map fun nm =>
            (nm, !p.ty.isAnyRef && isPromotableLocalQualTy sym p.ty && addrTaken.contains nm)
        let rctx : LowerRefCtx := {
          sym, varAbis, varMemLocals, addrTakenLocals := addrTaken
          retIsMemRef := fd.retTy.isRef, retC0Ty := retC0
        }
        let (c0Body, _) ← lowerStmtListToC0 rctx body
        let mut upstreamLoc : Option String := none
        let mut upstreamFn : Option String := none
        let mut isFidelity := false
        let mut isExtension := false
        let mut boundedReasons : List String := []
        for p in fd.pragmas do
          match p with
          | .upstream loc fn? =>
            upstreamLoc := some loc
            upstreamFn := fn?.orElse (fun () => some fd.name)
          | .fidelity => isFidelity := true
          | .extension => isExtension := true
          | .bounded r => boundedReasons := boundedReasons ++ [r]
        let effInline := fd.isInline && fd.inlineAttr != .noinline && fd.inlineAttr != .cold
        out := out ++ [.fnDef {
          isStatic := fd.isStatic, isInline := effInline, retTy := retC0
          name := fd.name, params := namedParams, body := c0Body
          upstreamLoc, upstreamFn, isFidelity, isExtension, boundedReasons
        }]
    | .constTable td =>
      let elemC0 ← lowerQualTypeToC0 sym false td.elemTy
      let lenC0? ← td.lenExpr.mapM (lowerExprToC0 { sym })
      let initC0 ← match td.strInit with
        | some s => pure (ConstTableInit.strLit s)
        | none => pure (ConstTableInit.exprs (← td.init.mapM (lowerExprToC0 { sym })))
      out := out ++ [.constTable {
        elemTy := elemC0, name := td.name, lenExpr := lenC0?, init := initC0
      }]
    | _ => pure ()
  pure { decls := out, callTables := sym.callTables }

/-- Core PR-CPP-1 end-to-end compilation pipeline (Pass 0 → Pass 1 → Pass 3 → Pass 6). -/
public def compileCpp0Core (src : String) (headers : Std.HashMap String String := {})
    (hooks : ResolveHooks := {}) : Except String TranslationUnit := do
  let unit0 ← parseCpp0 src headers
  let (unit1, sym0) ← resolveNamespacesAndCollect unit0
  let sym := populateAliasReinterpretInfo sym0 unit1
  let unit3 ← checkAndResolveBodies hooks sym unit1 (promoteScalarAddr := false)
  lowerRefsAndEmitC0 sym unit3

end LeanQbe.T.Frontend.C0.Cpp
