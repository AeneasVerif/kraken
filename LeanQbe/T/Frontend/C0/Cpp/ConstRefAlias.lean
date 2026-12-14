/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import LeanQbe.T.Frontend.C0.Cpp.StackAllocPrep
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# C++0 Reference ABI Classification & Method Finalization (`Cpp.ConstRefAlias`)

Extracted from `ConstRef.lean` to keep module sizes well below limits:
* `RefAbi`, `refAbiOf`, `isConstTableExpr`, `localConstRefIsMemBacked`
* `methodUsesMemThis`, `fnParamRefAbiForSig`, `fnParamRefAbiAt`
* `finalizeMethodThisAndDeleted` (propagates deleted methods, local bare-`this` `.memThis`,
  and `c0_this` / `__cval` registrations)
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## Two-Tier Reference ABI Classification -/

/-- Lowered C0 ABI for a C++0 reference type (`T &` or `const T &`). -/
public inductive RefAbi : Type
  | valueReg
  | memPtr
  deriving Repr, BEq, Inhabited

/-- Determine the exact C0 ABI of a reference to `inner`:
* Mutable `T &` and any reference return ALWAYS use `.memPtr` (`T *`).
* `const T &` parameters/locals use `.valueReg` (1 register, zero memory loads) for scalars
  and `≤ 8B` structs/classes, and `.memPtr` (`const T *`) for `> 8B` structs/classes. -/
public def refAbiOf (sym : SymbolTable) (isConst : Bool) (isReturn : Bool) (inner : CppType)
    : RefAbi :=
  if isReturn || !isConst then .memPtr
  else
    match inner with
    | .bool | .int _ _ | .f64 | .ptr _ | .enumTag _ _ => .valueReg
    | .structTag [nm] _ | .named [nm] _ =>
      match sym.classes.get? nm with
      | some ci =>
        if !ci.isUnion && !ci.isPolymorphic && (ci.kind matches .regHandle _) then
          .valueReg
        else .memPtr
      | none => .memPtr
    | _ => .memPtr

/-- Return `true` if `e` indexes/references an immutable C0 constant table (`sym.constTables`). -/
public partial def isConstTableExpr (sym : SymbolTable) : CppExpr → Bool
  | .var canon => sym.constTables.contains canon
  | .index arr _ => isConstTableExpr sym arr
  | .ternary _ t f => isConstTableExpr sym t || isConstTableExpr sym f
  | _ => false

/-- Determine whether a local `const T &` initialized from `expr` (`isMemBacked`)
should use `.memPtr` (`true`) or register/frozen alias (`false`). -/
public def localConstRefIsMemBacked (sym : SymbolTable) (e : CppExpr) (isMemBacked : Bool) : Bool :=
  isMemBacked && !isConstTableExpr sym e

/-- Determine whether a `.regHandle` `const` method requires pointer `this` (`.memThis`)
due to aliasing writable capabilities, returning a reference, or local bare-`this` escape. -/
public def methodUsesMemThis (sym : SymbolTable) (ci : ClassInfo) (mi : MethodInfo) : Bool :=
  if !mi.isConst then true
  else match ci.kind with
    | .regHandle _ =>
      let clsTy := CppType.structTag [ci.canonName] false
      let retAlias := mi.retTy.isRef && typesMayAlias sym clsTy mi.retTy.stripRef.ty
      let paramAlias := mi.params.any fun p =>
        (writableCapsOfQual sym p.ty).any (typesMayAlias sym clsTy)
      let clsFieldAlias :=
        !mi.isStatic &&
          (writableCapsOfQual sym (QualType.plain clsTy)).any (typesMayAlias sym clsTy)
      retAlias || paramAlias || clsFieldAlias || mi.hasBareThis
    | _ => true

/-- Alias-aware `RefAbi` calculation for parameter `paramIdx` of a signature
`(retTy, params)` when `inner` is the referenced type. -/
public def fnParamRefAbiForSig (sym : SymbolTable) (_ : Bool) (retTy : QualType)
    (params : List ParamDecl) (paramIdx : Nat) (inner : QualType) : RefAbi :=
  if !inner.isConst then .memPtr
  else if refAbiOf sym true false inner.ty == .memPtr then .memPtr
  else if retTy.isRef && typesMayAlias sym inner.ty retTy.stripRef.ty then .memPtr
  else
    let indexed := (List.range params.length).zip params
    let hasWriter := indexed.any fun (j, pj) =>
      j != paramIdx && (writableCapsOfQual sym pj.ty).any (typesMayAlias sym inner.ty)
    if hasWriter then .memPtr else .valueReg

/-- Alias-aware `RefAbi` lookup for parameter `paramIdx` of mangled function `fnName`. -/
public def fnParamRefAbiAt (sym : SymbolTable) (fnName : String) (paramIdx : Nat)
    (inner : QualType) : RefAbi :=
  if !inner.isConst then .memPtr
  else if refAbiOf sym true false inner.ty == .memPtr then .memPtr
  else match sym.fnByMangled.get? fnName with
    | some fi => fnParamRefAbiForSig sym false fi.retTy fi.params paramIdx inner
    | none => .valueReg

/-! ## Pre-Pass 3 Method `this` ABI & Deleted-Method Finalization -/

private def baseHelperStem (nm : String) : String :=
  if nm.endsWith "__cval" || nm.endsWith "__sroa" then (nm.dropEnd 6).toString
  else if nm.endsWith "__val" || nm.endsWith "__mem" then (nm.dropEnd 5).toString
  else nm

/-- Pre-Pass 3 finalizer for class methods:
1. Propagates `md.isDeleted` onto `sym.fnByMangled` / `fnOverloads` / `freeOperators`.
2. Marks `.regHandle` `const` methods with a local bare `this` escape (`stmtHasBareThisEscape`)
   as `hasBareThis := true` so `methodUsesMemThis` selects `.memThis`.
3. Updates `c0_this` ABI and registers `{mangledName}__cval` in `sym.fnByMangled` whenever
   `methodUsesMemThis` becomes `true`. -/
public def finalizeMethodThisAndDeleted (sym : SymbolTable) (unit : CppUnit) : SymbolTable :=
  Id.run do
  let mut bareThisMeths : Std.HashSet String := {}
  let mut deletedMeths : Std.HashSet String := {}
  for d in unit.decls do
    if let .classDecl cd := d then
      if let some ci := sym.classes.get? cd.name then
        for md in cd.methods do
          if md.isDeleted then
            if let some ms := ci.methods.get? md.name then
              for mi in ms do
                if mi.isConst == md.isConst && mi.isStatic == md.isStatic &&
                    paramDeclsMatchPrep mi.params md.params then
                  deletedMeths := deletedMeths.insert mi.mangledName
          if let some body := md.body then
            if body.any stmtHasBareThisEscape then
              if let some ms := ci.methods.get? md.name then
                for mi in ms do
                  if mi.isConst == md.isConst && mi.isStatic == md.isStatic &&
                      mi.params.length == md.params.length then
                    bareThisMeths := bareThisMeths.insert mi.mangledName
  if bareThisMeths.isEmpty && deletedMeths.isEmpty then
    return sym
  let mut byM := sym.fnByMangled
  let mut ovs := sym.fnOverloads
  let mut freeOps' := sym.freeOperators
  if !deletedMeths.isEmpty then
    for (k, fi) in byM.toList do
      let baseK := baseHelperStem k
      let isDel := fi.isDeleted || deletedMeths.contains k || deletedMeths.contains baseK
      if isDel != fi.isDeleted then
        byM := byM.insert k { fi with isDeleted := isDel }
    for (stem, xs) in ovs.toList do
      let xs' := xs.map fun fi =>
        let baseK := baseHelperStem fi.mangledName
        let isDel := fi.isDeleted || deletedMeths.contains fi.mangledName ||
          deletedMeths.contains baseK
        if isDel != fi.isDeleted then { fi with isDeleted := isDel } else fi
      ovs := ovs.insert stem xs'
    freeOps' := sym.freeOperators.map fun (op, fi) =>
      let baseK := baseHelperStem fi.mangledName
      let isDel := fi.isDeleted || deletedMeths.contains fi.mangledName ||
        deletedMeths.contains baseK
      if isDel != fi.isDeleted then (op, { fi with isDeleted := isDel }) else (op, fi)
  let mut clss := sym.classes
  if !bareThisMeths.isEmpty then
    for (cnm, ci) in clss.toList do
      let mut meths' : Std.HashMap String (List MethodInfo) := {}
      let mut anyChanged := false
      for (mnm, ms) in ci.methods.toList do
        let ms' := ms.map fun mi =>
          if bareThisMeths.contains mi.mangledName && !mi.hasBareThis then
            { mi with hasBareThis := true }
          else mi
        if ms' != ms then anyChanged := true
        meths' := meths'.insert mnm ms'
      if anyChanged then
        let updatedCi := { ci with methods := meths' }
        for (_, ms) in meths'.toList do
          for mi in ms do
            if bareThisMeths.contains mi.mangledName then
              if let some prevFi := byM.get? mi.mangledName then
                let usePtr := !mi.isStatic && methodUsesMemThis sym updatedCi mi
                let fiUpdated := {
                  prevFi with
                  hasThisParam := !mi.isStatic
                  params :=
                    if mi.isStatic then prevFi.params
                    else
                      let inner : QualType :=
                        { ty := .structTag [ci.canonName] false, isConst := mi.isConst }
                      let thisP : ParamDecl :=
                        if usePtr then { ty := QualType.plain (.ptr inner), name := some "c0_this" }
                        else { ty := inner, name := some "c0_this" }
                      thisP :: mi.params
                }
                byM := byM.insert mi.mangledName fiUpdated
                if !mi.isStatic && (ci.kind matches .regHandle _) && mi.isConst && usePtr then
                  let cvalNm := s!"{mi.mangledName}__cval"
                  let clsTy : QualType :=
                    { ty := .structTag [ci.canonName] false, isConst := true }
                  let pThis : ParamDecl := { ty := clsTy, name := some "c0_this" }
                  let cvalFi : FnInfo := {
                    fiUpdated with
                    mangledName := cvalNm, stem := cvalNm
                    params := pThis :: mi.params, isStatic := true, isInline := true
                    hasThisParam := true
                  }
                  byM := byM.insert cvalNm cvalFi
        clss := clss.insert cnm updatedCi
  return {
    sym with
    fnByMangled := byM, fnOverloads := ovs, freeOperators := freeOps', classes := clss
  }

end LeanQbe.T.Frontend.C0.Cpp
