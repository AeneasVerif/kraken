/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
import LeanQbe.T.Frontend.C0.Cpp.AstMap
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# C++0 Pre-Pass-3 Shared Alias & Cast Helpers (`Cpp.StackAllocPrepSummary`)

Shared constants, field-chain helpers, strict-aliasing / writable-capability predicates, and
Pass-2.5 mutable-cast helpers re-exported by `StackAllocPrep`.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

public def fnRefClsPrefix : String := "__cpp0_fnref_"

/-- Collect all field names visible on `clsCanon` and its ancestors. -/
public def classFieldNamesInHierarchy (sym : SymbolTable) (clsCanon : String) : Std.HashSet String
    :=
  match sym.classes.get? clsCanon with
  | none => {}
  | some ci =>
    (clsCanon :: ci.ancestors).foldl (fun acc anc =>
      match sym.classes.get? anc with
      | some aci =>
        aci.fields.foldl (fun a f => if f.name == "__base" then a else a.insert f.name) acc
      | none => acc) {}

/-- Return the root local variable name if `e` is `nm` or a field chain `nm.f1.f2`. -/
public partial def rootVarOfFieldChain? : CppExpr → Option String
  | .var nm => some nm
  | .field b _ => rootVarOfFieldChain? b
  | _ => none

/-- Return all root local variable names across field chains and ternary `c ? a : b` branches. -/
public partial def rootVarsOfFieldChain : CppExpr → List String
  | .var nm => [nm]
  | .field b _ => rootVarsOfFieldChain b
  | .ternary _ t f => rootVarsOfFieldChain t ++ rootVarsOfFieldChain f
  | _ => []

public abbrev dedupStr (xs : List String) : List String := dedupStrList xs

/-! ## Strict-Aliasing & Writable-Capability Helpers (Shared by StackAllocPrep & ConstRefAlias) -/

private def unwrapScalarAlias (sym : SymbolTable) : Nat → CppType → CppType
  | 0, t => t
  | d + 1, t =>
    match t with
    | .enumTag p _ | .named p _ =>
      let nm := manglePath p
      match sym.enums.get? nm with
      | some ei => unwrapScalarAlias sym d ei.baseTy.ty
      | none =>
        match sym.typedefs.get? nm with
        | some tgt => unwrapScalarAlias sym d tgt.ty
        | none => t
    | _ => t

private def isCharOrVoidAlias (sym : SymbolTable) (t : CppType) : Bool :=
  match unwrapScalarAlias sym 8 t with
  | .void | .int false 8 | .int true 8 => true
  | _ => false

private def sameScalarAlias (sym : SymbolTable) (a b : CppType) : Bool :=
  let a := unwrapScalarAlias sym 8 a
  let b := unwrapScalarAlias sym 8 b
  if a == b then true
  else match a, b with
    | .int _ w1, .int _ w2 => w1 == w2
    | .ptr _, .ptr _ => true
    | _, _ => false

/-- Symmetric strict-aliasing and aggregate-subobject containment check: returns `true`
if writing to an lvalue of type `writeTy` may alias an object of type `readTy`. -/
public def typesMayAlias (sym : SymbolTable) (readTy writeTy : CppType) : Bool :=
  if isCharOrVoidAlias sym readTy || isCharOrVoidAlias sym writeTy then true
  else
    let rec contain (depth : Nat) (haystack needle : CppType) : Bool :=
      match depth with
      | 0 => true
      | d + 1 =>
        if sameScalarAlias sym haystack needle then true
        else match haystack with
          | .array elem _ | .span elem | .optional elem
          | .boringArray elem | .inplaceVector elem _ =>
            contain d elem.ty needle
          | .tuple ts => ts.any (fun t => contain d t.ty needle)
          | .anonAggregate _ flds => flds.any (fun fi => contain d fi.ty.ty needle)
          | .expected ok err => contain d ok.ty needle || contain d err.ty needle
          | .structTag p _ | .unionTag p _ | .named p _ =>
            let nm := manglePath p
            match sym.classes.get? nm with
            | some ci =>
              ci.fields.any (fun fi => contain d fi.ty.ty needle) ||
              (ci.isPolymorphic && sym.classes.toList.any fun (_, subCi) =>
                subCi.ancestors.contains nm &&
                subCi.fields.any (fun fi => contain d fi.ty.ty needle))
            | none =>
              match sym.typedefs.get? nm with
              | some tgt => contain d tgt.ty needle
              | none => false
          | _ => false
    contain 12 readTy writeTy || contain 12 writeTy readTy

/-- Collect all types writable through pointers/references reachable from parameter type `qt`
(treating `mutable` fields as writable even through `const` aggregates). -/
public def writableCapsOfQual (sym : SymbolTable) (qt : QualType) : List CppType :=
  let rec go (depth : Nat) (seen : List String) (t : QualType) : List CppType :=
    match depth with
    | 0 => [CppType.void]
    | d + 1 =>
      match t.ty with
      | .ptr inner | .ref inner | .rvalRef inner =>
        (if !inner.isConst then [inner.ty] else []) ++ go d seen inner
      | .span elem | .uniquePtr elem =>
        (if !elem.isConst then [elem.ty] else []) ++ go d seen elem
      | .boringArray elem =>
        let eff := { elem with isConst := t.isConst || elem.isConst }
        (if !eff.isConst then [elem.ty] else []) ++ go d seen eff
      | .array elem _ | .optional elem | .inplaceVector elem _ =>
        go d seen { elem with isConst := t.isConst || elem.isConst }
      | .expected ok err =>
        go d seen { ok with isConst := t.isConst || ok.isConst } ++
        go d seen { err with isConst := t.isConst || err.isConst }
      | .tuple ts =>
        ts.foldl (fun acc x => acc ++ go d seen { x with isConst := t.isConst || x.isConst }) []
      | .anonAggregate _ flds =>
        flds.foldl (fun acc fi =>
          let effConst := (if fi.isMutable then false else t.isConst) || fi.ty.isConst
          let mutCap := if fi.isMutable && !fi.ty.isConst then [fi.ty.ty] else []
          acc ++ mutCap ++ go d seen { fi.ty with isConst := effConst }) []
      | .structTag p _ | .unionTag p _ | .named p _ =>
        let nm := manglePath p
        if seen.contains nm then []
        else match sym.classes.get? nm with
          | some ci =>
            let isBoringHeapCls :=
              nm.startsWith "bssl_UniquePtr_" || nm.startsWith "bssl_Array_"
            let ownCaps := ci.fields.foldl (fun acc fi =>
              if isBoringHeapCls && fi.name == "m_heap" then acc
              else
                let effConst := (if fi.isMutable then false else t.isConst) || fi.ty.isConst
                let mutCap := if fi.isMutable && !fi.ty.isConst then [fi.ty.ty] else []
                acc ++ mutCap ++ go d (nm :: seen) { fi.ty with isConst := effConst }) []
            let polyCaps :=
              if !ci.isPolymorphic then []
              else sym.classes.toList.foldl (fun acc (subNm, subCi) =>
                if subCi.ancestors.contains nm && !seen.contains subNm then
                  let subSelf := if !t.isConst then [CppType.structTag [subNm] false] else []
                  let subFlds := subCi.fields.foldl (fun a fi =>
                    let effConst := (if fi.isMutable then false else t.isConst) || fi.ty.isConst
                    let mutCap := if fi.isMutable && !fi.ty.isConst then [fi.ty.ty] else []
                    a ++ mutCap ++
                      go d (subNm :: nm :: seen) { fi.ty with isConst := effConst }) []
                  acc ++ subSelf ++ subFlds
                else acc) []
            ownCaps ++ polyCaps
          | none =>
            match sym.typedefs.get? nm with
            | some tgt =>
              go d (nm :: seen) { tgt with isConst := t.isConst || tgt.isConst }
            | none => []
      | _ => []
  go 10 [] qt

/-- True iff any lowered variant (`bare`, `__mem`, `__val`, `__sroa`) of constructor `ctorMangled`
is marked `hasMutableReinterpret` in `sym.fnByMangled`. -/
public def ctorHasMutableReinterpret (sym : SymbolTable) (ctorMangled : String) : Bool :=
  (sym.fnByMangled.get? ctorMangled).any (·.hasMutableReinterpret) ||
  (sym.fnByMangled.get? s!"{ctorMangled}__mem").any (·.hasMutableReinterpret) ||
  (sym.fnByMangled.get? s!"{ctorMangled}__val").any (·.hasMutableReinterpret) ||
  (sym.fnByMangled.get? s!"{ctorMangled}__sroa").any (·.hasMutableReinterpret)

/-! ## Namespace-Conservative Mutable-Cast Detection (Pass 2.5 Alias Safety) -/

/-- Check whether canonical symbol key `k` can be named by unresolved Pass-2.5 path `(p, isG)`. -/
public def keyMatchesPathPrep (p : List String) (isG : Bool) (k : String) : Bool :=
  let full := manglePath p
  if full.isEmpty then false
  else if isG then k == full
  else k == full || k.endsWith s!"__{full}"

public def matchingClassesPrep (sym : SymbolTable) (p : List String) (isG : Bool) :
    List (String × ClassInfo) :=
  sym.classes.toList.filter fun (k, _) => keyMatchesPathPrep p isG k

public def matchingTypedefsPrep (sym : SymbolTable) (p : List String) (isG : Bool) :
    List (String × QualType) :=
  let top := sym.typedefs.toList.filter fun (k, _) => keyMatchesPathPrep p isG k
  let clsAliases := match p with
    | [alias] =>
      if isG then []
      else sym.classes.toList.filterMap fun (cls, ci) =>
        (ci.typeAliases.get? alias).map fun td => (s!"__ca__{cls}__{alias}", td)
    | _ =>
      if p.length >= 2 then
        let clsPath := p.dropLast
        let alias := p.getLast!
        sym.classes.toList.filterMap fun (cls, ci) =>
          if keyMatchesPathPrep clsPath isG cls then
            (ci.typeAliases.get? alias).map fun td => (s!"__ca__{cls}__{alias}", td)
          else none
      else []
  top ++ clsAliases

public def hasMatchingEnumPrep (sym : SymbolTable) (p : List String) (isG : Bool) : Bool :=
  sym.enums.toList.any fun (k, _) => keyMatchesPathPrep p isG k

mutual
  private partial def classMayWritePrep (sym : SymbolTable) (fuel : Nat) (seen : List String)
      (k : String) (ci : ClassInfo) : Bool :=
    if fuel == 0 then true
    else if seen.contains k then false
    else
      let isBoringHeapCls :=
        k.startsWith "bssl_UniquePtr_" || k.startsWith "bssl_Array_"
      let ownWrite := ci.fields.any fun fi =>
        if isBoringHeapCls && fi.name == "m_heap" then false
        else if fi.isMutable then true
        else qualTypeHasWritableCapPrep sym (fuel - 1) (k :: seen) { fi.ty with isConst := true }
      ownWrite ||
      (ci.isPolymorphic &&
        sym.classes.toList.any fun (subK, subCi) =>
          subCi.ancestors.contains k &&
          classMayWritePrep sym (fuel - 1) (k :: seen) subK subCi)

  /-- True iff a `const` object of type `qt` can still reach a writable location via a `mutable`
  field, nested non-const pointer/ref/span/unique_ptr, or nested aggregate (fail-closed on fuel
  exhaustion or unknown Pass-2.5 names). -/
  public partial def qualTypeHasWritableCapPrep (sym : SymbolTable) (fuel : Nat) (seen
      : List String)
      (qt : QualType) : Bool :=
    if fuel == 0 then true
    else match qt.ty with
    | .ptr inner | .ref inner | .rvalRef inner | .span inner | .uniquePtr inner =>
      pointeeMayWritePrep sym (fuel - 1) seen inner
    | .boringArray elem | .array elem _ | .arrayExpr elem _ | .optional elem
    | .inplaceVector elem _ | .inplaceVectorExpr elem _ =>
      qualTypeHasWritableCapPrep sym (fuel - 1) seen { elem with isConst := true }
    | .expected ok err =>
      qualTypeHasWritableCapPrep sym (fuel - 1) seen { ok with isConst := true } ||
      qualTypeHasWritableCapPrep sym (fuel - 1) seen { err with isConst := true }
    | .tuple ts =>
      ts.any fun x => qualTypeHasWritableCapPrep sym (fuel - 1) seen { x with isConst := true }
    | .anonAggregate _ flds =>
      flds.any fun f =>
        f.isMutable || qualTypeHasWritableCapPrep sym (fuel - 1) seen { f.ty with isConst := true }
    | .structTag p isG | .unionTag p isG | .named p isG =>
      let clss := matchingClassesPrep sym p isG
      let tds := matchingTypedefsPrep sym p isG
      let isEnum := hasMatchingEnumPrep sym p isG
      if clss.isEmpty && tds.isEmpty && !isEnum then true
      else
        clss.any (fun (k, ci) => classMayWritePrep sym (fuel - 1) seen k ci) ||
        tds.any (fun (k, td) =>
          seen.contains k ||
          qualTypeHasWritableCapPrep sym (fuel - 1) (k :: seen) { td with isConst := true })
    | .bool | .int _ _ | .f64 | .void | .enumTag _ _ | .fnPtr _ _ | .nullptrTy => false
    | _ => true

  /-- True iff dereferencing a pointer/ref/span/unique_ptr to `qt` permits writing directly
  (`!qt.isConst`) or transitively through nested `mutable` fields / pointer capabilities. -/
  public partial def pointeeMayWritePrep (sym : SymbolTable) (fuel : Nat) (seen : List String)
      (qt : QualType) : Bool :=
    if fuel == 0 then true
    else match qt.ty with
    | .named p isG =>
      let clss := matchingClassesPrep sym p isG
      let tds := matchingTypedefsPrep sym p isG
      let isEnum := hasMatchingEnumPrep sym p isG
      if clss.isEmpty && tds.isEmpty && !isEnum then true
      else if !qt.isConst && (!clss.isEmpty || isEnum) then true
      else
        clss.any (fun (k, ci) => classMayWritePrep sym (fuel - 1) seen k ci) ||
        tds.any (fun (k, td) =>
          seen.contains k ||
          pointeeMayWritePrep sym (fuel - 1) (k :: seen)
            { td with isConst := qt.isConst || td.isConst })
    | _ =>
      if !qt.isConst then true
      else qualTypeHasWritableCapPrep sym (fuel - 1) seen qt

  /-- True iff casting to target type `tgt` yields a pointer/reference/view capable of writing
  memory (conservatively checking all namespace/typedef candidates and failing closed on fuel
  exhaustion or unresolved names). -/
  public partial def isMutablePtrCastTarget (sym : SymbolTable) (tgt : QualType)
      (fuel : Nat := 16) (seen : List String := []) : Bool :=
    if fuel == 0 then true
    else match tgt.ty with
    | .ptr inner | .ref inner | .rvalRef inner | .span inner | .uniquePtr inner =>
      pointeeMayWritePrep sym (fuel - 1) seen inner
    | .named p isG =>
      let clss := matchingClassesPrep sym p isG
      let tds := matchingTypedefsPrep sym p isG
      let isEnum := hasMatchingEnumPrep sym p isG
      if clss.isEmpty && tds.isEmpty && !isEnum then true
      else
        tds.any fun (k, td) =>
          seen.contains k ||
          isMutablePtrCastTarget sym { td with isConst := tgt.isConst || td.isConst }
            (fuel - 1) (k :: seen)
    | _ => false
end

/-- True iff `e` contains a `reinterpret_cast`, `static_cast`, or C-style cast to a pointer or
reference type that can write memory directly, through nested pointers, or via `mutable`/pointer
aggregate fields. -/
public partial def exprHasMutablePtrCast (sym : SymbolTable) : CppExpr → Bool
  | .reinterpretCast tgt sub | .staticCast tgt sub | .cast tgt sub =>
    isMutablePtrCastTarget sym tgt || exprHasMutablePtrCast sym sub
  | .stdCall "cpp0::dyn_cast" tyArgs args =>
    tyArgs.any (fun tgt => pointeeMayWritePrep sym 16 [] { tgt with isConst := true }) ||
      args.any (exprHasMutablePtrCast sym)
  | e => AstMap.anyExprChildren (exprHasMutablePtrCast sym) e

private def lvalHasMutablePtrCast (sym : SymbolTable) (lv : CppLVal) : Bool :=
  AstMap.anyLValExprs (exprHasMutablePtrCast sym) lv

/-- True iff `s` contains any cast to a writable/mutable-bearing pointer/reference type (or a
local `using` type alias introducing one). -/
public partial def stmtHasMutablePtrCast (sym : SymbolTable) (s : CppStmt) : Bool :=
  match s with
  | .usingStmt (.typeAlias _ tgt) =>
    isMutablePtrCastTarget sym tgt || qualTypeHasWritableCapPrep sym 16 [] tgt
  | _ =>
    AstMap.anyStmtChildren (exprHasMutablePtrCast sym) (lvalHasMutablePtrCast sym)
      (stmtHasMutablePtrCast sym) s

end LeanQbe.T.Frontend.C0.Cpp
