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
# C++0 Interprocedural Stack-Escape Summaries (`Cpp.StackAllocPrepSummary`)

Shared constants, type predicates, and whole-TU fixpoint interprocedural escape summaries
(`FnEscapeSummary`, `FnEscapeEffects`, `computeFnEscapeEffects`) re-exported by `StackAllocPrep`.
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

/-- Interprocedural stack-pointer escape summary for a single function or method.
Parameter index `0` is `this` for non-static methods, constructors, and destructors. -/
public structure FnEscapeSummary : Type where
  paramToParam : List (Nat × Nat) := []
  paramDerefToParam : List (Nat × Nat) := []
  paramDeepStore : List (Nat × Nat) := []
  paramDerefDeepStore : List (Nat × Nat) := []
  paramToRet : List Nat := []
  paramDerefToRet : List Nat := []
  paramEscapesGlobal : List Nat := []
  retMayBeNonParam : Bool := false
  deriving Repr, BEq, Inhabited

/-- Whole-TU interprocedural escape summary table indexed by function and method keys. -/
public structure FnEscapeEffects : Type where
  byFn : Std.HashMap String FnEscapeSummary := {}
  byMethod : Std.HashMap String FnEscapeSummary := {}
  deriving Inhabited

public def maxOpt (a b : Option Nat) : Option Nat :=
  match a, b with
  | some x, some y => some (Nat.max x y)
  | some x, none => some x | none, some y => some y | none, none => none

public def foldMaxOpt (xs : List (Option Nat)) : Option Nat := xs.foldl maxOpt none

public abbrev dedupNat (xs : List Nat) : List Nat := dedupHashable xs

public abbrev dedupStr (xs : List String) : List String := dedupStrList xs

abbrev dedupPair (xs : List (Nat × Nat)) : List (Nat × Nat) := dedupHashable xs

public def unionSet (a b : Std.HashSet String) : Std.HashSet String :=
  b.toList.foldl Std.HashSet.insert a

def mergeSummary (a b : FnEscapeSummary) : FnEscapeSummary := {
  paramToParam := dedupPair (a.paramToParam ++ b.paramToParam)
  paramDerefToParam := dedupPair (a.paramDerefToParam ++ b.paramDerefToParam)
  paramDeepStore := dedupPair (a.paramDeepStore ++ b.paramDeepStore)
  paramDerefDeepStore := dedupPair (a.paramDerefDeepStore ++ b.paramDerefDeepStore)
  paramToRet := dedupNat (a.paramToRet ++ b.paramToRet)
  paramDerefToRet := dedupNat (a.paramDerefToRet ++ b.paramDerefToRet)
  paramEscapesGlobal := dedupNat (a.paramEscapesGlobal ++ b.paramEscapesGlobal)
  retMayBeNonParam := a.retMayBeNonParam || b.retMayBeNonParam
}

public partial def tyCanContainStackRef (sym : SymbolTable) (qt : QualType)
    (fuel : Nat := 12) (seen : List String := []) : Bool :=
  if fuel == 0 then true
  else match qt.ty with
    | .void | .bool | .int _ _ | .f64 | .enumTag _ _ | .nullptrTy | .fnPtr _ _ => false
    | .ptr _ | .ref _ | .rvalRef _ | .span _ => true
    | .array elem _ | .optional elem | .uniquePtr elem | .boringArray elem
    | .inplaceVector elem _ =>
      tyCanContainStackRef sym elem (fuel - 1) seen
    | .expected ok err =>
      tyCanContainStackRef sym ok (fuel - 1) seen ||
      tyCanContainStackRef sym err (fuel - 1) seen
    | .tuple ts => ts.any fun t => tyCanContainStackRef sym t (fuel - 1) seen
    | .anonAggregate _ flds => flds.any fun f => tyCanContainStackRef sym f.ty (fuel - 1) seen
    | .structTag p _ | .unionTag p _ | .named p _ =>
      let nm := manglePath p
      if nm.startsWith fnRefClsPrefix then true
      else if seen.contains nm then false
      else match sym.classes.get? nm with
        | some ci => ci.fields.any fun f => tyCanContainStackRef sym f.ty (fuel - 1) (nm :: seen)
        | none =>
          match sym.typedefs.get? nm with
          | some tgt => tyCanContainStackRef sym tgt (fuel - 1) (nm :: seen)
          | none => !sym.enums.contains nm
    | _ => (isFnRefType? qt).isSome

/-- Recursive check for whether `qt` can carry a pointer, reference, `function_ref`, or 64-bit
integer address (including inside structs/unions/arrays/tuples/containers). -/
public partial def tyCanCarryPtrOrAddr (sym : SymbolTable) (qt : QualType)
    (fuel : Nat := 12) (seen : List String := []) : Bool :=
  if fuel == 0 then true
  else match qt.ty with
    | .void | .bool | .f64 | .enumTag _ _ | .nullptrTy | .fnPtr _ _ => false
    | .int _ w => w == 64
    | .ptr _ | .ref _ | .rvalRef _ | .span _ => true
    | .array elem _ | .optional elem | .uniquePtr elem | .boringArray elem
    | .inplaceVector elem _ =>
      tyCanCarryPtrOrAddr sym elem (fuel - 1) seen
    | .expected ok err =>
      tyCanCarryPtrOrAddr sym ok (fuel - 1) seen ||
      tyCanCarryPtrOrAddr sym err (fuel - 1) seen
    | .tuple ts => ts.any fun t => tyCanCarryPtrOrAddr sym t (fuel - 1) seen
    | .anonAggregate _ flds => flds.any fun f => tyCanCarryPtrOrAddr sym f.ty (fuel - 1) seen
    | .structTag p _ | .unionTag p _ | .named p _ =>
      let nm := manglePath p
      if nm.startsWith fnRefClsPrefix then true
      else if seen.contains nm then false
      else match sym.classes.get? nm with
        | some ci => ci.fields.any fun f => tyCanCarryPtrOrAddr sym f.ty (fuel - 1) (nm :: seen)
        | none =>
          match sym.typedefs.get? nm with
          | some tgt => tyCanCarryPtrOrAddr sym tgt (fuel - 1) (nm :: seen)
          | none => !sym.enums.contains nm
    | _ => (isFnRefType? qt).isSome

public def isInplaceVecQual (qt : QualType) : Bool :=
  match qt.stripRef.ty with
  | .inplaceVector _ _ => true
  | .structTag [nm] _ | .named [nm] _ => nm.startsWith "bssl_InplaceVector_"
  | _ => false

public def fldIsCArrayInSym (sym : SymbolTable) (fld : String) : Bool :=
  sym.classes.toList.any fun (_, ci) =>
    ci.fields.any fun f => f.name == fld && (f.ty.ty matches .array _ _)

public def fldIsInlineArrInSym (sym : SymbolTable) (fld : String) : Bool :=
  sym.classes.toList.any fun (_, ci) =>
    ci.fields.any fun f => f.name == fld &&
      ((f.ty.ty matches .array _ _) || isInplaceVecQual f.ty)

public def isPureNonPtrStdCall (fn : String) : Bool :=
  fn == "__cpp_sroa_flag" || fn == "__cpp_span_size" || fn == "__cpp_span_empty" ||
  fn == "__cpp_opt_eq" || fn == "__cpp_exp_eq" || fn == "__cpp_self_ne" ||
  fn == "__cpp_find" || fn == "cpp0::is_a" || fn == "__cpp_mv_dead" ||
  fn == "__cpp_mv_live" || fn == "__cpp_ivec_moved" || fn == "__cpp_std_dtor" ||
  fn == "__cpp_ext_dtor_placeholder" || fn == "cpp0::destroy" ||
  fn == "__cpp_placement_move"

public def isPassThrough1StdCall (fn : String) : Bool :=
  fn == "__cpp_span_data" || fn == "__cpp_span_sub" ||
  fn == "__cpp_opt_val" || fn == "__cpp_opt_unchk" ||
  fn == "__cpp_opt_take" || fn == "__cpp_opt_take_chk" ||
  fn == "__cpp_exp_val" || fn == "__cpp_exp_unchk" ||
  fn == "__cpp_exp_take" || fn == "__cpp_exp_take_chk" ||
  fn == "__cpp_exp_err" || fn == "__cpp_exp_err_unchk" ||
  fn == "__cpp_std_copy" || fn == "cpp0::dyn_cast" || fn == "__cpp_to_span" ||
  fn == "__cpp_try_chk" || fn == "__cpp_try_take" ||
  fn == "__cpp_try_err" || fn == "__cpp_try_err_void"

public def isMultiArgValueStdCall (fn : String) : Bool :=
  fn == "__cpp_opt_valor" || fn == "__cpp_exp_valor" ||
  fn == "__cpp_min" || fn == "__cpp_max" || fn == "min" || fn == "max" ||
  fn == "__cpp_clamp" || fn == "clamp"

public def stdCallValueArgs (fn : String) (args : List CppExpr) : List CppExpr :=
  if fn == "__cpp_opt_valor" || fn == "__cpp_exp_valor" ||
      fn == "__cpp_min" || fn == "__cpp_max" || fn == "min" || fn == "max" then
    args.take 2
  else if fn == "__cpp_clamp" || fn == "clamp" then
    args.take 3
  else if fn == "__cpp_span_data" || fn == "__cpp_span_sub" then
    args.take 1
  else args

public def isByValAggQual (qt : QualType) : Bool :=
  !(qt.ty matches .ptr _ | .ref _ | .rvalRef _ | .span _)

public def isKnownSafeExternalCall (nm : String) : Bool :=
  nm == "c0_abort" || nm.startsWith "c0_slab_" || nm.startsWith "c0_page_" ||
  nm.startsWith "c0_buddy_" || nm.startsWith "c0_f64_" ||
  nm == "c0_malloc" || nm == "c0_calloc" || nm == "c0_realloc" || nm == "c0_free" ||
  nm == "c0_mheap_malloc" || nm == "c0_mheap_realloc" || nm == "c0_mheap_free" ||
  nm == "bssl_make_span" || nm == "bssl_make_const_span" ||
  nm == "bssl_memzero" || nm == "bssl_cleanse" || nm == "bssl_crypto_memcmp"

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

private partial def hasMutableCarryField (sym : SymbolTable) (qt : QualType)
    (fuel : Nat := 8) (seen : List String := []) : Bool :=
  if fuel == 0 then true
  else match qt.ty with
    | .array elem _ => hasMutableCarryField sym elem (fuel - 1) seen
    | .anonAggregate _ flds =>
      flds.any fun fi =>
        (fi.isMutable && !fi.ty.isConst && tyCanCarryPtrOrAddr sym fi.ty) ||
        hasMutableCarryField sym fi.ty (fuel - 1) seen
    | .structTag p _ | .unionTag p _ | .named p _ =>
      let nm := manglePath p
      if seen.contains nm then false
      else match sym.classes.get? nm with
        | some ci =>
          let ownHas := ci.fields.any fun fi =>
            (fi.isMutable && !fi.ty.isConst && tyCanCarryPtrOrAddr sym fi.ty) ||
            hasMutableCarryField sym fi.ty (fuel - 1) (nm :: seen)
          ownHas ||
          (ci.isPolymorphic && sym.classes.toList.any fun (subNm, subCi) =>
            subCi.ancestors.contains nm && !seen.contains subNm &&
            subCi.fields.any fun fi =>
              (fi.isMutable && !fi.ty.isConst && tyCanCarryPtrOrAddr sym fi.ty) ||
              hasMutableCarryField sym fi.ty (fuel - 1) (subNm :: nm :: seen))
        | none =>
          match sym.typedefs.get? nm with
          | some tgt => hasMutableCarryField sym tgt (fuel - 1) (nm :: seen)
          | none => false
    | _ => false

private partial def byValAggCanDeepReceive (sym : SymbolTable) (qt : QualType)
    (fuel : Nat := 10) (seen : List String := []) : Bool :=
  if fuel == 0 then true
  else match qt.ty with
    | .ptr inn | .ref inn | .rvalRef inn | .span inn | .uniquePtr inn | .boringArray inn =>
      inn.ty == .void ||
      (writableCapsOfQual sym inn).any fun t =>
        t == .void || tyCanCarryPtrOrAddr sym (QualType.plain t)
    | .array elem _ | .optional elem | .inplaceVector elem _ =>
      byValAggCanDeepReceive sym elem (fuel - 1) seen
    | .expected ok err =>
      byValAggCanDeepReceive sym ok (fuel - 1) seen ||
      byValAggCanDeepReceive sym err (fuel - 1) seen
    | .tuple ts => ts.any fun t => byValAggCanDeepReceive sym t (fuel - 1) seen
    | .anonAggregate _ flds =>
      flds.any fun f => byValAggCanDeepReceive sym f.ty (fuel - 1) seen
    | .structTag p _ | .unionTag p _ | .named p _ =>
      let nm := manglePath p
      if seen.contains nm then false
      else match sym.classes.get? nm with
        | some ci =>
          let isBoringHeapCls :=
            nm.startsWith "bssl_UniquePtr_" || nm.startsWith "bssl_Array_"
          ci.fields.any fun f =>
            !(isBoringHeapCls && f.name == "m_heap") &&
            byValAggCanDeepReceive sym f.ty (fuel - 1) (nm :: seen)
        | none =>
          match sym.typedefs.get? nm with
          | some tgt => byValAggCanDeepReceive sym tgt (fuel - 1) (nm :: seen)
          | none => false
    | _ => false

/-- True iff parameter type `qt` can receive a shallow store of a pointer/address (including
writable `void*`, a `const` struct with a `mutable` pointer-carrying field, or a by-value
aggregate containing a writable pointer/reference to a pointer-carrying type). -/
public def canReceiveStackStore (sym : SymbolTable) (qt : QualType) : Bool :=
  match qt.ty with
  | .ptr inn | .ref inn | .rvalRef inn | .span inn =>
    (!inn.isConst && (inn.ty == .void || tyCanCarryPtrOrAddr sym inn)) ||
    hasMutableCarryField sym inn
  | _ =>
    (writableCapsOfQual sym qt).any fun t =>
      t == .void || tyCanCarryPtrOrAddr sym (QualType.plain t)

/-- True iff parameter type `qt` can receive a deep (`>= 2` deref) store of a pointer/address. -/
public def canDeepReceiveStackStore (sym : SymbolTable) (qt : QualType) : Bool :=
  match qt.ty with
  | .ptr inn | .ref inn | .rvalRef inn | .span inn =>
    inn.ty == .void ||
    (writableCapsOfQual sym inn).any fun t =>
      t == .void || tyCanCarryPtrOrAddr sym (QualType.plain t)
  | _ => byValAggCanDeepReceive sym qt

def parseVDispTag? (nm : String) : Option (String × String) :=
  let virtPfx := "__cpp0_virt__:"
  let vdtorPfx := "__cpp0_vdtor__:"
  if nm.startsWith virtPfx then
    let rest := (nm.drop virtPfx.length).toString
    match rest.splitOn ":" with
    | [rCls, mMang] => some (rCls, mMang)
    | _ => none
  else if nm.startsWith vdtorPfx then
    let rCls := (nm.drop vdtorPfx.length).toString
    if rCls.isEmpty then none else some (rCls, s!"{rCls}__dtor")
  else none

public def stripVDispTag (nm : String) : String :=
  match parseVDispTag? nm with
  | some (_, mMang) => mMang
  | none => nm

public def lookupSummaryForMethod? (sym : SymbolTable) (effs : FnEscapeEffects)
    (cls? : Option String) (meth : String) : Option FnEscapeSummary :=
  match parseVDispTag? meth with
  | some (recvCls, baseMangled) =>
    if meth.startsWith "__cpp0_vdtor__:" then
      let subClasses := sym.classes.toList.filterMap fun (_, ci) =>
        if ci.canonName == recvCls || ci.ancestors.contains recvCls then some ci else none
      let dtorNames := dedupStr (subClasses.filterMap fun ci =>
        if ci.isAbstract then none else ci.dtorMangledName)
      if dtorNames.isEmpty then none
      else dtorNames.foldlM (fun acc dm =>
        match effs.byFn.get? dm <|> effs.byMethod.get? dm with
        | some s => some (mergeSummary acc s)
        | none => none) {}
    else
      let baseMi? : Option MethodInfo :=
        sym.classes.toList.findSome? fun (_, ci) =>
          ci.methods.toList.findSome? fun (_, mis) =>
            mis.find? (·.mangledName == baseMangled)
      match baseMi? with
      | none => none
      | some baseMi =>
        let rawNm := baseMi.methodName
        let wantConst := baseMi.isConst
        let wantArity := baseMi.params.length
        let subClasses := sym.classes.toList.filterMap fun (_, ci) =>
          if ci.canonName == recvCls || ci.ancestors.contains recvCls then some ci else none
        let concreteMangled := dedupStr (subClasses.filterMap fun ci =>
          let found? := (ci.canonName :: ci.ancestors).findSome? fun anc =>
            (sym.classes.get? anc).bind fun aci =>
              (aci.methods.getD rawNm []).find? fun mi =>
                !mi.isStatic && mi.isConst == wantConst && mi.params.length == wantArity
          found?.bind fun mi => if mi.isPureVirtual then none else some mi.mangledName)
        if concreteMangled.isEmpty then none
        else concreteMangled.foldlM (fun acc mName =>
          match effs.byMethod.get? mName <|> effs.byFn.get? mName with
          | some s => some (mergeSummary acc s)
          | none => none) {}
  | none =>
    (cls?.bind fun c => effs.byMethod.get? s!"{c}::{meth}") <|>
      effs.byMethod.get? meth <|> effs.byFn.get? meth

private def shiftSummaryParams (s : FnEscapeSummary) (delta : Nat) : FnEscapeSummary := {
  paramToParam := s.paramToParam.map fun (a, b) => (a + delta, b + delta)
  paramDerefToParam := s.paramDerefToParam.map fun (a, b) => (a + delta, b + delta)
  paramDeepStore := s.paramDeepStore.map fun (a, b) => (a + delta, b + delta)
  paramDerefDeepStore := s.paramDerefDeepStore.map fun (a, b) => (a + delta, b + delta)
  paramToRet := s.paramToRet.map (· + delta)
  paramDerefToRet := s.paramDerefToRet.map (· + delta)
  paramEscapesGlobal := s.paramEscapesGlobal.map (· + delta)
  retMayBeNonParam := s.retMayBeNonParam
}

public def lookupSummaryForCall? (sym : SymbolTable) (effs : FnEscapeEffects) (fn : List String) :
    Option FnEscapeSummary :=
  let stem := manglePath fn
  if (parseVDispTag? stem).isSome then
    lookupSummaryForMethod? sym effs none stem
  else if let some tblNm := parseCallTableCallee? stem then
    let tuPfx := "__cpp0_fnreftbl_tu"
    if tblNm.startsWith tuPfx then
      let rest := (tblNm.drop tuPfx.length).toString
      let thPfx := s!"__cpp0_fnref_th_tu{rest}_"
      let thNames := dedupStr (sym.fnByMangled.toList.filterMap fun (nm, _) =>
        if nm.startsWith thPfx then
          let suf := (nm.drop thPfx.length).toString
          if !suf.isEmpty && suf.all Char.isDigit then some nm else none
        else none)
      if thNames.isEmpty then none
      else
        (thNames.foldlM (fun acc th =>
          match effs.byFn.get? th with
          | some s => some (mergeSummary acc s)
          | none => none) {}).map fun s => shiftSummaryParams s 1
    else none
  else if stem.startsWith fnRefClsPrefix && stem.endsWith "__ctor__sroa" then
    some { paramToRet := [0] }
  else if let some indTag := parseIndCallCallee? stem then
    -- Single-TU closed-world `fnref_tu{i}_{sig}` merges all local thunks (failing closed to `none`
    -- if none exist). Multi-TU `fnref_{sig}` is open across TUs so it conservatively returns `none`
    -- (matching open function pointers) to prevent cross-TU stack-escape bypasses.
    if indTag.startsWith "fnref_tu" then
      let thPfx := s!"__cpp0_fnref_th_tu{(indTag.drop "fnref_tu".length).toString}_"
      let thNames := dedupStr (sym.fnByMangled.toList.filterMap fun (nm, _) =>
        if nm.startsWith thPfx then
          let suf := (nm.drop thPfx.length).toString
          if !suf.isEmpty && suf.all Char.isDigit then some nm else none
        else none)
      if thNames.isEmpty then none
      else
        (thNames.foldlM (fun acc th =>
          match effs.byFn.get? th with
          | some s => some (mergeSummary acc s)
          | none => none) {}).map fun s => shiftSummaryParams s 1
    else none
  else
    effs.byFn.get? stem <|> effs.byMethod.get? stem <|>
      (fn.getLast?.bind fun raw => effs.byFn.get? raw <|> effs.byMethod.get? raw)

/-! ## Whole-TU Interprocedural Summary Computation (`computeFnEscapeEffects`) -/

private structure SumCtx : Type where
  sym : SymbolTable
  effs : FnEscapeEffects
  retIsRef : Bool := false
  classFields : Std.HashSet String := {}
  localVars : Std.HashSet String := {}
  varTys : Std.HashMap String QualType := {}
  localArrays : Std.HashSet String := {}
  paramRefs : Std.HashMap String Nat := {}
  varDirect : Std.HashMap String (List Nat) := {}
  varDeref : Std.HashMap String (List Nat) := {}
  varPtrTarget : Std.HashMap String (List Nat) := {}
  localPts : Std.HashMap String (List String) := {}
  localPtsUnk : Std.HashSet String := {}
  addrTakenLocals : Std.HashSet String := {}
  paramDerefDirect : Std.HashMap Nat (List Nat) := {}
  paramDeepDerefDirect : Std.HashMap Nat (List Nat) := {}
  paramDerefUnk : Std.HashSet Nat := {}
  varDerefUnk : Std.HashSet String := {}
  summary : FnEscapeSummary := {}

private def SumCtx.addDirect (c : SumCtx) (nm : String) (ps : List Nat) : SumCtx :=
  if ps.isEmpty then c
  else { c with varDirect := c.varDirect.insert nm (dedupNat (c.varDirect.getD nm [] ++ ps)) }

private def SumCtx.addDeref (c : SumCtx) (nm : String) (ps : List Nat) : SumCtx :=
  if ps.isEmpty then c
  else { c with varDeref := c.varDeref.insert nm (dedupNat (c.varDeref.getD nm [] ++ ps)) }

private def SumCtx.addPtrTarget (c : SumCtx) (nm : String) (ps : List Nat) : SumCtx :=
  if ps.isEmpty then c
  else
    let cur := c.varPtrTarget.getD nm []
    { c with varPtrTarget := c.varPtrTarget.insert nm (dedupNat (cur ++ ps)) }

private def SumCtx.addLocalPts (c : SumCtx) (nm : String) (tgts : List String) : SumCtx :=
  if tgts.isEmpty then c
  else
    let cur := c.localPts.getD nm []
    { c with localPts := c.localPts.insert nm (dedupStr (cur ++ tgts)) }

private def SumCtx.markLocalPtsUnk (c : SumCtx) (nm : String) : SumCtx :=
  { c with localPtsUnk := c.localPtsUnk.insert nm }

private def SumCtx.addParamDerefDirect (c : SumCtx) (d : Nat) (ps : List Nat) : SumCtx :=
  if ps.isEmpty then c
  else
    let cur := c.paramDerefDirect.getD d []
    { c with paramDerefDirect := c.paramDerefDirect.insert d (dedupNat (cur ++ ps)) }

private def SumCtx.addParamDeepDerefDirect (c : SumCtx) (d : Nat) (ps : List Nat) : SumCtx :=
  if ps.isEmpty then c
  else
    let cur := c.paramDeepDerefDirect.getD d []
    { c with paramDeepDerefDirect := c.paramDeepDerefDirect.insert d (dedupNat (cur ++ ps)) }

private def SumCtx.markParamDerefUnk (c : SumCtx) (d : Nat) : SumCtx :=
  { c with paramDerefUnk := c.paramDerefUnk.insert d }

private def SumCtx.setVarDerefUnk (c : SumCtx) (nm : String) (isUnk : Bool) : SumCtx :=
  { c with varDerefUnk := if isUnk then c.varDerefUnk.insert nm else c.varDerefUnk.erase nm }

private def SumCtx.addSummary (c : SumCtx) (s : FnEscapeSummary) : SumCtx :=
  { c with summary := mergeSummary c.summary s }

private def mapNatListChanged (prev next : Std.HashMap String (List Nat)) : Bool :=
  next.toList.any fun (k, vs) =>
    let pvs := prev.getD k []
    vs.any fun v => !pvs.contains v

private def natMapNatListChanged (prev next : Std.HashMap Nat (List Nat)) : Bool :=
  next.toList.any fun (k, vs) =>
    let pvs := prev.getD k []
    vs.any fun v => !pvs.contains v

private def mapStrListChanged (prev next : Std.HashMap String (List String)) : Bool :=
  next.toList.any fun (k, vs) =>
    let pvs := prev.getD k []
    vs.any fun v => !pvs.contains v

private def sumCtxChanged (prev next : SumCtx) : Bool :=
  prev.summary != next.summary ||
  mapNatListChanged prev.varDirect next.varDirect ||
  mapNatListChanged prev.varDeref next.varDeref ||
  mapNatListChanged prev.varPtrTarget next.varPtrTarget ||
  natMapNatListChanged prev.paramDerefDirect next.paramDerefDirect ||
  natMapNatListChanged prev.paramDeepDerefDirect next.paramDeepDerefDirect ||
  next.paramDerefUnk.toList.any (fun k => !prev.paramDerefUnk.contains k) ||
  next.varDerefUnk.toList.any (fun k => !prev.varDerefUnk.contains k) ||
  mapStrListChanged prev.localPts next.localPts ||
  next.localPtsUnk.toList.any fun k => !prev.localPtsUnk.contains k

partial def sumRootVarsOfLValExpr : CppExpr → List String
  | .var nm => [nm]
  | .thisExpr | .unary .deref .thisExpr | .arrow .thisExpr _ => ["__this__"]
  | .field b _ | .index b _ | .cast _ b | .staticCast _ b
  | .reinterpretCast _ b | .stdMove b => sumRootVarsOfLValExpr b
  | .ternary _ t f => sumRootVarsOfLValExpr t ++ sumRootVarsOfLValExpr f
  | _ => []

private def isFnRefQualPrep (qt : QualType) : Bool :=
  (isFnRefType? qt).isSome ||
  match qt.stripRef.ty with
  | .structTag [cls] _ | .named [cls] _ => cls.startsWith fnRefClsPrefix
  | _ => false

private partial def collectBodyArrayLocalsStmt (acc : Std.HashSet String) (s : CppStmt) :
    Std.HashSet String :=
  let acc1 := match s with
    | .decl ty nm _ | .autoDecl ty nm _ | .ctorDecl ty nm _ =>
      if !ty.isAnyRef && ((ty.ty matches .array _ _) || isInplaceVecQual ty) then
        acc.insert nm
      else acc
    | .callStmt tgts _ _ _ =>
      tgts.foldl (fun a t => match t with
        | .decl dty nm =>
          if !dty.isAnyRef && ((dty.ty matches .array _ _) || isInplaceVecQual dty) then
            a.insert nm
          else a
        | _ => a) acc
    | _ => acc
  AstMap.foldStmtChildren (fun a _ => a) (fun a _ => a) collectBodyArrayLocalsStmt acc1 s

private def markCallArgsImplicitAddr (acc0 : Std.HashSet String)
    (params? : Option (List ParamDecl)) (args : List CppExpr) : Std.HashSet String :=
  match params? with
  | some ps =>
    (List.range args.length).foldl (fun acc i =>
      let takesAddr := match ps[i]? with
        | some p => p.ty.isAnyRef || isFnRefQualPrep p.ty
        | none => true
      if takesAddr then (sumRootVarsOfLValExpr args[i]!).foldl Std.HashSet.insert acc
      else acc) acc0
  | none =>
    args.foldl (fun acc a => (sumRootVarsOfLValExpr a).foldl Std.HashSet.insert acc) acc0

public def lookupCtorParamsPrep? (sym : SymbolTable) (fnNm : String) :
    Option (List ParamDecl) :=
  match sym.fnByMangled.get? fnNm with
  | some fi => some fi.params
  | none =>
    let (stem, isMem) : String × Bool :=
      if fnNm.endsWith "__mem" then ((fnNm.dropEnd 5).toString, true)
      else if fnNm.endsWith "__val" then ((fnNm.dropEnd 5).toString, false)
      else if fnNm.endsWith "__sroa" then ((fnNm.dropEnd 6).toString, false)
      else (fnNm, false)
    sym.classes.toList.findSome? fun (clsNm, ci) =>
      (ci.ctors.find? (·.mangledName == stem)).map fun c =>
        if isMem then
          let thisP : ParamDecl :=
            { ty := QualType.plain (.ptr (QualType.plain (.structTag [clsNm] false))) }
          thisP :: c.params
        else c.params

private def resolveCallParamsForAddr? (sym : SymbolTable) (fn : List String) :
    Option (List ParamDecl) :=
  match fn with
  | [s] =>
    if s.startsWith "__cpp0_fnref_bind" || s.startsWith "__cpp0_fnref_ctor" then none
    else lookupCtorParamsPrep? sym s
  | _ => lookupCtorParamsPrep? sym (manglePath fn)

private def resolveMethodParamsForAddr? (sym : SymbolTable) (meth : String) :
    Option (List ParamDecl) :=
  let realM := stripVDispTag meth
  match sym.fnByMangled.get? meth <|> sym.fnByMangled.get? realM with
  | some fi => some (if fi.hasThisParam then fi.params.drop 1 else fi.params)
  | none => none

private def markCtorArgsImplicitAddr (sym : SymbolTable) (acc0 : Std.HashSet String)
    (ty : QualType) (args : List CppExpr) : Std.HashSet String :=
  if isFnRefQualPrep ty then markCallArgsImplicitAddr acc0 none args
  else match ty.stripRef.ty with
    | .structTag p _ | .unionTag p _ | .named p _ =>
      match sym.classes.get? (manglePath p) with
      | some ci =>
        let cands := ci.ctors.filter fun c => c.params.length >= args.length
        if cands.isEmpty then markCallArgsImplicitAddr acc0 none args
        else
          (List.range args.length).foldl (fun acc i =>
            let anyRef := cands.any fun c =>
              match c.params[i]? with
              | some pm => pm.ty.isAnyRef || isFnRefQualPrep pm.ty
              | none => true
            if anyRef then (sumRootVarsOfLValExpr args[i]!).foldl Std.HashSet.insert acc
            else acc) acc0
      | none => markCallArgsImplicitAddr acc0 none args
    | _ => acc0

private def qualTyIsPlainScalarAddr (qt : QualType) : Bool :=
  !qt.isAnyRef &&
  match qt.ty with
  | .void | .bool | .int _ _ | .f64 | .enumTag _ => true
  | _ => false

private def methodCannotLeakThisAddr (sym : SymbolTable) (meth : String) : Bool :=
  let realM := stripVDispTag meth
  if realM.startsWith "bssl_UniquePtr_" || realM.startsWith "bssl_Array_" then true
  else match sym.fnByMangled.get? meth <|> sym.fnByMangled.get? realM with
    | some fi =>
      let userParams := if fi.hasThisParam then fi.params.drop 1 else fi.params
      qualTyIsPlainScalarAddr fi.retTy && userParams.all (fun p => qualTyIsPlainScalarAddr p.ty)
    | none => false

private partial def collectImplicitAddrTakenExpr (sym : SymbolTable)
    (arrLocals : Std.HashSet String) (skipPureScalarMethods : Bool)
    (acc : Std.HashSet String) (e : CppExpr) :
    Std.HashSet String :=
  match e with
  | .sizeofExpr _ => acc
  | _ =>
    let acc1 := match e with
      | .unary .addrOf sub =>
        (sumRootVarsOfLValExpr sub).foldl Std.HashSet.insert acc
      | .var nm => if arrLocals.contains nm then acc.insert nm else acc
      | .field b fld =>
        if fldIsCArrayInSym sym fld then
          (sumRootVarsOfLValExpr b).foldl Std.HashSet.insert acc
        else acc
      | .spanMake _ p _ =>
        (sumRootVarsOfLValExpr p).foldl Std.HashSet.insert acc
      | .methodCall obj meth args =>
        let a1 :=
          if skipPureScalarMethods && methodCannotLeakThisAddr sym meth then acc
          else (sumRootVarsOfLValExpr obj).foldl Std.HashSet.insert acc
        markCallArgsImplicitAddr a1 (resolveMethodParamsForAddr? sym meth) args
      | .arrowMethodCall _ meth args =>
        markCallArgsImplicitAddr acc (resolveMethodParamsForAddr? sym meth) args
      | .call fn _ args =>
        markCallArgsImplicitAddr acc (resolveCallParamsForAddr? sym fn) args
      | .callExpr _ args =>
        markCallArgsImplicitAddr acc none args
      | .ctorCall ty args =>
        markCtorArgsImplicitAddr sym acc ty args
      | .stdCall fn _ args =>
        if fn == "bssl_make_span" || fn == "bssl_make_const_span" ||
            fn == "__cpp_to_span" || fn == "__cpp_placement_move" ||
            fn == "swap" || fn == "__cpp_span_data" then
          markCallArgsImplicitAddr acc none args
        else acc
      | _ => acc
    AstMap.foldExprChildren (collectImplicitAddrTakenExpr sym arrLocals skipPureScalarMethods)
      acc1 e

private def collectImplicitAddrTakenLVal (sym : SymbolTable) (arrLocals : Std.HashSet String)
    (skipPureScalarMethods : Bool) (acc : Std.HashSet String) (lv : CppLVal) :
    Std.HashSet String :=
  AstMap.foldLValExprs (collectImplicitAddrTakenExpr sym arrLocals skipPureScalarMethods) acc lv

private partial def collectImplicitAddrTakenStmt (sym : SymbolTable)
    (arrLocals : Std.HashSet String) (retIsRef skipPureScalarMethods : Bool)
    (acc : Std.HashSet String) (s : CppStmt) : Std.HashSet String :=
  let acc1 := match s with
    | .decl ty _ (.expr e) | .autoDecl ty _ e =>
      if ty.isAnyRef || isFnRefQualPrep ty then
        (sumRootVarsOfLValExpr e).foldl Std.HashSet.insert acc
      else acc
    | .decl ty _ (.ctorArgs args) | .ctorDecl ty _ args =>
      markCtorArgsImplicitAddr sym acc ty args
    | .callStmt _ fn _ args =>
      markCallArgsImplicitAddr acc (resolveCallParamsForAddr? sym fn) args
    | .retStmt vals =>
      if retIsRef then
        vals.foldl (fun a v => (sumRootVarsOfLValExpr v).foldl Std.HashSet.insert a) acc
      else acc
    | _ => acc
  AstMap.foldStmtChildren (collectImplicitAddrTakenExpr sym arrLocals skipPureScalarMethods)
    (collectImplicitAddrTakenLVal sym arrLocals skipPureScalarMethods)
    (collectImplicitAddrTakenStmt sym arrLocals retIsRef skipPureScalarMethods) acc1 s

/-- Collect all local variables whose address is explicitly (`&x`) or implicitly taken
(via ref binding, non-static method `this`, ref/fnRef call arguments, array decay, `spanMake`,
`__cpp_placement_move`, or ref return). Shared by `StackAllocPrepSummary`, `StackAllocPrep`, and
`MoveSemCheck`. -/
public def collectBodyImplicitAddrTaken (sym : SymbolTable) (retIsRef : Bool)
    (inits : List MemberInit) (body : List CppStmt) (skipPureScalarMethods : Bool := false) :
    Std.HashSet String :=
  let arrLocals := body.foldl collectBodyArrayLocalsStmt {}
  let acc0 := inits.foldl (fun a mi =>
    mi.args.foldl (collectImplicitAddrTakenExpr sym arrLocals skipPureScalarMethods) a) {}
  body.foldl (collectImplicitAddrTakenStmt sym arrLocals retIsRef skipPureScalarMethods) acc0

private partial def unwrapSumTypedef (sym : SymbolTable) (qt : QualType)
    (fuel : Nat := 8) : QualType :=
  if fuel == 0 then qt
  else match qt.ty with
    | .named p _ =>
      match sym.typedefs.get? (manglePath p) with
      | some tgt => unwrapSumTypedef sym tgt (fuel - 1)
      | none => qt
    | _ => qt

private def sumLookupFieldTy? (sym : SymbolTable) (qt : QualType) (fld : String) :
    Option QualType :=
  let u := unwrapSumTypedef sym qt.stripRef
  match u.ty with
  | .anonAggregate _ flds => (flds.find? (·.name == some fld)).map (·.ty)
  | .structTag p _ | .unionTag p _ | .named p _ =>
    let key := manglePath p
    (sym.classes.get? key).bind fun ci =>
      (ci.canonName :: ci.ancestors).findSome? fun anc =>
        (sym.classes.get? anc).bind fun aci =>
          (aci.fields.find? fun f => f.name == fld && f.name != "__base").map (·.ty)
  | _ => none

private partial def sumInferExprTy? (c : SumCtx) : CppExpr → Option QualType
  | .var nm =>
    (c.varTys.get? nm).bind fun ty => if ty.hasAuto then none else some ty
  | .thisExpr => c.varTys.get? "this"
  | .cast ty _ | .staticCast ty _ | .reinterpretCast ty _ =>
    if ty.hasAuto then none else some ty
  | .unary .addrOf sub =>
    (sumInferExprTy? c sub).map fun st => QualType.plain (.ptr st.stripRef)
  | .field b fld => (sumInferExprTy? c b).bind fun bt => sumLookupFieldTy? c.sym bt fld
  | .arrow p fld =>
    (sumInferExprTy? c p).bind fun pt =>
      let upt := unwrapSumTypedef c.sym pt.stripRef
      match upt.ty with
      | .ptr inn | .uniquePtr inn => sumLookupFieldTy? c.sym inn fld
      | _ => none
  | .unary .deref p =>
    (sumInferExprTy? c p).bind fun pt =>
      let upt := unwrapSumTypedef c.sym pt.stripRef
      match upt.ty with | .ptr inn | .uniquePtr inn => some inn | _ => none
  | .index a _ =>
    (sumInferExprTy? c a).bind fun aty =>
      let uaty := unwrapSumTypedef c.sym aty.stripRef
      match uaty.ty with
      | .ptr el | .array el _ | .span el | .boringArray el | .inplaceVector el _ => some el
      | _ => none
  | .stdCall fn tyArgs _ =>
    match fn, tyArgs with
    | "__cpp_sroa_flag", _ | "__cpp_span_empty", _ | "__cpp_opt_eq", _
    | "__cpp_exp_eq", _ | "__cpp_self_ne", _ | "cpp0::is_a", _ => some (QualType.plain .bool)
    | "__cpp_span_size", _ => some (QualType.plain CppType.u64)
    | "__cpp_span_data", [elem] => some (QualType.plain (.ptr elem))
    | "__cpp_span_sub", [elem] => some (QualType.plain (.span elem))
    | "__cpp_span_idx", [elem] | "__cpp_span_at", [elem] => some elem
    | "__cpp_opt_val", [elem] | "__cpp_opt_unchk", [elem] | "__cpp_opt_valor", [elem]
    | "__cpp_opt_take", [elem] | "__cpp_opt_take_chk", [elem]
    | "__cpp_std_copy", [elem] => some { elem with isConst := false }
    | "__cpp_exp_val", [okTy, _] | "__cpp_exp_unchk", [okTy, _]
    | "__cpp_exp_valor", [okTy, _] | "__cpp_exp_take", [okTy, _]
    | "__cpp_exp_take_chk", [okTy, _] => some { okTy with isConst := false }
    | "__cpp_exp_err", [_, errTy] | "__cpp_exp_err_unchk", [_, errTy] =>
      some { errTy with isConst := false }
    | "__cpp_min", [valTy] | "__cpp_max", [valTy] | "__cpp_clamp", [valTy] =>
      some { valTy with isConst := false }
    | _, _ => none
  | _ => none

private def isInlineArrayQualSum (sym : SymbolTable) (qt : QualType) : Bool :=
  !qt.isAnyRef &&
  let u := unwrapSumTypedef sym qt
  (u.ty matches .array _ _) || isInplaceVecQual u

private def isInlineArrayExprSum (c : SumCtx) (e : CppExpr) : Bool :=
  match sumInferExprTy? c e with
  | some ty => isInlineArrayQualSum c.sym ty
  | none =>
    match e with
    | .var nm =>
      c.localArrays.contains nm ||
        (!c.localVars.contains nm && c.classFields.contains nm && fldIsInlineArrInSym c.sym nm)
    | .field _ fld | .arrow _ fld => fldIsInlineArrInSym c.sym fld
    | _ => false

private partial def thisMemberFieldChain? (localVars classFields : Std.HashSet String) :
    CppExpr → Option (List String)
  | .arrow .thisExpr fld => some [fld]
  | .var fld => if !localVars.contains fld && classFields.contains fld then some [fld] else none
  | .field (.unary .deref .thisExpr) fld => some [fld]
  | .field b fld => (thisMemberFieldChain? localVars classFields b).map (· ++ [fld])
  | .index b _ => thisMemberFieldChain? localVars classFields b
  | _ => none

private def thisMemberFieldKeys (flds : List String) : List String :=
  let rec go (pfx : List String) : List String → List String
    | [] => []
    | f :: rest =>
      let cur := pfx ++ [f]
      s!"this->{String.intercalate "." cur}" :: go cur rest
  go [] flds

private def lookupThisMemberKey? (c : SumCtx) (flds : List String) : Option String :=
  (thisMemberFieldKeys flds).reverse.find? fun fk =>
    c.varDirect.contains fk || c.varDeref.contains fk ||
    c.localPts.contains fk || c.localPtsUnk.contains fk

mutual
  private partial def sumAddrOfLValExprTargets (c : SumCtx) (e : CppExpr) :
      List String × Bool :=
    match e with
    | .var nm =>
      if c.paramRefs.contains nm then ([], false)
      else if (c.varTys.get? nm).any (·.isAnyRef) then
        (c.localPts.getD nm [], c.localPtsUnk.contains nm)
      else if !c.localVars.contains nm && c.classFields.contains nm then ([], false)
      else ([nm], false)
    | .field b _ => sumAddrOfLValExprTargets c b
    | .unary .deref p | .arrow p _ => sumExprLocalTargets c p
    | .stdCall "__cpp_span_idx" _ (sp :: _) | .stdCall "__cpp_span_at" _ (sp :: _) =>
      sumExprLocalTargets c sp
    | .index a _ =>
      if isInlineArrayExprSum c a then sumAddrOfLValExprTargets c a
      else sumExprLocalTargets c a
    | .cast _ s | .staticCast _ s | .reinterpretCast _ s | .stdMove s =>
      sumAddrOfLValExprTargets c s
    | .ternary _ t f =>
      let (ts, tu) := sumAddrOfLValExprTargets c t
      let (fs, fu) := sumAddrOfLValExprTargets c f
      (dedupStr (ts ++ fs), tu || fu)
    | _ => ([], true)

  private partial def sumInlineArrayRootElemTargets (c : SumCtx) (e : CppExpr) :
      List String × Bool :=
    match e with
    | .var nm =>
      if c.localArrays.contains nm then (c.localPts.getD nm [], c.localPtsUnk.contains nm)
      else sumExprLocalTargets c e
    | .field b _ => sumInlineArrayRootElemTargets c b
    | .index a _ =>
      if isInlineArrayExprSum c a then sumInlineArrayRootElemTargets c a
      else sumExprLocalTargets c e
    | _ => sumExprLocalTargets c e

  private partial def sumExprLocalTargets (c : SumCtx) (e : CppExpr) : List String × Bool :=
    if let some flds := thisMemberFieldChain? c.localVars c.classFields e then
      match lookupThisMemberKey? c flds with
      | some fk => (c.localPts.getD fk [], c.localPtsUnk.contains fk)
      | none => ([], false)
    else match e with
    | .nullptr | .intLit _ _ _ | .floatLit _ | .boolLit _
    | .sizeofExpr _ | .sizeofTy _ | .alignofTy _ | .offsetof _ _ | .thisExpr => ([], false)
    | .var nm =>
      if c.localArrays.contains nm then ([nm], false)
      else (c.localPts.getD nm [], c.localPtsUnk.contains nm)
    | .unary .addrOf sub => sumAddrOfLValExprTargets c sub
    | .field b fld =>
      if fldIsCArrayInSym c.sym fld then sumAddrOfLValExprTargets c b
      else sumExprLocalTargets c b
    | .cast _ s | .staticCast _ s | .reinterpretCast _ s | .stdMove s
    | .optSome _ s | .expOk _ _ (some s) | .expErr _ _ s | .spanMake _ s _ =>
      sumExprLocalTargets c s
    | .binary .add l r | .binary .sub l r =>
      let (ls, lu) := sumExprLocalTargets c l
      let (rs, ru) := sumExprLocalTargets c r
      (dedupStr (ls ++ rs), lu || ru)
    | .ternary _ t f =>
      let (ts, tu) := sumExprLocalTargets c t
      let (fs, fu) := sumExprLocalTargets c f
      (dedupStr (ts ++ fs), tu || fu)
    | .index a _ =>
      if isInlineArrayExprSum c a then sumInlineArrayRootElemTargets c a
      else
        let (ts, u) := sumExprLocalTargets c a
        let ts2 := dedupStr (ts.flatMap fun t => c.localPts.getD t [])
        let u2 := u || ts.isEmpty || ts.any fun t => c.localPtsUnk.contains t
        (ts2, u2)
    | .unary .deref p | .arrow p _ =>
      let (ts, u) := sumExprLocalTargets c p
      let ts2 := dedupStr (ts.flatMap fun t => c.localPts.getD t [])
      let u2 := u || ts.isEmpty || ts.any fun t => c.localPtsUnk.contains t
      (ts2, u2)
    | .stdCall fn _ args =>
      if isPureNonPtrStdCall fn then ([], false)
      else if fn == "__cpp_span_idx" || fn == "__cpp_span_at" then
        match args.head? with
        | some sp =>
          let (ts, u) := sumExprLocalTargets c sp
          let ts2 := dedupStr (ts.flatMap fun t => c.localPts.getD t [])
          let u2 := u || ts.isEmpty || ts.any fun t => c.localPtsUnk.contains t
          (ts2, u2)
        | none => ([], true)
      else if isPassThrough1StdCall fn || fn == "bssl_make_span" ||
          fn == "bssl_make_const_span" then
        match args.head? with
        | some a => sumExprLocalTargets c a
        | none => ([], false)
      else if isMultiArgValueStdCall fn then
        (stdCallValueArgs fn args).foldl (fun (acc, unk) a =>
          let (ts, u) := sumExprLocalTargets c a
          (dedupStr (acc ++ ts), unk || u)) ([], false)
      else ([], true)
    | .call _ _ _ | .methodCall _ _ _ | .arrowMethodCall _ _ _ | .callExpr _ _ => ([], true)
    | _ => ([], false)
end

private partial def sumInferLValTy? (c : SumCtx) : CppLVal → Option QualType
  | .var nm => c.varTys.get? nm
  | .dot b fld => (sumInferLValTy? c b).bind fun bt => sumLookupFieldTy? c.sym bt fld
  | .arrow p fld =>
    (sumInferExprTy? c p).bind fun pt =>
      match pt.stripRef.ty with
      | .ptr inn | .uniquePtr inn => sumLookupFieldTy? c.sym inn fld
      | _ => none
  | .deref p =>
    (sumInferExprTy? c p).bind fun pt =>
      match pt.stripRef.ty with | .ptr inn | .uniquePtr inn => some inn | _ => none
  | .index a _ =>
    (sumInferExprTy? c a).bind fun aty =>
      match aty.stripRef.ty with
      | .ptr el | .array el _ | .span el | .boringArray el | .inplaceVector el _ => some el
      | _ => none
  | .exprDot b fld => (sumInferExprTy? c b).bind fun bt => sumLookupFieldTy? c.sym bt fld

private def sumLocalPtsFlow (c : SumCtx) (tgts : List String) (hasUnk : Bool) :
    List Nat × List Nat :=
  let allTgts := if hasUnk then dedupStr (tgts ++ c.addrTakenLocals.toList) else tgts
  allTgts.foldl (fun (ad, adr) tgt =>
    (dedupNat (ad ++ c.varDirect.getD tgt []),
     dedupNat (adr ++ c.varDeref.getD tgt []))) ([], [])

mutual
  private partial def sumAddrOfLValExprFlow (c : SumCtx) (e : CppExpr) : List Nat × List Nat :=
    match e with
    | .var nm =>
      if let some i := c.paramRefs.get? nm then ([i], [])
      else if let some ps := c.varPtrTarget.get? nm then (ps, [])
      else if !c.localVars.contains nm && c.classFields.contains nm then ([0], [])
      else ([], [])
    | .field b _ => sumAddrOfLValExprFlow c b
    | .unary .deref p | .arrow p _ => sumExprFlow c p
    | .stdCall "__cpp_span_idx" _ (sp :: _) | .stdCall "__cpp_span_at" _ (sp :: _) =>
      sumExprFlow c sp
    | .index a _ =>
      if isInlineArrayExprSum c a then sumAddrOfLValExprFlow c a
      else sumExprFlow c a
    | .cast _ s | .staticCast _ s | .reinterpretCast _ s | .stdMove s =>
      sumAddrOfLValExprFlow c s
    | .ternary _ t f =>
      let (td, tdr) := sumAddrOfLValExprFlow c t
      let (fd, fdr) := sumAddrOfLValExprFlow c f
      (dedupNat (td ++ fd), dedupNat (tdr ++ fdr))
    | .call _ _ _ | .methodCall _ _ _ | .arrowMethodCall _ _ _ | .callExpr _ _ =>
      sumExprFlow c e
    | _ => ([], [])

  private partial def sumExprFlow (c : SumCtx) (e : CppExpr) : List Nat × List Nat :=
    if let some flds := thisMemberFieldChain? c.localVars c.classFields e then
      match lookupThisMemberKey? c flds with
      | some fk =>
        let (ld, ldr) := sumLocalPtsFlow c (c.localPts.getD fk []) (c.localPtsUnk.contains fk)
        (dedupNat (c.varDirect.getD fk [] ++ ld),
         dedupNat (0 :: c.varDeref.getD fk [] ++ ldr))
      | none =>
        ([], dedupNat (0 :: c.varDeref.getD "this" []))
    else match e with
    | .sizeofExpr _ | .sizeofTy _ | .alignofTy _ | .offsetof _ _
    | .intLit _ _ _ | .floatLit _ | .boolLit _ | .nullptr => ([], [])
    | .thisExpr => (dedupNat (0 :: c.varDirect.getD "this" []), c.varDeref.getD "this" [])
    | .var nm =>
      let (bd, bdr) :=
        if c.varDirect.contains nm || c.varDeref.contains nm then
          (c.varDirect.getD nm [], c.varDeref.getD nm [])
        else if !c.localVars.contains nm && c.classFields.contains nm then
          let fk := s!"this->{nm}"
          if c.varDirect.contains fk || c.varDeref.contains fk then
            let (ld, ldr) := sumLocalPtsFlow c (c.localPts.getD fk []) (c.localPtsUnk.contains fk)
            (dedupNat (c.varDirect.getD fk [] ++ ld),
             dedupNat (0 :: c.varDeref.getD fk [] ++ ldr))
          else ([], dedupNat (0 :: c.varDeref.getD "this" []))
        else ([], [])
      if (c.varTys.get? nm).any (·.isAnyRef) && !c.paramRefs.contains nm then
        let (ld, ldr) := sumLocalPtsFlow c (c.localPts.getD nm []) (c.localPtsUnk.contains nm)
        (dedupNat (bd ++ ld), dedupNat (bdr ++ ldr))
      else (bd, bdr)
    | .arrow .thisExpr fld =>
      let fk := s!"this->{fld}"
      if c.varDirect.contains fk || c.varDeref.contains fk then
        let (ld, ldr) := sumLocalPtsFlow c (c.localPts.getD fk []) (c.localPtsUnk.contains fk)
        (dedupNat (c.varDirect.getD fk [] ++ ld),
         dedupNat (0 :: c.varDeref.getD fk [] ++ ldr))
      else
        ([], dedupNat (0 :: c.varDeref.getD "this" []))
    | .unary .deref p | .arrow p _ =>
      let (pd, pdr) := sumExprFlow c p
      let (tgts, unk) := sumExprLocalTargets c p
      let (ld, ldr) := sumLocalPtsFlow c tgts unk
      let pdd := pd.flatMap (c.paramDerefDirect.getD · [])
      let pddr := pd.flatMap (c.paramDeepDerefDirect.getD · []) ++
        pdr.flatMap (fun i => c.paramDerefDirect.getD i [] ++ c.paramDeepDerefDirect.getD i [])
      (dedupNat (ld ++ pdd), dedupNat (pd ++ pdr ++ ldr ++ pdd ++ pddr))
    | .unary .addrOf sub =>
      let (ad, adr) := sumAddrOfLValExprFlow c sub
      if !ad.isEmpty || !adr.isEmpty then (ad, adr)
      else match sub with
        | .var nm => sumExprFlow c (.var nm)
        | _ => ([], [])
    | .unary .lognot _ => ([], [])
    | .unary _ sub => sumExprFlow c sub
    | .field b _ => sumExprFlow c b
    | .index a _ =>
      if isInlineArrayExprSum c a then sumExprFlow c a
      else
        let (ad, adr) := sumExprFlow c a
        let (tgts, unk) := sumExprLocalTargets c a
        let (ld, ldr) := sumLocalPtsFlow c tgts unk
        (ld, dedupNat (ad ++ adr ++ ldr))
    | .cast _ s | .staticCast _ s | .reinterpretCast _ s | .stdMove s => sumExprFlow c s
    | .binary op l r =>
      match op with
      | .eq | .ne | .lt | .le | .gt | .ge | .logand | .logor => ([], [])
      | _ =>
        let (ld, ldr) := sumExprFlow c l
        let (rd, rdr) := sumExprFlow c r
        (dedupNat (ld ++ rd), dedupNat (ldr ++ rdr))
    | .ternary _ t f =>
      let (td, tdr) := sumExprFlow c t
      let (fd, fdr) := sumExprFlow c f
      (dedupNat (td ++ fd), dedupNat (tdr ++ fdr))
    | .tupleLit es | .ctorCall _ es =>
      es.foldl (fun (ad, adr) x =>
        let (xd, xdr) := sumExprFlow c x
        (dedupNat (ad ++ xd), dedupNat (adr ++ xdr))) ([], [])
    | .optSome _ v | .expOk _ _ (some v) | .expErr _ _ v | .spanMake _ v _ => sumExprFlow c v
    | .stdCall fn _ args =>
      if isPureNonPtrStdCall fn then ([], [])
      else if fn == "__cpp_span_idx" || fn == "__cpp_span_at" then
        match args.head? with
        | some sp =>
          let (sd, sdr) := sumExprFlow c sp
          let (tgts, unk) := sumExprLocalTargets c sp
          let (ld, ldr) := sumLocalPtsFlow c tgts unk
          (ld, dedupNat (sd ++ sdr ++ ldr))
        | none => ([], [])
      else if isPassThrough1StdCall fn || fn == "bssl_make_span" ||
          fn == "bssl_make_const_span" then
        match args.head? with
        | some a => sumExprFlow c a
        | none => ([], [])
      else if isMultiArgValueStdCall fn then
        (stdCallValueArgs fn args).foldl (fun (ad, adr) a =>
          let (xd, xdr) := sumExprFlow c a
          (dedupNat (ad ++ xd), dedupNat (adr ++ xdr))) ([], [])
      else
        let (allD, allDr) := args.foldl (fun (ad, adr) a =>
          let (xd, xdr) := sumExprFlow c a
          (ad ++ xd, adr ++ xdr)) ([], [])
        (dedupNat allD, dedupNat (allD ++ allDr))
    | .call fn _ args =>
      let argFlows := args.map (sumExprFlow c)
      match lookupSummaryForCall? c.sym c.effs fn with
      | some cs =>
        let d1 := cs.paramToRet.flatMap fun i => (argFlows[i]?.map (·.1)).getD []
        let dr1 := cs.paramToRet.flatMap fun i => (argFlows[i]?.map (·.2)).getD []
        let dr2 := cs.paramDerefToRet.flatMap fun i =>
          match argFlows[i]? with | some (a, b) => a ++ b | none => []
        (dedupNat d1, dedupNat (dr1 ++ dr2))
      | none =>
        if isKnownSafeExternalCall (manglePath fn) then ([], [])
        else
          let (allD, allDr) := args.foldl (fun (ad, adr) a =>
            let canCarry := match sumInferExprTy? c a with
              | some ty => tyCanCarryPtrOrAddr c.sym ty
              | none => true
            if canCarry then
              let (xd, xdr) := sumExprFlow c a
              (ad ++ xd, adr ++ xdr)
            else (ad, adr)) ([], [])
          (dedupNat allD, dedupNat (allD ++ allDr))
    | .methodCall obj meth args | .arrowMethodCall obj meth args =>
      let allAs := obj :: args
      let argFlows := allAs.map (sumExprFlow c)
      match lookupSummaryForMethod? c.sym c.effs none meth with
      | some cs =>
        let d1 := cs.paramToRet.flatMap fun i => (argFlows[i]?.map (·.1)).getD []
        let dr1 := cs.paramToRet.flatMap fun i => (argFlows[i]?.map (·.2)).getD []
        let dr2 := cs.paramDerefToRet.flatMap fun i =>
          match argFlows[i]? with | some (a, b) => a ++ b | none => []
        (dedupNat d1, dedupNat (dr1 ++ dr2))
      | none =>
        let (allD, allDr) := allAs.foldl (fun (ad, adr) a =>
          let canCarry := match sumInferExprTy? c a with
            | some ty => tyCanCarryPtrOrAddr c.sym ty
            | none => true
          if canCarry then
            let (xd, xdr) := sumExprFlow c a
            (ad ++ xd, adr ++ xdr)
          else (ad, adr)) ([], [])
        (dedupNat allD, dedupNat (allD ++ allDr))
    | .callExpr callee args =>
      let allAs := callee :: args
      let (allD, allDr) := allAs.foldl (fun (ad, adr) a =>
        let canCarry := match sumInferExprTy? c a with
          | some ty => tyCanCarryPtrOrAddr c.sym ty
          | none => true
        if canCarry then
          let (xd, xdr) := sumExprFlow c a
          (ad ++ xd, adr ++ xdr)
        else (ad, adr)) ([], [])
      (dedupNat allD, dedupNat (allD ++ allDr))
    | _ => ([], [])
end

/-- Transitive visited-set BFS over `c.localPts` starting from `seeds`. Returns
`(allVisited, deepTargetsAtHop2Plus, deepUnk)`. -/
private def transitiveLocalPts (c : SumCtx) (seeds : List String) (initUnk : Bool) :
    List String × List String × Bool := Id.run do
  let mut visited : Std.HashSet String := {}
  let mut queue : List String := []
  let mut allVis : List String := []
  for s in seeds do
    if !visited.contains s then
      visited := visited.insert s
      allVis := s :: allVis
      queue := s :: queue
  let mut deepTgts : List String := []
  let mut deepUnk := initUnk
  let mut fuel := c.localPts.size + c.varTys.size + 16
  while !queue.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let cur := queue.head!
    queue := queue.tail!
    if c.localPtsUnk.contains cur then
      deepUnk := true
    for nxt in c.localPts.getD cur [] do
      if !visited.contains nxt then
        visited := visited.insert nxt
        allVis := nxt :: allVis
        deepTgts := nxt :: deepTgts
        queue := nxt :: queue
  if !queue.isEmpty then deepUnk := true
  return (allVis, deepTgts, deepUnk)

private def collectDeepDstParams (c : SumCtx) (dd ddr : List Nat) (allVis : List String)
    (deepUnk : Bool) : List Nat := Id.run do
  let mut out := dedupNat (dd ++ ddr)
  for t in allVis do
    out := dedupNat (out ++ c.varDirect.getD t [] ++ c.varDeref.getD t [] ++
      c.varPtrTarget.getD t [])
  if deepUnk then
    for anm in c.addrTakenLocals.toList do
      out := dedupNat (out ++ c.varDirect.getD anm [] ++ c.varDeref.getD anm [] ++
        c.varPtrTarget.getD anm [])
  return out

private def applyCallSummaryToCtx (c0 : SumCtx) (cs : FnEscapeSummary)
    (allArgs : List CppExpr) (isMethodValRecv : Bool := false)
    (paramTys? : Option (List QualType) := none) : SumCtx := Id.run do
  let mut c := c0
  let mut p2p : List (Nat × Nat) := []
  let mut pd2p : List (Nat × Nat) := []
  let mut pdeep : List (Nat × Nat) := []
  let mut pddeep : List (Nat × Nat) := []
  let mut esc : List Nat := []
  let isRefAt (idx : Nat) : Bool :=
    (idx == 0 && isMethodValRecv) ||
    ((paramTys?.bind (·[idx]?)).map (·.isAnyRef) == some true)
  let srcFlow (c : SumCtx) (si : Nat) (sArg : CppExpr) : List Nat × List Nat :=
    if isRefAt si then
      let (ad, adr) := sumExprFlow c (.unary .addrOf sArg)
      let (vd, vdr) := sumExprFlow c sArg
      (dedupNat (ad ++ vd), dedupNat (adr ++ vdr))
    else sumExprFlow c sArg
  let dstTargets (c : SumCtx) (di : Nat) (dArg : CppExpr) : List String × Bool :=
    if di == 0 && isMethodValRecv then
      let rs := rootVarsOfFieldChain dArg
      (dedupStr rs, rs.isEmpty)
    else if isRefAt di then
      sumAddrOfLValExprTargets c dArg
    else sumExprLocalTargets c dArg
  let dstFlow (c : SumCtx) (di : Nat) (dArg : CppExpr) : List Nat × List Nat :=
    if isRefAt di then sumAddrOfLValExprFlow c dArg
    else sumExprFlow c dArg
  for (si, di) in cs.paramToParam do
    if let (some sArg, some dArg) := (allArgs[si]?, allArgs[di]?) then
      let (sd, sdr) := srcFlow c si sArg
      let (dd, ddr) := dstFlow c di dArg
      let (sLocTgts, sLocUnk) :=
        if isRefAt si then sumAddrOfLValExprTargets c sArg else sumExprLocalTargets c sArg
      for d in dd do
        c := c.addParamDerefDirect d sd |>.addParamDeepDerefDirect d sdr
        if sLocUnk && sArg != .nullptr && sd.isEmpty && sdr.isEmpty && sLocTgts.isEmpty then
          c := c.markParamDerefUnk d
        for s in sd do p2p := (s, d) :: p2p
        for s in sdr do pd2p := (s, d) :: pd2p
      for d in ddr do
        c := c.addParamDeepDerefDirect d (sd ++ sdr)
        if sLocUnk && sArg != .nullptr && sd.isEmpty && sdr.isEmpty && sLocTgts.isEmpty then
          c := c.markParamDerefUnk d
        for s in sd do pdeep := (s, d) :: pdeep
        for s in sdr do pddeep := (s, d) :: pddeep
      let (dTgts, dUnk) := dstTargets c di dArg
      for tgt in dTgts do
        c := c.addDirect tgt sd |>.addDeref tgt sdr |>.addLocalPts tgt sLocTgts
        if sLocUnk then c := c.markLocalPtsUnk tgt
      if dUnk && (!sd.isEmpty || !sdr.isEmpty) then
        for lnm in c.addrTakenLocals.toList do
          c := c.addDirect lnm sd |>.addDeref lnm sdr
  for (si, di) in cs.paramDerefToParam do
    if let (some sArg, some dArg) := (allArgs[si]?, allArgs[di]?) then
      let (sd, sdr) := sumExprFlow c sArg
      let allS := dedupNat (sd ++ sdr)
      let (dd, ddr) := dstFlow c di dArg
      for d in dd do
        for s in allS do pd2p := (s, d) :: pd2p
      for d in ddr do
        for s in allS do pddeep := (s, d) :: pddeep
      let (dTgts, dUnk) := dstTargets c di dArg
      for tgt in dTgts do
        c := c.addDeref tgt allS
      if dUnk && !allS.isEmpty then
        for lnm in c.addrTakenLocals.toList do
          c := c.addDeref lnm allS
  for (si, di) in cs.paramDeepStore do
    if let (some sArg, some dArg) := (allArgs[si]?, allArgs[di]?) then
      let (sd, sdr) := srcFlow c si sArg
      let allS := dedupNat (sd ++ sdr)
      let (sLocTgts, sLocUnk) :=
        if isRefAt si then sumAddrOfLValExprTargets c sArg else sumExprLocalTargets c sArg
      let (dd, ddr) := dstFlow c di dArg
      let (dTgts, dUnk) := dstTargets c di dArg
      let (allVis, deepTgts, deepUnk) := transitiveLocalPts c dTgts dUnk
      for d in collectDeepDstParams c dd ddr allVis deepUnk do
        for s in sd do pdeep := (s, d) :: pdeep
        for s in sdr do pddeep := (s, d) :: pddeep
      for t2 in deepTgts do
        c := c.addDirect t2 allS |>.addDeref t2 allS |>.addLocalPts t2 sLocTgts
        if sLocUnk then c := c.markLocalPtsUnk t2
      if deepUnk && !allS.isEmpty then
        for anm in c.addrTakenLocals.toList do
          c := c.addDirect anm allS |>.addDeref anm allS
  for (si, di) in cs.paramDerefDeepStore do
    if let (some sArg, some dArg) := (allArgs[si]?, allArgs[di]?) then
      let (sd, sdr) := sumExprFlow c sArg
      let allS := dedupNat (sd ++ sdr)
      let (dd, ddr) := dstFlow c di dArg
      let (dTgts, dUnk) := dstTargets c di dArg
      let (allVis, deepTgts, deepUnk) := transitiveLocalPts c dTgts dUnk
      for d in collectDeepDstParams c dd ddr allVis deepUnk do
        for s in allS do pddeep := (s, d) :: pddeep
      for t2 in deepTgts do
        c := c.addDeref t2 allS
      if deepUnk && !allS.isEmpty then
        for anm in c.addrTakenLocals.toList do
          c := c.addDeref anm allS
  for si in cs.paramEscapesGlobal do
    if let some sArg := allArgs[si]? then
      let (sd, sdr) := srcFlow c si sArg
      esc := esc ++ dedupNat (sd ++ sdr)
  c.addSummary {
    paramToParam := p2p, paramDerefToParam := pd2p
    paramDeepStore := pdeep, paramDerefDeepStore := pddeep
    paramEscapesGlobal := esc
  }

private def applyUnknownCallToCtx (c0 : SumCtx) (paramTys? : Option (List QualType))
    (isMethodValRecv : Bool) (allArgs : List CppExpr) : SumCtx := Id.run do
  let mut c := c0
  let mut p2p : List (Nat × Nat) := []
  let mut pd2p : List (Nat × Nat) := []
  let mut pdeep : List (Nat × Nat) := []
  let mut pddeep : List (Nat × Nat) := []
  for i in [:allArgs.length] do
    let sArg := allArgs[i]!
    let sTy? := paramTys?.bind (·[i]?) <|> sumInferExprTy? c sArg
    let srcCanCarry := match sTy? with
      | some ty => tyCanCarryPtrOrAddr c.sym ty
      | none => true
    if !srcCanCarry then continue
    let (sd, sdr) := sumExprFlow c sArg
    let allS := dedupNat (sd ++ sdr)
    let (sLocTgts, sLocUnk) := sumExprLocalTargets c sArg
    if allS.isEmpty && sLocTgts.isEmpty && !sLocUnk then continue
    for j in [:allArgs.length] do
      let dArg := allArgs[j]!
      if dArg == .nullptr then continue
      let dTy? : Option QualType := match paramTys?.bind (·[j]?) with
        | some pty => some pty
        | none =>
          match sumInferExprTy? c dArg with
          | some ty =>
            if j == 0 && isMethodValRecv then some (QualType.plain (.ptr ty.stripRef))
            else some ty
          | none => none
      let dstCanRecv := match dTy? with
        | some ty => canReceiveStackStore c.sym ty
        | none => true
      let dstCanDeepRecv := match dTy? with
        | some ty => canDeepReceiveStackStore c.sym ty
        | none => true
      let isByValDst := dTy?.any isByValAggQual
      let doShallow := dstCanRecv && (j != i || isByValDst)
      let doDeep := dstCanDeepRecv
      if !doShallow && !doDeep then continue
      let (dd, ddr) := sumExprFlow c dArg
      let (dTgts, dUnk) :=
        if j == 0 && isMethodValRecv then
          let rs := rootVarsOfFieldChain dArg
          (dedupStr rs, rs.isEmpty)
        else sumExprLocalTargets c dArg
      if doShallow then
        for d in dd do
          c := c.addParamDerefDirect d sd |>.addParamDeepDerefDirect d sdr
          for s in sd do p2p := (s, d) :: p2p
          for s in sdr do pd2p := (s, d) :: pd2p
        for d in ddr do
          c := c.addParamDeepDerefDirect d (sd ++ sdr)
          for s in sd do pdeep := (s, d) :: pdeep
          for s in sdr do pddeep := (s, d) :: pddeep
        for tgt in dTgts do
          c := c.addDirect tgt sd |>.addDeref tgt sdr |>.addLocalPts tgt sLocTgts
          if sLocUnk then c := c.markLocalPtsUnk tgt
        if dUnk && !allS.isEmpty then
          for lnm in c.addrTakenLocals.toList do
            c := c.addDirect lnm sd |>.addDeref lnm sdr
      if doDeep then
        let (allVis, deepTgts, deepUnk) := transitiveLocalPts c dTgts dUnk
        for d in collectDeepDstParams c dd ddr allVis deepUnk do
          for s in sd do pdeep := (s, d) :: pdeep
          for s in sdr do pddeep := (s, d) :: pddeep
        for t2 in deepTgts do
          c := c.addDirect t2 allS |>.addDeref t2 allS |>.addLocalPts t2 sLocTgts
          if sLocUnk then c := c.markLocalPtsUnk t2
        if deepUnk && !allS.isEmpty then
          for anm in c.addrTakenLocals.toList do
            c := c.addDirect anm allS |>.addDeref anm allS
  c.addSummary {
    paramToParam := p2p, paramDerefToParam := pd2p
    paramDeepStore := pdeep, paramDerefDeepStore := pddeep
  }

private partial def sumFieldKeyExpr? : CppExpr → Option String
  | .var nm => some nm
  | .field b fld => (sumFieldKeyExpr? b).map fun s => s!"{s}.{fld}"
  | _ => none

private partial def sumFieldKeyLVal? : CppLVal → Option String
  | .var nm => some nm
  | .dot b fld => (sumFieldKeyLVal? b).map fun s => s!"{s}.{fld}"
  | _ => none

private partial def sumExprMayPointNonParam (c : SumCtx) : CppExpr → Bool
  | .nullptr | .intLit _ _ _ | .floatLit _ | .boolLit _
  | .sizeofExpr _ | .sizeofTy _ | .alignofTy _ | .offsetof _ _ => false
  | .cast _ s | .staticCast _ s | .reinterpretCast _ s | .stdMove s
  | .optSome _ s | .expOk _ _ (some s) | .expErr _ _ s | .spanMake _ s _ =>
    sumExprMayPointNonParam c s
  | .ternary _ t f => sumExprMayPointNonParam c t || sumExprMayPointNonParam c f
  | .var nm =>
    !c.localVars.contains nm && !c.paramRefs.contains nm && !c.classFields.contains nm &&
    !c.varDirect.contains nm && !c.varDeref.contains nm
  | .call fn _ args =>
    match lookupSummaryForCall? c.sym c.effs fn with
    | some cs =>
      cs.retMayBeNonParam ||
      (cs.paramToRet ++ cs.paramDerefToRet).any fun i =>
        (args[i]?.any (sumExprMayPointNonParam c))
    | none => !isKnownSafeExternalCall (manglePath fn)
  | .methodCall obj meth args | .arrowMethodCall obj meth args =>
    let allAs := obj :: args
    match lookupSummaryForMethod? c.sym c.effs none meth with
    | some cs =>
      cs.retMayBeNonParam ||
      (cs.paramToRet ++ cs.paramDerefToRet).any fun i =>
        (allAs[i]?.any (sumExprMayPointNonParam c))
    | none => true
  | .qualVar _ _ | .callExpr _ _ => true
  | _ => false

private partial def sumExprDerefedParamUnk (c : SumCtx) (e : CppExpr) : Bool :=
  match e with
  | .var nm => c.varDerefUnk.contains nm || sumExprMayPointNonParam c e
  | .field b _ =>
    (sumFieldKeyExpr? e).any c.varDerefUnk.contains || sumExprDerefedParamUnk c b
  | .cast _ b | .staticCast _ b | .reinterpretCast _ b | .stdMove b
  | .spanMake _ b _ | .optSome _ b | .expOk _ _ (some b) | .expErr _ _ b =>
    sumExprDerefedParamUnk c b
  | .ternary _ t f => sumExprDerefedParamUnk c t || sumExprDerefedParamUnk c f
  | .unary .deref p | .arrow p _ =>
    let (pd, pdr) := sumExprFlow c p
    (pd ++ pdr).any c.paramDerefUnk.contains || sumExprDerefedParamUnk c p
  | .index a _ =>
    if isInlineArrayExprSum c a then sumExprDerefedParamUnk c a
    else
      let (ad, adr) := sumExprFlow c a
      (ad ++ adr).any c.paramDerefUnk.contains || sumExprDerefedParamUnk c a
  | .qualVar _ _ | .call _ _ _ | .methodCall _ _ _ | .arrowMethodCall _ _ _ | .callExpr _ _ =>
    sumExprMayPointNonParam c e
  | _ => false

private partial def sumDstDerefsParamUnk (c : SumCtx) : CppExpr → Bool
  | .unary .deref p | .arrow p _ => sumExprDerefedParamUnk c p
  | .field b _ | .cast _ b | .staticCast _ b | .reinterpretCast _ b | .stdMove b =>
    sumDstDerefsParamUnk c b
  | .index a _ =>
    if isInlineArrayExprSum c a then sumDstDerefsParamUnk c a
    else sumExprDerefedParamUnk c a
  | .ternary _ t f => sumDstDerefsParamUnk c t || sumDstDerefsParamUnk c f
  | _ => false

private def applyDstExprAssignToCtx (c0 : SumCtx) (dstE : CppExpr) (canCarry : Bool)
    (rd rdr : List Nat) (rhsLocTgts : List String) (rhsLocUnk : Bool)
    (rhsNonParam : Bool := false) : SumCtx := Id.run do
  let (shallowDsts, deepDsts) := sumAddrOfLValExprFlow c0 dstE
  let escUnk :=
    if canCarry && sumDstDerefsParamUnk c0 dstE then dedupNat (rd ++ rdr) else []
  let mut c :=
    if canCarry && (!shallowDsts.isEmpty || !deepDsts.isEmpty || !escUnk.isEmpty) then
      let p2p := shallowDsts.flatMap fun d => rd.map fun s => (s, d)
      let pd2p := shallowDsts.flatMap fun d => rdr.map fun s => (s, d)
      let pdeep := deepDsts.flatMap fun d => rd.map fun s => (s, d)
      let pddeep := deepDsts.flatMap fun d => rdr.map fun s => (s, d)
      c0.addSummary {
        paramToParam := p2p, paramDerefToParam := pd2p
        paramDeepStore := pdeep, paramDerefDeepStore := pddeep
        paramEscapesGlobal := escUnk
      }
    else c0
  if canCarry then
    for d in shallowDsts do
      c := c.addParamDerefDirect d rd |>.addParamDeepDerefDirect d rdr
      if (rhsNonParam || rhsLocUnk) && rd.isEmpty && rdr.isEmpty && rhsLocTgts.isEmpty then
        c := c.markParamDerefUnk d
    for d in deepDsts do
      c := c.addParamDeepDerefDirect d (rd ++ rdr)
      if (rhsNonParam || rhsLocUnk) && rd.isEmpty && rdr.isEmpty && rhsLocTgts.isEmpty then
        c := c.markParamDerefUnk d
  let (tgts, isUnk) := sumAddrOfLValExprTargets c dstE
  for tgt in tgts do
    c := c.addDirect tgt rd |>.addDeref tgt rdr |>.addLocalPts tgt rhsLocTgts
    if rhsLocUnk then c := c.markLocalPtsUnk tgt
  if canCarry then
    let allR := dedupNat (rd ++ rdr)
    if let some flds := thisMemberFieldChain? c.localVars c.classFields dstE then
      c := c.addDeref "this" allR |>.addDeref "c0_this" allR
      for fk in thisMemberFieldKeys flds do
        c := c.addDirect fk rd |>.addDeref fk rdr |>.addLocalPts fk rhsLocTgts
        if rhsLocUnk then c := c.markLocalPtsUnk fk
  if isUnk && (!rd.isEmpty || !rdr.isEmpty) then
    for nm in c.addrTakenLocals.toList do
      c := c.addDirect nm rd |>.addDeref nm rdr
  return c

private partial def scanSumCallsExpr (c0 : SumCtx) (e : CppExpr) : SumCtx :=
  let c1 := AstMap.foldExprChildren scanSumCallsExpr c0 e
  match e with
  | .call fn _ args =>
    let fnNm := manglePath fn
    let pTys? := (lookupCtorParamsPrep? c1.sym fnNm).map (·.map (·.ty))
    match lookupSummaryForCall? c1.sym c1.effs fn with
    | some cs => applyCallSummaryToCtx c1 cs args false pTys?
    | none =>
      if isKnownSafeExternalCall fnNm then c1
      else applyUnknownCallToCtx c1 pTys? false args
  | .methodCall obj meth args | .arrowMethodCall obj meth args =>
    let isVal := e matches .methodCall _ _ _
    match lookupSummaryForMethod? c1.sym c1.effs none meth with
    | some cs => applyCallSummaryToCtx c1 cs (obj :: args) isVal
    | none => applyUnknownCallToCtx c1 none isVal (obj :: args)
  | .callExpr callee args =>
    applyUnknownCallToCtx c1 none false (callee :: args)
  | .stdCall "__cpp_placement_move" tyArgs [dstE, srcE] =>
    let (sd, sdr) := sumExprFlow c1 srcE
    let (slt, slu) := sumExprLocalTargets c1 srcE
    let canCarry := match tyArgs.head? with
      | some elem => tyCanCarryPtrOrAddr c1.sym elem
      | none => true
    applyDstExprAssignToCtx c1 dstE canCarry sd sdr slt slu
  | _ => c1

private def scanSumCallsLVal (c0 : SumCtx) (lv : CppLVal) : SumCtx :=
  AstMap.foldLValExprs scanSumCallsExpr c0 lv

private def applyLValAssignToCtx (c0 : SumCtx) (lv : CppLVal)
    (rd rdr : List Nat) (rhsLocTgts : List String) (rhsLocUnk : Bool)
    (rhsNonParam : Bool := false) : SumCtx :=
  let lvCanCarry := match sumInferLValTy? c0 lv with
    | some lvTy => tyCanCarryPtrOrAddr c0.sym lvTy
    | none => true
  applyDstExprAssignToCtx c0 (cppLValToExpr lv) lvCanCarry rd rdr rhsLocTgts rhsLocUnk rhsNonParam

private partial def countSumStmts (s : CppStmt) : Nat :=
  AstMap.foldStmtChildren (fun a _ => a) (fun a _ => a) (fun a sub => a + countSumStmts sub) 1 s

private partial def sumStmtHasGotoOrLabel : CppStmt → Bool
  | .gotoStmt _ | .labelStmt _ _ => true
  | s => AstMap.anyStmtChildren (fun _ => false) (fun _ => false) sumStmtHasGotoOrLabel s

private partial def scanSumStmt (c0 : SumCtx) (s : CppStmt) : Except String SumCtx := do
  match s with
  | .block ss =>
    let mut c := c0
    for st in ss do c ← scanSumStmt c st
    pure c
  | .decl ty nm (.expr e) | .autoDecl ty nm e =>
    let c1 := scanSumCallsExpr c0 e
    let (ed, edr) := sumExprFlow c1 e
    let effTy? := if ty.hasAuto then sumInferExprTy? c1 e else some ty
    let vt' := match effTy? with | some et => c1.varTys.insert nm et | none => c1.varTys
    let isArr := match effTy? with
      | some et => !et.isAnyRef && ((et.ty matches .array _ _) || isInplaceVecQual et)
      | none => false
    let la' := if isArr then c1.localArrays.insert nm else c1.localArrays.erase nm
    let lv' := c1.localVars.insert nm
    let c2 := {
      (c1.addDirect nm ed |>.addDeref nm edr).setVarDerefUnk nm (sumExprDerefedParamUnk c1 e) with
      varTys := vt', localArrays := la', localVars := lv'
    }
    if ty.isAnyRef then
      let c3 := c2.addPtrTarget nm (dedupNat (ed ++ edr))
      let (locTgts, locUnk) := sumExprLocalTargets c3 (.unary .addrOf e)
      let c4 := c3.addLocalPts nm locTgts
      pure (if locUnk then c4.markLocalPtsUnk nm else c4)
    else
      let (locTgts, locUnk) := sumExprLocalTargets c2 e
      let c3 := c2.addLocalPts nm locTgts
      pure (if locUnk then c3.markLocalPtsUnk nm else c3)
  | .decl ty nm (.ctorArgs args) | .ctorDecl ty nm args =>
    let isArr := !ty.isAnyRef && ((ty.ty matches .array _ _) || isInplaceVecQual ty)
    let la' := if isArr then c0.localArrays.insert nm else c0.localArrays.erase nm
    let c1 := { args.foldl scanSumCallsExpr c0 with
      varTys := c0.varTys.insert nm ty, localArrays := la', localVars := c0.localVars.insert nm }
    pure (args.foldl (fun acc a =>
      let (ad, adr) := sumExprFlow acc a
      let (lt, lu) := sumExprLocalTargets acc a
      let acc1 := acc.addDirect nm ad |>.addDeref nm adr |>.addLocalPts nm lt
      if lu then acc1.markLocalPtsUnk nm else acc1) c1)
  | .decl ty nm .zeroInit =>
    let isArr := !ty.isAnyRef && ((ty.ty matches .array _ _) || isInplaceVecQual ty)
    let la' := if isArr then c0.localArrays.insert nm else c0.localArrays.erase nm
    pure {
      c0 with
      varTys := c0.varTys.insert nm ty, localArrays := la', localVars := c0.localVars.insert nm
    }
  | .assign lv _ rhs =>
    let c1 := scanSumCallsExpr (scanSumCallsLVal c0 lv) rhs
    let (rd, rdr) := sumExprFlow c1 rhs
    let (rlt, rlu) := sumExprLocalTargets c1 rhs
    let c2 := match sumFieldKeyLVal? lv with
      | some fk =>
        c1.setVarDerefUnk fk (c1.varDerefUnk.contains fk || sumExprDerefedParamUnk c1 rhs)
      | none => c1
    pure (applyLValAssignToCtx c2 lv rd rdr rlt rlu (sumExprMayPointNonParam c2 rhs))
  | .retStmt vals =>
    let mut acc := c0
    for v in vals do
      let c1 := scanSumCallsExpr acc v
      let (vd, vdr) :=
        if c1.retIsRef then sumExprFlow c1 (.unary .addrOf v)
        else sumExprFlow c1 v
      let retNonParam := sumExprMayPointNonParam c1 v || sumExprDerefedParamUnk c1 v
      acc := c1.addSummary {
        paramToRet := vd, paramDerefToRet := vdr, retMayBeNonParam := retNonParam
      }
    pure acc
  | .callStmt tgts fn _ args =>
    let c1 := args.foldl scanSumCallsExpr c0
    let fnNm := manglePath fn
    let pTys? := (lookupCtorParamsPrep? c1.sym fnNm).map (·.map (·.ty))
    let c2 := match lookupSummaryForCall? c1.sym c1.effs fn with
      | some cs => applyCallSummaryToCtx c1 cs args false pTys?
      | none =>
        if isKnownSafeExternalCall fnNm then c1
        else applyUnknownCallToCtx c1 pTys? false args
    let callExpr := CppExpr.call fn false args
    let (rd, rdr) := sumExprFlow c2 callExpr
    let callUnk := sumExprDerefedParamUnk c2 callExpr
    pure (tgts.foldl (fun acc t =>
      match t with
      | .decl dty nm =>
        let isArr := !dty.isAnyRef && ((dty.ty matches .array _ _) || isInplaceVecQual dty)
        let la' := if isArr then acc.localArrays.insert nm else acc.localArrays.erase nm
        let acc1 := {
          (acc.addDirect nm rd |>.addDeref nm rdr).setVarDerefUnk nm callUnk with
          varTys := acc.varTys.insert nm dty, localArrays := la'
          localVars := acc.localVars.insert nm }
        if tyCanCarryPtrOrAddr acc1.sym dty then acc1.markLocalPtsUnk nm else acc1
      | .lval lv => applyLValAssignToCtx acc lv rd rdr [] true true
      | .discard => acc) c2)
  | .exprStmt e | .assumeStmt e | .checkStmt e _ | .assertStmt e _ =>
    pure (scanSumCallsExpr c0 e)
  | .ifStmt cond t e? =>
    let c1 := scanSumCallsExpr c0 cond
    let c2 ← scanSumStmt c1 t
    match e? with | some el => scanSumStmt c2 el | none => pure c2
  | .whileStmt cond b =>
    let maxIter := c0.varTys.size + countSumStmts b + 16
    let mut cur := c0
    for _ in [:maxIter] do
      let c1 := scanSumCallsExpr cur cond
      let next ← scanSumStmt c1 b
      if !sumCtxChanged cur next then return next
      cur := next
    throw "stack escape summary analysis did not converge in loop"
  | .doWhileStmt b cond =>
    let maxIter := c0.varTys.size + countSumStmts b + 16
    let mut cur := c0
    for _ in [:maxIter] do
      let c1 ← scanSumStmt cur b
      let next := scanSumCallsExpr c1 cond
      if !sumCtxChanged cur next then return next
      cur := next
    throw "stack escape summary analysis did not converge in loop"
  | .forStmt i? cond? st? b =>
    let cInit ← match i? with | some i => scanSumStmt c0 i | none => pure c0
    let maxIter := cInit.varTys.size + countSumStmts b + 16
    let mut cur := cInit
    for _ in [:maxIter] do
      let c1 := match cond? with | some cd => scanSumCallsExpr cur cd | none => cur
      let c2 ← scanSumStmt c1 b
      let next ← match st? with | some st => scanSumStmt c2 st | none => pure c2
      if !sumCtxChanged cur next then return next
      cur := next
    throw "stack escape summary analysis did not converge in loop"
  | .switchStmt scrut arms =>
    let mut acc := scanSumCallsExpr c0 scrut
    for arm in arms do
      for st in arm.body do
        acc ← scanSumStmt acc st
    pure acc
  | .labelStmt _ inner => scanSumStmt c0 inner
  | _ => pure c0

private def summarizeBody (sym : SymbolTable) (effs : FnEscapeEffects)
    (clsName? : Option String) (classFields : Std.HashSet String) (hasThis : Bool)
    (retTy : QualType) (params : List ParamDecl) (inits : List MemberInit)
    (body : List CppStmt) : Except String FnEscapeSummary := do
  let mut vd : Std.HashMap String (List Nat) := {}
  let mut vdr : Std.HashMap String (List Nat) := {}
  let mut vt : Std.HashMap String QualType := {}
  let mut pRefs : Std.HashMap String Nat := {}
  let mut locVars : Std.HashSet String := {}
  let off := if hasThis then 1 else 0
  if hasThis then
    vd := vd.insert "this" [0] |>.insert "c0_this" [0]
    if let some cls := clsName? then
      let thisTy := QualType.plain (.ptr (QualType.plain (.structTag [cls] false)))
      vt := vt.insert "this" thisTy |>.insert "c0_this" thisTy
      if let some ci := sym.classes.get? cls then
        for f in ci.fields do
          if f.name != "__base" then vt := vt.insert f.name f.ty
  for (i, p) in (List.range params.length).zip params do
    if let some nm := p.name then
      let idx := i + off
      vt := vt.insert nm p.ty
      locVars := locVars.insert nm
      if p.ty.isAnyRef then
        pRefs := pRefs.insert nm idx
        vdr := vdr.insert nm [idx]
      else
        vd := vd.insert nm [idx]
  let addrTaken := collectBodyImplicitAddrTaken sym retTy.isAnyRef inits body
  let mut ctx : SumCtx := {
    sym, effs, retIsRef := retTy.isAnyRef, classFields, localVars := locVars, varTys := vt
    paramRefs := pRefs, varDirect := vd, varDeref := vdr, addrTakenLocals := addrTaken
  }
  if hasThis then
    for mi in inits do
      let fldCanCarry := match vt.get? mi.fieldName with
        | some fty => tyCanCarryPtrOrAddr sym fty
        | none => true
      for a in mi.args do
        ctx := scanSumCallsExpr ctx a
        if fldCanCarry then
          let (ad, adr) := sumExprFlow ctx a
          let (aloc, aunk) := sumExprLocalTargets ctx a
          let p2p := ad.map fun s => (s, 0)
          let pd2p := adr.map fun s => (s, 0)
          ctx := ctx.addSummary { paramToParam := p2p, paramDerefToParam := pd2p }
          let allA := dedupNat (ad ++ adr)
          let fk := s!"this->{mi.fieldName}"
          ctx := ctx.addDirect fk ad |>.addDeref fk adr
            |>.addLocalPts fk aloc
            |>.addDeref "this" allA |>.addDeref "c0_this" allA
          if aunk then ctx := ctx.markLocalPtsUnk fk
  if body.any sumStmtHasGotoOrLabel then
    let totalStmts := body.foldl (fun a s => a + countSumStmts s) 0
    let maxIter := totalStmts + params.length + 16
    let mut converged := false
    for _ in [:maxIter] do
      let mut next := ctx
      for st in body do
        next ← scanSumStmt next st
      if !sumCtxChanged ctx next then
        ctx := next
        converged := true
        break
      ctx := next
    if !converged then
      throw "stack escape summary analysis did not converge in goto/label CFG"
  else
    for st in body do
      ctx ← scanSumStmt ctx st
  if tyCanCarryPtrOrAddr sym retTy then return ctx.summary
  else return {
    ctx.summary with
    paramToRet := [], paramDerefToRet := [], retMayBeNonParam := false
  }

private partial def sumExprHasAnyCall : CppExpr → Bool
  | .call _ _ _ | .methodCall _ _ _ | .arrowMethodCall _ _ _ | .callExpr _ _ => true
  | e => AstMap.anyExprChildren sumExprHasAnyCall e

private partial def lvalIsThisMember (paramNms flds : Std.HashSet String) : CppLVal → Bool
  | .arrow .thisExpr _ | .deref .thisExpr => true
  | .var nm => !paramNms.contains nm && flds.contains nm
  | .dot b _ => lvalIsThisMember paramNms flds b
  | .index b _ | .exprDot b _ => (thisMemberFieldChain? paramNms flds b).isSome
  | _ => false

private partial def sumStmtMayInjectNonParamThisPtr (paramNms flds : Std.HashSet String) :
    CppStmt → Bool
  | .callStmt _ _ _ _ => true
  | .assign lv _ rhs =>
    let isThisFld := lvalIsThisMember paramNms flds lv
    let rhsPureParamOrLit : Bool := match rhs with
      | .var p => paramNms.contains p
      | .nullptr | .intLit _ _ _ | .boolLit _ | .floatLit _ => true
      | _ => false
    (isThisFld && !rhsPureParamOrLit) || sumExprHasAnyCall rhs
  | s =>
    AstMap.anyStmtChildren sumExprHasAnyCall (fun _ => false)
      (sumStmtMayInjectNonParamThisPtr paramNms flds) s

/-- Compute whole-TU interprocedural stack-pointer escape summaries via fixpoint iteration. -/
public def computeFnEscapeEffects (sym : SymbolTable) (unit : CppUnit) :
    Except String FnEscapeEffects := do
  -- Pre-seed all defined callables with bottom (`{}`) so intra-TU calls don't trigger the
  -- conservative unknown-callee fallback on iteration 0 before their summaries are computed.
  let mut seedByFn : Std.HashMap String FnEscapeSummary := {}
  let mut seedByMeth : Std.HashMap String FnEscapeSummary := {}
  for d in unit.decls do
    match d with
    | .fnDecl fd =>
      if fd.body.isSome then
        seedByFn := seedByFn.insert fd.name {}
        if let some fi := sym.fnByMangled.get? fd.name then
          seedByFn := seedByFn.insert fi.stem {}
    | .classDecl cd =>
      let ci? := sym.classes.get? cd.name
      for md in cd.methods do
        if md.body.isSome then
          seedByMeth := seedByMeth.insert s!"{cd.name}::{md.name}" {} |>.insert md.name {}
          if let some ci := ci? then
            for mi in ci.methods.getD md.name [] do
              if mi.isConst == md.isConst && mi.isStatic == md.isStatic &&
                  mi.params.length == md.params.length then
                seedByFn := seedByFn.insert mi.mangledName {}
                seedByMeth := seedByMeth.insert mi.mangledName {}
      for c in cd.ctors do
        if c.body.isSome || !c.inits.isEmpty then
          seedByMeth := seedByMeth.insert s!"{cd.name}::__ctor" {}
          if let some ci := ci? then
            for ciCtor in ci.ctors do
              if ciCtor.params.length == c.params.length then
                seedByFn := seedByFn.insert ciCtor.mangledName {}
                  |>.insert s!"{ciCtor.mangledName}__val" {}
                  |>.insert s!"{ciCtor.mangledName}__sroa" {}
                  |>.insert s!"{ciCtor.mangledName}__mem" {}
      if let some dt := cd.dtor then
        if dt.body.isSome then
          if let some dm := ci?.bind (·.dtorMangledName) then
            seedByFn := seedByFn.insert dm {}
    | _ => pure ()
  let mut effs : FnEscapeEffects := { byFn := seedByFn, byMethod := seedByMeth }
  let callableCount : Nat := unit.decls.foldl (fun acc d =>
    match d with
    | .fnDecl _ | .operatorDecl _ => acc + 1
    | .classDecl cd =>
      acc + cd.methods.length + cd.ctors.length +
        (if cd.dtor.isSome then 1 else 0) + cd.operators.length + cd.assignOps.length
    | _ => acc) 0
  let maxIter := callableCount + 16
  let mut converged := false
  for _ in [:maxIter] do
    let mut nextByFn := effs.byFn
    let mut nextByMeth := effs.byMethod
    let mut changed := false
    let updFn (k : String) (s : FnEscapeSummary)
        (m : Std.HashMap String FnEscapeSummary) (ch : Bool) :=
      let merged := match m.get? k with | some p => mergeSummary p s | none => s
      let isNew := m.get? k != some merged
      (m.insert k merged, ch || isNew)
    for d in unit.decls do
      match d with
      | .fnDecl fd =>
        if let some body := fd.body then
          let s ← summarizeBody sym effs none {} false fd.retTy fd.params [] body
          let (m1, c1) := updFn fd.name s nextByFn changed
          nextByFn := m1; changed := c1
          if let some fi := sym.fnByMangled.get? fd.name then
            let (m2, c2) := updFn fi.stem s nextByFn changed
            nextByFn := m2; changed := c2
      | .classDecl cd =>
        let flds := classFieldNamesInHierarchy sym cd.name
        let ci? := sym.classes.get? cd.name
        for md in cd.methods do
          if let some body := md.body then
            let s ← summarizeBody sym effs (some cd.name) flds (!md.isStatic)
              md.retTy md.params [] body
            let (mm1, c1) := updFn s!"{cd.name}::{md.name}" s nextByMeth changed
            let (mm2, c2) := updFn md.name s mm1 c1
            nextByMeth := mm2; changed := c2
            if let some ci := ci? then
              for mi in ci.methods.getD md.name [] do
                if mi.isConst == md.isConst && mi.isStatic == md.isStatic &&
                    mi.params.length == md.params.length then
                  let (mf, cf) := updFn mi.mangledName s nextByFn changed
                  let (mm3, c3) := updFn mi.mangledName s nextByMeth cf
                  nextByFn := mf; nextByMeth := mm3; changed := c3
        for c in cd.ctors do
          if c.body.isSome || !c.inits.isEmpty then
            let s0 ← summarizeBody sym effs (some cd.name) flds true (QualType.plain .void)
              c.params c.inits (c.body.getD [])
            let paramIntoThis := dedupNat (
              (s0.paramToParam.filterMap fun (si, di) =>
                if si > 0 && di == 0 then some si else none) ++
              (s0.paramDerefToParam.filterMap fun (si, di) =>
                if si > 0 && di == 0 then some si else none))
            let deepOnThis := dedupNat (s0.paramDeepStore.filterMap fun (si, di) =>
              if si > 0 && di == 0 then some si else none)
            let derefDeepOnThis := dedupNat (s0.paramDerefDeepStore.filterMap fun (si, di) =>
              if si > 0 && di == 0 then some si else none)
            let paramNms : Std.HashSet String :=
              c.params.foldl (fun a p => match p.name with | some n => a.insert n | none => a) {}
            let thisMayHaveNonParamPtr : Bool :=
              !cd.fieldDefaults.isEmpty || paramIntoThis.isEmpty ||
              c.inits.any (fun mi => mi.args.any fun a =>
                match a with
                | .var nm => !paramNms.contains nm
                | .nullptr | .intLit _ _ _ | .boolLit _ | .floatLit _ => false
                | _ => true) ||
              (c.body.getD []).any (sumStmtMayInjectNonParamThisPtr paramNms flds)
            let extraDeepOnThis := deepOnThis.flatMap fun si =>
              paramIntoThis.filterMap fun di =>
                if s0.paramToParam.contains (si, di) || s0.paramDeepStore.contains (si, di) then
                  none
                else some (si, di)
            let extraDerefDeepOnThis := derefDeepOnThis.flatMap fun si =>
              paramIntoThis.filterMap fun di =>
                if s0.paramDerefToParam.contains (si, di) ||
                    s0.paramDerefDeepStore.contains (si, di) then none
                else some (si, di)
            let s : FnEscapeSummary := {
              s0 with
              paramDeepStore := dedupPair (s0.paramDeepStore ++ extraDeepOnThis)
              paramDerefDeepStore := dedupPair (s0.paramDerefDeepStore ++ extraDerefDeepOnThis)
              paramEscapesGlobal := dedupNat (s0.paramEscapesGlobal ++
                if thisMayHaveNonParamPtr then deepOnThis ++ derefDeepOnThis else [])
            }
            let sNoThis : FnEscapeSummary := {
              paramToParam := s.paramToParam.filterMap fun (si, di) =>
                if si > 0 && di > 0 then some (si - 1, di - 1) else none
              paramDerefToParam := s.paramDerefToParam.filterMap fun (si, di) =>
                if si > 0 && di > 0 then some (si - 1, di - 1) else none
              paramDeepStore := s.paramDeepStore.filterMap fun (si, di) =>
                if si > 0 && di > 0 then some (si - 1, di - 1) else none
              paramDerefDeepStore := s.paramDerefDeepStore.filterMap fun (si, di) =>
                if si > 0 && di > 0 then some (si - 1, di - 1) else none
              paramToRet := dedupNat (s.paramToParam.filterMap fun (si, di) =>
                if si > 0 && di == 0 then some (si - 1) else none)
              paramDerefToRet := dedupNat (s.paramDerefToParam.filterMap fun (si, di) =>
                if si > 0 && di == 0 then some (si - 1) else none)
              paramEscapesGlobal := dedupNat (s.paramEscapesGlobal.filterMap fun si =>
                if si > 0 then some (si - 1) else none)
            }
            let (mm1, c1) := updFn s!"{cd.name}::__ctor" s nextByMeth changed
            nextByMeth := mm1; changed := c1
            if let some ci := ci? then
              for ciCtor in ci.ctors do
                if ciCtor.params.length == c.params.length then
                  let (mf1, cf1) := updFn ciCtor.mangledName sNoThis nextByFn changed
                  let (mf2, cf2) := updFn s!"{ciCtor.mangledName}__val" sNoThis mf1 cf1
                  let (mf3, cf3) := updFn s!"{ciCtor.mangledName}__sroa" sNoThis mf2 cf2
                  let (mf4, cf4) := updFn s!"{ciCtor.mangledName}__mem" s mf3 cf3
                  nextByFn := mf4; changed := cf4
        if let some dt := cd.dtor then
          if let some body := dt.body then
            let s ← summarizeBody sym effs (some cd.name) flds true (QualType.plain .void)
              [] [] body
            if let some dm := ci?.bind (·.dtorMangledName) then
              let (mf, cf) := updFn dm s nextByFn changed
              nextByFn := mf; changed := cf
      | _ => pure ()
    effs := { byFn := nextByFn, byMethod := nextByMeth }
    if !changed then
      converged := true
      break
  if !converged then
    throw "interprocedural stack escape summary analysis did not converge"
  return effs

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
