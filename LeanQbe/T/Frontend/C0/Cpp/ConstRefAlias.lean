/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import LeanQbe.T.Frontend.C0.Cpp.StackAllocPrep
import LeanQbe.T.Frontend.C0.Cpp.AstMap
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# C++0 Reference ABI Classification & Whole-TU Alias/Reinterpret Analysis (`Cpp.ConstRefAlias`)

Extracted from `ConstRef.lean` to keep module sizes well below limits:
* `RefAbi`, `refAbiOf`, `isConstTableExpr`, `localConstRefIsMemBacked`
* `typesMayAlias`, `writableCapsOfQual`, `methodUsesMemThis`,
  `fnParamRefAbiForSig`, `fnParamRefAbiAt`
* `populateAliasReinterpretInfo` (Pass 2.5 whole-TU alias/reinterpret/extern-escape propagation)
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
due to aliasing writable capabilities, returning a reference, or mutable pointer casts. -/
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
      retAlias || paramAlias || clsFieldAlias || mi.hasMutableReinterpret
    | _ => true

/-- Alias-aware `RefAbi` calculation for parameter `paramIdx` of a signature
`(hasMutReinterp, retTy, params)` when `inner` is the referenced type. -/
public def fnParamRefAbiForSig (sym : SymbolTable) (hasMutReinterp : Bool) (retTy : QualType)
    (params : List ParamDecl) (paramIdx : Nat) (inner : QualType) : RefAbi :=
  if !inner.isConst then .memPtr
  else if refAbiOf sym true false inner.ty == .memPtr then .memPtr
  else if hasMutReinterp then .memPtr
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
    | some fi => fnParamRefAbiForSig sym fi.hasMutableReinterpret fi.retTy fi.params paramIdx inner
    | none => .valueReg

/-! ## Pass 2.5: Whole-TU Alias / Reinterpret / Extern-Escape Analysis -/

private def mergeEdges (m : Std.HashMap String (List String)) (k : String)
    (cs : List String) : Std.HashMap String (List String) :=
  m.insert k (m.getD k [] ++ cs)

private def isKnownPureRuntimeExtern (nm : String) : Bool :=
  nm == "c0_abort" || nm.startsWith "c0_page_" ||
  nm.startsWith "c0_slab_" || nm.startsWith "c0_buddy_" ||
  nm.startsWith "c0_f64_" ||
  nm == "c0_malloc" || nm == "c0_calloc" || nm == "c0_realloc" || nm == "c0_free" ||
  nm == "bssl_crypto_memcmp"

private def isSynthBoringAllocHelper (clsNm methNm : String) : Bool :=
  (clsNm.startsWith "bssl_UniquePtr_" || clsNm.startsWith "bssl_Array_" ||
    clsNm.startsWith "bssl_InplaceVector_") &&
  (methNm == "__alloc_zero" || methNm == "__alloc_raw" || methNm == "__alloc_val")

private def shortClsName (nm : String) : String :=
  (nm.splitOn "__").getLastD nm

private def clsNamePair (nm : String) : List String :=
  let s := shortClsName nm
  if s == nm then [nm] else [nm, s]

private partial def clsTagsOfQualPrep (sym : SymbolTable)
    (localAliases : Std.HashMap String QualType := {}) (qt : QualType)
    (fuel : Nat := 16) (seen : List String := []) : Option (List String) :=
  if fuel == 0 then none
  else
    let resolvePath (p : List String) (isG : Bool) : Option (List String) :=
      let clss := matchingClassesPrep sym p isG
      let localTds : List (String × QualType) := match p with
        | [alias] =>
          if isG then []
          else match localAliases.get? alias with
            | some tgt => [(s!"__la__{alias}", tgt)]
            | none => []
        | _ => []
      let tds := localTds ++ matchingTypedefsPrep sym p isG
      let isEnum := hasMatchingEnumPrep sym p isG
      if clss.isEmpty && tds.isEmpty && !isEnum then
        none
      else
        let clsNames := clss.flatMap fun (k, _) => clsNamePair k
        let rec expandTds (xs : List (String × QualType)) (acc : List String) :
            Option (List String) :=
          match xs with
          | [] => some acc
          | (k, td) :: rest =>
            if seen.contains k then none
            else match clsTagsOfQualPrep sym localAliases td (fuel - 1) (k :: seen) with
              | none => none
              | some ts => expandTds rest (acc ++ ts)
        (expandTds tds clsNames).map dedupStr
    match qt.stripRef.ty with
    | .structTag p isG | .unionTag p isG | .named p isG => resolvePath p isG
    | .array elem _ | .arrayExpr elem _ | .optional elem | .uniquePtr elem | .boringArray elem
    | .inplaceVector elem _ | .inplaceVectorExpr elem _ =>
      clsTagsOfQualPrep sym localAliases elem (fuel - 1) seen
    | .expected ok err => do
      let a ← clsTagsOfQualPrep sym localAliases ok (fuel - 1) seen
      let b ← clsTagsOfQualPrep sym localAliases err (fuel - 1) seen
      pure (dedupStr (a ++ b))
    | .tuple ts => do
      let mut acc : List String := []
      for t in ts do
        let xs ← clsTagsOfQualPrep sym localAliases t (fuel - 1) seen
        acc := acc ++ xs
      pure (dedupStr acc)
    | .anonAggregate _ flds => do
      let mut acc : List String := []
      for f in flds do
        let xs ← clsTagsOfQualPrep sym localAliases f.ty (fuel - 1) seen
        acc := acc ++ xs
      pure (dedupStr acc)
    | .bool | .int _ _ | .f64 | .void | .ptr _ | .span _ | .fnPtr _ _
    | .enumTag _ _ | .nullptrTy =>
      some []
    | _ => none

private def subobjClassTags (sym : SymbolTable) (qt : QualType)
    (fuel : Nat := 12) : Option (List String) :=
  clsTagsOfQualPrep sym {} qt fuel []

private def classFieldTysInHierarchy (sym : SymbolTable) (clsCanon : String) :
    Std.HashMap String QualType :=
  match sym.classes.get? clsCanon with
  | none => {}
  | some ci =>
    (clsCanon :: ci.ancestors).foldl (fun acc anc =>
      match sym.classes.get? anc with
      | some aci =>
        aci.fields.foldl (fun a f => if f.name == "__base" then a else a.insert f.name f.ty) acc
      | none => acc) {}

private def classSubobjTags (sym : SymbolTable) (cd : ClassDecl) (ci : ClassInfo) :
    Option (List String) := do
  let baseNames :=
    ci.ancestors ++ ci.baseClass.toList ++ cd.bases.map (fun b => manglePath b.basePath)
  let mut acc : List String := baseNames.flatMap clsNamePair
  for fi in ci.fields do
    if fi.name != "__base" then
      let ts ← subobjClassTags sym fi.ty
      acc := acc ++ ts
  for fi in cd.fields do
    if fi.name != some "__base" then
      let ts ← subobjClassTags sym fi.ty
      acc := acc ++ ts
  pure (dedupStr acc)

private partial def collectLocalNamesStmt (acc : Std.HashSet String)
    (s : CppStmt) : Std.HashSet String :=
  let acc1 := match s with
    | .decl _ nm _ | .autoDecl _ nm _ | .ctorDecl _ nm _
    | .tryStmt _ nm _ | .rangeFor _ nm _ _ => acc.insert nm
    | .structBindDecl _ _ vars _ =>
      vars.foldl (fun a v => if v.isDiscard then a else a.insert v.name) acc
    | .callStmt tgts _ _ _ =>
      tgts.foldl (fun a t => match t with | .decl _ nm => a.insert nm | _ => a) acc
    | _ => acc
  AstMap.foldStmtChildren (fun a _ => a) (fun a _ => a) collectLocalNamesStmt acc1 s

private def collectBodyLocalNames (params : List ParamDecl) (body : List CppStmt) :
    Std.HashSet String :=
  let pSet := params.foldl (fun a p => match p.name with | some nm => a.insert nm | none => a) {}
  body.foldl collectLocalNamesStmt pSet

private def allClassFieldNames (sym : SymbolTable) : Std.HashSet String :=
  sym.classes.toList.foldl (fun acc (_, ci) =>
    ci.fields.foldl (fun a f => if f.name == "__base" then a else a.insert f.name) acc) {}

private def ctorDtorTagsOfOpt (tags? : Option (List String)) : List String :=
  match tags? with
  | some tags => tags.flatMap fun c => [s!"#ctor:{c}", s!"#dtor:{c}"]
  | none => ["#any_ctor", "#any_dtor"]

private def dtorTagsOfOpt (tags? : Option (List String)) : List String :=
  match tags? with
  | some tags => tags.map fun c => s!"#dtor:{c}"
  | none => ["#any_dtor"]

private def retTyTempCtorDtorTags (sym : SymbolTable)
    (localAliases : Std.HashMap String QualType := {}) (qt : QualType) : List String :=
  if qt.isAnyRef then []
  else ctorDtorTagsOfOpt (clsTagsOfQualPrep sym localAliases qt)

private def sigParamRetCtorDtorTags (sym : SymbolTable) (params : List ParamDecl)
    (retTy? : Option QualType) : List String :=
  let pTags := params.flatMap fun p => retTyTempCtorDtorTags sym {} p.ty
  let rTags := match retTy? with
    | some rt => retTyTempCtorDtorTags sym {} rt
    | none => []
  dedupStr (pTags ++ rTags)

private def allScopeAliases (sc : PrepScope) : Std.HashMap String QualType :=
  sc.localAliases.toList.foldl (fun m (k, v) => m.insert k v) sc.curUsings.typeAliases

private def callableRetTempTags (sym : SymbolTable)
    (localAliases : Std.HashMap String QualType) (calleeTy : QualType) : List String :=
  if let some (_, rt, _) := lookupFnRefSig? sym calleeTy then
    retTyTempCtorDtorTags sym localAliases rt
  else if let some (rt, _) := isFnRefType? calleeTy.stripRef then
    retTyTempCtorDtorTags sym localAliases rt
  else match calleeTy.stripRef.ty with
    | .fnPtr rt _ => retTyTempCtorDtorTags sym localAliases rt
    | _ =>
      match lookupClassOfCanonicalQual? sym calleeTy with
      | some ci =>
        match lookupMethodsInHierarchyPrep sym ci.canonName "__op_call" with
        | some (_, _, mis) => mis.flatMap fun mi => retTyTempCtorDtorTags sym localAliases mi.retTy
        | none => ["#any_ctor", "#any_dtor"]
      | none => ["#any_ctor", "#any_dtor"]

private def callRetTempTags (sym : SymbolTable) (sc : PrepScope)
    (localTys : Std.HashMap String QualType) (fn : List String) (isG : Bool) : List String :=
  let localAliases := allScopeAliases sc
  let stem := manglePath fn
  if fn.length == 1 && fn.head!.startsWith fnRefCtorSentinelPfx then []
  else if fn.length == 1 && fn.head!.startsWith fnRefCallSentinelPfx then
    let cls := (fn.head!.drop fnRefCallSentinelPfx.length).toString
    match lookupFnRefSig? sym (QualType.plain (.structTag [cls] false)) with
    | some (_, rt, _) => retTyTempCtorDtorTags sym localAliases rt
    | none => ["#any_ctor", "#any_dtor"]
  else if isKnownPureRuntimeExtern stem then []
  else
    let locTags? : Option (List String) := match fn with
      | [nm] => (localTys.get? nm).map (callableRetTempTags sym localAliases)
      | _ => none
    let fnCands : List FnInfo :=
      let direct := match sym.fnByMangled.get? stem with | some fi => [fi] | none => []
      let ovs := sym.fnOverloads.getD stem []
      let byRaw := match fn.getLast? with
        | some raw => if isG then [] else sym.fnOverloads.getD raw []
        | none => []
      let byPath := sym.fnByMangled.toList.filterMap fun (k, fi) =>
        if keyMatchesPathPrep fn isG k then some fi else none
      direct ++ ovs ++ byRaw ++ byPath
    let localAliasHit := match fn with
      | [alias] => !isG && localAliases.contains alias
      | _ => false
    let clsMatches :=
      localAliasHit ||
      !(matchingClassesPrep sym fn isG).isEmpty ||
      !(matchingTypedefsPrep sym fn isG).isEmpty
    let ctorTags :=
      if clsMatches then
        ctorDtorTagsOfOpt (clsTagsOfQualPrep sym localAliases (QualType.plain (.named fn isG)))
      else []
    let fnTags := fnCands.flatMap fun fi => retTyTempCtorDtorTags sym localAliases fi.retTy
    let isBuiltin := match fn.getLast? with
      | some raw => (c0BuiltinRetTy? raw).isSome
      | none => false
    match locTags? with
    | some lt => dedupStr (lt ++ fnTags ++ ctorTags)
    | none =>
      if !fnCands.isEmpty || clsMatches || isBuiltin then dedupStr (fnTags ++ ctorTags)
      else ["#any_ctor", "#any_dtor"]

private def methodRetTempTags (sym : SymbolTable) (sc : PrepScope)
    (localTys : Std.HashMap String QualType) (recv : CppExpr) (isArr : Bool) (meth : String) :
    List String :=
  let localAliases := allScopeAliases sc
  let recvTy? := (inferSimpleExprTyInScope? sym sc localTys recv).bind fun ot =>
    if isArr then
      match unwrapCanonicalTypedefPrep? sym ot.stripRef with
      | some u => match u.ty with | .ptr inn | .uniquePtr inn => some inn | _ => none
      | none => none
    else some ot.stripRef
  let knownCls? := recvTy?.bind (lookupClassOfCanonicalQual? sym)
  match knownCls? with
  | some ci =>
    let mTags := match lookupMethodsInHierarchyPrep sym ci.canonName meth with
      | some (_, _, mis) => mis.flatMap fun mi => retTyTempCtorDtorTags sym localAliases mi.retTy
      | none => []
    let fTags := match lookupFieldTyInClass? sym ci meth with
      | some fty => callableRetTempTags sym localAliases fty
      | none => []
    let comb := dedupStr (mTags ++ fTags)
    if comb.isEmpty && (lookupMethodsInHierarchyPrep sym ci.canonName meth).isNone &&
        (lookupFieldTyInClass? sym ci meth).isNone then
      ["#any_ctor", "#any_dtor"]
    else comb
  | none =>
    match recvTy?.bind (unwrapCanonicalTypedefPrep? sym) with
    | some u =>
      match u.ty with
      | .optional elem =>
        if meth == "has_value" || meth == "empty" then []
        else if meth == "reset" then dtorTagsOfOpt (clsTagsOfQualPrep sym localAliases elem)
        else if meth == "value" || meth == "value_or" || meth == "value_unchecked" then
          retTyTempCtorDtorTags sym localAliases elem
        else ["#any_ctor", "#any_dtor"]
      | .expected ok err =>
        if meth == "has_value" || meth == "is_ok" || meth == "is_err" then []
        else if meth == "value" || meth == "value_or" || meth == "value_unchecked" then
          retTyTempCtorDtorTags sym localAliases ok
        else if meth == "error" || meth == "error_unchecked" then
          retTyTempCtorDtorTags sym localAliases err
        else ["#any_ctor", "#any_dtor"]
      | .span _ | .boringArray _ =>
        if meth == "size" || meth == "empty" || meth == "data" || meth == "begin" ||
            meth == "end" then []
        else ["#any_ctor", "#any_dtor"]
      | .inplaceVector elem _ =>
        if meth == "size" || meth == "empty" || meth == "capacity" || meth == "data" ||
            meth == "full" then []
        else if meth == "pop_back" || meth == "clear" || meth == "resize" then
          dtorTagsOfOpt (clsTagsOfQualPrep sym localAliases elem)
        else ["#any_ctor", "#any_dtor"]
      | _ => ["#any_ctor", "#any_dtor"]
    | none => ["#any_ctor", "#any_dtor"]

private def unaryOpTag? : UnaryOp → List String
  | .neg => ["#op:op_neg"]
  | .bitnot => ["#op:op_bitnot"]
  | .lognot => ["#op:op_lognot", "#op:op_bool"]
  | .deref => ["#op:op_deref"]
  | _ => []

private def binOpTag? : BinOp → List String
  | .add => ["#op:op_add"] | .sub => ["#op:op_sub"] | .mul => ["#op:op_mul"]
  | .div => ["#op:op_div"] | .mod => ["#op:op_mod"]
  | .bitand => ["#op:op_bitand"] | .bitor => ["#op:op_bitor"] | .bitxor => ["#op:op_bitxor"]
  | .shl => ["#op:op_shl"] | .shr => ["#op:op_shr"]
  | .eq => ["#op:op_eq"] | .ne => ["#op:op_ne"] | .lt => ["#op:op_lt"]
  | .le => ["#op:op_le"] | .gt => ["#op:op_gt"] | .ge => ["#op:op_ge"]
  | .logand | .logor => ["#op:op_bool"]

private def resolvedQualRetTags (sym : SymbolTable) (sc : PrepScope) (qt : QualType) :
    List String :=
  match resolveTypeInPrepScope? sym sc qt with
  | some rt => retTyTempCtorDtorTags sym (allScopeAliases sc) rt
  | none => ["#any_ctor", "#any_dtor"]

private partial def collectDirectCallStemsExpr (sym : SymbolTable) (sc : PrepScope)
    (localTys : Std.HashMap String QualType) (locNms allFlds : Std.HashSet String)
    (e : CppExpr) : List String :=
  let localAliases := allScopeAliases sc
  let own : List String := match e with
    | .unary op _ => unaryOpTag? op
    | .binary op _ _ => binOpTag? op
    | .ternary _ _ _ => ["#op:op_bool"]
    | .cast ty _ | .staticCast ty _ => if ty.ty == .bool then ["#op:op_bool"] else []
    | .index _ _ => ["#op:op_index"]
    | .arrow _ _ => ["#op:op_arrow"]
    | .callExpr callee _ =>
      let retToks := match inferSimpleExprTyInScope? sym sc localTys callee with
        | some cty => callableRetTempTags sym localAliases cty
        | none => ["#any_ctor", "#any_dtor"]
      ["#op:op_call", "#indirect"] ++ retToks
    | .call fn isG _ =>
      let rawTok := match fn.getLast? with | some r => [s!"#raw:{r}"] | none => []
      let indTok := match fn with
        | [nm] => if locNms.contains nm then ["#op:op_call", "#indirect"] else []
        | _ => []
      let dtorTok :=
        if fn.length >= 2 && fn.getLast? == some "destroy" then
          let ownerQt := QualType.plain (.named fn.dropLast false)
          dtorTagsOfOpt (clsTagsOfQualPrep sym localAliases ownerQt)
        else []
      let retTok := callRetTempTags sym sc localTys fn isG
      [manglePath fn] ++ rawTok ++ indTok ++ dtorTok ++ retTok
    | .stdCall fn tyArgs args =>
      if fn == "cpp0::destroy" then
        let tyToks := tyArgs.flatMap fun t =>
          match resolveTypeInPrepScope? sym sc t with
          | some rt => dtorTagsOfOpt (clsTagsOfQualPrep sym localAliases rt)
          | none => ["#any_dtor"]
        let argToks := match args.head?.bind (inferSimpleExprTyInScope? sym sc localTys) with
          | some pt =>
            match unwrapCanonicalTypedefPrep? sym pt.stripRef with
            | some upt =>
              match upt.ty with
              | .ptr inn | .uniquePtr inn => dtorTagsOfOpt (clsTagsOfQualPrep sym localAliases inn)
              | _ => dtorTagsOfOpt (clsTagsOfQualPrep sym localAliases pt)
            | none => ["#any_dtor"]
          | none => []
        let toks := dedupStr (tyToks ++ argToks)
        if toks.isEmpty then ["#any_dtor"] else toks
      else if fn == "bssl_make_unique" then
        let toks := tyArgs.flatMap fun t =>
          match resolveTypeInPrepScope? sym sc t with
          | some rt => ctorDtorTagsOfOpt (clsTagsOfQualPrep sym localAliases rt)
          | none => ["#any_ctor", "#any_dtor"]
        if toks.isEmpty then ["#any_ctor", "#any_dtor"] else toks
      else if fn == "min" || fn == "max" || fn == "clamp" || fn == "find" then
        ["#op:op_lt", "#op:op_eq"] ++ tyArgs.flatMap (resolvedQualRetTags sym sc)
      else if fn == "swap" then
        ["#op:op_assign", "#any_ctor", "#any_dtor"]
      else
        tyArgs.flatMap (resolvedQualRetTags sym sc)
    | .methodCall recv m _ =>
      let indTok := if allFlds.contains m then ["#op:op_call", "#indirect"] else []
      [m, s!"#meth:{m}"] ++ indTok ++ methodRetTempTags sym sc localTys recv false m
    | .arrowMethodCall recv m _ =>
      let indTok := if allFlds.contains m then ["#op:op_call", "#indirect"] else []
      ["#op:op_arrow", m, s!"#meth:{m}"] ++ indTok ++
        methodRetTempTags sym sc localTys recv true m
    | .ctorCall ty _ =>
      match resolveTypeInPrepScope? sym sc ty with
      | some rt => ctorDtorTagsOfOpt (clsTagsOfQualPrep sym localAliases rt)
      | none => ["#any_ctor", "#any_dtor"]
    | .optSome ty? v =>
      let el? := match ty? with
        | some t => resolveTypeInPrepScope? sym sc t
        | none => inferSimpleExprTyInScope? sym sc localTys v
      match el? with
      | some el => retTyTempCtorDtorTags sym localAliases el
      | none => ["#any_ctor", "#any_dtor"]
    | .expOk ok? err? v? =>
      let okT := match ok? with
        | some t => resolvedQualRetTags sym sc t
        | none =>
          match v? with
          | some v =>
            match inferSimpleExprTyInScope? sym sc localTys v with
            | some rt => retTyTempCtorDtorTags sym localAliases rt
            | none => ["#any_ctor", "#any_dtor"]
          | none => []
      let erT := match err? with
        | some t => resolvedQualRetTags sym sc t
        | none => []
      okT ++ erT
    | .expErr ok? err? v =>
      let okT := match ok? with
        | some t => resolvedQualRetTags sym sc t
        | none => []
      let erT := match err? with
        | some t => resolvedQualRetTags sym sc t
        | none =>
          match inferSimpleExprTyInScope? sym sc localTys v with
          | some rt => retTyTempCtorDtorTags sym localAliases rt
          | none => ["#any_ctor", "#any_dtor"]
      okT ++ erT
    | _ => []
  AstMap.foldExprChildren
    (fun acc sub =>
      acc ++ collectDirectCallStemsExpr sym sc localTys locNms allFlds sub) own e

private partial def collectDirectCallStemsLVal (sym : SymbolTable) (sc : PrepScope)
    (localTys : Std.HashMap String QualType) (locNms allFlds : Std.HashSet String) :
    CppLVal → List String
  | .index a i =>
    ["#op:op_index"] ++
      collectDirectCallStemsExpr sym sc localTys locNms allFlds a ++
      collectDirectCallStemsExpr sym sc localTys locNms allFlds i
  | .deref p =>
    ["#op:op_deref"] ++ collectDirectCallStemsExpr sym sc localTys locNms allFlds p
  | .arrow p _ =>
    ["#op:op_deref", "#op:op_arrow"] ++
      collectDirectCallStemsExpr sym sc localTys locNms allFlds p
  | .dot b _ => collectDirectCallStemsLVal sym sc localTys locNms allFlds b
  | lv => AstMap.foldLValExprs
      (fun acc e => acc ++ collectDirectCallStemsExpr sym sc localTys locNms allFlds e)
      [] lv

private def seedParamTys (seedTys : Std.HashMap String QualType)
    (params : List ParamDecl) : Std.HashMap String QualType :=
  params.foldl (fun m p =>
    match p.name with | some nm => m.insert nm p.ty | none => m) seedTys

private def bindLocalResolvedPrep (sym : SymbolTable) (sc : PrepScope)
    (lt : Std.HashMap String QualType) (nm : String) (rawTy : QualType) :
    Std.HashMap String QualType :=
  match resolveTypeInPrepScope? sym sc rawTy with
  | some rt => lt.insert nm rt
  | none => lt.erase nm

mutual
  private partial def collectDirectCallStemsStmtList (sym : SymbolTable) (sc0 : PrepScope)
      (localTys0 : Std.HashMap String QualType) (locNms allFlds : Std.HashSet String)
      (ss : List CppStmt) : List String × Std.HashMap String QualType × PrepScope :=
    ss.foldl (fun (acc, lt, sc) s =>
      let (stems, lt', sc') := collectDirectCallStemsStmtScoped sym sc lt locNms allFlds s
      (acc ++ stems, lt', sc')) ([], localTys0, sc0)

  private partial def collectDirectCallStemsStmtScoped (sym : SymbolTable) (sc : PrepScope)
      (localTys : Std.HashMap String QualType) (locNms allFlds : Std.HashSet String)
      (s : CppStmt) : List String × Std.HashMap String QualType × PrepScope :=
    let ge := fun e => collectDirectCallStemsExpr sym sc localTys locNms allFlds e
    let gl := collectDirectCallStemsLVal sym sc localTys locNms allFlds
    let localAliases := allScopeAliases sc
    let own : List String := match s with
      | .decl ty _ (.expr _) =>
        let boolTok := if ty.ty == .bool then ["#op:op_bool"] else []
        let tags? := match resolveTypeInPrepScope? sym sc ty with
          | some rt => clsTagsOfQualPrep sym localAliases rt
          | none => none
        let clsTok := if ty.isAnyRef then dtorTagsOfOpt tags? else ctorDtorTagsOfOpt tags?
        boolTok ++ clsTok
      | .autoDecl ty _ initE =>
        if ty.isPtr then []
        else match deduceSimpleAutoTyInScope? sym sc localTys ty initE with
          | some dt =>
            let boolTok := if dt.stripRef.ty == .bool then ["#op:op_bool"] else []
            boolTok ++ ctorDtorTagsOfOpt (clsTagsOfQualPrep sym localAliases dt)
          | none => ["#any_ctor", "#any_dtor"]
      | .structBindDecl _ _ _ initE =>
        match inferSimpleExprTyInScope? sym sc localTys initE with
        | some dt => ctorDtorTagsOfOpt (clsTagsOfQualPrep sym localAliases dt)
        | none => ["#any_ctor", "#any_dtor"]
      | .decl ty _ .zeroInit | .decl ty _ (.ctorArgs _) | .ctorDecl ty _ _ =>
        match resolveTypeInPrepScope? sym sc ty with
        | some rt => ctorDtorTagsOfOpt (clsTagsOfQualPrep sym localAliases rt)
        | none => ["#any_ctor", "#any_dtor"]
      | .rangeFor ty _ _ _ =>
        if ty.hasAuto then ["#any_ctor", "#any_dtor"]
        else match resolveTypeInPrepScope? sym sc ty with
          | some rt => ctorDtorTagsOfOpt (clsTagsOfQualPrep sym localAliases rt)
          | none => ["#any_ctor", "#any_dtor"]
      | .usingStmt (.typeAlias _ tgt) =>
        match resolveTypeInPrepScope? sym sc tgt with
        | some rt => ctorDtorTagsOfOpt (clsTagsOfQualPrep sym localAliases rt)
        | none => ctorDtorTagsOfOpt (clsTagsOfQualPrep sym localAliases tgt)
      | .ifStmt _ _ _ | .whileStmt _ _ | .doWhileStmt _ _ | .forStmt _ (some _) _ _
      | .assumeStmt _ | .checkStmt _ _ | .assertStmt _ _ => ["#op:op_bool"]
      | .assign _ _ _ => ["#op:op_assign"]
      | .callStmt _ fn isG _ =>
        let rawTok := match fn.getLast? with | some r => [s!"#raw:{r}"] | none => []
        let indTok := match fn with
          | [nm] => if locNms.contains nm then ["#op:op_call", "#indirect"] else []
          | _ => []
        [manglePath fn] ++ rawTok ++ indTok ++ callRetTempTags sym sc localTys fn isG
      | _ => []
    match s with
    | .usingStmt u =>
      (own, localTys, applyPrepUsing sym sc u)
    | .block ss =>
      let (stems, _, _) :=
        collectDirectCallStemsStmtList sym sc localTys locNms allFlds ss
      (own ++ stems, localTys, sc)
    | .decl ty nm init =>
      let initStems := match init with
        | .zeroInit => []
        | .expr e => ge e
        | .ctorArgs es => es.flatMap ge
      (own ++ initStems, bindLocalResolvedPrep sym sc localTys nm ty, sc)
    | .autoDecl ty nm initE =>
      let lt' := match deduceSimpleAutoTyInScope? sym sc localTys ty initE with
        | some dt => localTys.insert nm dt
        | none => localTys.erase nm
      (own ++ ge initE, lt', sc)
    | .structBindDecl _ _ vars initE =>
      let lt' := bindStructBindLocalTysInScope sym sc localTys vars initE
      (own ++ ge initE, lt', sc)
    | .ctorDecl ty nm args =>
      (own ++ args.flatMap ge, bindLocalResolvedPrep sym sc localTys nm ty, sc)
    | .callStmt tgts _ _ args =>
      let tStems := tgts.flatMap fun | .lval lv => gl lv | _ => []
      let lt' := tgts.foldl (fun a t =>
        match t with | .decl dty nm => bindLocalResolvedPrep sym sc a nm dty | _ => a)
        localTys
      (own ++ tStems ++ args.flatMap ge, lt', sc)
    | .ifStmt c t e? | .ifConstexprStmt c t e? =>
      let (tStems, _, _) :=
        collectDirectCallStemsStmtScoped sym sc localTys locNms allFlds t
      let eStems := match e? with
        | some el =>
          (collectDirectCallStemsStmtScoped sym sc localTys locNms allFlds el).1
        | none => []
      (own ++ ge c ++ tStems ++ eStems, localTys, sc)
    | .whileStmt c b =>
      let (bStems, _, _) :=
        collectDirectCallStemsStmtScoped sym sc localTys locNms allFlds b
      (own ++ ge c ++ bStems, localTys, sc)
    | .doWhileStmt b c =>
      let (bStems, _, _) :=
        collectDirectCallStemsStmtScoped sym sc localTys locNms allFlds b
      (own ++ bStems ++ ge c, localTys, sc)
    | .forStmt i? c? st? b =>
      let (iStems, forTys, forSc) := match i? with
        | some (.block ss) =>
          collectDirectCallStemsStmtList sym sc localTys locNms allFlds ss
        | some i => collectDirectCallStemsStmtScoped sym sc localTys locNms allFlds i
        | none => ([], localTys, sc)
      let cStems := match c? with
        | some c => collectDirectCallStemsExpr sym forSc forTys locNms allFlds c
        | none => []
      let stStems := match st? with
        | some stS =>
          (collectDirectCallStemsStmtScoped sym forSc forTys locNms allFlds stS).1
        | none => []
      let (bStems, _, _) :=
        collectDirectCallStemsStmtScoped sym forSc forTys locNms allFlds b
      (own ++ iStems ++ cStems ++ stStems ++ bStems, localTys, sc)
    | .rangeFor ty nm rangeE b =>
      let forTys :=
        if !ty.hasAuto then bindLocalResolvedPrep sym sc localTys nm ty else localTys.erase nm
      let (bStems, _, _) :=
        collectDirectCallStemsStmtScoped sym sc forTys locNms allFlds b
      (own ++ ge rangeE ++ bStems, localTys, sc)
    | .switchStmt scE arms =>
      let aStems := arms.flatMap fun arm =>
        let (bStems, _, _) :=
          collectDirectCallStemsStmtList sym sc localTys locNms allFlds arm.body
        arm.vals.flatMap ge ++ bStems
      (own ++ ge scE ++ aStems, localTys, sc)
    | .labelStmt _ inner =>
      let (iStems, lt', sc') :=
        collectDirectCallStemsStmtScoped sym sc localTys locNms allFlds inner
      (own ++ iStems, lt', sc')
    | .tryStmt ty nm e =>
      let lt' :=
        if !ty.hasAuto then bindLocalResolvedPrep sym sc localTys nm ty else localTys.erase nm
      (own ++ ge e, lt', sc)
    | _ =>
      let childStems := AstMap.foldStmtChildren
        (fun acc e => acc ++ ge e)
        (fun acc lv => acc ++ gl lv)
        (fun acc _ => acc) [] s
      (own ++ childStems, localTys, sc)
end

private def scanParamDefaults (sym : SymbolTable) (sc : PrepScope)
    (seedTys : Std.HashMap String QualType) (locNms allFlds : Std.HashSet String)
    (params : List ParamDecl) : Bool × List String :=
  params.foldl (fun (dirty, calls) p =>
    match p.defaultVal with
    | some defE =>
      (dirty || exprHasMutablePtrCast sym defE,
       calls ++ collectDirectCallStemsExpr sym sc seedTys locNms allFlds defE)
    | none => (dirty, calls)) (false, [])

private structure DefinedCallables : Type where
  fns : Std.HashSet String := {}
  meths : Std.HashSet String := {}
  ctors : Std.HashSet String := {}

private def collectDefinedCallables (unit : CppUnit) : DefinedCallables := Id.run do
  let mut res : DefinedCallables := {}
  for d in unit.decls do
    match d with
    | .fnDecl fd =>
      if fd.body.isSome then
        res := { res with fns := res.fns.insert fd.name }
    | .classDecl cd =>
      for md in cd.methods do
        if md.body.isSome then
          let k := s!"{cd.name}::{md.name}:{md.isConst}:{md.isStatic}:{md.params.length}"
          res := { res with meths := res.meths.insert k }
      for c in cd.ctors do
        if c.body.isSome then
          let k := s!"{cd.name}:{c.params.length}"
          res := { res with ctors := res.ctors.insert k }
    | _ => pure ()
  return res

private def opKindOfFn? (sym : SymbolTable) (fnNm : String) : Option String :=
  match (sym.fnByMangled.get? fnNm).bind fun fi =>
      if fi.rawName.startsWith "op_" then some fi.rawName else none with
  | some k => some k
  | none =>
    let parts := fnNm.splitOn "__op_"
    if parts.length > 1 then
      let rest := (parts.drop 1).headD ""
      some ("op_" ++ ((rest.splitOn "__").headD rest))
    else none

private def recordDirtyFnRaw (sym : SymbolTable) (fnNm : String)
    (raws : Std.HashSet String) : Std.HashSet String :=
  let r1 := match sym.fnByMangled.get? fnNm with
    | some fi => raws.insert fi.rawName |>.insert fi.stem
    | none => raws
  let r2 := match (fnNm.splitOn "__").getLast? with
    | some tail => r1.insert tail
    | none => r1
  r2.insert fnNm

private def baseHelperStem (nm : String) : String :=
  if nm.endsWith "__cval" || nm.endsWith "__sroa" then (nm.dropEnd 6).toString
  else if nm.endsWith "__val" || nm.endsWith "__mem" then (nm.dropEnd 5).toString
  else nm

private structure AliasScanState : Type where
  directFns : Std.HashSet String := {}
  fnEdges : Std.HashMap String (List String) := {}
  methodDirect : Std.HashSet String := {}
  bareThisMeths : Std.HashSet String := {}
  bodylessCallees : Std.HashSet String := {}
  dirtyRawNames : Std.HashSet String := {}
  dirtyMethNames : Std.HashSet String := {}
  dirtyCtors : Std.HashSet String := {}
  dirtyDtors : Std.HashSet String := {}
  deletedMeths : Std.HashSet String := {}
  opEdges : List (String × List String) := []
  dirtyOpKinds : Std.HashSet String := {}
  dirtyFnPtrTargets : Std.HashSet String := {}

private def scanClassDeclAlias (sym : SymbolTable) (allFlds : Std.HashSet String)
    (defined : DefinedCallables) (cd : ClassDecl) (st0 : AliasScanState) : AliasScanState :=
  Id.run do
  let mut st := st0
  let shortCls := shortClsName cd.name
  let encFlds := (classFieldNamesInHierarchy sym cd.name).toList
  let encFldSet : Std.HashSet String := encFlds.foldl Std.HashSet.insert {}
  let encFldTys := classFieldTysInHierarchy sym cd.name
  let some ci := sym.classes.get? cd.name | return st
  let clsSc := prepScopeForClass sym ci
  let (subobjCtorCalls, subobjDtorCalls) := match classSubobjTags sym cd ci with
    | some subTags =>
      (subTags.map fun c => s!"#ctor:{c}", subTags.map fun c => s!"#dtor:{c}")
    | none => (["#any_ctor"], ["#any_dtor"])
  let fieldDefDirty := cd.fieldDefaults.any fun (_, e) => exprHasMutablePtrCast sym e
  let fieldDefCalls := cd.fieldDefaults.flatMap fun (_, e) =>
    collectDirectCallStemsExpr sym clsSc encFldTys encFldSet allFlds e
  let synthCtorEdges := fieldDefCalls ++ subobjCtorCalls
  if fieldDefDirty then
    st := { st with dirtyCtors := st.dirtyCtors.insert cd.name |>.insert shortCls }
    for ciCtor in ci.ctors do
      st := { st with directFns := st.directFns.insert ciCtor.mangledName }
  if !synthCtorEdges.isEmpty then
    st := { st with fnEdges := mergeEdges st.fnEdges s!"{cd.name}::__ctor_synth" synthCtorEdges }
  if !subobjDtorCalls.isEmpty then
    st := { st with fnEdges := mergeEdges st.fnEdges s!"{cd.name}::__dtor" subobjDtorCalls }
  if ci.isPolymorphic then
    for anc in ci.ancestors do
      if (sym.classes.get? anc).any (·.isPolymorphic) then
        st := { st with
          fnEdges := mergeEdges st.fnEdges s!"{anc}::__dtor" [s!"#dtor:{cd.name}"]
        }
  for md in cd.methods do
    if md.isDeleted then
      if let some ms := ci.methods.get? md.name then
        for mi in ms do
          if mi.isConst == md.isConst && mi.isStatic == md.isStatic &&
              paramDeclsMatchPrep mi.params md.params then
            st := { st with deletedMeths := st.deletedMeths.insert mi.mangledName }
    let (defDirty, defCalls) := scanParamDefaults sym clsSc encFldTys encFldSet allFlds md.params
    match md.body with
    | some body =>
      let hasMutCast := defDirty || body.any (stmtHasMutablePtrCast sym)
      let hasBareThis := body.any stmtHasBareThisEscape
      if hasMutCast then
        let dops :=
          if md.name == "__op_call" then st.dirtyOpKinds.insert "op_call"
          else if md.name == "__op_bool" || md.name == "op_bool" then
            st.dirtyOpKinds.insert "op_bool"
          else st.dirtyOpKinds
        st := { st with
          dirtyMethNames := st.dirtyMethNames.insert md.name
          dirtyOpKinds := dops
        }
        if let some ms := ci.methods.get? md.name then
          for mi in ms do
            if mi.isConst == md.isConst && mi.isStatic == md.isStatic &&
                mi.params.length == md.params.length then
              st := { st with
                methodDirect := st.methodDirect.insert mi.mangledName
                directFns := st.directFns.insert mi.mangledName
                dirtyFnPtrTargets :=
                  if mi.isStatic && !isSynthBoringAllocHelper cd.name md.name then
                    st.dirtyFnPtrTargets.insert mi.mangledName
                  else st.dirtyFnPtrTargets
              }
      else if hasBareThis then
        if let some ms := ci.methods.get? md.name then
          for mi in ms do
            if mi.isConst == md.isConst && mi.isStatic == md.isStatic &&
                mi.params.length == md.params.length then
              st := { st with bareThisMeths := st.bareThisMeths.insert mi.mangledName }
      let locNms := encFlds.foldl Std.HashSet.insert (collectBodyLocalNames md.params body)
      let paramTys := seedParamTys encFldTys md.params
      let (bodyCalls, _, _) :=
        collectDirectCallStemsStmtList sym clsSc paramTys locNms allFlds body
      let sigCalls := sigParamRetCtorDtorTags sym md.params (some md.retTy)
      let callees := defCalls ++ sigCalls ++ bodyCalls
      st := { st with fnEdges := mergeEdges st.fnEdges s!"{cd.name}::{md.name}" callees }
    | none =>
      if !defCalls.isEmpty then
        st := { st with fnEdges := mergeEdges st.fnEdges s!"{cd.name}::{md.name}" defCalls }
      let methKey := s!"{cd.name}::{md.name}:{md.isConst}:{md.isStatic}:{md.params.length}"
      let isBodylessExtern :=
        !md.isDeleted && !md.isPureVirtual && md.name != fnRefSigMethName &&
          !cd.name.startsWith fnRefClsPrefix && !defined.meths.contains methKey
      if defDirty || isBodylessExtern then
        let dops :=
          if md.name == "__op_call" then st.dirtyOpKinds.insert "op_call"
          else if md.name == "__op_bool" || md.name == "op_bool" then
            st.dirtyOpKinds.insert "op_bool"
          else st.dirtyOpKinds
        st := { st with
          dirtyMethNames := st.dirtyMethNames.insert md.name
          dirtyOpKinds := dops
        }
        if let some ms := ci.methods.get? md.name then
          for mi in ms do
            if mi.isConst == md.isConst && mi.isStatic == md.isStatic &&
                mi.params.length == md.params.length then
              st := { st with
                methodDirect :=
                  if defDirty then st.methodDirect.insert mi.mangledName else st.methodDirect
                directFns :=
                  if defDirty then st.directFns.insert mi.mangledName else st.directFns
                bodylessCallees :=
                  if isBodylessExtern then st.bodylessCallees.insert mi.mangledName
                  else st.bodylessCallees
                dirtyFnPtrTargets :=
                  if mi.isStatic && !isSynthBoringAllocHelper cd.name md.name then
                    st.dirtyFnPtrTargets.insert mi.mangledName
                  else st.dirtyFnPtrTargets
              }
  for (cIdx, c) in (List.range cd.ctors.length).zip cd.ctors do
    let (defDirty, defCalls) := scanParamDefaults sym clsSc encFldTys encFldSet allFlds c.params
    match c.body with
    | some body =>
      let initDirty :=
        defDirty || fieldDefDirty ||
          c.inits.any fun mi => mi.args.any (exprHasMutablePtrCast sym)
      let bodyDirty := body.any (stmtHasMutablePtrCast sym)
      if initDirty || bodyDirty then
        st := { st with dirtyCtors := st.dirtyCtors.insert cd.name |>.insert shortCls }
        for ciCtor in ci.ctors do
          if ciCtor.params.length == c.params.length then
            st := { st with directFns := st.directFns.insert ciCtor.mangledName }
      let locNms := encFlds.foldl Std.HashSet.insert (collectBodyLocalNames c.params body)
      let paramTys := seedParamTys encFldTys c.params
      let initCalls :=
        c.inits.flatMap fun mi =>
          mi.args.flatMap (collectDirectCallStemsExpr sym clsSc paramTys locNms allFlds)
      let (bodyCalls, _, _) :=
        collectDirectCallStemsStmtList sym clsSc paramTys locNms allFlds body
      let sigCalls := sigParamRetCtorDtorTags sym c.params none
      let allCalls := defCalls ++ sigCalls ++ synthCtorEdges ++ initCalls ++ bodyCalls
      st := { st with
        fnEdges := mergeEdges st.fnEdges s!"{cd.name}::__ctor_{cIdx}" allCalls
      }
    | none =>
      let ctorKey := s!"{cd.name}:{c.params.length}"
      let isBodylessExtern :=
        !c.isDeleted && !c.isDefaulted && !defined.ctors.contains ctorKey &&
          !cd.name.startsWith fnRefClsPrefix
      if defDirty || fieldDefDirty || isBodylessExtern then
        st := { st with dirtyCtors := st.dirtyCtors.insert cd.name |>.insert shortCls }
        for ciCtor in ci.ctors do
          if ciCtor.params.length == c.params.length then
            if defDirty || fieldDefDirty then
              st := { st with directFns := st.directFns.insert ciCtor.mangledName }
            else
              st := { st with bodylessCallees := st.bodylessCallees.insert ciCtor.mangledName }
      let ctorEdges := defCalls ++ (if !c.isDeleted then synthCtorEdges else [])
      if !ctorEdges.isEmpty then
        st := { st with fnEdges := mergeEdges st.fnEdges s!"{cd.name}::__ctor_{cIdx}" ctorEdges }
  if let some dt := cd.dtor then
    match dt.body with
    | some body =>
      if body.any (stmtHasMutablePtrCast sym) then
        st := { st with dirtyDtors := st.dirtyDtors.insert cd.name |>.insert shortCls }
        if let some dm := ci.dtorMangledName then
          st := { st with directFns := st.directFns.insert dm }
      let locNms := encFlds.foldl Std.HashSet.insert (collectBodyLocalNames [] body)
      let (callees, _, _) :=
        collectDirectCallStemsStmtList sym clsSc encFldTys locNms allFlds body
      st := { st with fnEdges := mergeEdges st.fnEdges s!"{cd.name}::__dtor" callees }
    | none =>
      if !dt.isDefaulted && !dt.isPureVirtual then
        st := { st with dirtyDtors := st.dirtyDtors.insert cd.name |>.insert shortCls }
        if let some dm := ci.dtorMangledName then
          st := { st with bodylessCallees := st.bodylessCallees.insert dm }
  for od in cd.operators do
    let opK := mangleOpName od.op
    let (defDirty, defCalls) := scanParamDefaults sym clsSc encFldTys encFldSet allFlds od.params
    match od.body with
    | some body =>
      if defDirty || body.any (stmtHasMutablePtrCast sym) then
        st := { st with dirtyOpKinds := st.dirtyOpKinds.insert opK }
      let locNms := encFlds.foldl Std.HashSet.insert (collectBodyLocalNames od.params body)
      let paramTys := seedParamTys encFldTys od.params
      let (bodyCalls, _, _) :=
        collectDirectCallStemsStmtList sym clsSc paramTys locNms allFlds body
      let sigCalls := sigParamRetCtorDtorTags sym od.params (some od.retTy)
      let callees := defCalls ++ sigCalls ++ bodyCalls
      st := { st with opEdges := (opK, callees) :: st.opEdges }
    | none =>
      if defDirty then
        st := { st with dirtyOpKinds := st.dirtyOpKinds.insert opK }
      if !defCalls.isEmpty then
        st := { st with opEdges := (opK, defCalls) :: st.opEdges }
  for aop in cd.assignOps do
    let (defDirty, defCalls) :=
      scanParamDefaults sym clsSc encFldTys encFldSet allFlds [aop.param]
    match aop.body with
    | some body =>
      if defDirty || body.any (stmtHasMutablePtrCast sym) then
        st := { st with dirtyOpKinds := st.dirtyOpKinds.insert "op_assign" }
      let locNms := encFlds.foldl Std.HashSet.insert (collectBodyLocalNames [aop.param] body)
      let paramTys := seedParamTys encFldTys [aop.param]
      let (bodyCalls, _, _) :=
        collectDirectCallStemsStmtList sym clsSc paramTys locNms allFlds body
      let sigCalls := sigParamRetCtorDtorTags sym [aop.param] (some aop.retTy)
      let callees := defCalls ++ sigCalls ++ bodyCalls
      st := { st with opEdges := ("op_assign", callees) :: st.opEdges }
    | none =>
      if defDirty then
        st := { st with dirtyOpKinds := st.dirtyOpKinds.insert "op_assign" }
      if !defCalls.isEmpty then
        st := { st with opEdges := ("op_assign", defCalls) :: st.opEdges }
  return st

private def applyAliasResultsToSym (sym : SymbolTable) (dirtyFns dirtyMeths bareThisMeths
    deletedMeths : Std.HashSet String) : SymbolTable := Id.run do
  let mut byM := sym.fnByMangled
  for (k, fi) in byM.toList do
    let baseK := baseHelperStem k
    let hasMut := fi.hasMutableReinterpret ||
      dirtyFns.contains k || dirtyFns.contains fi.stem || dirtyFns.contains baseK
    let isDel := fi.isDeleted || deletedMeths.contains k || deletedMeths.contains baseK
    if hasMut != fi.hasMutableReinterpret || isDel != fi.isDeleted then
      byM := byM.insert k { fi with hasMutableReinterpret := hasMut, isDeleted := isDel }
  let mut ovs := sym.fnOverloads
  for (stem, xs) in ovs.toList do
    let xs' := xs.map fun fi =>
      let baseK := baseHelperStem fi.mangledName
      let hasMut := fi.hasMutableReinterpret ||
        dirtyFns.contains fi.mangledName || dirtyFns.contains stem || dirtyFns.contains baseK ||
        (byM.get? fi.mangledName).any (·.hasMutableReinterpret)
      let isDel := fi.isDeleted || deletedMeths.contains fi.mangledName ||
        deletedMeths.contains baseK
      if hasMut != fi.hasMutableReinterpret || isDel != fi.isDeleted then
        { fi with hasMutableReinterpret := hasMut, isDeleted := isDel }
      else fi
    ovs := ovs.insert stem xs'
  let freeOps' := sym.freeOperators.map fun (op, fi) =>
    let baseK := baseHelperStem fi.mangledName
    let hasMut := fi.hasMutableReinterpret ||
      dirtyFns.contains fi.mangledName || dirtyFns.contains fi.stem || dirtyFns.contains baseK ||
      (byM.get? fi.mangledName).any (·.hasMutableReinterpret)
    let isDel := fi.isDeleted || deletedMeths.contains fi.mangledName ||
      deletedMeths.contains baseK
    if hasMut != fi.hasMutableReinterpret || isDel != fi.isDeleted then
      (op, { fi with hasMutableReinterpret := hasMut, isDeleted := isDel })
    else (op, fi)
  let mut clss := sym.classes
  for (cnm, ci) in clss.toList do
    let mut meths' : Std.HashMap String (List MethodInfo) := {}
    let mut updatedCi := ci
    for (mnm, ms) in ci.methods.toList do
      let ms' := ms.map fun mi =>
        if dirtyMeths.contains mi.mangledName || bareThisMeths.contains mi.mangledName then
          { mi with hasMutableReinterpret := true }
        else mi
      meths' := meths'.insert mnm ms'
    let ops' := ci.operators.map fun (op, mi) =>
      let hasMut := mi.hasMutableReinterpret ||
        dirtyMeths.contains mi.mangledName || bareThisMeths.contains mi.mangledName ||
        dirtyFns.contains mi.mangledName ||
        (byM.get? mi.mangledName).any (·.hasMutableReinterpret)
      if hasMut != mi.hasMutableReinterpret then
        (op, { mi with hasMutableReinterpret := hasMut })
      else (op, mi)
    updatedCi := { updatedCi with methods := meths', operators := ops' }
    for (_, ms) in meths'.toList do
      for mi in ms do
        if let some prevFi := byM.get? mi.mangledName then
          let usePtr := !mi.isStatic && methodUsesMemThis sym updatedCi mi
          let fiUpdated := {
            prevFi with
            hasMutableReinterpret := mi.hasMutableReinterpret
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
            let clsTy : QualType := { ty := .structTag [ci.canonName] false, isConst := true }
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

/-- Pre-Pass 3 whole-unit scan detecting mutable pointer casts (`reinterpret_cast` / C-cast to
non-const pointer) and bodyless non-const pointer/ref externs, propagating alias-promotion flags
to `SymbolTable`. -/
public def populateAliasReinterpretInfo (sym : SymbolTable) (unit : CppUnit) : SymbolTable
    := Id.run do
  let allFlds := allClassFieldNames sym
  let defined := collectDefinedCallables unit
  let mut st : AliasScanState := {}
  for d in unit.decls do
    match d with
    | .fnDecl fd =>
      let fnSc := prepScopeForFn sym fd.name
      let (defDirty, defCalls) := scanParamDefaults sym fnSc {} {} allFlds fd.params
      let opK? := opKindOfFn? sym fd.name
      match fd.body with
      | some body =>
        let locNms := collectBodyLocalNames fd.params body
        let paramTys := seedParamTys {} fd.params
        let (bodyCalls, _, _) :=
          collectDirectCallStemsStmtList sym fnSc paramTys locNms allFlds body
        let sigCalls := sigParamRetCtorDtorTags sym fd.params (some fd.retTy)
        let callees := defCalls ++ sigCalls ++ bodyCalls
        if let some opK := opK? then
          st := { st with opEdges := (opK, callees) :: st.opEdges }
        if defDirty || body.any (stmtHasMutablePtrCast sym) then
          let dops := match opK? with
            | some opK => st.dirtyOpKinds.insert opK
            | none => st.dirtyOpKinds
          let dfp :=
            if opK?.isNone then
              st.dirtyFnPtrTargets.insert fd.name
            else st.dirtyFnPtrTargets
          st := { st with
            directFns := st.directFns.insert fd.name
            dirtyRawNames := recordDirtyFnRaw sym fd.name st.dirtyRawNames
            dirtyOpKinds := dops
            dirtyFnPtrTargets := dfp
          }
        st := { st with fnEdges := mergeEdges st.fnEdges fd.name callees }
      | none =>
        if !defCalls.isEmpty then
          st := { st with fnEdges := mergeEdges st.fnEdges fd.name defCalls }
          if let some opK := opK? then
            st := { st with opEdges := (opK, defCalls) :: st.opEdges }
        let isBodylessExtern :=
          !defined.fns.contains fd.name && !fd.isDeleted && !isKnownPureRuntimeExtern fd.name
        if defDirty || isBodylessExtern then
          let dops := match opK? with
            | some opK => st.dirtyOpKinds.insert opK
            | none => st.dirtyOpKinds
          let dfp :=
            if opK?.isNone || isBodylessExtern then
              st.dirtyFnPtrTargets.insert fd.name
            else st.dirtyFnPtrTargets
          st := { st with
            directFns := if defDirty then st.directFns.insert fd.name else st.directFns
            bodylessCallees :=
              if isBodylessExtern then st.bodylessCallees.insert fd.name else st.bodylessCallees
            dirtyRawNames := recordDirtyFnRaw sym fd.name st.dirtyRawNames
            dirtyOpKinds := dops
            dirtyFnPtrTargets := dfp
          }
    | .operatorDecl od =>
      let opK := mangleOpName od.op
      let opSc : PrepScope := { curNs := [], curUsings := sym.activeUsings [] }
      let (defDirty, defCalls) := scanParamDefaults sym opSc {} {} allFlds od.params
      match od.body with
      | some body =>
        if defDirty || body.any (stmtHasMutablePtrCast sym) then
          st := { st with dirtyOpKinds := st.dirtyOpKinds.insert opK }
        let locNms := collectBodyLocalNames od.params body
        let paramTys := seedParamTys {} od.params
        let (bodyCalls, _, _) :=
          collectDirectCallStemsStmtList sym opSc paramTys locNms allFlds body
        let sigCalls := sigParamRetCtorDtorTags sym od.params (some od.retTy)
        let callees := defCalls ++ sigCalls ++ bodyCalls
        st := { st with opEdges := (opK, callees) :: st.opEdges }
      | none =>
        if defDirty then
          st := { st with dirtyOpKinds := st.dirtyOpKinds.insert opK }
        if !defCalls.isEmpty then
          st := { st with opEdges := (opK, defCalls) :: st.opEdges }
    | .classDecl cd =>
      st := scanClassDeclAlias sym allFlds defined cd st
    | _ => pure ()
  if st.directFns.isEmpty && st.methodDirect.isEmpty && st.bareThisMeths.isEmpty &&
      st.bodylessCallees.isEmpty && st.dirtyCtors.isEmpty && st.dirtyDtors.isEmpty &&
      st.dirtyOpKinds.isEmpty && st.deletedMeths.isEmpty then
    return sym
  let mut dirtyFns := st.directFns
  let mut dirtyMeths := st.methodDirect
  let mut dirtyRawNames := st.dirtyRawNames
  let mut dirtyMethNames := st.dirtyMethNames
  let mut dirtyCtors := st.dirtyCtors
  let mut dirtyDtors := st.dirtyDtors
  let mut dirtyOpKinds := st.dirtyOpKinds
  let mut dirtyFnPtrTargets := st.dirtyFnPtrTargets
  let calleeIsDirty (df dm dr dmn dc dd dops dfp : Std.HashSet String) (c : String) : Bool :=
    if c.startsWith "#op:" then dops.contains ((c.drop 4).toString)
    else if c == "#indirect" then dops.contains "op_call" || !dfp.isEmpty
    else if c.startsWith "#raw:" then
      let raw := (c.drop 5).toString
      dr.contains raw || dmn.contains raw
    else if c.startsWith "#meth:" then dmn.contains ((c.drop 6).toString)
    else if c.startsWith "#ctor:" then dc.contains ((c.drop 6).toString)
    else if c.startsWith "#dtor:" then dd.contains ((c.drop 6).toString)
    else if c == "#any_ctor" then !dc.isEmpty
    else if c == "#any_dtor" then !dd.isEmpty
    else
      df.contains c || dm.contains c || dmn.contains c || st.bodylessCallees.contains c ||
      dr.contains c ||
      (sym.fnOverloads.getD c []).any (fun fi =>
        df.contains fi.mangledName || st.bodylessCallees.contains fi.mangledName)
  let callableCount : Nat := unit.decls.foldl (fun acc d =>
    match d with
    | .fnDecl _ | .operatorDecl _ => acc + 1
    | .classDecl cd =>
      acc + cd.methods.length + cd.ctors.length + 2 + cd.operators.length + cd.assignOps.length
    | _ => acc) 0
  let mut converged := false
  for _ in [:callableCount + 16] do
    let mut changed := false
    for (opK, es) in st.opEdges do
      if !dirtyOpKinds.contains opK && es.any (calleeIsDirty dirtyFns dirtyMeths
          dirtyRawNames dirtyMethNames dirtyCtors dirtyDtors dirtyOpKinds dirtyFnPtrTargets) then
        dirtyOpKinds := dirtyOpKinds.insert opK
        changed := true
    for d in unit.decls do
      if let .fnDecl fd := d then
        if !dirtyFns.contains fd.name then
          let callees := st.fnEdges.getD fd.name []
          if callees.any (calleeIsDirty dirtyFns dirtyMeths dirtyRawNames dirtyMethNames
              dirtyCtors dirtyDtors dirtyOpKinds dirtyFnPtrTargets) then
            dirtyFns := dirtyFns.insert fd.name
            dirtyRawNames := recordDirtyFnRaw sym fd.name dirtyRawNames
            if let some opK := opKindOfFn? sym fd.name then
              dirtyOpKinds := dirtyOpKinds.insert opK
            else
              dirtyFnPtrTargets := dirtyFnPtrTargets.insert fd.name
            changed := true
      if let .classDecl cd := d then
        let shortCls := shortClsName cd.name
        if let some ci := sym.classes.get? cd.name then
          for md in cd.methods do
            let callees := st.fnEdges.getD s!"{cd.name}::{md.name}" []
            if callees.any (calleeIsDirty dirtyFns dirtyMeths dirtyRawNames dirtyMethNames
                dirtyCtors dirtyDtors dirtyOpKinds dirtyFnPtrTargets) then
              if md.name == "__op_call" && !dirtyOpKinds.contains "op_call" then
                dirtyOpKinds := dirtyOpKinds.insert "op_call"
                changed := true
              if (md.name == "__op_bool" || md.name == "op_bool") &&
                  !dirtyOpKinds.contains "op_bool" then
                dirtyOpKinds := dirtyOpKinds.insert "op_bool"
                changed := true
              if let some ms := ci.methods.get? md.name then
                for mi in ms do
                  if mi.isConst == md.isConst && mi.isStatic == md.isStatic &&
                      mi.params.length == md.params.length &&
                      !dirtyMeths.contains mi.mangledName then
                    dirtyMeths := dirtyMeths.insert mi.mangledName
                    dirtyFns := dirtyFns.insert mi.mangledName
                    dirtyMethNames := dirtyMethNames.insert md.name
                    if mi.isStatic && !isSynthBoringAllocHelper cd.name md.name then
                      dirtyFnPtrTargets := dirtyFnPtrTargets.insert mi.mangledName
                    changed := true
          let synthCtorCallees := st.fnEdges.getD s!"{cd.name}::__ctor_synth" []
          if synthCtorCallees.any (calleeIsDirty dirtyFns dirtyMeths dirtyRawNames dirtyMethNames
              dirtyCtors dirtyDtors dirtyOpKinds dirtyFnPtrTargets) then
            if !dirtyCtors.contains cd.name then
              dirtyCtors := dirtyCtors.insert cd.name |>.insert shortCls
              changed := true
            for ciCtor in ci.ctors do
              if !dirtyFns.contains ciCtor.mangledName then
                dirtyFns := dirtyFns.insert ciCtor.mangledName
                changed := true
          for (cIdx, c) in (List.range cd.ctors.length).zip cd.ctors do
            let callees := st.fnEdges.getD s!"{cd.name}::__ctor_{cIdx}" []
            if callees.any (calleeIsDirty dirtyFns dirtyMeths dirtyRawNames dirtyMethNames
                dirtyCtors dirtyDtors dirtyOpKinds dirtyFnPtrTargets) then
              if !dirtyCtors.contains cd.name then
                dirtyCtors := dirtyCtors.insert cd.name |>.insert shortCls
                changed := true
              for ciCtor in ci.ctors do
                if ciCtor.params.length == c.params.length &&
                    !dirtyFns.contains ciCtor.mangledName then
                  dirtyFns := dirtyFns.insert ciCtor.mangledName
                  changed := true
          if !dirtyDtors.contains cd.name then
            let callees := st.fnEdges.getD s!"{cd.name}::__dtor" []
            if callees.any (calleeIsDirty dirtyFns dirtyMeths dirtyRawNames dirtyMethNames
                dirtyCtors dirtyDtors dirtyOpKinds dirtyFnPtrTargets) then
              dirtyDtors := dirtyDtors.insert cd.name |>.insert shortCls
              if let some dm := ci.dtorMangledName then
                dirtyFns := dirtyFns.insert dm
              changed := true
    if !changed then
      converged := true
      break
  if !converged then
    for d in unit.decls do
      match d with
      | .fnDecl fd =>
        dirtyFns := dirtyFns.insert fd.name
      | .classDecl cd =>
        if let some ci := sym.classes.get? cd.name then
          for (_, ms) in ci.methods.toList do
            for mi in ms do
              dirtyMeths := dirtyMeths.insert mi.mangledName
              dirtyFns := dirtyFns.insert mi.mangledName
          for ciCtor in ci.ctors do
            dirtyFns := dirtyFns.insert ciCtor.mangledName
          if let some dm := ci.dtorMangledName then
            dirtyFns := dirtyFns.insert dm
      | _ => pure ()
  return applyAliasResultsToSym sym dirtyFns dirtyMeths st.bareThisMeths st.deletedMeths

end LeanQbe.T.Frontend.C0.Cpp
