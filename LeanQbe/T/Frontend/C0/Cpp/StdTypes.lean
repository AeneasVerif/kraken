/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Layout
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import LeanQbe.T.Frontend.C0.Cpp.ConstRef
public import LeanQbe.T.Frontend.C0.Cpp.StdTypesRaii
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# C++0 Value Templates (`optional`, `expected`, `span`), `TRY`, Range-`for` & `std::*` (`StdTypes`)

Pure (non-`meta`) implementation of Passes 2 and 5 for PR-CPP-3:
* Canonical type comparison & SROA validation for `optional<T>`, `expected<T, E>`,
  `expected<void, E>`, and `span<T>` (including nested value templates such as
  `optional<span<u32>>` and `const optional<T> &` register-tuple references).
* `expandSugar` (Pass 2, runs BEFORE Pass 3 `checkAndResolveBodies` and Pass 4 RAII):
  - `TRY(decl, expr)` & `TRY_VOID(expr)` → early-return `if (!ok) return expected::err(...)`.
  - Range-based `for (auto x : rng)` / `for (const auto & x : rng)` / `for (auto & x : rng)`
    over `span<T>` and fixed-size `T[N]` → canonical counted `for` loop (`fwhile`-ready).
  - `std::swap(a, b)` → single-evaluation lvalue swap checked in Pass 3.
* `lowerStdTypesWithSym` & `lowerStdTypes` (Pass 5):
  - Monomorphized SROA lowering: `optional<T>` → `(bool, T)`, `expected<T, E>` → `(bool, T, E)`
    (or `(bool, E)` for `void`), `span<T>` → `(T *, u64)`, plus SysV LP64 wrapper structs when
    stored inside `struct`/`class` fields (`c0_record_bytes!`-compatible).
  - Lazy `static inline` short-circuit-safe accessors & `std::` helpers (`cpp0_opt_val_*`,
    `cpp0_exp_val_*`, `cpp0_exp_err_*`, `cpp0_span_at_*`, `cpp0_span_sub_*`, `cpp0_std_min_*`,
    `cpp0_std_max_*`, `cpp0_std_clamp_*`, `cpp0_std_find_*`, `cpp0_opt_eq_*`).
  - Statement-boundary multi-return hoisting with short-circuit preservation on `&&`/`||`/`?:`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## Canonical Type Predicates & SROA Component Validation -/

/-- Sentinel type representing untyped `std::nullopt` prior to target `optional<T>` coercion. -/
public def nulloptSentinelTy : QualType :=
  QualType.plain (.optional (QualType.plain .nullptrTy))

/-- True iff `e` is an untyped `std::nullopt` literal (`.optNone none`). -/
public def isNulloptExpr : CppExpr → Bool
  | .optNone none => true
  | _ => false

/-- True iff `qt` is the `nulloptSentinelTy` placeholder. -/
public def isNulloptTy (qt : QualType) : Bool :=
  match qt.ty with
  | .optional inner => inner.ty == .nullptrTy
  | _ => false

/-- True iff `ty` is one of the builtin monomorphized value templates. -/
public def isStdTemplateCppTy : CppType → Bool
  | .optional _ | .expected _ _ | .span _ => true
  | _ => false

/-- Strip `const StdTmpl &` / `StdTmpl &` to the underlying std template type if present. -/
public def stdTemplateOfQual? (qt : QualType) : Option QualType :=
  if isStdTemplateCppTy qt.ty then some qt
  else match qt.ty with
    | .ref inner => if isStdTemplateCppTy inner.ty then some inner else none
    | _ => none

/-- True iff `qt` is a builtin value template or a reference to one. -/
public def isStdSroaQualTy (qt : QualType) : Bool :=
  (stdTemplateOfQual? qt).isSome

/-- Canonicalize aggregate/enum tag paths to a single canonical name if resolved in `sym`. -/
public def canonTagName? (sym : SymbolTable) : CppType → Option String
  | .structTag [nm] false | .unionTag [nm] false | .enumTag [nm] false => some nm
  | .named [nm] false =>
    if sym.classes.contains nm || sym.enums.contains nm then some nm else none
  | _ => none

/-- Exact canonical C++0 type equality (ignoring top-level value `const`, preserving inner
pointer/reference/span pointee `const`). -/
public partial def canonTypeEq (sym : SymbolTable) (a b : CppType) : Bool :=
  if let (some na, some nb) := (canonTagName? sym a, canonTagName? sym b) then
    na == nb
  else
    match a, b with
    | .void, .void => true
    | .bool, .bool => true
    | .int s1 w1, .int s2 w2 => s1 == s2 && w1 == w2
    | .f64, .f64 => true
    | .nullptrTy, .nullptrTy => true
    | .ptr p1, .ptr p2 => p1.isConst == p2.isConst && canonTypeEq sym p1.ty p2.ty
    | .ref r1, .ref r2 => r1.isConst == r2.isConst && canonTypeEq sym r1.ty r2.ty
    | .array e1 l1, .array e2 l2 =>
      e1.isConst == e2.isConst && l1 == l2 && canonTypeEq sym e1.ty e2.ty
    | .tuple ts1, .tuple ts2 =>
      ts1.length == ts2.length &&
      (ts1.zip ts2).all fun (q1, q2) => canonTypeEq sym q1.ty q2.ty
    | .optional e1, .optional e2 => canonTypeEq sym e1.ty e2.ty
    | .expected o1 er1, .expected o2 er2 =>
      canonTypeEq sym o1.ty o2.ty && canonTypeEq sym er1.ty er2.ty
    | .span e1, .span e2 => e1.isConst == e2.isConst && canonTypeEq sym e1.ty e2.ty
    | .fnPtr r1 ps1, .fnPtr r2 ps2 => fnPtrSigsMatch sym r1 ps1 r2 ps2
    | _, _ => a == b

public partial def checkCopyableStdValueTy (sym : SymbolTable) (ctxDesc : String) (qt : QualType) :
    Except String Unit := do
  match qt.stripRef.ty with
  | .structTag [nm] _ | .unionTag [nm] _ | .named [nm] _ =>
    if let some ci := sym.classes.get? nm then
      if ci.isNonTriviallyCopyable then
        throw (s!"{ctxDesc}: move-only/RAII or non-copyable / non-trivially-copyable class " ++
          s!"'{nm}' cannot be copied by value")
  | .array elem _ | .optional elem => checkCopyableStdValueTy sym ctxDesc elem
  | .expected ok err =>
    checkCopyableStdValueTy sym ctxDesc ok
    checkCopyableStdValueTy sym ctxDesc err
  | .tuple ts =>
    for t in ts do checkCopyableStdValueTy sym ctxDesc t
  | _ => pure ()

private def checkSroaScalarLeaf (sym : SymbolTable) (ctxDesc : String) (qt : QualType)
    (allowRegHandleRaii : Bool := false) : Except String QualType := do
  match qt.ty with
  | .void => throw s!"{ctxDesc}: 'void' is not a valid scalar value component"
  | .f64 =>
    throw s!"{ctxDesc}: 'f64' is unsupported inside multi-return SROA templates (ABI restriction)"
  | .ref _ =>
    throw s!"{ctxDesc}: reference type 'T &' cannot be stored inside optional/expected"
  | .array _ _ =>
    throw s!"{ctxDesc}: fixed array cannot be stored by value inside optional/expected (use span)"
  | .tuple _ | .auto | .nullptrTy =>
    throw s!"{ctxDesc}: unsupported component type {repr qt.ty}"
  | .bool | .int _ _ | .ptr _ | .fnPtr _ _ | .enumTag _ _ =>
    pure { qt with isConst := false }
  | .structTag [nm] _ | .unionTag [nm] _ | .named [nm] _ =>
    if let some ci := sym.classes.get? nm then
      if ci.isPolymorphic || ci.isAbstract then
        throw (s!"{ctxDesc}: polymorphic/abstract class '{nm}' cannot be stored by value " ++
          "inside optional/expected (use pointer 'T *')")
      if ci.isNonTriviallyCopyable then
        if !(allowRegHandleRaii && isRegHandleRaiiClass ci) then
          if allowRegHandleRaii then
            throw (s!"{ctxDesc}: non-copyable / non-.regHandle RAII class '{nm}' is unsupported " ++
              "inside optional/expected (only 8-byte .regHandle RAII classes with copy or move " ++
              "constructor are supported)")
          else
            checkCopyableStdValueTy sym ctxDesc qt
      if ci.sizeBytes == 1 || ci.sizeBytes == 2 || ci.sizeBytes == 4 || ci.sizeBytes == 8 then
        pure { qt with isConst := false }
      else
        throw (s!"{ctxDesc}: >8B aggregate '{nm}' ({ci.sizeBytes} bytes) cannot be stored by " ++
          "value inside optional/expected (pass pointer or <=8B handle)")
    else if sym.enums.contains nm then
      pure { qt with isConst := false }
    else
      throw s!"{ctxDesc}: unknown aggregate type '{nm}'"
  | other =>
    throw s!"{ctxDesc}: unsupported component type {repr other}"

/-- Compute the flattened scalar register components of a builtin value template (`≤ 7` regs). -/
public partial def sroaComponents (sym : SymbolTable) (qt : QualType) :
    Except String (List QualType) := do
  if let .ref inner := qt.ty then
    if isStdTemplateCppTy inner.ty then
      if !inner.isConst then
        throw ("mutable reference 'T &' to SROA value template (optional/expected/span) " ++
          "is unsupported in C++0 (pass by value or 'const T &')")
      return ← sroaComponents sym inner
  match qt.ty with
  | .optional elem =>
    if elem.ty == .void then
      throw "optional<void> is invalid in C++0"
    if elem.ty == .nullptrTy then
      throw "untyped 'std::nullopt' requires an explicit optional<T> target type"
    let valCs ←
      if isStdSroaQualTy elem then sroaComponents sym elem
      else pure [← checkSroaScalarLeaf sym "optional<T>" elem true]
    let all := QualType.plain .bool :: valCs
    if all.length > 7 then
      throw s!"optional<T> flattened width {all.length} exceeds 7-register ABI limit"
    pure all
  | .expected okTy errTy =>
    if errTy.ty == .void then
      throw "expected<T, void> is invalid: error type cannot be void"
    let errCs ←
      if isStdSroaQualTy errTy then
        if stdValHasRaii sym errTy then
          throw "expected<T, E> error type cannot contain a destructor/RAII payload"
        sroaComponents sym errTy
      else pure [← checkSroaScalarLeaf sym "expected<T, E> error type" errTy false]
    let okCs ←
      if okTy.ty == .void then pure []
      else if isStdSroaQualTy okTy then sroaComponents sym okTy
      else pure [← checkSroaScalarLeaf sym "expected<T, E> value type" okTy true]
    let all := QualType.plain .bool :: (okCs ++ errCs)
    if all.length > 7 then
      throw s!"expected<T, E> flattened width {all.length} exceeds 7-register ABI limit"
    pure all
  | .span elem =>
    if elem.ty == .void then
      throw "span<void> is invalid in C++0 (use span<u8> or span<const u8>)"
    if elem.isRef then
      throw "span<T &> is invalid: span cannot hold references"
    if elem.hasAuto then
      throw "span<auto> is invalid"
    if isStdSroaQualTy elem then
      throw "span<...> of SROA value templates is unsupported (use span of C0 struct/scalar)"
    pure [QualType.plain (.ptr elem), QualType.plain CppType.u64]
  | other =>
    throw s!"internal error: sroaComponents called on non-std type {repr other}"

/-- Recursively validate any builtin `optional`/`expected`/`span` occurring inside `qt`. -/
public partial def validateStdTypesInQual (sym : SymbolTable) (qt : QualType) : Except String Unit
    := do
  if isStdSroaQualTy qt then
    let _ ← sroaComponents sym qt
    return
  match qt.ty with
  | .ptr inner | .ref inner | .array inner _ => validateStdTypesInQual sym inner
  | .tuple ts => ts.forM (validateStdTypesInQual sym)
  | _ => pure ()

/-- True iff `src` (`span<U>`) implicitly converts to `tgt` (`span<const U>`). -/
public def isSpanConstQualification (sym : SymbolTable) (srcTy tgtTy : CppType) : Bool :=
  match srcTy, tgtTy with
  | .span sElem, .span tElem =>
    !sElem.isConst && tElem.isConst && canonTypeEq sym sElem.ty tElem.ty
  | _, _ => false

/-! ## Pass 2: `expandSugar` (`TRY`, `TRY_VOID`, Range-`for`, `std::swap`) -/

private structure SugarCtx where
  sym : SymbolTable
  curNs : List String := []
  curUsings : ScopeUsings := {}
  retTy : QualType := QualType.plain .void
  localNames : Std.HashSet String := {}

private abbrev SugarM := StateT Nat (Except String)

private def freshSugarId : SugarM Nat := do
  let n ← get
  set (n + 1)
  pure n

private def unwrapBlockStmts : CppStmt → List CppStmt
  | .block ss => ss
  | s => [s]

private def stabilizeSwapSide (e : CppExpr) :
    SugarM (List CppStmt × CppExpr × CppLVal) := do
  match e with
  | .var nm => pure ([], .var nm, .var nm)
  | .unary .deref ptrE =>
    let k ← freshSugarId
    let pNm := s!"__cpp_swp_p_{k}"
    let bindP := CppStmt.autoDecl (QualType.plain (.ptr (QualType.plain .auto))) pNm ptrE
    pure ([bindP], .unary .deref (.var pNm), .deref (.var pNm))
  | .arrow ptrE fld =>
    let k ← freshSugarId
    let pNm := s!"__cpp_swp_p_{k}"
    let bindP := CppStmt.autoDecl (QualType.plain (.ptr (QualType.plain .auto))) pNm ptrE
    pure ([bindP], .arrow (.var pNm) fld, .arrow (.var pNm) fld)
  | .index arrE idxE =>
    let k ← freshSugarId
    let iNm := s!"__cpp_swp_i_{k}"
    let bindI := CppStmt.autoDecl (QualType.plain .auto) iNm idxE
    match arrE with
    | .var aNm =>
      pure ([bindI], .index (.var aNm) (.var iNm), .index (.var aNm) (.var iNm))
    | _ =>
      let aNm := s!"__cpp_swp_a_{k}"
      let bindA := CppStmt.autoDecl (QualType.plain .auto) aNm arrE
      pure ([bindA, bindI], .index (.var aNm) (.var iNm), .index (.var aNm) (.var iNm))
  | .field (.var base) fld =>
    pure ([], .field (.var base) fld, .dot (.var base) fld)
  | _ =>
    throw "std::swap arguments must be assignable lvalues"

private def resolveStaticConstTableRange? (ctx : SugarCtx) (rangeE : CppExpr) :
    Option (String × Nat) :=
  match rangeE with
  | .var nm =>
    if ctx.localNames.contains nm then none
    else
      match resolveFnStemInScope ctx.sym ctx.curNs ctx.curUsings [nm] false with
      | .ok (some canon) =>
        (ctx.sym.constTables.get? canon).map fun (_, len) => (canon, len)
      | _ => none
  | .qualVar path isG =>
    match resolveFnStemInScope ctx.sym ctx.curNs ctx.curUsings path isG with
    | .ok (some canon) =>
      (ctx.sym.constTables.get? canon).map fun (_, len) => (canon, len)
    | _ => none
  | _ => none

mutual
  private partial def expandSugarStmtList (ctx : SugarCtx) (stmts : List CppStmt) :
      SugarM (List CppStmt × SugarCtx) := do
    let mut cur := ctx
    let mut out : List CppStmt := []
    for s in stmts do
      let (expanded, next) ← expandSugarStmt cur s
      cur := next
      out := out ++ expanded
    pure (out, cur)

  private partial def expandSugarSingleAsBlock (ctx : SugarCtx) (s : CppStmt) :
      SugarM CppStmt := do
    let (ss, _) ← expandSugarStmt ctx s
    match ss with
    | [one] => pure one
    | many => pure (.block many)

  private partial def expandSugarStmt (ctx : SugarCtx) (s : CppStmt) :
      SugarM (List CppStmt × SugarCtx) := do
    match s with
    | .block ss =>
      let (ss', _) ← expandSugarStmtList ctx ss
      pure ([.block ss'], ctx)
    | .decl ty nm init =>
      pure ([.decl ty nm init], { ctx with localNames := ctx.localNames.insert nm })
    | .autoDecl ty nm init =>
      pure ([.autoDecl ty nm init], { ctx with localNames := ctx.localNames.insert nm })
    | .ctorDecl ty nm args =>
      pure ([.ctorDecl ty nm args], { ctx with localNames := ctx.localNames.insert nm })
    | .structBindDecl isC isR vars init =>
      let locs := vars.foldl (fun acc v => if v.isDiscard then acc else acc.insert v.name)
        ctx.localNames
      pure ([.structBindDecl isC isR vars init], { ctx with localNames := locs })
    | .callStmt tgts fn isG args =>
      let locs := tgts.foldl (fun acc t =>
        match t with | .decl _ nm => acc.insert nm | _ => acc) ctx.localNames
      pure ([.callStmt tgts fn isG args], { ctx with localNames := locs })
    | .ifStmt c t e? =>
      let t' ← expandSugarSingleAsBlock ctx t
      let e'? ← e?.mapM (expandSugarSingleAsBlock ctx)
      pure ([.ifStmt c t' e'?], ctx)
    | .whileStmt c b =>
      pure ([.whileStmt c (← expandSugarSingleAsBlock ctx b)], ctx)
    | .doWhileStmt b c =>
      pure ([.doWhileStmt (← expandSugarSingleAsBlock ctx b) c], ctx)
    | .forStmt i? c? st? b =>
      let (i'?, forCtx) ← match i? with
        | some (.block ss) =>
          let (ss', c') ← expandSugarStmtList ctx ss
          pure (some (.block ss'), c')
        | some initS =>
          let (ss', c') ← expandSugarStmt ctx initS
          let one := match ss' with | [x] => x | xs => .block xs
          pure (some one, c')
        | none => pure (none, ctx)
      let st'? ← st?.mapM (expandSugarSingleAsBlock forCtx)
      let b' ← expandSugarSingleAsBlock forCtx b
      pure ([.forStmt i'? c? st'? b'], ctx)
    | .switchStmt scrut arms =>
      let arms' ← arms.mapM fun arm => do
        let (b', _) ← expandSugarStmtList ctx arm.body
        pure { arm with body := b' }
      pure ([.switchStmt scrut arms'], ctx)
    | .labelStmt lbl inner =>
      let (ss, next) ← expandSugarStmt ctx inner
      match ss with
      | [] => pure ([.labelStmt lbl .empty], next)
      | h :: tl => pure (.labelStmt lbl h :: tl, next)
    | .tryStmt declTy varName expr =>
      let (retOk, retErr) ← match ctx.retTy.ty with
        | .expected okT errT => pure (okT, errT)
        | _ =>
          throw ("'TRY' is only valid inside a function returning 'expected<T, E>' " ++
            s!"(enclosing function returns {repr ctx.retTy.ty})")
      let k ← freshSugarId
      let tmp := s!"__cpp_try_{k}"
      let s1 := CppStmt.autoDecl (QualType.plain .auto) tmp
        (.stdCall "__cpp_try_chk" [] [expr])
      let errRet := CppExpr.stdCall "__cpp_try_err" [retOk, retErr] [.var tmp]
      let s2 := CppStmt.ifStmt (.unary .lognot (.methodCall (.var tmp) "is_ok" []))
        (.block [.retStmt [errRet]]) none
      let valE :=
        if declTy.isRef then CppExpr.methodCall (.var tmp) "value_unchecked" []
        else CppExpr.stdCall "__cpp_try_take" [] [.var tmp]
      let s3 :=
        if declTy.hasAuto then CppStmt.autoDecl declTy varName valE
        else CppStmt.decl declTy varName (.expr valE)
      let nextCtx := { ctx with localNames := ctx.localNames.insert varName }
      pure ([s1, s2, s3], nextCtx)
    | .tryVoidStmt expr =>
      let (retOk, retErr) ← match ctx.retTy.ty with
        | .expected okT errT => pure (okT, errT)
        | _ =>
          throw ("'TRY_VOID' is only valid inside a function returning 'expected<T, E>' " ++
            s!"(enclosing function returns {repr ctx.retTy.ty})")
      let k ← freshSugarId
      let tmp := s!"__cpp_tryv_{k}"
      let s1 := CppStmt.autoDecl (QualType.plain .auto) tmp
        (.stdCall "__cpp_try_chk" [] [expr])
      let errRet := CppExpr.stdCall "__cpp_try_err_void" [retOk, retErr] [.var tmp]
      let s2 := CppStmt.ifStmt (.unary .lognot (.methodCall (.var tmp) "is_ok" []))
        (.block [.retStmt [errRet]]) none
      pure ([.block [s1, s2]], ctx)
    | .rangeFor elemTy varName rangeE body =>
      let k ← freshSugarId
      let idxNm := s!"__cpp_idx_{k}"
      let bodyCtx := { ctx with localNames := ctx.localNames.insert varName }
      let bExpanded ← expandSugarSingleAsBlock bodyCtx body
      let bodyStmts := unwrapBlockStmts bExpanded
      if let some (tblCanon, tblLen) := resolveStaticConstTableRange? ctx rangeE then
        let elemAccess := CppExpr.index (.var tblCanon) (.var idxNm)
        let bindElem :=
          if elemTy.hasAuto then CppStmt.autoDecl elemTy varName elemAccess
          else CppStmt.decl elemTy varName (.expr elemAccess)
        let forS := CppStmt.forStmt
          (some (.decl (QualType.plain CppType.u64) idxNm (.expr (.intLit 0 .ull true))))
          (some (.binary .lt (.var idxNm) (.intLit (Int.ofNat tblLen) .ull true)))
          (some (.incDec (.var idxNm) true))
          (.block (bindElem :: bodyStmts))
        pure ([forS], ctx)
      else
        let rngNm := s!"__cpp_rng_{k}"
        let lenNm := s!"__cpp_len_{k}"
        let ptrNm := s!"__cpp_ptr_{k}"
        let sRng := CppStmt.autoDecl (QualType.plain .auto) rngNm
          (.stdCall "__cpp_to_span" [] [rangeE])
        let sLen := CppStmt.decl (QualType.plain CppType.u64) lenNm
          (.expr (.methodCall (.var rngNm) "size" []))
        let sPtr := CppStmt.autoDecl (QualType.plain (.ptr (QualType.plain .auto))) ptrNm
          (.methodCall (.var rngNm) "data" [])
        let elemAccess := CppExpr.index (.var ptrNm) (.var idxNm)
        let bindElem :=
          if elemTy.hasAuto then CppStmt.autoDecl elemTy varName elemAccess
          else CppStmt.decl elemTy varName (.expr elemAccess)
        let forS := CppStmt.forStmt
          (some (.decl (QualType.plain CppType.u64) idxNm (.expr (.intLit 0 .ull true))))
          (some (.binary .lt (.var idxNm) (.var lenNm)))
          (some (.incDec (.var idxNm) true))
          (.block (bindElem :: bodyStmts))
        pure ([.block [sRng, sLen, sPtr, forS]], ctx)
    | .exprStmt (.stdCall "swap" tyArgs args) =>
      if tyArgs.length > 1 then
        throw "std::swap accepts at most 1 template type argument"
      let [a, b] := args
        | throw s!"std::swap expects exactly 2 arguments, got {args.length}"
      let (preA, aExpr, aLV) ← stabilizeSwapSide a
      let (preB, bExpr, bLV) ← stabilizeSwapSide b
      let k ← freshSugarId
      let tmp := s!"__cpp_swp_t_{k}"
      let chkA := CppExpr.stdCall "__cpp_swap_lhs" tyArgs [aExpr, bExpr]
      let bindTmp := CppStmt.autoDecl (QualType.plain .auto) tmp chkA
      let assignA := CppStmt.assign aLV none bExpr
      let assignB := CppStmt.assign bLV none (.var tmp)
      pure ([.block (preA ++ preB ++ [bindTmp, assignA, assignB])], ctx)
    | other => pure ([other], ctx)
end

private def paramNameSet (ps : List ParamDecl) : Std.HashSet String :=
  ps.foldl (fun acc p => match p.name with | some nm => acc.insert nm | none => acc) {}

private def expandSugarDecl (sym : SymbolTable) (d : CppDecl) : SugarM CppDecl := do
  match d with
  | .fnDecl fd =>
    match fd.body with
    | none => pure d
    | some body =>
      let curNs := sym.fnEnclosingNs.getD fd.name []
      let curUsings := sym.fnScopeUsings.getD fd.name (sym.activeUsings curNs)
      let ctx : SugarCtx := {
        sym, curNs, curUsings, retTy := fd.retTy, localNames := paramNameSet fd.params
      }
      let (body', _) ← expandSugarStmtList ctx body
      pure (.fnDecl { fd with body := some body' })
  | .operatorDecl od =>
    match od.body with
    | none => pure d
    | some body =>
      let ctx : SugarCtx := { sym, retTy := od.retTy, localNames := paramNameSet od.params }
      let (body', _) ← expandSugarStmtList ctx body
      pure (.operatorDecl { od with body := some body' })
  | .classDecl cd =>
    if cd.isForwardDecl then return d
    let ci? := sym.classes.get? cd.name
    let curNs := ci?.map (·.nsPath) |>.getD []
    let mut clsUsings := sym.activeUsings curNs
    if let some ci := ci? then
      for (k, v) in ci.typeAliases.toList do
        clsUsings := { clsUsings with typeAliases := clsUsings.typeAliases.insert k v }
    let methods' ← cd.methods.mapM fun md => do
      match md.body with
      | none => pure md
      | some body =>
        let rty ← MonadExcept.ofExcept (resolveTypeInScope sym curNs clsUsings md.retTy)
        let ctx : SugarCtx := {
          sym, curNs, curUsings := clsUsings, retTy := rty
          localNames := paramNameSet md.params
        }
        let (body', _) ← expandSugarStmtList ctx body
        pure { md with body := some body' }
    let ops' ← cd.operators.mapM fun od => do
      match od.body with
      | none => pure od
      | some body =>
        let rty ← MonadExcept.ofExcept (resolveTypeInScope sym curNs clsUsings od.retTy)
        let ctx : SugarCtx := {
          sym, curNs, curUsings := clsUsings, retTy := rty
          localNames := paramNameSet od.params
        }
        let (body', _) ← expandSugarStmtList ctx body
        pure { od with body := some body' }
    pure (.classDecl { cd with methods := methods', operators := ops' })
  | other => pure other

/-- Pass 2 entry point: expand `TRY`/`TRY_VOID`, range-based `for`, and `std::swap` statements
prior to Pass 3 (`checkAndResolveBodies`) and Pass 4 (`insertRaiiDtors`). -/
public def expandSugar (sym : SymbolTable) (unit : CppUnit) : Except String CppUnit := do
  let (decls', _) ← (unit.decls.mapM (expandSugarDecl sym)).run 0
  pure { decls := decls' }

/-! ## Pass 5: `lowerStdTypes` — SROA Lowering, Lazy Helpers & Multi-Return Hoisting -/

private structure WrapperSpec where
  structName : String
  origTy : QualType
  fieldNames : List String
  fieldTys : List QualType

private structure LowerStdState where
  sym : SymbolTable
  nextId : Nat := 0
  curRetTy? : Option QualType := none
  sroaVars : Std.HashMap String (QualType × List String) := {}
  localTypes : Std.HashMap String QualType := {}
  structFieldStd : Std.HashMap String (Std.HashMap String WrapperSpec) := {}
  wrappers : Std.HashMap String ClassDecl := {}
  wrapperOrder : List String := []
  helpers : Std.HashMap String FnDecl := {}
  helperOrder : List String := []
  preStmts : List CppStmt := []

private abbrev LowerStdM := StateT LowerStdState (Except String)

private def freshStdTmp (pfx : String := "__cpp_t") : LowerStdM String := do
  let st ← get
  modify fun s => { s with nextId := s.nextId + 1 }
  pure s!"{pfx}_{st.nextId}"

private def emitPreStmt (s : CppStmt) : LowerStdM Unit :=
  modify fun st => { st with preStmts := st.preStmts ++ [s] }

private def runIsolatedPre {α : Type} (act : LowerStdM α) : LowerStdM (List CppStmt × α) := do
  let savedPre := (← get).preStmts
  modify fun st => { st with preStmts := [] }
  let res ← act
  let myPre := (← get).preStmts
  modify fun st => { st with preStmts := savedPre }
  pure (myPre, res)

private def registerHelperFn (fd : FnDecl) : LowerStdM Unit := do
  let st ← get
  if !st.helpers.contains fd.name then
    let fi : FnInfo := {
      mangledName := fd.name, stem := fd.name, rawName := fd.name
      retTy := fd.retTy, params := fd.params
      isStatic := true, isInline := true, hasDef := true
    }
    modify fun s => {
      s with
      helpers := s.helpers.insert fd.name fd
      helperOrder := s.helperOrder ++ [fd.name]
      sym := { s.sym with fnByMangled := s.sym.fnByMangled.insert fd.name fi }
    }

/-- Synthesize deterministic zero expressions for each scalar component of `qt` (hoisting a
`= {0}` local declaration when a component is a `≤ 8B` register struct). -/
private def emitZeroCompsFor (qt : QualType) : LowerStdM (List CppExpr) := do
  let sym := (← get).sym
  let leafTys ←
    if isStdSroaQualTy qt then MonadExcept.ofExcept (sroaComponents sym qt)
    else pure [← MonadExcept.ofExcept (checkSroaScalarLeaf sym "zero-init" qt true)]
  leafTys.mapM fun lt => do
    match lt.ty with
    | .bool => pure (.boolLit false)
    | .int false 64 => pure (.intLit 0 .ull true)
    | .int true 64 => pure (.intLit 0 .ll true)
    | .int false _ => pure (.intLit 0 .u true)
    | .int true _ => pure (.intLit 0 .none true)
    | .ptr _ => pure (.cast lt .nullptr)
    | .enumTag _ _ => pure (.cast lt (.intLit 0 .none true))
    | .structTag [nm] _ | .unionTag [nm] _ | .named [nm] _ =>
      if sym.enums.contains nm then
        pure (.cast lt (.intLit 0 .none true))
      else
        let zNm ← freshStdTmp "__cpp_z"
        emitPreStmt (.decl { lt with isConst := false } zNm .zeroInit)
        pure (.var zNm)
    | _ => pure (.intLit 0 .none true)

/-- Injective type tag for std helpers/wrappers preserving inner `const` on `.span` & arrays. -/
private partial def mangleStdType (qt : QualType) : String :=
  match qt.ty with
  | .ptr e =>
    let c := if e.isConst then "cp" else "p"
    s!"{c}_{mangleStdType e}"
  | .ref e =>
    let c := if e.isConst then "cr" else "r"
    s!"{c}_{mangleStdType e}"
  | .rvalRef e =>
    let c := if e.isConst then "crr" else "rr"
    s!"{c}_{mangleStdType e}"
  | .span e =>
    let c := if e.isConst then "c_" else ""
    s!"sp_{c}{mangleStdType e}"
  | .optional e =>
    let c := if e.isConst then "c_" else ""
    s!"opt_{c}{mangleStdType e}"
  | .expected ok err =>
    let co := if ok.isConst then "c_" else ""
    let ce := if err.isConst then "c_" else ""
    s!"exp_{co}{mangleStdType ok}_{ce}{mangleStdType err}"
  | .array e len? =>
    let c := if e.isConst then "c_" else ""
    s!"arr_{len?.getD 0}_{c}{mangleStdType e}"
  | .uniquePtr e =>
    let c := if e.isConst then "c_" else ""
    s!"uptr_{c}{mangleStdType e}"
  | .boringArray e =>
    let c := if e.isConst then "c_" else ""
    s!"barr_{c}{mangleStdType e}"
  | .inplaceVector e cap =>
    let c := if e.isConst then "c_" else ""
    s!"ivec_{cap}_{c}{mangleStdType e}"
  | .tuple ts =>
    let tags := ts.map fun t => (if t.isConst then "c_" else "") ++ mangleStdType t
    s!"tup{ts.length}_{String.intercalate "_" tags}"
  | .fnPtr ret ps =>
    let rTag := (if ret.isConst then "c_" else "") ++ mangleStdType ret
    let psTags := ps.map fun p => (if p.isConst then "c_" else "") ++ mangleStdType p
    let psPart := if psTags.isEmpty then "" else "_" ++ String.intercalate "_" psTags
    s!"fp{ps.length}_{rTag}{psPart}"
  | _ => mangleTypeInj qt

private def retQualTypeOfComps : List QualType → QualType
  | [] => QualType.plain .void
  | [t] => t
  | ts => QualType.plain (.tuple ts)

/-- Ensure a lazy `static inline` checked accessor for `optional<T>::value()` or
`expected<T, E>::value()` exists and return its name. -/
private def ensureCheckedValHelper (pfx : String) (valTy : QualType) : LowerStdM String := do
  let sym := (← get).sym
  let valComps ←
    if isStdSroaQualTy valTy then MonadExcept.ofExcept (sroaComponents sym valTy)
    else pure [{ valTy with isConst := false }]
  let fnName := s!"{pfx}_{mangleStdType valTy}"
  let mut params : List ParamDecl := [{ ty := QualType.plain .bool, name := some "h" }]
  let mut retExprs : List CppExpr := []
  for i in [:valComps.length] do
    let vNm := s!"v_{i}"
    params := params ++ [{ ty := valComps[i]!, name := some vNm }]
    retExprs := retExprs ++ [.var vNm]
  let fd : FnDecl := {
    name := fnName, isStatic := true, isInline := true
    retTy := retQualTypeOfComps valComps
    params
    body := some [.checkStmt (.var "h") 0, .retStmt retExprs]
  }
  registerHelperFn fd
  pure fnName

private def ensureExpErrHelper (errTy : QualType) : LowerStdM String := do
  let sym := (← get).sym
  let errComps ←
    if isStdSroaQualTy errTy then MonadExcept.ofExcept (sroaComponents sym errTy)
    else pure [{ errTy with isConst := false }]
  let fnName := s!"cpp0_exp_err_{mangleStdType errTy}"
  let mut params : List ParamDecl := [{ ty := QualType.plain .bool, name := some "ok" }]
  let mut retExprs : List CppExpr := []
  for i in [:errComps.length] do
    let eNm := s!"e_{i}"
    params := params ++ [{ ty := errComps[i]!, name := some eNm }]
    retExprs := retExprs ++ [.var eNm]
  let fd : FnDecl := {
    name := fnName, isStatic := true, isInline := true
    retTy := retQualTypeOfComps errComps
    params
    body := some [.checkStmt (.unary .lognot (.var "ok")) 0, .retStmt retExprs]
  }
  registerHelperFn fd
  pure fnName

private def ensureStdCopyHelper (copyTy : QualType) : LowerStdM String := do
  let plainTy := { copyTy.stripRef with isConst := false }
  let fnName := s!"cpp0_std_copy_{mangleStdType plainTy}"
  if (← get).helpers.contains fnName then
    return fnName
  let sym := (← get).sym
  let compTys ← MonadExcept.ofExcept (sroaComponents sym plainTy)
  let fd ← MonadExcept.ofExcept (buildStdCopyHelperDecl sym fnName plainTy compTys)
  registerHelperFn fd
  pure fnName

private def ensureSpanAtHelper (elemTy : QualType) : LowerStdM String := do
  let cTag := if elemTy.isConst then "c_" else ""
  let fnName := s!"cpp0_span_at_{cTag}{mangleStdType elemTy}"
  let ptrTy := QualType.plain (.ptr elemTy)
  let u64Ty := QualType.plain CppType.u64
  let fd : FnDecl := {
    name := fnName, isStatic := true, isInline := true
    retTy := ptrTy
    params := [
      { ty := ptrTy, name := some "data" },
      { ty := u64Ty, name := some "len" },
      { ty := u64Ty, name := some "idx" }
    ]
    body := some [
      .checkStmt (.binary .lt (.var "idx") (.var "len")) 0,
      .retStmt [.unary .addrOf (.index (.var "data") (.var "idx"))]
    ]
  }
  registerHelperFn fd
  pure fnName

private def ensureSpanSubHelper (elemTy : QualType) (twoArg : Bool) : LowerStdM String := do
  let arTag := if twoArg then "2" else "1"
  let cTag := if elemTy.isConst then "c_" else ""
  let fnName := s!"cpp0_span_sub{arTag}_{cTag}{mangleStdType elemTy}"
  let ptrTy := QualType.plain (.ptr elemTy)
  let u64Ty := QualType.plain CppType.u64
  let retTy := QualType.plain (.tuple [ptrTy, u64Ty])
  let fd : FnDecl :=
    if twoArg then
      {
        name := fnName, isStatic := true, isInline := true, retTy
        params := [
          { ty := ptrTy, name := some "data" },
          { ty := u64Ty, name := some "len" },
          { ty := u64Ty, name := some "off" },
          { ty := u64Ty, name := some "cnt" }
        ]
        body := some [
          .checkStmt (.binary .logand (.binary .le (.var "off") (.var "len"))
            (.binary .le (.var "cnt") (.binary .sub (.var "len") (.var "off")))) 0,
          .retStmt [.binary .add (.var "data") (.var "off"), .var "cnt"]
        ]
      }
    else
      {
        name := fnName, isStatic := true, isInline := true, retTy
        params := [
          { ty := ptrTy, name := some "data" },
          { ty := u64Ty, name := some "len" },
          { ty := u64Ty, name := some "off" }
        ]
        body := some [
          .checkStmt (.binary .le (.var "off") (.var "len")) 0,
          .retStmt [.binary .add (.var "data") (.var "off"),
            .binary .sub (.var "len") (.var "off")]
        ]
      }
  registerHelperFn fd
  pure fnName

private def ensureMinMaxHelper (isMax : Bool) (valTy : QualType) (cmpBody : CppExpr) :
    LowerStdM String := do
  let tag := if isMax then "max" else "min"
  MonadExcept.ofExcept (checkCopyableStdValueTy (← get).sym s!"std::{tag}" valTy)
  let plainTy := { valTy with isConst := false }
  let fnName := s!"cpp0_std_{tag}_{mangleStdType plainTy}"
  let chosen := CppExpr.ternary cmpBody (.var "b") (.var "a")
  let fd : FnDecl := {
    name := fnName, isStatic := true, isInline := true
    retTy := plainTy
    params := [{ ty := plainTy, name := some "a" }, { ty := plainTy, name := some "b" }]
    body := some [.retStmt [chosen]]
  }
  registerHelperFn fd
  pure fnName

private def ensureClampHelper (valTy : QualType) (ltVLo ltHiV : CppExpr) :
    LowerStdM String := do
  MonadExcept.ofExcept (checkCopyableStdValueTy (← get).sym "std::clamp" valTy)
  let plainTy := { valTy with isConst := false }
  let fnName := s!"cpp0_std_clamp_{mangleStdType plainTy}"
  let bodyE := CppExpr.ternary ltVLo (.var "lo") (.ternary ltHiV (.var "hi") (.var "v"))
  let fd : FnDecl := {
    name := fnName, isStatic := true, isInline := true
    retTy := plainTy
    params := [
      { ty := plainTy, name := some "v" },
      { ty := plainTy, name := some "lo" },
      { ty := plainTy, name := some "hi" }
    ]
    body := some [.retStmt [bodyE]]
  }
  registerHelperFn fd
  pure fnName

private def ensureFindHelper (baseElemTy targetParamTy : QualType) (eqBody : CppExpr) :
    LowerStdM String := do
  MonadExcept.ofExcept (checkCopyableStdValueTy (← get).sym "std::find" targetParamTy)
  let fnName := s!"cpp0_std_find_{mangleStdType baseElemTy}_{mangleStdType targetParamTy}"
  let constPtrTy := QualType.plain (.ptr { baseElemTy with isConst := true })
  let u64Ty := QualType.plain CppType.u64
  let retTy := QualType.plain (.tuple [QualType.plain .bool, u64Ty])
  let loop := CppStmt.forStmt
    (some (.decl u64Ty "__i" (.expr (.intLit 0 .ull true))))
    (some (.binary .lt (.var "__i") (.var "__len")))
    (some (.incDec (.var "__i") true))
    (.block [
      .ifStmt eqBody (.block [.retStmt [.boolLit true, .var "__i"]]) none
    ])
  let fd : FnDecl := {
    name := fnName, isStatic := true, isInline := true
    retTy
    params := [
      { ty := constPtrTy, name := some "__d" },
      { ty := u64Ty, name := some "__len" },
      { ty := targetParamTy, name := some "__t" }
    ]
    body := some [loop, .retStmt [.boolLit false, .intLit 0 .ull true]]
  }
  registerHelperFn fd
  pure fnName

/-- Synthesize a wrapper C0 struct for a `struct`/`class` data member of std template type. -/
private def ensureWrapperStruct (qt : QualType) : LowerStdM WrapperSpec := do
  let st ← get
  let _ ← MonadExcept.ofExcept (sroaComponents st.sym qt)
  if stdValHasRaii st.sym qt then
    throw "struct/class field with RAII payload inside optional/expected is unsupported in C++0"
  match qt.ty with
  | .optional elem =>
    if isStdSroaQualTy elem then
      throw "nested value templates inside struct fields are unsupported (store flat fields)"
    let sName := s!"cpp0_s_opt_{mangleStdType elem}"
    let fNames := ["has_val", "val"]
    let fTys := [QualType.plain CppType.u8, { elem with isConst := false }]
    if !st.wrappers.contains sName then
      let flds : List CppFieldDecl := [
        { name := some "has_val", ty := QualType.plain CppType.u8 },
        { name := some "val", ty := { elem with isConst := false } }
      ]
      let cd : ClassDecl := { name := sName, isClass := false, fields := flds }
      let ci : ClassInfo := {
        canonName := sName, rawName := sName, kind := .memOnly
        fields := [
          { name := "has_val", ty := QualType.plain CppType.u8 },
          { name := "val", ty := { elem with isConst := false } }
        ]
      }
      modify fun s => {
        s with
        wrappers := s.wrappers.insert sName cd
        wrapperOrder := s.wrapperOrder ++ [sName]
        sym := { s.sym with classes := s.sym.classes.insert sName ci }
      }
    pure { structName := sName, origTy := qt, fieldNames := fNames, fieldTys := fTys }
  | .expected okTy errTy =>
    if isStdSroaQualTy okTy || isStdSroaQualTy errTy then
      throw "nested value templates inside struct fields are unsupported"
    let sName := s!"cpp0_s_exp_{mangleStdType okTy}_{mangleStdType errTy}"
    let (fNames, fTys, flds, fInfos) :=
      if okTy.ty == .void then
        let u8t := QualType.plain CppType.u8
        let et := { errTy with isConst := false }
        (["ok", "err"], [u8t, et],
         [{ name := some "ok", ty := u8t : CppFieldDecl }, { name := some "err", ty := et }],
         [{ name := "ok", ty := u8t : FieldInfo }, { name := "err", ty := et }])
      else
        let u8t := QualType.plain CppType.u8
        let vt := { okTy with isConst := false }
        let et := { errTy with isConst := false }
        (["ok", "val", "err"], [u8t, vt, et],
         [{ name := some "ok", ty := u8t : CppFieldDecl },
          { name := some "val", ty := vt }, { name := some "err", ty := et }],
         [{ name := "ok", ty := u8t : FieldInfo },
          { name := "val", ty := vt }, { name := "err", ty := et }])
    if !st.wrappers.contains sName then
      let cd : ClassDecl := { name := sName, isClass := false, fields := flds }
      let ci : ClassInfo := {
        canonName := sName, rawName := sName, kind := .memOnly, fields := fInfos
      }
      modify fun s => {
        s with
        wrappers := s.wrappers.insert sName cd
        wrapperOrder := s.wrapperOrder ++ [sName]
        sym := { s.sym with classes := s.sym.classes.insert sName ci }
      }
    pure { structName := sName, origTy := qt, fieldNames := fNames, fieldTys := fTys }
  | .span elem =>
    let cTag := if elem.isConst then "c_" else ""
    let sName := s!"cpp0_s_sp_{cTag}{mangleStdType elem}"
    let ptrTy := QualType.plain (.ptr elem)
    let u64Ty := QualType.plain CppType.u64
    let fNames := ["data", "len"]
    let fTys := [ptrTy, u64Ty]
    if !st.wrappers.contains sName then
      let cd : ClassDecl := {
        name := sName, isClass := false
        fields := [{ name := some "data", ty := ptrTy }, { name := some "len", ty := u64Ty }]
      }
      let ci : ClassInfo := {
        canonName := sName, rawName := sName, kind := .memOnly
        fields := [{ name := "data", ty := ptrTy }, { name := "len", ty := u64Ty }]
      }
      modify fun s => {
        s with
        wrappers := s.wrappers.insert sName cd
        wrapperOrder := s.wrapperOrder ++ [sName]
        sym := { s.sym with classes := s.sym.classes.insert sName ci }
      }
    pure { structName := sName, origTy := qt, fieldNames := fNames, fieldTys := fTys }
  | _ => throw s!"internal error: ensureWrapperStruct on {repr qt}"

private def lookupWrapperField? (st : LowerStdState) (aggTy : QualType) (fld : String) :
    Option WrapperSpec :=
  match aggTy.stripRef.ty with
  | .structTag [nm] _ | .named [nm] _ =>
    (st.structFieldStd.get? nm).bind (·.get? fld)
  | .ptr inner =>
    match inner.ty with
    | .structTag [nm] _ | .named [nm] _ =>
      (st.structFieldStd.get? nm).bind (·.get? fld)
    | _ => none
  | _ => none

private def lookupClassFieldTy? (sym : SymbolTable) (aggTy : QualType) (fld : String) :
    Option QualType :=
  match aggTy.stripRef.ty with
  | .structTag [nm] _ | .unionTag [nm] _ | .named [nm] _ =>
    ((sym.classes.get? nm).bind fun ci => ci.fields.find? (·.name == fld)).map (·.ty)
  | _ => none

private def isStdArithCppTy : CppType → Bool
  | .bool | .int _ _ | .f64 => true
  | _ => false

private def combineTernaryScalarTypes (sym : SymbolTable)
    (t1? t2? : Option QualType) : Option QualType :=
  match t1?, t2? with
  | some q1, some q2 =>
    let a := q1.stripRef
    let b := q2.stripRef
    let t1 := unwrapUnscopedEnum sym a.ty
    let t2 := unwrapUnscopedEnum sym b.ty
    if isStdArithCppTy t1 && isStdArithCppTy t2 then
      (usualArithCpp t1 t2).toOption.map QualType.plain
    else match t1, t2 with
      | .ptr p1, .ptr p2 =>
        let mc := p1.isConst || p2.isConst
        if p1.ty == .void || p2.ty == .void then
          some (QualType.plain (.ptr { ty := .void, isConst := mc }))
        else if canonTypeEq sym p1.ty p2.ty then
          some (QualType.plain (.ptr { ty := p1.ty, isConst := mc }))
        else
          match canonTagName? sym p1.ty, canonTagName? sym p2.ty with
          | some c1, some c2 =>
            match commonAncestor? sym c1 c2 with
            | some anc =>
              some (QualType.plain (.ptr { ty := .structTag [anc] false, isConst := mc }))
            | none => some a
          | _, _ => some a
      | .ptr _, .nullptrTy => some a
      | .nullptrTy, .ptr _ => some b
      | _, _ => some a
  | some q1, none => some q1.stripRef
  | none, some q2 => some q2.stripRef
  | none, none => none

private partial def inferScalarExprType? (st : LowerStdState) (e : CppExpr) : Option QualType :=
  let binArith (lhs rhs : CppExpr) : Option QualType := do
    let l ← inferScalarExprType? st lhs
    let r ← inferScalarExprType? st rhs
    let lt := unwrapUnscopedEnum st.sym l.stripRef.ty
    let rt := unwrapUnscopedEnum st.sym r.stripRef.ty
    if isStdArithCppTy lt && isStdArithCppTy rt then
      (usualArithCpp lt rt).toOption.map QualType.plain
    else none
  match e with
  | .intLit v suf isDec => some (QualType.plain (cppTypeOfC0Int (intLitType v suf isDec)))
  | .floatLit _ => some (QualType.plain .f64)
  | .boolLit _ => some (QualType.plain .bool)
  | .nullptr => some (QualType.plain .nullptrTy)
  | .var nm =>
    match st.localTypes.get? nm with
    | some qt => some qt
    | none =>
      match st.sym.constTables.get? nm with
      | some (elemTy, len) =>
        some (QualType.mkConst (.array { elemTy with isConst := true } (some len)))
      | none => none
  | .cast ty _ | .staticCast ty _ | .reinterpretCast ty _ => some { ty with isConst := false }
  | .sizeofTy _ | .sizeofExpr _ | .alignofTy _ | .offsetof _ _ =>
    some (QualType.plain CppType.u64)
  | .unary op sub =>
    match op with
    | .lognot => some (QualType.plain .bool)
    | .deref =>
      (inferScalarExprType? st sub).bind fun qt =>
        match qt.stripRef.ty with | .ptr inner => some inner | _ => none
    | .addrOf =>
      (inferScalarExprType? st sub).map fun qt => QualType.plain (.ptr qt.stripRef)
    | .neg | .pos | .bitnot =>
      (inferScalarExprType? st sub).map fun qt =>
        let t := unwrapUnscopedEnum st.sym qt.stripRef.ty
        if t == .f64 then QualType.plain .f64 else QualType.plain (intPromoteExact t)
  | .binary op lhs rhs =>
    match op with
    | .eq | .ne | .lt | .le | .gt | .ge | .logand | .logor => some (QualType.plain .bool)
    | .shl | .shr =>
      (inferScalarExprType? st lhs).map fun l =>
        QualType.plain (intPromoteExact (unwrapUnscopedEnum st.sym l.stripRef.ty))
    | .add =>
      match inferScalarExprType? st lhs, inferScalarExprType? st rhs with
      | some l, _ =>
        if l.stripRef.ty matches .ptr _ then some l.stripRef else binArith lhs rhs
      | _, some r =>
        if r.stripRef.ty matches .ptr _ then some r.stripRef else none
      | _, _ => none
    | .sub =>
      match inferScalarExprType? st lhs, inferScalarExprType? st rhs with
      | some l, some r =>
        if (l.stripRef.ty matches .ptr _) && (r.stripRef.ty matches .ptr _) then
          some (QualType.plain CppType.i64)
        else if l.stripRef.ty matches .ptr _ then some l.stripRef
        else binArith lhs rhs
      | some l, none =>
        if l.stripRef.ty matches .ptr _ then some l.stripRef else none
      | _, _ => none
    | _ => binArith lhs rhs
  | .ternary _ t f =>
    combineTernaryScalarTypes st.sym (inferScalarExprType? st t) (inferScalarExprType? st f)
  | .field sub fld =>
    (inferScalarExprType? st sub).bind fun qt => lookupClassFieldTy? st.sym qt fld
  | .arrow sub fld =>
    (inferScalarExprType? st sub).bind fun qt =>
      match qt.stripRef.ty with
      | .ptr inner => lookupClassFieldTy? st.sym inner fld
      | _ => none
  | .index arr _ =>
    (inferScalarExprType? st arr).bind fun qt =>
      match qt.stripRef.ty with
      | .ptr elem | .array elem _ => some elem
      | _ => none
  | .call [fn] _ _ =>
    (st.sym.fnByMangled.get? fn).map (·.retTy)
      <|> c0BuiltinRetTy? fn
      <|> (match fn with
        | "c0_f64_abs" | "c0_f64_sqrt" | "c0_f64_fma"
        | "c0_f64_min" | "c0_f64_max" => some (QualType.plain .f64)
        | _ =>
          if fn == fnNullSentinelName || fn.startsWith fnRefSentinelPfx then
            some (QualType.plain CppType.u32)
          else none)
  | .stdCall fn tyArgs _ =>
    match fn, tyArgs with
    | "__cpp_sroa_flag", _ | "__cpp_span_empty", _
    | "__cpp_opt_eq", _ | "__cpp_exp_eq", _ => some (QualType.plain .bool)
    | "__cpp_span_size", _ => some (QualType.plain CppType.u64)
    | "__cpp_span_data", [elem] => some (QualType.plain (.ptr elem))
    | "__cpp_span_idx", [elem] | "__cpp_span_at", [elem] => some elem
    | "__cpp_opt_val", [elem] | "__cpp_opt_unchk", [elem] | "__cpp_opt_valor", [elem]
    | "__cpp_opt_take", [elem] | "__cpp_opt_take_chk", [elem] =>
      some { elem with isConst := false }
    | "__cpp_exp_val", [okTy, _] | "__cpp_exp_unchk", [okTy, _]
    | "__cpp_exp_valor", [okTy, _] | "__cpp_exp_take", [okTy, _]
    | "__cpp_exp_take_chk", [okTy, _] => some { okTy with isConst := false }
    | "__cpp_exp_err", [_, errTy] | "__cpp_exp_err_unchk", [_, errTy] =>
      some { errTy with isConst := false }
    | "__cpp_min", [valTy] | "__cpp_max", [valTy] | "__cpp_clamp", [valTy] =>
      some { valTy with isConst := false }
    | _, _ => none
  | _ => none

private partial def inferLValType? (st : LowerStdState) : CppLVal → Option QualType
  | .var nm => st.localTypes.get? nm
  | .deref p =>
    (inferScalarExprType? st p).bind fun qt =>
      match qt.stripRef.ty with | .ptr inner => some inner | _ => none
  | .arrow p fld =>
    (inferScalarExprType? st p).bind fun qt =>
      match qt.stripRef.ty with
      | .ptr inner => lookupClassFieldTy? st.sym inner fld
      | _ => none
  | .index arr _ =>
    (inferScalarExprType? st arr).bind fun qt =>
      match qt.stripRef.ty with | .ptr elem | .array elem _ => some elem | _ => none
  | .dot base fld =>
    (inferLValType? st base).bind fun qt => lookupClassFieldTy? st.sym qt fld
  | .exprDot base fld =>
    (inferScalarExprType? st base).bind fun qt => lookupClassFieldTy? st.sym qt fld

private partial def inferBaseAggType? (st : LowerStdState) (e : CppExpr) : Option QualType :=
  inferScalarExprType? st e

/-- Check whether `e` produces an SROA value tuple in Pass 5. -/
private partial def exprHasSroaResult (st : LowerStdState) : CppExpr → Bool
  | .var nm => st.sroaVars.contains nm
  | .optSome _ _ | .optNone _ | .expOk _ _ _ | .expErr _ _ _ | .spanMake _ _ _ => true
  | .stdCall "__cpp_span_sub" _ _ | .stdCall "__cpp_find" _ _
  | .stdCall "__cpp_std_copy" _ _ => true
  | .stdCall "__cpp_opt_val" [elemTy] _ | .stdCall "__cpp_opt_unchk" [elemTy] _
  | .stdCall "__cpp_opt_take" [elemTy] _ | .stdCall "__cpp_opt_take_chk" [elemTy] _
  | .stdCall "__cpp_opt_valor" [elemTy] _ =>
    isStdSroaQualTy elemTy
  | .stdCall "__cpp_exp_val" [okTy, _] _ | .stdCall "__cpp_exp_unchk" [okTy, _] _
  | .stdCall "__cpp_exp_take" [okTy, _] _ | .stdCall "__cpp_exp_take_chk" [okTy, _] _
  | .stdCall "__cpp_exp_valor" [okTy, _] _ =>
    isStdSroaQualTy okTy
  | .stdCall "__cpp_exp_err" [_, errTy] _ | .stdCall "__cpp_exp_err_unchk" [_, errTy] _ =>
    isStdSroaQualTy errTy
  | .call [fn] _ _ =>
    match st.sym.fnByMangled.get? fn with
    | some fi => isStdSroaQualTy fi.retTy
    | none => false
  | .ternary _ t e => exprHasSroaResult st t || exprHasSroaResult st e
  | .field base fld | .arrow base fld =>
    match inferBaseAggType? st base with
    | some bty => (lookupWrapperField? st bty fld).isSome
    | none => false
  | _ => false

/-! ### Expression & Statement SROA Lowering -/

private def hasVarChainRoot : CppExpr → Bool
  | .var _ => true
  | .field b _ => hasVarChainRoot b
  | _ => false

private def isMemChainRoot : CppExpr → Bool
  | .unary .deref _ | .arrow _ _ | .index _ _ => true
  | .field b _ => isMemChainRoot b
  | _ => false

private def hoistStdAggBaseOnce (bty : QualType) (baseE : CppExpr) : LowerStdM CppExpr := do
  let baseVal := { bty.stripRef with isConst := false }
  if hasVarChainRoot baseE then pure baseE
  else if isMemChainRoot baseE then
    let pTmp ← freshStdTmp "__cpp_bp"
    let ptrTy := QualType.plain (.ptr baseVal)
    emitPreStmt (.decl ptrTy pTmp (.expr (.unary .addrOf baseE)))
    pure (.unary .deref (.var pTmp))
  else
    let bTmp ← freshStdTmp "__cpp_b"
    emitPreStmt (.decl baseVal bTmp (.expr baseE))
    pure (.var bTmp)

private def hoistStdPtrOnce (pty : QualType) (ptrE : CppExpr) : LowerStdM CppExpr := do
  if ptrE matches .var _ then pure ptrE
  else
    let pTmp ← freshStdTmp "__cpp_p"
    emitPreStmt (.decl { pty.stripRef with isConst := false } pTmp (.expr ptrE))
    pure (.var pTmp)

private def lowerValueOrEager (resTy : QualType) (flagE valE defE : CppExpr)
    (lowerSub : CppExpr → LowerStdM CppExpr) : LowerStdM CppExpr := do
  let plainT := { resTy with isConst := false }
  let d' ← lowerSub defE
  let dCast := CppExpr.cast plainT d'
  let defArg ← match d' with
    | .intLit _ _ _ | .boolLit _ | .floatLit _ | .nullptr | .var _ => pure dCast
    | _ =>
      let dt ← freshStdTmp "__cpp_def"
      emitPreStmt (.decl plainT dt (.expr dCast))
      pure (.var dt)
  pure (.ternary flagE valE defArg)

private def sroaFieldVarNames (baseName : String) (n : Nat) : List String :=
  (List.range n).map fun i => s!"{baseName}__f{i}"

private partial def isUntypedSroaExpr : CppExpr → Bool
  | .optNone none | .optSome none _ | .spanMake none _ _ => true
  | .expOk none _ _ | .expOk _ none _ => true
  | .expErr none _ _ | .expErr _ none _ => true
  | .ternary _ t e => isUntypedSroaExpr t && isUntypedSroaExpr e
  | _ => false

mutual
  private partial def flattenCallArgs (args : List CppExpr) : LowerStdM (List CppExpr) := do
    let mut out : List CppExpr := []
    for a in args do
      let st ← get
      if exprHasSroaResult st a then
        let (_, comps) ← lowerSroaExpr a
        out := out ++ comps
      else
        out := out ++ [← lowerScalarExpr a]
    pure out

  private partial def lowerValOrSroa (ty : QualType) (e : CppExpr) :
      LowerStdM (List CppExpr) := do
    if isStdSroaQualTy ty then
      let (_, cs) ← lowerSroaExpr e (some ty)
      pure cs
    else
      let v ← lowerScalarExprWith (some ty) e
      pure [.cast { ty with isConst := false } v]

  private partial def lowerSroaValueOr (resTy : QualType) (flagE : CppExpr)
      (valCs : List CppExpr) (defE : CppExpr) : LowerStdM (QualType × List CppExpr) := do
    let plainRes := { resTy.stripRef with isConst := false }
    let compTys ← MonadExcept.ofExcept (sroaComponents (← get).sym plainRes)
    let fVar ← match flagE with
      | .var nm => pure nm
      | _ =>
        let t ← freshStdTmp "__cpp_vof"
        emitPreStmt (.decl (QualType.plain .bool) t (.expr flagE))
        pure t
    let mut valVars : List CppExpr := []
    for (ct, vc) in compTys.zip valCs do
      match vc with
      | .var _ | .boolLit _ | .intLit _ _ _ | .nullptr =>
        valVars := valVars ++ [vc]
      | _ =>
        let vt ← freshStdTmp "__cpp_vov"
        emitPreStmt (.decl { ct with isConst := false } vt (.expr vc))
        valVars := valVars ++ [.var vt]
    let (_, defCs) ← lowerSroaExpr defE (some plainRes)
    let mut resVars : List String := []
    for ct in compTys do
      let rt ← freshStdTmp "__cpp_vo"
      emitPreStmt (.decl { ct with isConst := false } rt .zeroInit)
      resVars := resVars ++ [rt]
    let thnAssigns := (resVars.zip valVars).map fun (v, ce) => CppStmt.assign (.var v) none ce
    let elsAssigns := (resVars.zip defCs).map fun (v, ce) => CppStmt.assign (.var v) none ce
    emitPreStmt (.ifStmt (.var fVar) (.block thnAssigns) (some (.block elsAssigns)))
    pure (plainRes, resVars.map CppExpr.var)

  private partial def ensureOptEqHelper (elemTy : QualType) (eqBody : CppExpr) :
      LowerStdM String := do
    let plainTy := { elemTy with isConst := false }
    let fnName := s!"cpp0_opt_eq_{mangleStdType plainTy}"
    if (← get).helpers.contains fnName then
      return fnName
    let st0 ← get
    let bTy := QualType.plain .bool
    let isSroa := isStdSroaQualTy plainTy
    let elemComps ←
      if isSroa then MonadExcept.ofExcept (sroaComponents st0.sym plainTy)
      else pure [plainTy]
    let aNames := if isSroa then sroaFieldVarNames "a" elemComps.length else ["a"]
    let bNames := if isSroa then sroaFieldVarNames "b" elemComps.length else ["b"]
    let aParams := (elemComps.zip aNames).map fun (ct, nm) => { ty := ct, name := some nm }
    let bParams := (elemComps.zip bNames).map fun (ct, nm) => { ty := ct, name := some nm }
    let params : List ParamDecl :=
      [{ ty := bTy, name := some "h1" }] ++ aParams ++
      [{ ty := bTy, name := some "h2" }] ++ bParams
    let savedSroa := st0.sroaVars
    let savedLocs := st0.localTypes
    let helperSroa : Std.HashMap String (QualType × List String) :=
      if isSroa then
        ({} : Std.HashMap String (QualType × List String)).insert "a" (plainTy, aNames)
          |>.insert "b" (plainTy, bNames)
      else {}
    let helperLocs : Std.HashMap String QualType :=
      let base := ({} : Std.HashMap String QualType).insert "h1" bTy |>.insert "h2" bTy
      if isSroa then base
      else base.insert "a" plainTy |>.insert "b" plainTy
    modify fun s => { s with sroaVars := helperSroa, localTypes := helperLocs }
    let (eqPre, eqBody') ← runIsolatedPre (lowerScalarExpr eqBody)
    modify fun s => { s with sroaVars := savedSroa, localTypes := savedLocs }
    let bothNone := CppExpr.binary .logand (.unary .lognot (.var "h1"))
      (.unary .lognot (.var "h2"))
    let bodyStmts : List CppStmt :=
      if eqPre.isEmpty then
        let bothSome := CppExpr.binary .logand
          (.binary .logand (.var "h1") (.var "h2")) eqBody'
        [.retStmt [.binary .logor bothNone bothSome]]
      else
        let mismatch := CppExpr.binary .logor (.unary .lognot (.var "h1"))
          (.unary .lognot (.var "h2"))
        [.ifStmt bothNone (.block [.retStmt [.boolLit true]]) none,
         .ifStmt mismatch (.block [.retStmt [.boolLit false]]) none] ++
        eqPre ++ [.retStmt [eqBody']]
    let fd : FnDecl := {
      name := fnName, isStatic := true, isInline := true
      retTy := bTy, params, body := some bodyStmts
    }
    registerHelperFn fd
    pure fnName

  private partial def ensureExpEqHelper (okTy errTy : QualType) (okEq errEq : CppExpr) :
      LowerStdM String := do
    let plainOk := { okTy with isConst := false }
    let plainErr := { errTy with isConst := false }
    let fnName := s!"cpp0_exp_eq_{mangleStdType plainOk}_{mangleStdType plainErr}"
    if (← get).helpers.contains fnName then
      return fnName
    let st0 ← get
    let bTy := QualType.plain .bool
    let okIsVoid := plainOk.ty == .void
    let okSroa := !okIsVoid && isStdSroaQualTy plainOk
    let errSroa := isStdSroaQualTy plainErr
    let okComps ←
      if okIsVoid then pure []
      else if okSroa then MonadExcept.ofExcept (sroaComponents st0.sym plainOk)
      else pure [plainOk]
    let errComps ←
      if errSroa then MonadExcept.ofExcept (sroaComponents st0.sym plainErr)
      else pure [plainErr]
    let aOkNms := if okSroa then sroaFieldVarNames "a_ok" okComps.length else ["a_ok"]
    let bOkNms := if okSroa then sroaFieldVarNames "b_ok" okComps.length else ["b_ok"]
    let aErrNms := if errSroa then sroaFieldVarNames "a_err" errComps.length else ["a_err"]
    let bErrNms := if errSroa then sroaFieldVarNames "b_err" errComps.length else ["b_err"]
    let mkPs (cs : List QualType) (nms : List String) : List ParamDecl :=
      (cs.zip nms).map fun (ct, nm) => { ty := ct, name := some nm }
    let params : List ParamDecl :=
      [{ ty := bTy, name := some "ok1" }] ++ mkPs okComps aOkNms ++ mkPs errComps aErrNms ++
      [{ ty := bTy, name := some "ok2" }] ++ mkPs okComps bOkNms ++ mkPs errComps bErrNms
    let savedSroa := st0.sroaVars
    let savedLocs := st0.localTypes
    let mut sroaM : Std.HashMap String (QualType × List String) := {}
    let mut locM : Std.HashMap String QualType :=
      ({} : Std.HashMap String QualType).insert "ok1" bTy |>.insert "ok2" bTy
    if !okIsVoid then
      if okSroa then
        sroaM := sroaM.insert "a_ok" (plainOk, aOkNms) |>.insert "b_ok" (plainOk, bOkNms)
      else locM := locM.insert "a_ok" plainOk |>.insert "b_ok" plainOk
    if errSroa then
      sroaM := sroaM.insert "a_err" (plainErr, aErrNms) |>.insert "b_err" (plainErr, bErrNms)
    else locM := locM.insert "a_err" plainErr |>.insert "b_err" plainErr
    modify fun s => { s with sroaVars := sroaM, localTypes := locM }
    let (okPre, okEq') ←
      if okIsVoid then pure ([], CppExpr.boolLit true)
      else runIsolatedPre (lowerScalarExpr okEq)
    let (errPre, errEq') ← runIsolatedPre (lowerScalarExpr errEq)
    modify fun s => { s with sroaVars := savedSroa, localTypes := savedLocs }
    let bodyStmts : List CppStmt :=
      [.ifStmt (.binary .ne (.var "ok1") (.var "ok2")) (.block [.retStmt [.boolLit false]]) none,
       .ifStmt (.var "ok1") (.block (okPre ++ [.retStmt [okEq']])) none] ++
      errPre ++ [.retStmt [errEq']]
    let fd : FnDecl := {
      name := fnName, isStatic := true, isInline := true
      retTy := bTy, params, body := some bodyStmts
    }
    registerHelperFn fd
    pure fnName

  private partial def mergeInnerPtrConst (x y : QualType) : QualType :=
    let ty' := match x.ty, y.ty with
      | .ptr p1, .ptr p2 =>
        let p := mergeInnerPtrConst p1 p2
        .ptr { p with isConst := p1.isConst || p2.isConst }
      | .span e1, .span e2 =>
        let e := mergeInnerPtrConst e1 e2
        .span { e with isConst := e1.isConst || e2.isConst }
      | .optional e1, .optional e2 => .optional (mergeInnerPtrConst e1 e2)
      | .expected o1 er1, .expected o2 er2 =>
        .expected (mergeInnerPtrConst o1 o2) (mergeInnerPtrConst er1 er2)
      | _, _ => x.ty
    { x with ty := ty' }

  private partial def mergeSroaTernaryQual (tqt eqt : QualType) (expectedTy? : Option QualType) :
      QualType :=
    let merged0 := { mergeInnerPtrConst tqt eqt with isConst := tqt.isConst && eqt.isConst }
    match expectedTy? with
    | some exp =>
      let m := mergeInnerPtrConst merged0 exp
      { m with isConst := merged0.isConst || exp.isConst }
    | none => merged0

  /-- Lower an expression of builtin SROA type into `(origType, scalarComponentExprs)`,
  hoisting multi-return function calls to `preStmts` as needed. -/
  private partial def lowerSroaExpr (e : CppExpr) (expectedTy? : Option QualType := none) :
      LowerStdM (QualType × List CppExpr) := do
    let st ← get
    let expOptElem? := expectedTy?.bind fun qt =>
      match (stdTemplateOfQual? qt).getD qt |>.ty with
      | .optional elem => some elem
      | _ => none
    let expPair? := expectedTy?.bind fun qt =>
      match (stdTemplateOfQual? qt).getD qt |>.ty with
      | .expected okT errT => some (okT, errT)
      | _ => none
    let expSpanElem? := expectedTy?.bind fun qt =>
      match (stdTemplateOfQual? qt).getD qt |>.ty with
      | .span elem => some elem
      | _ => none
    match e with
    | .var nm =>
      match st.sroaVars.get? nm with
      | some (qt, fVars) => pure (qt, fVars.map CppExpr.var)
      | none => throw s!"internal error: variable '{nm}' is not an SROA value template"
    | .optSome elem? val =>
      let some elem := elem?.orElse (fun () => expOptElem?)
        | throw "untyped optional::some requires an explicit optional<T> target type"
      let qt := QualType.plain (.optional elem)
      let _ ← MonadExcept.ofExcept (sroaComponents st.sym qt)
      let vcs ← lowerValOrSroa elem val
      pure (qt, .boolLit true :: vcs)
    | .optNone elem? =>
      let some elem := elem?.orElse (fun () => expOptElem?)
        | throw "untyped 'std::nullopt' requires an explicit optional<T> target type"
      let qt := QualType.plain (.optional elem)
      let _ ← MonadExcept.ofExcept (sroaComponents st.sym qt)
      let zcs ← emitZeroCompsFor elem
      pure (qt, .boolLit false :: zcs)
    | .expOk okTy? errTy? val? =>
      let some okTy := okTy?.orElse (fun () => expPair?.map (·.1))
        | throw "untyped expected::ok requires an explicit expected<T, E> target type"
      let some errTy := errTy?.orElse (fun () => expPair?.map (·.2))
        | throw "untyped expected::ok requires an explicit expected<T, E> target type"
      let qt := QualType.plain (.expected okTy errTy)
      let _ ← MonadExcept.ofExcept (sroaComponents st.sym qt)
      let errZeros ← emitZeroCompsFor errTy
      if okTy.ty == .void then
        pure (qt, .boolLit true :: errZeros)
      else
        let some v := val?
          | throw "expected<T, E>::ok(v) requires a value argument for non-void T"
        let okCs ← lowerValOrSroa okTy v
        pure (qt, (.boolLit true :: okCs) ++ errZeros)
    | .expErr okTy? errTy? errE =>
      let some okTy := okTy?.orElse (fun () => expPair?.map (·.1))
        | throw "untyped expected::err requires an explicit expected<T, E> target type"
      let some errTy := errTy?.orElse (fun () => expPair?.map (·.2))
        | throw "untyped expected::err requires an explicit expected<T, E> target type"
      let qt := QualType.plain (.expected okTy errTy)
      let _ ← MonadExcept.ofExcept (sroaComponents st.sym qt)
      let errCs ← lowerValOrSroa errTy errE
      if okTy.ty == .void then
        pure (qt, .boolLit false :: errCs)
      else
        let okZeros ← emitZeroCompsFor okTy
        pure (qt, (.boolLit false :: okZeros) ++ errCs)
    | .spanMake elem? ptrE lenE =>
      let some elem := elem?.orElse (fun () => expSpanElem?)
        | throw "untyped span requires an explicit span<T> target type"
      let qt := QualType.plain (.span elem)
      let _ ← MonadExcept.ofExcept (sroaComponents st.sym qt)
      let p' ← lowerScalarExpr ptrE
      let l' ← lowerScalarExpr lenE
      pure (qt, [.cast (QualType.plain (.ptr elem)) p', .cast (QualType.plain CppType.u64) l'])
    | .stdCall "__cpp_span_sub" [elemTy] (spE :: restArgs) =>
      let qt := QualType.plain (.span elemTy)
      let (_, [dataE, lenE]) ← lowerSroaExpr spE
        | throw "internal error: span has 2 components"
      let subArgs ← restArgs.mapM lowerScalarExpr
      let hName ← ensureSpanSubHelper elemTy (subArgs.length == 2)
      let tData ← freshStdTmp "__cpp_spd"
      let tLen ← freshStdTmp "__cpp_spl"
      let ptrTy := QualType.plain (.ptr elemTy)
      let u64Ty := QualType.plain CppType.u64
      emitPreStmt (.callStmt [.decl ptrTy tData, .decl u64Ty tLen]
        [hName] true (dataE :: lenE :: subArgs))
      pure (qt, [.var tData, .var tLen])
    | .stdCall "__cpp_find" [baseElemTy, targetParamTy] [spE, valE, eqBody] =>
      let qt := QualType.plain (.optional (QualType.plain CppType.u64))
      let (_, [dataE, lenE]) ← lowerSroaExpr spE
        | throw "internal error: span has 2 components"
      let val' ← lowerScalarExpr valE
      let hName ← ensureFindHelper baseElemTy targetParamTy eqBody
      let tHas ← freshStdTmp "__cpp_fnd_h"
      let tIdx ← freshStdTmp "__cpp_fnd_i"
      emitPreStmt (.callStmt
        [.decl (QualType.plain .bool) tHas, .decl (QualType.plain CppType.u64) tIdx]
        [hName] true [dataE, lenE, val'])
      pure (qt, [.var tHas, .var tIdx])
    | .stdCall "__cpp_std_copy" [copyTy] [argE] =>
      let plainTy := { copyTy.stripRef with isConst := false }
      let (_, cs) ← lowerSroaExpr argE (some plainTy)
      let compTys ← MonadExcept.ofExcept (sroaComponents (← get).sym plainTy)
      let hName ← ensureStdCopyHelper plainTy
      let mut tgts : List CppCallTarget := []
      let mut vars : List CppExpr := []
      for ct in compTys do
        let t ← freshStdTmp "__cpp_cp"
        tgts := tgts ++ [.decl ct t]
        vars := vars ++ [.var t]
      emitPreStmt (.callStmt tgts [hName] true cs)
      pure (plainTy, vars)
    | .stdCall "__cpp_opt_unchk" [elemTy] [optE] | .stdCall "__cpp_opt_take" [elemTy] [optE] =>
      let (_, cs) ← lowerSroaExpr optE
      pure (elemTy, cs.drop 1)
    | .stdCall "__cpp_opt_val" [elemTy] [optE] | .stdCall "__cpp_opt_take_chk" [elemTy] [optE] =>
      let (_, cs) ← lowerSroaExpr optE
      let hName ← ensureCheckedValHelper "cpp0_opt_val" elemTy
      let compTys ← MonadExcept.ofExcept (sroaComponents (← get).sym elemTy)
      let mut tgts : List CppCallTarget := []
      let mut vars : List CppExpr := []
      for ct in compTys do
        let t ← freshStdTmp "__cpp_ov"
        tgts := tgts ++ [.decl ct t]
        vars := vars ++ [.var t]
      emitPreStmt (.callStmt tgts [hName] true cs)
      pure (elemTy, vars)
    | .stdCall "__cpp_opt_valor" [elemTy] [optE, defE] =>
      let (_, cs) ← lowerSroaExpr optE
      let flagE :: restCs := cs
        | throw "internal error: optional has at least 1 component"
      lowerSroaValueOr elemTy flagE restCs defE
    | .stdCall "__cpp_exp_unchk" [okTy, _] [expE] | .stdCall "__cpp_exp_take" [okTy, _] [expE] =>
      let (_, cs) ← lowerSroaExpr expE
      let nOk := (← MonadExcept.ofExcept (sroaComponents (← get).sym okTy)).length
      pure (okTy, (cs.drop 1).take nOk)
    | .stdCall "__cpp_exp_val" [okTy, _] [expE]
    | .stdCall "__cpp_exp_take_chk" [okTy, _] [expE] =>
      let (_, cs) ← lowerSroaExpr expE
      let compTys ← MonadExcept.ofExcept (sroaComponents (← get).sym okTy)
      let hName ← ensureCheckedValHelper "cpp0_exp_val" okTy
      let mut tgts : List CppCallTarget := []
      let mut vars : List CppExpr := []
      for ct in compTys do
        let t ← freshStdTmp "__cpp_ev"
        tgts := tgts ++ [.decl ct t]
        vars := vars ++ [.var t]
      emitPreStmt (.callStmt tgts [hName] true (cs.head! :: (cs.drop 1).take compTys.length))
      pure (okTy, vars)
    | .stdCall "__cpp_exp_valor" [okTy, _] [expE, defE] =>
      let (_, cs) ← lowerSroaExpr expE
      let compTys ← MonadExcept.ofExcept (sroaComponents (← get).sym okTy)
      let flagE :: restCs := cs
        | throw "internal error: expected has at least 1 component"
      lowerSroaValueOr okTy flagE (restCs.take compTys.length) defE
    | .stdCall "__cpp_exp_err_unchk" [_, errTy] [expE] =>
      let (_, cs) ← lowerSroaExpr expE
      let nErr := (← MonadExcept.ofExcept (sroaComponents (← get).sym errTy)).length
      pure (errTy, cs.drop (cs.length - nErr))
    | .stdCall "__cpp_exp_err" [_, errTy] [expE] =>
      let (_, cs) ← lowerSroaExpr expE
      let compTys ← MonadExcept.ofExcept (sroaComponents (← get).sym errTy)
      let hName ← ensureExpErrHelper errTy
      let mut tgts : List CppCallTarget := []
      let mut vars : List CppExpr := []
      for ct in compTys do
        let t ← freshStdTmp "__cpp_ee"
        tgts := tgts ++ [.decl ct t]
        vars := vars ++ [.var t]
      let errArgs := cs.head! :: cs.drop (cs.length - compTys.length)
      emitPreStmt (.callStmt tgts [hName] true errArgs)
      pure (errTy, vars)
    | .call [fn] isG args =>
      let some fi := st.sym.fnByMangled.get? fn
        | throw s!"internal error: unknown SROA-returning function '{fn}'"
      let retQt := fi.retTy.stripRef
      let compTys ← MonadExcept.ofExcept (sroaComponents st.sym retQt)
      let flatArgs ← flattenCallArgs args
      let mut tgts : List CppCallTarget := []
      let mut vars : List CppExpr := []
      for ct in compTys do
        let t ← freshStdTmp "__cpp_mr"
        tgts := tgts ++ [.decl ct t]
        vars := vars ++ [.var t]
      emitPreStmt (.callStmt tgts [fn] isG flatArgs)
      pure (retQt, vars)
    | .ternary cond thn els =>
      let cond' ← lowerScalarExpr cond
      let (thnPre, elsPre, qt, thnCs, elsCs) ←
        if isUntypedSroaExpr thn && !isUntypedSroaExpr els then
          let (ePre, (eqt, eCs)) ← runIsolatedPre (lowerSroaExpr els expectedTy?)
          let (tPre, (tqt, tCs)) ← runIsolatedPre (lowerSroaExpr thn (some eqt))
          pure (tPre, ePre, mergeSroaTernaryQual tqt eqt expectedTy?, tCs, eCs)
        else
          let (tPre, (tqt, tCs)) ← runIsolatedPre (lowerSroaExpr thn expectedTy?)
          let (ePre, (eqt, eCs)) ← runIsolatedPre (lowerSroaExpr els (some tqt))
          pure (tPre, ePre, mergeSroaTernaryQual tqt eqt expectedTy?, tCs, eCs)
      let compTys ← MonadExcept.ofExcept (sroaComponents (← get).sym qt)
      let mut tmpVars : List String := []
      for ct in compTys do
        let t ← freshStdTmp "__cpp_tern"
        emitPreStmt (.decl { ct with isConst := false } t .zeroInit)
        tmpVars := tmpVars ++ [t]
      let thnAssigns := (tmpVars.zip thnCs).map fun (v, ce) => CppStmt.assign (.var v) none ce
      let elsAssigns := (tmpVars.zip elsCs).map fun (v, ce) => CppStmt.assign (.var v) none ce
      emitPreStmt (.ifStmt cond' (.block (thnPre ++ thnAssigns))
        (some (.block (elsPre ++ elsAssigns))))
      pure (qt, tmpVars.map CppExpr.var)
    | .field base fld =>
      let some bty := inferBaseAggType? st base
        | throw s!"cannot infer aggregate type for SROA field '.{fld}'"
      let some ws := lookupWrapperField? st bty fld
        | throw s!"field '.{fld}' is not a wrapped std template field"
      let baseRaw ← lowerScalarExpr base
      let base' ← hoistStdAggBaseOnce bty baseRaw
      let mkSub (fnm : String) := CppExpr.field (.field base' fld) fnm
      let comps := ((List.range ws.fieldNames.length).zip ws.fieldNames).map fun (idx, fnm) =>
        if idx == 0 && !(ws.origTy.ty matches .span _) then
          CppExpr.binary .ne (mkSub fnm) (.intLit 0 .u true)
        else mkSub fnm
      pure (ws.origTy, comps)
    | .arrow ptrE fld =>
      let some pty := inferBaseAggType? st ptrE
        | throw s!"cannot infer pointer type for SROA field '->{fld}'"
      let some ws := lookupWrapperField? st pty fld
        | throw s!"field '->{fld}' is not a wrapped std template field"
      let ptrRaw ← lowerScalarExpr ptrE
      let ptr' ← hoistStdPtrOnce pty ptrRaw
      let mkSub (fnm : String) := CppExpr.field (.arrow ptr' fld) fnm
      let comps := ((List.range ws.fieldNames.length).zip ws.fieldNames).map fun (idx, fnm) =>
        if idx == 0 && !(ws.origTy.ty matches .span _) then
          CppExpr.binary .ne (mkSub fnm) (.intLit 0 .u true)
        else mkSub fnm
      pure (ws.origTy, comps)
    | other =>
      throw s!"unsupported SROA value-template expression: {repr other}"

  private partial def lowerScalarExpr (e : CppExpr) : LowerStdM CppExpr :=
    lowerScalarExprWith none e

  /-- Lower a scalar (1-value) expression, preserving short-circuiting on `&&`, `||`, and `?:`. -/
  private partial def lowerScalarExprWith (expectedTy? : Option QualType) (e : CppExpr) :
      LowerStdM CppExpr := do
    match e with
    | .intLit _ _ _ | .floatLit _ | .boolLit _ | .nullptr | .var _ | .qualVar _ _ | .thisExpr =>
      pure e
    | .cast ty sub =>
      let _ ← MonadExcept.ofExcept (validateStdTypesInQual (← get).sym ty)
      pure (.cast ty (← lowerScalarExprWith (some ty) sub))
    | .staticCast ty sub =>
      let _ ← MonadExcept.ofExcept (validateStdTypesInQual (← get).sym ty)
      pure (.staticCast ty (← lowerScalarExprWith (some ty) sub))
    | .reinterpretCast ty sub =>
      let _ ← MonadExcept.ofExcept (validateStdTypesInQual (← get).sym ty)
      pure (.reinterpretCast ty (← lowerScalarExpr sub))
    | .sizeofTy ty => pure (.sizeofTy ty)
    | .sizeofExpr sub => pure (.sizeofExpr (← lowerScalarExpr sub))
    | .offsetof ty fld => pure (.offsetof ty fld)
    | .unary op sub => pure (.unary op (← lowerScalarExpr sub))
    | .binary .logand lhs rhs =>
      let l' ← lowerScalarExpr lhs
      let (rhsPre, r') ← runIsolatedPre (lowerScalarExpr rhs)
      if rhsPre.isEmpty then
        pure (.binary .logand l' r')
      else
        let sc ← freshStdTmp "__cpp_sc"
        emitPreStmt (.decl (QualType.plain .bool) sc (.expr (.boolLit false)))
        emitPreStmt (.ifStmt l' (.block (rhsPre ++ [.assign (.var sc) none r'])) none)
        pure (.var sc)
    | .binary .logor lhs rhs =>
      let l' ← lowerScalarExpr lhs
      let (rhsPre, r') ← runIsolatedPre (lowerScalarExpr rhs)
      if rhsPre.isEmpty then
        pure (.binary .logor l' r')
      else
        let sc ← freshStdTmp "__cpp_sc"
        emitPreStmt (.decl (QualType.plain .bool) sc (.expr (.boolLit true)))
        emitPreStmt (.ifStmt (.unary .lognot l')
          (.block (rhsPre ++ [.assign (.var sc) none r'])) none)
        pure (.var sc)
    | .binary op lhs rhs =>
      pure (.binary op (← lowerScalarExpr lhs) (← lowerScalarExpr rhs))
    | .ternary cond thn els =>
      let c' ← lowerScalarExpr cond
      let (tPre, t') ← runIsolatedPre (lowerScalarExprWith expectedTy? thn)
      let (ePre, e') ← runIsolatedPre (lowerScalarExprWith expectedTy? els)
      if tPre.isEmpty && ePre.isEmpty then
        pure (.ternary c' t' e')
      else
        let stNow ← get
        let ty? :=
          combineTernaryScalarTypes stNow.sym
            (inferScalarExprType? stNow t') (inferScalarExprType? stNow e') <|> expectedTy?
        let some resTy := ty?
          | throw "cannot infer scalar '?:' result type when branch has hoisted statements"
        let tmpTy := { resTy.stripRef with isConst := false }
        if tmpTy.ty == .void then
          emitPreStmt (.ifStmt c'
            (.block (tPre ++ [.exprStmt t']))
            (some (.block (ePre ++ [.exprStmt e']))))
          pure (.intLit 0 .none true)
        else
          let tmpTy' :=
            if tmpTy.ty == .nullptrTy then QualType.plain (.ptr (QualType.plain .void))
            else tmpTy
          let tmp ← freshStdTmp "__cpp_tern"
          emitPreStmt (.decl tmpTy' tmp .zeroInit)
          emitPreStmt (.ifStmt c'
            (.block (tPre ++ [.assign (.var tmp) none t']))
            (some (.block (ePre ++ [.assign (.var tmp) none e']))))
          pure (.var tmp)
    | .field base fld => pure (.field (← lowerScalarExpr base) fld)
    | .arrow ptr fld => pure (.arrow (← lowerScalarExpr ptr) fld)
    | .index arr idx => pure (.index (← lowerScalarExpr arr) (← lowerScalarExpr idx))
    | .call fn isG args =>
      pure (.call fn isG (← flattenCallArgs args))
    | .tupleLit es =>
      pure (.tupleLit (← es.mapM lowerScalarExpr))
    | .stdCall "__cpp_sroa_flag" _ [sub] =>
      let (_, cs) ← lowerSroaExpr sub
      pure cs.head!
    | .stdCall "__cpp_opt_unchk" [_] [sub] | .stdCall "__cpp_opt_take" [_] [sub] =>
      let (_, cs) ← lowerSroaExpr sub
      pure cs[1]!
    | .stdCall "__cpp_opt_val" [elemTy] [sub] | .stdCall "__cpp_opt_take_chk" [elemTy] [sub] =>
      let (_, cs) ← lowerSroaExpr sub
      let hName ← ensureCheckedValHelper "cpp0_opt_val" elemTy
      pure (.call [hName] true [cs[0]!, cs[1]!])
    | .stdCall "__cpp_opt_valor" [elemTy] [sub, defE] =>
      let (_, cs) ← lowerSroaExpr sub
      lowerValueOrEager elemTy cs[0]! cs[1]! defE lowerScalarExpr
    | .stdCall "__cpp_opt_eq" [elemTy] [aE, bE, eqBody] =>
      let (_, csA) ← lowerSroaExpr aE
      let (_, csB) ← lowerSroaExpr bE
      let hName ← ensureOptEqHelper elemTy eqBody
      pure (.call [hName] true (csA ++ csB))
    | .stdCall "__cpp_exp_eq" [okTy, errTy] [aE, bE, okEq, errEq] =>
      let (_, csA) ← lowerSroaExpr aE
      let (_, csB) ← lowerSroaExpr bE
      let hName ← ensureExpEqHelper okTy errTy okEq errEq
      pure (.call [hName] true (csA ++ csB))
    | .stdCall "__cpp_exp_unchk" [okTy, _] [sub] | .stdCall "__cpp_exp_take" [okTy, _] [sub] =>
      let (_, cs) ← lowerSroaExpr sub
      if okTy.ty == .void then pure (.intLit 0 .none true)
      else pure cs[1]!
    | .stdCall "__cpp_exp_val" [okTy, _] [sub] | .stdCall "__cpp_exp_take_chk" [okTy, _] [sub] =>
      let (_, cs) ← lowerSroaExpr sub
      if okTy.ty == .void then
        let hName ← ensureCheckedValHelper "cpp0_exp_void" (QualType.plain .bool)
        pure (.call [hName] true [cs[0]!, .boolLit true])
      else
        let hName ← ensureCheckedValHelper "cpp0_exp_val" okTy
        pure (.call [hName] true [cs[0]!, cs[1]!])
    | .stdCall "__cpp_exp_err_unchk" [_, _] [sub] =>
      let (_, cs) ← lowerSroaExpr sub
      pure cs.getLast!
    | .stdCall "__cpp_exp_err" [_, errTy] [sub] =>
      let (_, cs) ← lowerSroaExpr sub
      let hName ← ensureExpErrHelper errTy
      pure (.call [hName] true [cs[0]!, cs.getLast!])
    | .stdCall "__cpp_exp_valor" [okTy, _] [sub, defE] =>
      let (_, cs) ← lowerSroaExpr sub
      lowerValueOrEager okTy cs[0]! cs[1]! defE lowerScalarExpr
    | .stdCall "__cpp_span_data" [_] [spE] =>
      let (_, [dataE, _]) ← lowerSroaExpr spE | throw "internal error: span arity"
      pure dataE
    | .stdCall "__cpp_span_size" [_] [spE] =>
      let (_, [_, lenE]) ← lowerSroaExpr spE | throw "internal error: span arity"
      pure lenE
    | .stdCall "__cpp_span_empty" [_] [spE] =>
      let (_, [_, lenE]) ← lowerSroaExpr spE | throw "internal error: span arity"
      pure (.binary .eq lenE (.intLit 0 .ull true))
    | .stdCall "__cpp_span_idx" [_] [spE, idxE] =>
      let (_, [dataE, _]) ← lowerSroaExpr spE | throw "internal error: span arity"
      let idx' ← lowerScalarExpr idxE
      pure (.index dataE idx')
    | .stdCall "__cpp_span_at" [elemTy] [spE, idxE] =>
      let (_, [dataE, lenE]) ← lowerSroaExpr spE | throw "internal error: span arity"
      let idx' ← lowerScalarExpr idxE
      let hName ← ensureSpanAtHelper elemTy
      pure (.unary .deref (.call [hName] true
        [dataE, lenE, .cast (QualType.plain CppType.u64) idx']))
    | .stdCall "__cpp_min" [valTy] [aE, bE, cmpBody] =>
      let a' ← lowerScalarExpr aE
      let b' ← lowerScalarExpr bE
      let hName ← ensureMinMaxHelper false valTy cmpBody
      pure (.call [hName] true [a', b'])
    | .stdCall "__cpp_max" [valTy] [aE, bE, cmpBody] =>
      let a' ← lowerScalarExpr aE
      let b' ← lowerScalarExpr bE
      let hName ← ensureMinMaxHelper true valTy cmpBody
      pure (.call [hName] true [a', b'])
    | .stdCall "__cpp_clamp" [valTy] [vE, loE, hiE, ltVLo, ltHiV] =>
      let v' ← lowerScalarExpr vE
      let lo' ← lowerScalarExpr loE
      let hi' ← lowerScalarExpr hiE
      let hName ← ensureClampHelper valTy ltVLo ltHiV
      pure (.call [hName] true [v', lo', hi'])
    | other =>
      throw s!"unsupported unlowered C++0 std expression: {repr other}"
end

private partial def lowerLValScalar (lv : CppLVal) : LowerStdM CppLVal := do
  match lv with
  | .var nm => pure (.var nm)
  | .deref p => pure (.deref (← lowerScalarExpr p))
  | .arrow p fld => pure (.arrow (← lowerScalarExpr p) fld)
  | .index a i => pure (.index (← lowerScalarExpr a) (← lowerScalarExpr i))
  | .dot b fld => pure (.dot (← lowerLValScalar b) fld)
  | .exprDot b fld => pure (.exprDot (← lowerScalarExpr b) fld)

private def hasVarLValRoot : CppLVal → Bool
  | .var _ => true
  | .dot b _ => hasVarLValRoot b
  | _ => false

private def lvalToCppExpr : CppLVal → CppExpr
  | .var nm => .var nm
  | .deref p => .unary .deref p
  | .arrow p fld => .arrow p fld
  | .index a i => .index a i
  | .dot b fld => .field (lvalToCppExpr b) fld
  | .exprDot b fld => .field b fld

mutual
  private partial def lowerStmtListStd (stmts : List CppStmt) : LowerStdM (List CppStmt) := do
    let savedSroa := (← get).sroaVars
    let savedLocs := (← get).localTypes
    let mut out : List CppStmt := []
    for s in stmts do
      let (pre, ss) ← runIsolatedPre (lowerStmtStd s)
      out := out ++ pre ++ ss
    modify fun st => { st with sroaVars := savedSroa, localTypes := savedLocs }
    pure out

  private partial def lowerSingleAsBlockStd (s : CppStmt) : LowerStdM CppStmt := do
    match s with
    | .block ss => pure (.block (← lowerStmtListStd ss))
    | _ =>
      let ss ← lowerStmtListStd [s]
      match ss with
      | [one] => pure one
      | many => pure (.block many)

  private partial def lowerStmtStd (s : CppStmt) : LowerStdM (List CppStmt) := do
    let st ← get
    match s with
    | .empty => pure [.empty]
    | .block ss => pure [.block (← lowerStmtListStd ss)]
    | .decl ty nm init =>
      if let some tmplQt := stdTemplateOfQual? ty then
        let compTys ← MonadExcept.ofExcept (sroaComponents st.sym ty)
        let fVars := sroaFieldVarNames nm compTys.length
        let declStmts : List CppStmt ← match init with
          | .zeroInit =>
            let zcs ← emitZeroCompsFor tmplQt
            pure <| ((compTys.zip fVars).zip zcs).map fun ((ct, fv), ze) =>
              CppStmt.decl ct fv (.expr ze)
          | .expr (.call [fn] isG args) =>
            -- Direct multi-return binding `(T0 x__f0, T1 x__f1) = fn(args);` (zero extra temps!)
            if (st.sym.fnByMangled.get? fn).any (fun fi => isStdSroaQualTy fi.retTy) then
              let flatArgs ← flattenCallArgs args
              let tgts := (compTys.zip fVars).map fun (ct, fv) => CppCallTarget.decl ct fv
              pure [.callStmt tgts [fn] isG flatArgs]
            else
              let (_, cs) ← lowerSroaExpr (.call [fn] isG args) (some tmplQt)
              pure <| ((compTys.zip fVars).zip cs).map fun ((ct, fv), ce) =>
                CppStmt.decl ct fv (.expr ce)
          | .expr initE =>
            let (_, cs) ← lowerSroaExpr initE (some tmplQt)
            pure <| ((compTys.zip fVars).zip cs).map fun ((ct, fv), ce) =>
              CppStmt.decl ct fv (.expr ce)
          | .ctorArgs _ =>
            throw s!"unexpected unlowered ctorArgs on '{nm}'"
        modify fun s0 => { s0 with sroaVars := s0.sroaVars.insert nm (tmplQt, fVars) }
        pure declStmts
      else
        let _ ← MonadExcept.ofExcept (validateStdTypesInQual st.sym ty)
        let init' ← match init with
          | .zeroInit => pure CppInitVal.zeroInit
          | .expr e => pure (CppInitVal.expr (← lowerScalarExprWith (some ty) e))
          | .ctorArgs args => pure (CppInitVal.ctorArgs (← flattenCallArgs args))
        modify fun s0 => { s0 with localTypes := s0.localTypes.insert nm ty }
        pure [.decl ty nm init']
    | .assign (.var nm) none rhs =>
      if let some (qt, fVars) := st.sroaVars.get? nm then
        let (qt', cs) ← lowerSroaExpr rhs (some qt)
        let compTys ← MonadExcept.ofExcept (sroaComponents st.sym qt')
        -- Bind via fresh temps so self-referential RHS (`sp = sp.subspan(...)`) is 100% safe
        let mut tmps : List String := []
        let mut sOut : List CppStmt := []
        for (ct, ce) in compTys.zip cs do
          let t ← freshStdTmp "__cpp_asg"
          tmps := tmps ++ [t]
          sOut := sOut ++ [.decl ct t (.expr ce)]
        for (fv, t) in fVars.zip tmps do
          sOut := sOut ++ [.assign (.var fv) none (.var t)]
        pure sOut
      else
        let expTy? := (st.localTypes.get? nm).map QualType.stripRef
        pure [.assign (.var nm) none (← lowerScalarExprWith expTy? rhs)]
    | .assign (.dot baseLV fld) none rhs =>
      if let some bty := inferLValType? st baseLV then
        if let some ws := lookupWrapperField? st bty fld then
          let (_, cs) ← lowerSroaExpr rhs (some ws.origTy)
          let (preStab, baseLV') ←
            if hasVarLValRoot baseLV then pure ([], baseLV)
            else
              let baseScal ← lowerLValScalar baseLV
              let pTmp ← freshStdTmp "__cpp_bp"
              let ptrTy := QualType.plain (.ptr { bty.stripRef with isConst := false })
              let bindP := CppStmt.decl ptrTy pTmp
                (.expr (.unary .addrOf (lvalToCppExpr baseScal)))
              pure ([bindP], CppLVal.deref (.var pTmp))
          let pairs := ws.fieldNames.zip cs
          let writes := ((List.range pairs.length).zip pairs).map fun (idx, (fnm, ce)) =>
            let rhsVal :=
              if idx == 0 && !(ws.origTy.ty matches .span _) then
                CppExpr.ternary ce (.intLit 1 .u true) (.intLit 0 .u true)
              else ce
            CppStmt.assign (.dot (.dot baseLV' fld) fnm) none rhsVal
          return (preStab ++ writes)
      let expTy? := (inferLValType? st (.dot baseLV fld)).map QualType.stripRef
      pure [.assign (.dot (← lowerLValScalar baseLV) fld) none
        (← lowerScalarExprWith expTy? rhs)]
    | .assign (.arrow ptrE fld) none rhs =>
      if let some pty := inferBaseAggType? st ptrE then
        if let some ws := lookupWrapperField? st pty fld then
          let ptr' ← lowerScalarExpr ptrE
          let (_, cs) ← lowerSroaExpr rhs (some ws.origTy)
          let pTmp ← freshStdTmp "__cpp_fp"
          let bindP := CppStmt.decl { pty.stripRef with isConst := false } pTmp (.expr ptr')
          let pairs := ws.fieldNames.zip cs
          let writes := ((List.range pairs.length).zip pairs).map fun (idx, (fnm, ce)) =>
            let rhsVal :=
              if idx == 0 && !(ws.origTy.ty matches .span _) then
                CppExpr.ternary ce (.intLit 1 .u true) (.intLit 0 .u true)
              else ce
            CppStmt.assign (.dot (.arrow (.var pTmp) fld) fnm) none rhsVal
          return (bindP :: writes)
      let expTy? := (inferLValType? st (.arrow ptrE fld)).map QualType.stripRef
      pure [.assign (.arrow (← lowerScalarExpr ptrE) fld) none
        (← lowerScalarExprWith expTy? rhs)]
    | .assign lv op? rhs =>
      let lv' ← lowerLValScalar lv
      let expTy? := (inferLValType? st lv).map QualType.stripRef
      let rhs' ← lowerScalarExprWith expTy? rhs
      pure [.assign lv' op? rhs']
    | .incDec lv isInc =>
      pure [.incDec (← lowerLValScalar lv) isInc]
    | .exprStmt (.stdCall "__cpp_std_dtor" [dtorTy] [arg]) =>
      let (_, cs) ← lowerSroaExpr arg (some dtorTy)
      MonadExcept.ofExcept (buildStdDtorStmts st.sym dtorTy cs)
    | .exprStmt e =>
      if exprHasSroaResult st e then
        let _ ← lowerSroaExpr e
        pure []
      else
        pure [.exprStmt (← lowerScalarExpr e)]
    | .callStmt tgts fn isG args =>
      let flatArgs ← flattenCallArgs args
      let mut tgts' : List CppCallTarget := []
      for t in tgts do
        match t with
        | .discard => tgts' := tgts' ++ [.discard]
        | .decl dty nm =>
          let _ ← MonadExcept.ofExcept (validateStdTypesInQual st.sym dty)
          modify fun s0 => { s0 with localTypes := s0.localTypes.insert nm dty }
          tgts' := tgts' ++ [.decl dty nm]
        | .lval lv => tgts' := tgts' ++ [.lval (← lowerLValScalar lv)]
      pure [.callStmt tgts' fn isG flatArgs]
    | .ifStmt c t e? =>
      let c' ← lowerScalarExpr c
      let t' ← lowerSingleAsBlockStd t
      let e'? ← e?.mapM lowerSingleAsBlockStd
      pure [.ifStmt c' t' e'?]
    | .whileStmt c b =>
      let (cPre, c') ← runIsolatedPre (lowerScalarExpr c)
      let b' ← lowerSingleAsBlockStd b
      if cPre.isEmpty then
        pure [.whileStmt c' b']
      else
        let guard := CppStmt.ifStmt (.unary .lognot c') (.block [.breakStmt]) none
        pure [.whileStmt (.boolLit true) (.block (cPre ++ [guard] ++ unwrapBlockStmts b'))]
    | .doWhileStmt b c =>
      let b' ← lowerSingleAsBlockStd b
      let (cPre, c') ← runIsolatedPre (lowerScalarExpr c)
      let dw ← buildHoistedDoWhileStmt (fun p => freshStdTmp s!"__cpp_{p}") b' cPre c'
      pure [dw]
    | .forStmt i? c? st? b =>
      let savedSroa := st.sroaVars
      let savedLocs := st.localTypes
      let i'? ← match i? with
        | none => pure none
        | some (.block ss) =>
          let mut initOut : List CppStmt := []
          for s0 in ss do
            let (pre, ss0) ← runIsolatedPre (lowerStmtStd s0)
            initOut := initOut ++ pre ++ ss0
          pure (some (match initOut with | [one] => one | many => .block many))
        | some s0 =>
          let (pre, ss0) ← runIsolatedPre (lowerStmtStd s0)
          let all := pre ++ ss0
          pure (some (match all with | [one] => one | many => .block many))
      let (cPre, c'?) ← runIsolatedPre (c?.mapM lowerScalarExpr)
      let (stPre, st'?) ← match st? with
        | none => pure ([], none)
        | some stS =>
          let (p, ss0) ← runIsolatedPre (lowerStmtStd stS)
          pure (p, some (match ss0 with | [one] => one | many => .block many))
      let b' ← lowerSingleAsBlockStd b
      modify fun s0 => { s0 with sroaVars := savedSroa, localTypes := savedLocs }
      if cPre.isEmpty && stPre.isEmpty then
        pure [.forStmt i'? c'? st'? b']
      else
        let guardStmts := match c'? with
          | some ce => cPre ++ [CppStmt.ifStmt (.unary .lognot ce) (.block [.breakStmt]) none]
          | none => []
        let stepAll := match st'? with
          | some ste => some (match stPre ++ [ste] with | [one] => one | many => .block many)
          | none => none
        pure [.forStmt i'? none stepAll (.block (guardStmts ++ unwrapBlockStmts b'))]
    | .switchStmt scrut arms =>
      let scrut' ← lowerScalarExpr scrut
      let arms' ← arms.mapM fun arm => do
        pure { arm with body := ← lowerStmtListStd arm.body }
      pure [.switchStmt scrut' arms']
    | .retStmt vals =>
      match vals with
      | [v] =>
        if exprHasSroaResult st v then
          let (_, cs) ← lowerSroaExpr v (st.curRetTy?.bind stdTemplateOfQual?)
          pure [.retStmt cs]
        else
          let expTy? := st.curRetTy?.map QualType.stripRef
          pure [.retStmt [← lowerScalarExprWith expTy? v]]
      | _ =>
        pure [.retStmt (← vals.mapM lowerScalarExpr)]
    | .labelStmt lbl inner =>
      let ss ← lowerStmtListStd [inner]
      match ss with
      | [] => pure [.labelStmt lbl .empty]
      | h :: tl => pure (.labelStmt lbl h :: tl)
    | .assumeStmt c => pure [.assumeStmt (← lowerScalarExpr c)]
    | .checkStmt c ln => pure [.checkStmt (← lowerScalarExpr c) ln]
    | .assertStmt c ln => pure [.assertStmt (← lowerScalarExpr c) ln]
    | .staticAssertStmt c msg => pure [.staticAssertStmt (← lowerScalarExpr c) msg]
    | other => pure [other]
end

private def flattenFnParams (sym : SymbolTable) (params : List ParamDecl) :
    Except String (List ParamDecl × Std.HashMap String (QualType × List String) ×
      Std.HashMap String QualType) := do
  let mut flatParams : List ParamDecl := []
  let mut sroaMap : Std.HashMap String (QualType × List String) := {}
  let mut locMap : Std.HashMap String QualType := {}
  for i in [:params.length] do
    let p := params[i]!
    let baseNm := p.name.getD s!"__p{i}"
    if let some tmplQt := stdTemplateOfQual? p.ty then
      let compTys ← sroaComponents sym p.ty
      let fVars := sroaFieldVarNames baseNm compTys.length
      for (ct, fv) in compTys.zip fVars do
        flatParams := flatParams ++ [{ ty := ct, name := some fv }]
      if let some pnm := p.name then
        sroaMap := sroaMap.insert pnm (tmplQt, fVars)
    else
      validateStdTypesInQual sym p.ty
      flatParams := flatParams ++ [p]
      if let some pnm := p.name then
        locMap := locMap.insert pnm p.ty
  pure (flatParams, sroaMap, locMap)

private def flattenFnRetTy (sym : SymbolTable) (retTy : QualType) : Except String QualType := do
  if isStdSroaQualTy retTy then
    if retTy.isRef then
      throw "returning reference 'T &' to SROA value template (optional/expected/span) is invalid"
    let compTys ← sroaComponents sym retTy
    pure (retQualTypeOfComps compTys)
  else
    validateStdTypesInQual sym retTy
    pure retTy

/-- Pass 5 entry point (returning both lowered `CppUnit` and updated `SymbolTable` so Pass 6
`ConstRef.lowerRefsAndEmitC0` sees exact flattened parameter indices on mixed `span`/`optional` +
`T&` signatures). -/
public def lowerStdTypesWithSym (sym : SymbolTable) (unit : CppUnit) :
    Except String (CppUnit × SymbolTable) := do
  let runPass : LowerStdM (List CppDecl × Std.HashMap String (QualType × List ParamDecl)) := do
    let mut flatSigs : Std.HashMap String (QualType × List ParamDecl) := {}
    -- First pass over decls: precompute flattened signatures while keeping `s.sym.fnByMangled`
    -- unflattened during body SROA lowering so `isStdSroaQualTy fi.retTy` recognizes callees!
    for d in unit.decls do
      match d with
      | .fnDecl fd =>
        if fd.qualClass.isNone then
          let curSym := (← get).sym
          let (flatPs, _, _) ← MonadExcept.ofExcept (flattenFnParams curSym fd.params)
          let flatRet ← MonadExcept.ofExcept (flattenFnRetTy curSym fd.retTy)
          flatSigs := flatSigs.insert fd.name (flatRet, flatPs)
      | _ => pure ()
    -- Second pass: lower struct definitions and function bodies (flushing lazy helpers
    -- immediately before the first caller function so callees-first order holds!)
    let mut structDecls : List CppDecl := []
    let mut bodyDecls : List CppDecl := []
    let mut emittedHelperCount : Nat := 0
    for d in unit.decls do
      match d with
      | .classDecl cd =>
        if cd.isForwardDecl then
          structDecls := structDecls ++ [d]
        else
          let mut newFields : List CppFieldDecl := []
          let mut fieldMap : Std.HashMap String WrapperSpec := {}
          for f in cd.fields do
            if isStdTemplateCppTy f.ty.ty then
              let ws ← ensureWrapperStruct f.ty
              if let some fnm := f.name then
                fieldMap := fieldMap.insert fnm ws
              newFields := newFields ++ [{
                f with ty := { ty := .structTag [ws.structName] false, isConst := f.ty.isConst }
              }]
            else
              let _ ← MonadExcept.ofExcept (validateStdTypesInQual (← get).sym f.ty)
              newFields := newFields ++ [f]
          if !fieldMap.isEmpty then
            modify fun s =>
              { s with structFieldStd := s.structFieldStd.insert cd.name fieldMap }
          structDecls := structDecls ++ [.classDecl { cd with fields := newFields }]
      | .fnDecl fd =>
        if fd.qualClass.isSome then
          bodyDecls := bodyDecls ++ [d]
        else
          let curSym := (← get).sym
          let (flatPs, initSroa, initLocs) ←
            MonadExcept.ofExcept (flattenFnParams curSym fd.params)
          let flatRet ← MonadExcept.ofExcept (flattenFnRetTy curSym fd.retTy)
          match fd.body with
          | none =>
            bodyDecls := bodyDecls ++ [.fnDecl { fd with retTy := flatRet, params := flatPs }]
          | some body =>
            modify fun s =>
              { s with
                curRetTy? := some fd.retTy
                sroaVars := initSroa
                localTypes := initLocs
                preStmts := [] }
            let body' ← lowerStmtListStd body
            let stNow ← get
            let newHelperNames := stNow.helperOrder.drop emittedHelperCount
            emittedHelperCount := stNow.helperOrder.length
            let newHelperDecls := newHelperNames.filterMap fun nm =>
              (stNow.helpers.get? nm).map CppDecl.fnDecl
            bodyDecls := bodyDecls ++ newHelperDecls ++
              [.fnDecl { fd with retTy := flatRet, params := flatPs, body := some body' }]
      | other =>
        bodyDecls := bodyDecls ++ [other]
    let st ← get
    let wrapperDecls := st.wrapperOrder.filterMap fun nm =>
      (st.wrappers.get? nm).map CppDecl.classDecl
    let remHelpers := (st.helperOrder.drop emittedHelperCount).filterMap fun nm =>
      (st.helpers.get? nm).map CppDecl.fnDecl
    pure (wrapperDecls ++ structDecls ++ remHelpers ++ bodyDecls, flatSigs)
  let ((decls', flatSigs), finalSt) ← runPass.run { sym }
  let updatedByMangled := flatSigs.toList.foldl (fun m (nm, (fRet, fPs)) =>
    match m.get? nm with
    | some fi => m.insert nm { fi with retTy := fRet, params := fPs }
    | none => m) finalSt.sym.fnByMangled
  pure ({ decls := decls' }, { finalSt.sym with fnByMangled := updatedByMangled })

/-- Pass 5 entry point returning the lowered `CppUnit` (companion to `lowerStdTypesWithSym`). -/
def lowerStdTypes (sym : SymbolTable) (unit : CppUnit) : Except String CppUnit := do
  let (u, _) ← lowerStdTypesWithSym sym unit
  pure u

end LeanQbe.T.Frontend.C0.Cpp
