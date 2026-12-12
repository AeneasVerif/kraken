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
public import LeanQbe.T.Frontend.C0.Cpp.ClassRaii
public import LeanQbe.T.Frontend.C0.Cpp.OverloadStd
public import LeanQbe.T.Frontend.C0.Cpp.MoveSemHelpers
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# Copyable 8-Byte `.regHandle` RAII Smart Pointers (`CopySem`, `LK-F1`)

Supports Rule-of-Three / Rule-of-Five copyable `.regHandle` RAII classes (matching Lean 4's
`object_ref` / `expr` / `name` / `level`: `.regHandle _` class with `needsDtor = true`,
user-defined non-deleted non-defaulted copy constructor `T(const T &)`, optional user-defined
non-deleted non-defaulted copy assignment `T & operator=(const T &)`, optional move operations,
and destructor `~T()`):

* `collectCopySpecs`: collects copy constructor & copy assignment metadata for every copyable
  `.regHandle` RAII class.
* `checkCopyAssignBodies`: refreshes Pass-3 typechecked copy constructor declarations and field
  defaults, shields `this == &other` / `this != &other` / `return *this;`, and typechecks user
  `operator=(const T &)` bodies.
* `synthesizeAndLowerCopies`: runs right after `MoveSem` lowering and before Pass 4
  (`insertRaiiDtors`), synthesizing `static inline` `<cls>__copy_ctor__val`,
  `<cls>__copy_assign__val`, and `<cls>__copy_assign__mem` helpers and lowering all 7 copy sites
  (direct copy-ctor calls, copy-initialization, by-value arguments, return-by-value,
  copy-assignment, ternary expressions, and short-circuit RHS isolation).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## 1. Predicates, Metadata & Self-Comparison Detection -/

/-- True iff `ci` is a copyable `.regHandle` RAII class (`needsDtor && hasCopyCtor`). -/
def isCopyableRaiiRegHandle (ci : ClassInfo) : Bool :=
  (ci.kind matches .regHandle _) && ci.needsDtor && ci.hasCopyCtor

/-- True iff `ci` is a copy-assignable `.regHandle` RAII class (`needsDtor && hasCopyAssign`). -/
def isCopyAssignableRaiiRegHandle (ci : ClassInfo) : Bool :=
  (ci.kind matches .regHandle _) && ci.needsDtor && ci.hasCopyAssign

/-- True iff `c` is a user-defined (non-deleted, non-defaulted) copy constructor for `clsCanon`. -/
def isUserCopyCtorDecl (clsCanon : String) (c : CtorDecl) : Bool :=
  !c.isDeleted && !c.isDefaulted && isCopyCtorSig clsCanon c.params

/-- True iff `a` is a user-defined (non-deleted, non-defaulted) copy assignment for `clsCanon`. -/
def isUserCopyAssignDecl (sym : SymbolTable) (clsCanon : String) (a : AssignOpDecl) : Bool :=
  !a.isDeleted && !a.isDefaulted && a.param.ty.isRef && isCopyAssignParam sym clsCanon a.param

/-- Copy constructor and copy assignment metadata for a copyable `.regHandle` RAII class. -/
structure ClassCopySpec : Type where
  clsCanon : String
  origCopyCtorMangled : Option String := none
  copyCtorValName : String
  copyAssignValName : String
  copyAssignMemName : String
  copyCtorDecl : Option CtorDecl := none
  copyAssignDecl : Option AssignOpDecl := none
  baseCopyCls? : Option String := none
  delegatesCopyCtor : Bool := false
  delegatesCopyAssign : Bool := false
  usesSelfCmp : Bool := false
  deriving Inhabited

/-- Per-TU table of copyable `.regHandle` RAII classes and their field defaults. -/
structure CopyTable : Type where
  specs : Std.HashMap String ClassCopySpec := {}
  fieldDefaults : Std.HashMap String (List (String × CppExpr)) := {}
  deriving Inhabited

mutual
  private partial def exprHasSelfNe : CppExpr → Bool
    | .stdCall "__cpp_self_ne" [] [] => true
    | .stdCall _ _ as | .call _ _ as | .ctorCall _ as | .tupleLit as => as.any exprHasSelfNe
    | .callExpr c as | .methodCall c _ as | .arrowMethodCall c _ as =>
      exprHasSelfNe c || as.any exprHasSelfNe
    | .cast _ s | .staticCast _ s | .reinterpretCast _ s | .sizeofExpr s
    | .unary _ s | .field s _ | .arrow s _ | .stdMove s | .optSome _ s | .expErr _ _ s =>
      exprHasSelfNe s
    | .expOk _ _ (some s) => exprHasSelfNe s
    | .binary _ l r | .index l r | .spanMake _ l r => exprHasSelfNe l || exprHasSelfNe r
    | .ternary c t f => exprHasSelfNe c || exprHasSelfNe t || exprHasSelfNe f
    | _ => false

  private partial def lvalHasSelfNe : CppLVal → Bool
    | .var _ => false
    | .deref p | .arrow p _ | .exprDot p _ => exprHasSelfNe p
    | .index a i => exprHasSelfNe a || exprHasSelfNe i
    | .dot b _ => lvalHasSelfNe b

  private partial def stmtHasSelfNe : CppStmt → Bool
    | .block ss => ss.any stmtHasSelfNe
    | .decl _ _ (.expr e) | .autoDecl _ _ e | .structBindDecl _ _ _ e
    | .exprStmt e | .assumeStmt e | .checkStmt e _ | .assertStmt e _ => exprHasSelfNe e
    | .decl _ _ (.ctorArgs as) | .ctorDecl _ _ as | .retStmt as => as.any exprHasSelfNe
    | .assign lv _ rhs => lvalHasSelfNe lv || exprHasSelfNe rhs
    | .incDec lv _ => lvalHasSelfNe lv
    | .callStmt tgts _ _ as =>
      tgts.any (fun | .lval lv => lvalHasSelfNe lv | _ => false) || as.any exprHasSelfNe
    | .ifStmt c t e? => exprHasSelfNe c || stmtHasSelfNe t || (e?.any stmtHasSelfNe)
    | .whileStmt c b | .doWhileStmt b c => exprHasSelfNe c || stmtHasSelfNe b
    | .forStmt i? c? st? b =>
      (i?.any stmtHasSelfNe) || (c?.any exprHasSelfNe) ||
      (st?.any stmtHasSelfNe) || stmtHasSelfNe b
    | .switchStmt sc arms =>
      exprHasSelfNe sc || arms.any fun a =>
        a.vals.any exprHasSelfNe || a.body.any stmtHasSelfNe
    | .labelStmt _ inner => stmtHasSelfNe inner
    | _ => false
end

/-! ## 2. Copy Spec Collection (`collectCopySpecs`) -/

private def transparentRegHandleBase? (sym : SymbolTable) (ci : ClassInfo) : Option String :=
  if (ci.kind matches .regHandle _) && ci.needsDtor then
    match ci.fields with
    | [bf] => if bf.name == "__base" then classNameOfQualType? sym bf.ty else none
    | _ => none
  else none

/-- Collect copy constructor and copy assignment specs for all copyable `.regHandle` RAII
classes in `classes`. -/
def collectCopySpecs (sym : SymbolTable) (classes : List ClassDecl) :
    Except String CopyTable := do
  let sortedClasses := (classes.toArray.qsort fun a b =>
    let da := ((sym.classes.get? a.name).map (·.ancestors.length)).getD 0
    let db := ((sym.classes.get? b.name).map (·.ancestors.length)).getD 0
    da < db).toList
  let mut specs : Std.HashMap String ClassCopySpec := {}
  let mut fieldDefs : Std.HashMap String (List (String × CppExpr)) := {}
  for cd in sortedClasses do
    if cd.isForwardDecl then continue
    let some ci := sym.classes.get? cd.name | continue
    if isCopyableRaiiRegHandle ci then
      let baseCopyCls? := transparentRegHandleBase? sym ci
      let expCc? := cd.ctors.find? (isUserCopyCtorDecl cd.name)
      if let some cc := expCc? then
        if cc.body.isNone then
          throw (s!"copy constructor '{cd.name}(const {cd.name} &)' " ++
            "is declared without a definition")
      let ccInfo? := ci.ctors.find? fun c => !c.isDeleted && isCopyCtorSig cd.name c.params
      let expCa? := cd.assignOps.find? (isUserCopyAssignDecl sym cd.name)
      let delegatesCopyCtor := expCc?.isNone && baseCopyCls?.isSome
      let delegatesCopyAssign := expCa?.isNone && ci.hasCopyAssign && baseCopyCls?.isSome
      let mut usesSelfCmp := false
      if let some ca := expCa? then
        match ca.body with
        | none =>
          throw (s!"copy assignment '{cd.name}::operator=(const {cd.name} &)' " ++
            "is declared without a definition")
        | some rawBody =>
          let pNm := ca.param.name.getD "other"
          let shielded := rawBody.map (shieldAssignOpStmt pNm)
          usesSelfCmp := shielded.any stmtHasSelfNe
      else if delegatesCopyAssign then
        if let some baseCls := baseCopyCls? then
          if let some baseSpec := specs.get? baseCls then
            usesSelfCmp := baseSpec.usesSelfCmp
      specs := specs.insert cd.name {
        clsCanon := cd.name
        origCopyCtorMangled := ccInfo?.map (·.mangledName)
        copyCtorValName := s!"{cd.name}__copy_ctor__val"
        copyAssignValName := s!"{cd.name}__copy_assign__val"
        copyAssignMemName := s!"{cd.name}__copy_assign__mem"
        copyCtorDecl := expCc?
        copyAssignDecl := expCa?
        baseCopyCls?, delegatesCopyCtor, delegatesCopyAssign
        usesSelfCmp
      }
      if !cd.fieldDefaults.isEmpty then
        fieldDefs := fieldDefs.insert cd.name cd.fieldDefaults
  pure { specs, fieldDefaults := fieldDefs }

/-! ## 3. Typechecking Copy-Assignment Bodies (`checkCopyAssignBodies`) -/

/-- Refresh Pass-3 typechecked copy constructors and field defaults, and typecheck all user
`operator=(const T &)` bodies with self-comparison shielding. -/
def checkCopyAssignBodies (hooks : ResolveHooks) (sym : SymbolTable) (unit : CppUnit)
    (ct : CopyTable) : Except String CopyTable := do
  let mut specs := ct.specs
  let mut fieldDefs := ct.fieldDefaults
  for d in unit.decls do
    if let .classDecl cd := d then
      if !cd.isForwardDecl then
        if !cd.fieldDefaults.isEmpty then
          fieldDefs := fieldDefs.insert cd.name cd.fieldDefaults
        if let some ci := sym.classes.get? cd.name then
          if let some spec0 := specs.get? cd.name then
            let checkedCc? := cd.ctors.find? (isUserCopyCtorDecl cd.name)
            let mut spec := {
              spec0 with copyCtorDecl := checkedCc?.orElse fun () => spec0.copyCtorDecl
            }
            if let some aop := spec.copyAssignDecl then
              match aop.body with
              | none =>
                throw (s!"copy assignment '{cd.name}::operator=(const {cd.name} &)' " ++
                  "is declared without a definition")
              | some rawBody =>
                let pNm := aop.param.name.getD "other"
                let shielded := rawBody.map (shieldAssignOpStmt pNm)
                let us := (sym.activeUsings ci.nsPath).merge { typeAliases := ci.typeAliases }
                let aopHooks := ResolveHooks.compose {
                  resolveSpecialExpr := fun _ _ e =>
                    match e with
                    | .stdCall "__cpp_self_ne" [] [] =>
                      pure (some { expr := e, ty := QualType.plain .bool })
                    | _ => pure none
                } hooks
                let ctx : CheckCtx := {
                  sym, curNs := ci.nsPath, curUsings := us
                  enclosingClass := some ci.canonName, thisIsConst := false
                  retTy := QualType.plain .void
                  locals := [{
                    name := pNm, ty := aop.param.ty, isLVal := true
                    isMemBacked := false, isParam := true
                  }]
                }
                let (checkedBody, _) ← checkStmtList aopHooks ctx shielded
                let usesSelfCmp := checkedBody.any stmtHasSelfNe
                spec := {
                  spec with
                  copyAssignDecl := some { aop with body := some checkedBody }
                  usesSelfCmp
                }
            specs := specs.insert cd.name spec
  pure { ct with specs, fieldDefaults := fieldDefs }

/-! ## 4. Part A: Helper Synthesis (`__copy_ctor__val`, `__copy_assign__val/mem`) -/

private structure CopyRewriteCfg where
  clsCanon : String
  thisVar : String
  otherOrig : String
  otherNew : String
  selfNeVar? : Option String := none
  markDeadThisOnRet : Bool := false

mutual
  private partial def rewriteCopyHelperExpr (cfg : CopyRewriteCfg)
      (shadowed : Std.HashSet String) (e : CppExpr) : Except String CppExpr := do
    let go := rewriteCopyHelperExpr cfg shadowed
    match e with
    | .stdCall "__cpp_self_ne" [] [] =>
      match cfg.selfNeVar? with
      | some sv => pure (.var sv)
      | none => pure (.boolLit true)
    | .var nm =>
      if nm == cfg.otherOrig && !shadowed.contains nm then pure (.var cfg.otherNew)
      else pure (.var nm)
    | .unary .deref .thisExpr => pure (.var cfg.thisVar)
    | .arrow .thisExpr fld => pure (.field (.var cfg.thisVar) fld)
    | .arrowMethodCall .thisExpr m as =>
      pure (.methodCall (.var cfg.thisVar) m (← as.mapM go))
    | .thisExpr =>
      throw (s!"bare 'this' pointer is unsupported inside copy constructor/assignment " ++
        s!"of register-handle class '{cfg.clsCanon}' " ++
        "(use 'this->field', '*this', or 'this != &other')")
    | .cast t s => pure (.cast t (← go s))
    | .staticCast t s => pure (.staticCast t (← go s))
    | .reinterpretCast t s => pure (.reinterpretCast t (← go s))
    | .sizeofExpr s => pure (.sizeofExpr (← go s))
    | .unary op s => pure (.unary op (← go s))
    | .binary op l r => pure (.binary op (← go l) (← go r))
    | .ternary c t f => pure (.ternary (← go c) (← go t) (← go f))
    | .field b fld => pure (.field (← go b) fld)
    | .arrow p fld => pure (.arrow (← go p) fld)
    | .index a i => pure (.index (← go a) (← go i))
    | .call fn isG as => pure (.call fn isG (← as.mapM go))
    | .callExpr c as => pure (.callExpr (← go c) (← as.mapM go))
    | .methodCall o m as => pure (.methodCall (← go o) m (← as.mapM go))
    | .arrowMethodCall p m as => pure (.arrowMethodCall (← go p) m (← as.mapM go))
    | .ctorCall ty as => pure (.ctorCall ty (← as.mapM go))
    | .stdMove s => pure (.stdMove (← go s))
    | .stdCall fn ts as => pure (.stdCall fn ts (← as.mapM go))
    | .optSome t? v => pure (.optSome t? (← go v))
    | .expOk o? e? v? => pure (.expOk o? e? (← v?.mapM go))
    | .expErr o? e? v => pure (.expErr o? e? (← go v))
    | .spanMake t? p n => pure (.spanMake t? (← go p) (← go n))
    | .tupleLit es => pure (.tupleLit (← es.mapM go))
    | other => pure other

  private partial def rewriteCopyHelperLVal (cfg : CopyRewriteCfg)
      (shadowed : Std.HashSet String) (lv : CppLVal) : Except String CppLVal := do
    let ge := rewriteCopyHelperExpr cfg shadowed
    let gl := rewriteCopyHelperLVal cfg shadowed
    match lv with
    | .var nm =>
      if nm == cfg.otherOrig && !shadowed.contains nm then pure (.var cfg.otherNew)
      else pure (.var nm)
    | .deref .thisExpr => pure (.var cfg.thisVar)
    | .arrow .thisExpr fld => pure (.dot (.var cfg.thisVar) fld)
    | .deref p => pure (.deref (← ge p))
    | .arrow p fld => pure (.arrow (← ge p) fld)
    | .index a i => pure (.index (← ge a) (← ge i))
    | .dot b fld => pure (.dot (← gl b) fld)
    | .exprDot b fld => pure (.exprDot (← ge b) fld)

  private partial def rewriteCopyHelperStmtList (cfg : CopyRewriteCfg)
      (shadowed0 : Std.HashSet String) (ss : List CppStmt) : Except String (List CppStmt) := do
    let mut sh := shadowed0
    let mut out : List CppStmt := []
    for s in ss do
      let (s', sh') ← rewriteCopyHelperStmt cfg sh s
      sh := sh'
      out := out ++ [s']
    pure out

  private partial def rewriteCopyHelperStmt (cfg : CopyRewriteCfg)
      (shadowed : Std.HashSet String) (s : CppStmt) :
      Except String (CppStmt × Std.HashSet String) := do
    let ge := rewriteCopyHelperExpr cfg shadowed
    let gl := rewriteCopyHelperLVal cfg shadowed
    let mkRetThis : CppStmt :=
      if cfg.markDeadThisOnRet then
        .block [mkMarkDead cfg.thisVar, .retStmt [.var cfg.thisVar]]
      else .retStmt [.var cfg.thisVar]
    match s with
    | .block ss => pure (.block (← rewriteCopyHelperStmtList cfg shadowed ss), shadowed)
    | .decl ty nm init =>
      let init' ← match init with
        | .zeroInit => pure CppInitVal.zeroInit
        | .expr e => pure (.expr (← ge e))
        | .ctorArgs as => pure (.ctorArgs (← as.mapM ge))
      pure (.decl ty nm init', shadowed.insert nm)
    | .autoDecl ty nm e => pure (.autoDecl ty nm (← ge e), shadowed.insert nm)
    | .structBindDecl isC isR vars e =>
      let sh' := vars.foldl (fun acc v => if v.isDiscard then acc else acc.insert v.name) shadowed
      pure (.structBindDecl isC isR vars (← ge e), sh')
    | .ctorDecl ty nm as => pure (.ctorDecl ty nm (← as.mapM ge), shadowed.insert nm)
    | .assign lv op? rhs => pure (.assign (← gl lv) op? (← ge rhs), shadowed)
    | .incDec lv isInc => pure (.incDec (← gl lv) isInc, shadowed)
    | .exprStmt e => pure (.exprStmt (← ge e), shadowed)
    | .callStmt tgts fn isG args =>
      let mut tgts' : List CppCallTarget := []
      let mut sh' := shadowed
      for t in tgts do
        match t with
        | .lval lv => tgts' := tgts' ++ [.lval (← gl lv)]
        | .decl dty nm =>
          tgts' := tgts' ++ [.decl dty nm]
          sh' := sh'.insert nm
        | .discard => tgts' := tgts' ++ [.discard]
      pure (.callStmt tgts' fn isG (← args.mapM ge), sh')
    | .ifStmt c t e? =>
      let t' := (← rewriteCopyHelperStmt cfg shadowed t).1
      let e'? ← e?.mapM fun el => do pure (← rewriteCopyHelperStmt cfg shadowed el).1
      pure (.ifStmt (← ge c) t' e'?, shadowed)
    | .whileStmt c b =>
      pure (.whileStmt (← ge c) (← rewriteCopyHelperStmt cfg shadowed b).1, shadowed)
    | .doWhileStmt b c =>
      pure (.doWhileStmt (← rewriteCopyHelperStmt cfg shadowed b).1 (← ge c), shadowed)
    | .forStmt i? c? st? b =>
      let (i'?, forSh) ← match i? with
        | none => pure (none, shadowed)
        | some (.block ss) =>
          let mut ss' : List CppStmt := []
          let mut sh' := shadowed
          for x in ss do
            let (x', sh1) ← rewriteCopyHelperStmt cfg sh' x
            ss' := ss' ++ [x']
            sh' := sh1
          pure (some (.block ss'), sh')
        | some i =>
          let (i', sh') ← rewriteCopyHelperStmt cfg shadowed i
          pure (some i', sh')
      let c'? ← c?.mapM (rewriteCopyHelperExpr cfg forSh)
      let st'? ← st?.mapM fun stS => do pure (← rewriteCopyHelperStmt cfg forSh stS).1
      let b' := (← rewriteCopyHelperStmt cfg forSh b).1
      pure (.forStmt i'? c'? st'? b', shadowed)
    | .switchStmt sc arms =>
      let arms' ← arms.mapM fun a => do
        pure {
          a with
          vals := ← a.vals.mapM ge
          body := ← rewriteCopyHelperStmtList cfg shadowed a.body
        }
      pure (.switchStmt (← ge sc) arms', shadowed)
    | .retStmt [] | .retStmt [.unary .deref .thisExpr] => pure (mkRetThis, shadowed)
    | .retStmt vs => pure (.retStmt (← vs.mapM ge), shadowed)
    | .labelStmt l inner =>
      let (inner', sh') ← rewriteCopyHelperStmt cfg shadowed inner
      pure (.labelStmt l inner', sh')
    | .assumeStmt c => pure (.assumeStmt (← ge c), shadowed)
    | .checkStmt c ln => pure (.checkStmt (← ge c) ln, shadowed)
    | .assertStmt c ln => pure (.assertStmt (← ge c) ln, shadowed)
    | other => pure (other, shadowed)
end

private def synthesizeCopyHelpers (sym0 : SymbolTable) (ct : CopyTable) :
    Except String (List CppDecl × SymbolTable × Std.HashSet String × Std.HashSet String) := do
  let mut sym := sym0
  let mut decls : List CppDecl := []
  let mut synthFns : Std.HashSet String := {}
  let mut skipLowerFns : Std.HashSet String := {}
  let otherCpin := "other__cpin"
  let thisCpin := "c0_this__cpin"
  let sortedSpecs := (ct.specs.toList.toArray.qsort fun (a, _) (b, _) =>
    let da := ((sym0.classes.get? a).map (·.ancestors.length)).getD 0
    let db := ((sym0.classes.get? b).map (·.ancestors.length)).getD 0
    da < db).toList
  for (clsCanon, spec) in sortedSpecs do
    let some ci := sym.classes.get? clsCanon | continue
    let clsTy := QualType.plain (.structTag [clsCanon] false)
    let clsPtrTy := QualType.plain (.ptr clsTy)
    let ccParams : List ParamDecl := [{ ty := clsTy, name := some otherCpin }]
    if let some cc := spec.copyCtorDecl then
      let otherOrig := (cc.params.head?.bind (·.name)).getD "other"
      let cfg : CopyRewriteCfg := {
        clsCanon, thisVar := "c0_this", otherOrig, otherNew := otherCpin
        selfNeVar? := none, markDeadThisOnRet := true
      }
      let fieldDefs := ct.fieldDefaults.getD clsCanon []
      let mut initStmts : List CppStmt := []
      for fi in ci.fields do
        if fi.name == "__vtag" then continue
        let mi? := cc.inits.find? (·.fieldName == fi.name)
        let defE? := (fieldDefs.find? (·.1 == fi.name)).map (·.2)
        let initVal? := (mi?.bind (·.args.head?)).orElse fun () => defE?
        if let some ie := initVal? then
          let ie' ← rewriteCopyHelperExpr cfg {} ie
          let ieFinal := match nonUnionClassOfQualType? sym fi.ty, ie' with
            | some subCls, .call [cm] isG cargs =>
              if (findCtorByMangled sym cm).isSome || cm == s!"{subCls}__ctor" then
                .call [s!"{cm}__val"] isG cargs
              else ie'
            | _, _ => ie'
          initStmts := initStmts ++ [.assign (.dot (.var "c0_this") fi.name) none ieFinal]
      let bodyStmts ← rewriteCopyHelperStmtList cfg {} (cc.body.getD [])
      let stmts0 := [.decl clsTy "c0_this" .zeroInit] ++ initStmts ++ bodyStmts
      let stmts :=
        if cppBlockMayFallThrough stmts0 then
          stmts0 ++ [mkMarkDead "c0_this", .retStmt [.var "c0_this"]]
        else stmts0
      let ccFn : FnDecl := {
        name := spec.copyCtorValName, isStatic := true, isInline := true
        retTy := clsTy, params := ccParams, body := some stmts
      }
      decls := decls ++ [.fnDecl ccFn]
      synthFns := synthFns.insert spec.copyCtorValName
      sym := {
        sym with
        fnByMangled := sym.fnByMangled.insert spec.copyCtorValName {
          mangledName := spec.copyCtorValName, stem := spec.copyCtorValName
          nsPath := ci.nsPath, rawName := spec.copyCtorValName
          retTy := clsTy, params := ccParams
          isStatic := true, isInline := true, hasDef := true
        }
      }
    else if spec.delegatesCopyCtor then
      if let some baseCls := spec.baseCopyCls? then
        if let some baseSpec := ct.specs.get? baseCls then
          let stmts : List CppStmt := [
            .decl clsTy "c0_this" .zeroInit,
            .assign (.dot (.var "c0_this") "__base") none
              (.call [baseSpec.copyCtorValName] true [.field (.var otherCpin) "__base"]),
            mkMarkDead "c0_this",
            .retStmt [.var "c0_this"]
          ]
          let ccFn : FnDecl := {
            name := spec.copyCtorValName, isStatic := true, isInline := true
            retTy := clsTy, params := ccParams, body := some stmts
          }
          decls := decls ++ [.fnDecl ccFn]
          synthFns := synthFns.insert spec.copyCtorValName
          skipLowerFns := skipLowerFns.insert spec.copyCtorValName
          sym := {
            sym with
            fnByMangled := sym.fnByMangled.insert spec.copyCtorValName {
              mangledName := spec.copyCtorValName, stem := spec.copyCtorValName
              nsPath := ci.nsPath, rawName := spec.copyCtorValName
              retTy := clsTy, params := ccParams
              isStatic := true, isInline := true, hasDef := true
            }
          }
    let selfParam : List ParamDecl :=
      if spec.usesSelfCmp then [{ ty := QualType.plain .bool, name := some "__self_ne" }]
      else []
    let valParams : List ParamDecl :=
      [{ ty := clsTy, name := some thisCpin }, { ty := clsTy, name := some otherCpin }] ++
      selfParam
    let memParams : List ParamDecl :=
      [{ ty := clsPtrTy, name := some "c0_this" }, { ty := clsTy, name := some otherCpin }] ++
      selfParam
    let callArgs : List CppExpr :=
      [.unary .deref (.var "c0_this"), .var otherCpin] ++
      (if spec.usesSelfCmp then [.var "__self_ne"] else [])
    let emitAssignPair := fun (valBody : List CppStmt) (skipValLower : Bool) =>
      let caValFn : FnDecl := {
        name := spec.copyAssignValName, isStatic := true, isInline := true
        retTy := clsTy, params := valParams, body := some valBody
      }
      let caMemFn : FnDecl := {
        name := spec.copyAssignMemName, isStatic := true, isInline := true
        retTy := QualType.plain .void, params := memParams
        body := some [.assign (.deref (.var "c0_this")) none
          (.call [spec.copyAssignValName] true callArgs)]
      }
      let byM := sym.fnByMangled
        |>.insert spec.copyAssignValName {
          mangledName := spec.copyAssignValName, stem := spec.copyAssignValName
          nsPath := ci.nsPath, rawName := spec.copyAssignValName
          retTy := clsTy, params := valParams
          isStatic := true, isInline := true, hasDef := true
        }
        |>.insert spec.copyAssignMemName {
          mangledName := spec.copyAssignMemName, stem := spec.copyAssignMemName
          nsPath := ci.nsPath, rawName := spec.copyAssignMemName
          retTy := QualType.plain .void, params := memParams
          isStatic := true, isInline := true, hasDef := true
        }
      let sl0 := skipLowerFns.insert spec.copyAssignMemName
      let sl1 := if skipValLower then sl0.insert spec.copyAssignValName else sl0
      (decls ++ [.fnDecl caValFn, .fnDecl caMemFn],
       { sym with fnByMangled := byM },
       (synthFns.insert spec.copyAssignValName).insert spec.copyAssignMemName,
       sl1)
    if let some aop := spec.copyAssignDecl then
      let otherOrig := aop.param.name.getD "other"
      let selfNeVar? := if spec.usesSelfCmp then some "__self_ne" else none
      let cfg : CopyRewriteCfg := {
        clsCanon, thisVar := thisCpin, otherOrig, otherNew := otherCpin
        selfNeVar?, markDeadThisOnRet := false
      }
      let body0 ← rewriteCopyHelperStmtList cfg {} (aop.body.getD [])
      let body :=
        if cppBlockMayFallThrough body0 then body0 ++ [.retStmt [.var thisCpin]] else body0
      let (d', s', sf', sl') := emitAssignPair body false
      decls := d'; sym := s'; synthFns := sf'; skipLowerFns := sl'
    else if spec.delegatesCopyAssign then
      if let some baseCls := spec.baseCopyCls? then
        if let some baseSpec := ct.specs.get? baseCls then
          let baseArgs : List CppExpr :=
            [.field (.var thisCpin) "__base", .field (.var otherCpin) "__base"] ++
            (if spec.usesSelfCmp then [.var "__self_ne"] else [])
          let body : List CppStmt := [
            .assign (.dot (.var thisCpin) "__base") none
              (.call [baseSpec.copyAssignValName] true baseArgs),
            .retStmt [.var thisCpin]
          ]
          let (d', s', sf', sl') := emitAssignPair body true
          decls := d'; sym := s'; synthFns := sf'; skipLowerFns := sl'
  pure (decls, sym, synthFns, skipLowerFns)

/-! ## 5. Part B: Copy Lowering Across All Bodies (`CopyLowerM`) -/

private structure CopyLowerState where
  sym : SymbolTable
  ct : CopyTable
  synthFns : Std.HashSet String := {}
  origCopyCtorMap : Std.HashMap String ClassCopySpec := {}
  origCopyCtorValMap : Std.HashMap String ClassCopySpec := {}
  enclosingClass? : Option String := none
  thisIsConst : Bool := false
  retTy : QualType := QualType.plain .void
  freshId : Nat := 0
  localTys : Std.HashMap String QualType := {}
  addrTakenLocals : Std.HashSet String := {}
  preStmts : List CppStmt := []
  liveTemps : List (String × String) := []
  lastMarkDead? : Option String := none

private abbrev CopyLowerM := StateT CopyLowerState (Except String)

private def freshCopyTmp (pfx : String) : CopyLowerM String := do
  let st ← get
  set { st with freshId := st.freshId + 1 }
  pure s!"__cp_{pfx}_{st.freshId}"

private def registerCopyLocal (nm : String) (ty : QualType) : CopyLowerM Unit :=
  modify fun st => { st with localTys := st.localTys.insert nm ty }

private def emitCopyPre (s : CppStmt) : CopyLowerM Unit :=
  modify fun st => { st with preStmts := st.preStmts ++ [s] }

private def recordLiveCopyTemp (tmpNm : String) (dtorMangled : String) : CopyLowerM Unit :=
  modify fun st => { st with liveTemps := st.liveTemps ++ [(tmpNm, dtorMangled)] }

private def withIsolatedCopyPre {α : Type} (act : CopyLowerM α) :
    CopyLowerM (List CppStmt × List (String × String) × α) := do
  let st0 ← get
  set { st0 with preStmts := [], liveTemps := [] }
  let res ← act
  let st1 ← get
  set { st1 with preStmts := st0.preStmts, liveTemps := st0.liveTemps }
  pure (st1.preStmts, st1.liveTemps, res)

private def copySpecOfQualType? (st : CopyLowerState) (qt : QualType) : Option ClassCopySpec :=
  if qt.isAnyRef then none
  else (classNameOfQualType? st.sym qt).bind st.ct.specs.get?

private def isDtorCallName (sym : SymbolTable) (fn : String) : Bool :=
  (findClassByDtorMangled sym fn).isSome ||
  fn.endsWith "__dtor" || fn.endsWith "__dtor__val" ||
  fn.endsWith "__dtor__mem" || fn.endsWith "__dtor__sroa"

private def isOwnedTransferTempVar (nm : String) : Bool :=
  nm.endsWith "__mvin" ||
  nm.startsWith "__cpp_mv_xfer_" || nm.startsWith "__cpp_mv_shad_" ||
  nm.startsWith "__cpp_mv_retmv_" || nm.startsWith "__cpp_mv_init_" ||
  nm.startsWith "__cpp_mv_sub_" || nm.startsWith "__cpp_mv_arhs_" ||
  nm.startsWith "__cp_tern_" || nm.startsWith "__cp_vo_"

private partial def exprRootVar? : CppExpr → Option String
  | .var nm => some nm
  | .field b _ => exprRootVar? b
  | _ => none

private partial def lvalRootVar? : CppLVal → Option String
  | .var nm => some nm
  | .dot b _ => lvalRootVar? b
  | _ => none

private def sharesRootVar (lv : CppLVal) (e : CppExpr) : Bool :=
  match lvalRootVar? lv, exprRootVar? e with
  | some a, some b => a == b
  | _, _ => false

private def isCopyableValExprLVal (st : CopyLowerState) (e : CppExpr) : Bool :=
  match e with
  | .var nm =>
    if isOwnedTransferTempVar nm then false
    else isSyntacticLValIn st.sym st.enclosingClass? st.thisIsConst st.localTys e
  | _ => isSyntacticLValIn st.sym st.enclosingClass? st.thisIsConst st.localTys e

private def isCopyVarMemBacked (st : CopyLowerState) (nm : String) : Bool :=
  match st.localTys.get? nm with
  | some ty => ty.isAnyRef || st.addrTakenLocals.contains nm
  | none => true

private partial def isCopyExprMemLVal (st : CopyLowerState) (e : CppExpr) : Bool :=
  match e with
  | .var nm => isCopyVarMemBacked st nm
  | .unary .deref _ | .arrow _ _ | .index _ _ => true
  | .field b _ => isCopyExprMemLVal st b
  | .stdCall "__cpp_span_idx" _ _ | .stdCall "__cpp_span_at" _ _ => true
  | _ => (exprRetRefTyIn? st.sym st.enclosingClass? st.thisIsConst st.localTys e).isSome

private def wrapIfLValCopy (clsCanon : String) (e' : CppExpr) : CopyLowerM CppExpr := do
  let st ← get
  if let some spec := st.ct.specs.get? clsCanon then
    if isCopyableValExprLVal st e' then
      return .call [spec.copyCtorValName] true [e']
  pure e'

private def wrapIfLValStdCopy (stdTy : QualType) (e' : CppExpr) : CopyLowerM CppExpr := do
  let st ← get
  if !stdTy.isAnyRef && stdTyIsCopyableRaii st.sym stdTy then
    if isCopyableValExprLVal st e' then
      return .stdCall "__cpp_std_copy" [{ stdTy with isConst := false }] [e']
  pure e'

private def emitCondWithTemps (cPre : List CppStmt) (cTemps : List (String × String))
    (c' : CppExpr) : CopyLowerM CppExpr := do
  if cTemps.isEmpty then
    for s in cPre do emitCopyPre s
    pure c'
  else
    let tc ← freshCopyTmp "tc"
    emitCopyPre (.decl (QualType.plain .bool) tc (.expr (.boolLit false)))
    emitCopyPre (.block (cPre ++ [.assign (.var tc) none c'] ++ emitLiveTempCleanups cTemps))
    pure (.var tc)

private def buildCopyHoistedWhile (cPre : List CppStmt) (cTemps : List (String × String))
    (c' : CppExpr) (b' : CppStmt) : CopyLowerM CppStmt := do
  if cPre.isEmpty && cTemps.isEmpty then pure (.whileStmt c' b')
  else
    let cv ← freshCopyTmp "wc"
    let evalBlk := CppStmt.block
      (cPre ++ [.assign (.var cv) none c'] ++ emitLiveTempCleanups cTemps)
    let guard := CppStmt.ifStmt (.unary .lognot (.var cv)) (.block [.breakStmt]) none
    let bodyBlk := match b' with | .block _ => b' | one => .block [one]
    pure (.whileStmt (.boolLit true)
      (.block [.decl (QualType.plain .bool) cv (.expr (.boolLit false)),
        evalBlk, guard, bodyBlk]))

private def buildCopyHoistedDoWhile (b' : CppStmt) (cPre : List CppStmt)
    (cTemps : List (String × String)) (c' : CppExpr) : CopyLowerM CppStmt := do
  if cPre.isEmpty && cTemps.isEmpty then pure (.doWhileStmt b' c')
  else
    let cv ← freshCopyTmp "dwc"
    let declC := CppStmt.decl (QualType.plain .bool) cv (.expr (.boolLit false))
    let evalBlk := CppStmt.block
      (cPre ++ [.assign (.var cv) none c'] ++ emitLiveTempCleanups cTemps)
    let bodyBlk := match b' with | .block _ => b' | one => .block [one]
    if stmtHasUnnestedContinue b' then
      let lbl ← freshCopyTmp "dwl"
      let b2 := rewriteUnnestedContinue lbl bodyBlk
      pure (.block [declC, .doWhileStmt (.block [b2, .labelStmt lbl .empty, evalBlk]) (.var cv)])
    else
      pure (.block [declC, .doWhileStmt (.block [bodyBlk, evalBlk]) (.var cv)])

private def buildCopyHoistedFor (i'? : Option CppStmt) (cPre : List CppStmt)
    (cTemps : List (String × String)) (c'? : Option CppExpr) (st'? : Option CppStmt)
    (b' : CppStmt) : CopyLowerM CppStmt := do
  if cPre.isEmpty && cTemps.isEmpty then
    pure (.forStmt i'? c'? st'? b')
  else
    let condStmts ← match c'? with
      | some ce =>
        let cv ← freshCopyTmp "fc"
        let declC := CppStmt.decl (QualType.plain .bool) cv (.expr (.boolLit false))
        let evalBlk := CppStmt.block
          (cPre ++ [.assign (.var cv) none ce] ++ emitLiveTempCleanups cTemps)
        let guard := CppStmt.ifStmt (.unary .lognot (.var cv)) (.block [.breakStmt]) none
        pure [declC, evalBlk, guard]
      | none => pure []
    let bodyBlk := match b' with | .block _ => b' | one => .block [one]
    pure (.forStmt i'? none st'? (.block (condStmts ++ [bodyBlk])))

mutual
  /-- Lower an expression expected to produce an owned by-value copyable `.regHandle` `clsCanon`
  (copying lvalues via `copyCtorValName` and hoisting ternaries into a consumed temporary). -/
  private partial def lowerCopyValArg (clsCanon : String) (e : CppExpr) : CopyLowerM CppExpr := do
    match e with
    | .var nm =>
      if isOwnedTransferTempVar nm then pure (.var nm)
      else wrapIfLValCopy clsCanon (.var nm)
    | .ternary c t f =>
      let (cPre, cTemps, c') ← withIsolatedCopyPre (lowerCopyExpr false c)
      let condE ← emitCondWithTemps cPre cTemps c'
      let (tPre, tTemps, tVal) ← withIsolatedCopyPre (lowerCopyValArg clsCanon t)
      let (fPre, fTemps, fVal) ← withIsolatedCopyPre (lowerCopyValArg clsCanon f)
      let clsTy := QualType.plain (.structTag [clsCanon] false)
      let tmp ← freshCopyTmp "tern"
      registerCopyLocal tmp clsTy
      emitCopyPre (.decl clsTy tmp .zeroInit)
      emitCopyPre (.ifStmt condE
        (.block (tPre ++ [.assign (.var tmp) none tVal] ++ emitLiveTempCleanups tTemps))
        (some (.block (fPre ++ [.assign (.var tmp) none fVal] ++ emitLiveTempCleanups fTemps))))
      emitCopyPre (mkMarkDead tmp)
      pure (.var tmp)
    | _ =>
      let e' ← lowerCopyExpr true e
      wrapIfLValCopy clsCanon e'

  private partial def lowerCopyStdValArg (stdTy : QualType) (e : CppExpr) :
      CopyLowerM CppExpr := do
    let st ← get
    let plainTy := { stdTy.stripRef with isConst := false }
    match e with
    | .var nm =>
      if isOwnedTransferTempVar nm || st.lastMarkDead? == some nm then pure (.var nm)
      else wrapIfLValStdCopy plainTy (.var nm)
    | .ternary c t f =>
      let (cPre, cTemps, c') ← withIsolatedCopyPre (lowerCopyExpr false c)
      let condE ← emitCondWithTemps cPre cTemps c'
      let (tPre, tTemps, tVal) ← withIsolatedCopyPre (lowerCopyStdValArg plainTy t)
      let (fPre, fTemps, fVal) ← withIsolatedCopyPre (lowerCopyStdValArg plainTy f)
      let tmp ← freshCopyTmp "tern"
      registerCopyLocal tmp plainTy
      emitCopyPre (.decl plainTy tmp .zeroInit)
      emitCopyPre (.ifStmt condE
        (.block (tPre ++ [.assign (.var tmp) none tVal] ++ emitLiveTempCleanups tTemps))
        (some (.block (fPre ++ [.assign (.var tmp) none fVal] ++ emitLiveTempCleanups fTemps))))
      emitCopyPre (mkMarkDead tmp)
      pure (.var tmp)
    | _ =>
      let e' ← lowerCopyExpr true e
      wrapIfLValStdCopy plainTy e'

  private partial def lowerCallArgsWithParams (params : List ParamDecl) (skipFirst : Bool)
      (args : List CppExpr) : CopyLowerM (List CppExpr) := do
    let st ← get
    let (prefixArgs, restArgs) :=
      if skipFirst then (args.take 1, args.drop 1) else ([], args)
    let mut out : List CppExpr := []
    for a in prefixArgs do
      out := out ++ [← lowerCopyExpr false a]
    for (idx, a) in (List.range restArgs.length).zip restArgs do
      let a' ← match params[idx]? with
        | some p =>
          match copySpecOfQualType? st p.ty with
          | some spec => lowerCopyValArg spec.clsCanon a
          | none =>
            if !p.ty.isAnyRef && stdTyIsCopyableRaii st.sym p.ty then
              lowerCopyStdValArg p.ty a
            else lowerCopyExpr false a
        | none => lowerCopyExpr false a
      out := out ++ [a']
    pure out

  private partial def lowerCopyExpr (consume : Bool) (e : CppExpr) : CopyLowerM CppExpr := do
    let st ← get
    match e with
    | .call [fn] isG [arg] =>
      if let some spec := st.origCopyCtorValMap.get? fn then
        let arg' ← lowerCopyExpr false arg
        return .call [spec.copyCtorValName] true [arg']
      if st.synthFns.contains fn || isDtorCallName st.sym fn then
        return .call [fn] isG [← lowerCopyExpr false arg]
      match lookupCallTargetParams st.sym st.enclosingClass? st.thisIsConst
          st.localTys fn [arg] with
      | some (skipFirst, params) =>
        pure (.call [fn] isG (← lowerCallArgsWithParams params skipFirst [arg]))
      | none =>
        if fn.startsWith fnCallSentinelPfx then
          throw "cannot resolve function-pointer call signature for copy lowering"
        pure (.call [fn] isG [← lowerCopyExpr false arg])
    | .call [fn] isG args =>
      if st.synthFns.contains fn || isDtorCallName st.sym fn then
        return .call [fn] isG (← args.mapM (lowerCopyExpr false))
      match lookupCallTargetParams st.sym st.enclosingClass? st.thisIsConst st.localTys fn args with
      | some (skipFirst, params) =>
        pure (.call [fn] isG (← lowerCallArgsWithParams params skipFirst args))
      | none =>
        if fn.startsWith fnCallSentinelPfx then
          throw "cannot resolve function-pointer call signature for copy lowering"
        pure (.call [fn] isG (← args.mapM (lowerCopyExpr false)))
    | .call fn isG as =>
      pure (.call fn isG (← as.mapM (lowerCopyExpr false)))
    | .callExpr callee as =>
      let callee' ← lowerCopyExpr false callee
      pure (.callExpr callee' (← as.mapM (lowerCopyExpr false)))
    | .methodCall o m args =>
      let o' ← lowerCopyExpr false o
      let realM := (parseVirtDispatchTag? m).map (·.2) |>.getD m
      let args' ← match findMethodByMangled st.sym realM with
        | some (_, mi) => lowerCallArgsWithParams mi.params false args
        | none => args.mapM (lowerCopyExpr false)
      pure (.methodCall o' m args')
    | .arrowMethodCall p m args =>
      let p' ← lowerCopyExpr false p
      let realM := (parseVirtDispatchTag? m).map (·.2) |>.getD m
      let args' ← match findMethodByMangled st.sym realM with
        | some (_, mi) => lowerCallArgsWithParams mi.params false args
        | none => args.mapM (lowerCopyExpr false)
      pure (.arrowMethodCall p' m args')
    | .ternary c t f =>
      let ternTy? := inferMoveExprTyIn st.sym st.enclosingClass? st.thisIsConst st.localTys e
      if let some rTy := ternTy? then
        if let some spec := copySpecOfQualType? st rTy.stripRef then
          if consume then
            return ← lowerCopyValArg spec.clsCanon e
          -- Borrow position: keep pure lvalue ternary zero-copy; otherwise materialize temp
          let (tPre0, tTemps0, t'0) ← withIsolatedCopyPre (lowerCopyExpr false t)
          let (fPre0, fTemps0, f'0) ← withIsolatedCopyPre (lowerCopyExpr false f)
          let stNow ← get
          if tPre0.isEmpty && fPre0.isEmpty && tTemps0.isEmpty && fTemps0.isEmpty &&
             isCopyableValExprLVal stNow t'0 && isCopyableValExprLVal stNow f'0 then
            let c' ← lowerCopyExpr false c
            return .ternary c' t'0 f'0
          let (cPre, cTemps, c') ← withIsolatedCopyPre (lowerCopyExpr false c)
          let condE ← emitCondWithTemps cPre cTemps c'
          let (tPre, tTemps, tVal) ← withIsolatedCopyPre (lowerCopyValArg spec.clsCanon t)
          let (fPre, fTemps, fVal) ← withIsolatedCopyPre (lowerCopyValArg spec.clsCanon f)
          let clsTy := QualType.plain (.structTag [spec.clsCanon] false)
          let tmp ← freshCopyTmp "tern"
          registerCopyLocal tmp clsTy
          emitCopyPre (.decl clsTy tmp .zeroInit)
          emitCopyPre (.ifStmt condE
            (.block (tPre ++ [.assign (.var tmp) none tVal] ++ emitLiveTempCleanups tTemps))
            (some (.block (fPre ++ [.assign (.var tmp) none fVal] ++
              emitLiveTempCleanups fTemps))))
          if let some dm := (stNow.sym.classes.get? spec.clsCanon).bind (·.dtorMangledName) then
            recordLiveCopyTemp tmp dm
          return .var tmp
      let (tPre, tTemps, t') ← withIsolatedCopyPre (lowerCopyExpr false t)
      let (fPre, fTemps, f') ← withIsolatedCopyPre (lowerCopyExpr false f)
      if tPre.isEmpty && fPre.isEmpty && tTemps.isEmpty && fTemps.isEmpty then
        let c' ← lowerCopyExpr false c
        return .ternary c' t' f'
      let (cPre, cTemps, c') ← withIsolatedCopyPre (lowerCopyExpr false c)
      let condE ← emitCondWithTemps cPre cTemps c'
      match ternTy? with
      | some rTy =>
        if rTy.ty == .void then
          emitCopyPre (.ifStmt condE
            (.block (tPre ++ [.exprStmt t'] ++ emitLiveTempCleanups tTemps))
            (some (.block (fPre ++ [.exprStmt f'] ++ emitLiveTempCleanups fTemps))))
          pure (.intLit 0 .none true)
        else
          let tv ← freshCopyTmp "tv"
          let plainTy := { rTy.stripRef with isConst := false }
          registerCopyLocal tv plainTy
          emitCopyPre (.decl plainTy tv (.expr (zeroExprForQualType st.sym plainTy)))
          emitCopyPre (.ifStmt condE
            (.block (tPre ++ [.assign (.var tv) none t'] ++ emitLiveTempCleanups tTemps))
            (some (.block (fPre ++ [.assign (.var tv) none f'] ++ emitLiveTempCleanups fTemps))))
          pure (.var tv)
      | none =>
        for s in tPre do emitCopyPre s
        for s in fPre do emitCopyPre s
        for (tn, dm) in tTemps ++ fTemps do recordLiveCopyTemp tn dm
        pure (.ternary condE t' f')
    | .binary .logand l r =>
      let l' ← lowerCopyExpr false l
      let (rPre, rTemps, r') ← withIsolatedCopyPre (lowerCopyExpr false r)
      if rPre.isEmpty && rTemps.isEmpty then pure (.binary .logand l' r')
      else
        let sc ← freshCopyTmp "sc"
        emitCopyPre (.decl (QualType.plain .bool) sc (.expr (.boolLit false)))
        emitCopyPre (.ifStmt l'
          (.block (rPre ++ [.assign (.var sc) none r'] ++ emitLiveTempCleanups rTemps)) none)
        pure (.var sc)
    | .binary .logor l r =>
      let l' ← lowerCopyExpr false l
      let (rPre, rTemps, r') ← withIsolatedCopyPre (lowerCopyExpr false r)
      if rPre.isEmpty && rTemps.isEmpty then pure (.binary .logor l' r')
      else
        let sc ← freshCopyTmp "sc"
        emitCopyPre (.decl (QualType.plain .bool) sc (.expr (.boolLit true)))
        emitCopyPre (.ifStmt (.unary .lognot l')
          (.block (rPre ++ [.assign (.var sc) none r'] ++ emitLiveTempCleanups rTemps)) none)
        pure (.var sc)
    | .binary op l r =>
      pure (.binary op (← lowerCopyExpr false l) (← lowerCopyExpr false r))
    | .cast t s => pure (.cast t (← lowerCopyExpr false s))
    | .staticCast t s => pure (.staticCast t (← lowerCopyExpr false s))
    | .reinterpretCast t s => pure (.reinterpretCast t (← lowerCopyExpr false s))
    | .sizeofExpr s => pure (.sizeofExpr s)
    | .unary op s => pure (.unary op (← lowerCopyExpr false s))
    | .field b fld => pure (.field (← lowerCopyExpr false b) fld)
    | .arrow p fld => pure (.arrow (← lowerCopyExpr false p) fld)
    | .index a i => pure (.index (← lowerCopyExpr false a) (← lowerCopyExpr false i))
    | .ctorCall t as => pure (.ctorCall t (← as.mapM (lowerCopyExpr false)))
    | .stdMove s => pure (.stdMove (← lowerCopyExpr false s))
    | .stdCall fn ts as =>
      if (fn == "__cpp_opt_val" || fn == "__cpp_opt_unchk" ||
          fn == "__cpp_exp_val" || fn == "__cpp_exp_unchk") then
        let as' ← as.mapM (lowerCopyExpr false)
        let raw := CppExpr.stdCall fn ts as'
        if let some valTy := ts.head? then
          if valTy.ty != .void then
            if let some spec := copySpecOfQualType? st valTy then
              return .call [spec.copyCtorValName] true [raw]
            if !valTy.isAnyRef && stdTyIsCopyableRaii st.sym valTy then
              return .stdCall "__cpp_std_copy" [{ valTy with isConst := false }] [raw]
        return raw
      if (fn == "__cpp_opt_valor" || fn == "__cpp_exp_valor") then
        if let [recvE, defE] := as then
          if let some valTy := ts.head? then
            let plainVal := { valTy.stripRef with isConst := false }
            let isLeafCopy := (copySpecOfQualType? st plainVal).isSome
            let isStdCopy := !plainVal.isAnyRef && stdTyIsCopyableRaii st.sym plainVal
            if isLeafCopy || isStdCopy then
              let recvTy : QualType :=
                if fn == "__cpp_opt_valor" then QualType.plain (.optional plainVal)
                else QualType.plain (.expected plainVal (ts[1]?.getD (QualType.plain CppType.u32)))
              let recvIsOwned := match recvE with
                | .var nm => isOwnedTransferTempVar nm
                | _ => false
              let recv0 ← lowerCopyExpr false recvE
              let recvVar ← match recv0 with
                | .var nm => pure nm
                | _ =>
                  let rTmp ← freshCopyTmp "vorecv"
                  registerCopyLocal rTmp recvTy
                  emitCopyPre (.decl recvTy rTmp (.expr recv0))
                  pure rTmp
              let defVal ← match copySpecOfQualType? st plainVal with
                | some spec => lowerCopyValArg spec.clsCanon defE
                | none => lowerCopyStdValArg plainVal defE
              let defTmp ← freshCopyTmp "vodef"
              registerCopyLocal defTmp plainVal
              emitCopyPre (.decl plainVal defTmp (.expr defVal))
              let resTmp ← freshCopyTmp "vo"
              registerCopyLocal resTmp plainVal
              emitCopyPre (.decl plainVal resTmp .zeroInit)
              let unchkRaw :=
                if fn == "__cpp_opt_valor" then
                  CppExpr.stdCall "__cpp_opt_unchk" [plainVal] [.var recvVar]
                else
                  CppExpr.stdCall "__cpp_exp_unchk" ts [.var recvVar]
              let thenVal :=
                if recvIsOwned then unchkRaw
                else match copySpecOfQualType? st plainVal with
                  | some spec => .call [spec.copyCtorValName] true [unchkRaw]
                  | none => .stdCall "__cpp_std_copy" [plainVal] [unchkRaw]
              let flagE := CppExpr.stdCall "__cpp_sroa_flag" [] [.var recvVar]
              emitCopyPre (.ifStmt flagE
                (.block [.assign (.var resTmp) none thenVal])
                (some (.block [.assign (.var resTmp) none (.var defTmp), mkMarkDead defTmp])))
              if consume then
                emitCopyPre (mkMarkDead resTmp)
              else if let some spec := copySpecOfQualType? st plainVal then
                if let some dm := (st.sym.classes.get? spec.clsCanon).bind (·.dtorMangledName) then
                  recordLiveCopyTemp resTmp dm
              return .var resTmp
      pure (.stdCall fn ts (← as.mapM (lowerCopyExpr false)))
    | .optSome (some elem) v =>
      let v' ← match copySpecOfQualType? st elem with
        | some spec => lowerCopyValArg spec.clsCanon v
        | none =>
          if !elem.isAnyRef && stdTyIsCopyableRaii st.sym elem then lowerCopyStdValArg elem v
          else lowerCopyExpr false v
      pure (.optSome (some elem) v')
    | .optSome none v => pure (.optSome none (← lowerCopyExpr false v))
    | .expOk (some okTy) e? (some v) =>
      let v' ← match copySpecOfQualType? st okTy with
        | some spec => lowerCopyValArg spec.clsCanon v
        | none =>
          if !okTy.isAnyRef && stdTyIsCopyableRaii st.sym okTy then lowerCopyStdValArg okTy v
          else lowerCopyExpr false v
      pure (.expOk (some okTy) e? (some v'))
    | .expOk o? e? v? => pure (.expOk o? e? (← v?.mapM (lowerCopyExpr false)))
    | .expErr o? e? v => pure (.expErr o? e? (← lowerCopyExpr false v))
    | .spanMake t? p n =>
      pure (.spanMake t? (← lowerCopyExpr false p) (← lowerCopyExpr false n))
    | .tupleLit es => pure (.tupleLit (← es.mapM (lowerCopyExpr false)))
    | other => pure other

  private partial def lowerCopyLVal (lv : CppLVal) : CopyLowerM CppLVal := do
    match lv with
    | .var nm => pure (.var nm)
    | .deref p => pure (.deref (← lowerCopyExpr false p))
    | .arrow p fld => pure (.arrow (← lowerCopyExpr false p) fld)
    | .index a i => pure (.index (← lowerCopyExpr false a) (← lowerCopyExpr false i))
    | .dot b fld => pure (.dot (← lowerCopyLVal b) fld)
    | .exprDot b fld => pure (.exprDot (← lowerCopyExpr false b) fld)

  private partial def lowerCopyStmtList (stmts : List CppStmt) : CopyLowerM (List CppStmt) := do
    modify fun st => { st with lastMarkDead? := none }
    let mut out : List CppStmt := []
    for s in stmts do
      let (pre, temps, xs) ← withIsolatedCopyPre (lowerCopyStmt s)
      let post := emitLiveTempCleanups (filterNonExtendedTemps s xs temps)
      out := out ++ pre ++ xs ++ post
      let nextDead? : Option String :=
        match s with
        | .exprStmt (.stdCall "__cpp_mv_dead" [] [.var nm]) => some nm
        | _ => none
      modify fun st => { st with lastMarkDead? := nextDead? }
    pure out

  private partial def lowerCopySingleBlock (s : CppStmt) : CopyLowerM CppStmt := do
    let saved := (← get).localTys
    let out ← match s with
      | .block ss => pure (.block (← lowerCopyStmtList ss))
      | other =>
        let ss ← lowerCopyStmtList [other]
        pure (match ss with | [one] => one | many => .block many)
    modify fun st => { st with localTys := saved, lastMarkDead? := none }
    pure out

  private partial def lowerCopyStmt (s : CppStmt) : CopyLowerM (List CppStmt) := do
    let st ← get
    match s with
    | .block ss =>
      let saved := st.localTys
      let ss' ← lowerCopyStmtList ss
      modify fun s0 => { s0 with localTys := saved, lastMarkDead? := none }
      pure [.block ss']
    | .decl ty nm .zeroInit =>
      registerCopyLocal nm ty
      pure [.decl ty nm .zeroInit]
    | .decl ty nm (.ctorArgs [.call [cm] isG [arg]]) =>
      if let some spec := st.origCopyCtorMap.get? cm then
        let arg' ← lowerCopyExpr false arg
        registerCopyLocal nm ty
        return [.decl ty nm (.expr (.call [spec.copyCtorValName] true [arg']))]
      let arg' ← lowerCopyExpr false (.call [cm] isG [arg])
      registerCopyLocal nm ty
      pure [.decl ty nm (.ctorArgs [arg'])]
    | .decl ty nm (.ctorArgs as) =>
      let as' ← as.mapM (lowerCopyExpr false)
      registerCopyLocal nm ty
      pure [.decl ty nm (.ctorArgs as')]
    | .decl ty nm (.expr rhs) =>
      if let some spec := copySpecOfQualType? st ty then
        if let .var srcNm := rhs then
          if srcNm.endsWith "__mvin" then
            registerCopyLocal nm ty
            return [.decl ty nm (.expr (.var srcNm))]
        if let .ternary c t f := rhs then
          let (cPre, cTemps, c') ← withIsolatedCopyPre (lowerCopyExpr false c)
          let condE ← emitCondWithTemps cPre cTemps c'
          let (tPre, tTemps, tVal) ← withIsolatedCopyPre (lowerCopyValArg spec.clsCanon t)
          let (fPre, fTemps, fVal) ← withIsolatedCopyPre (lowerCopyValArg spec.clsCanon f)
          registerCopyLocal nm ty
          return [
            .decl ty nm .zeroInit,
            .ifStmt condE
              (.block (tPre ++ [.assign (.var nm) none tVal] ++ emitLiveTempCleanups tTemps))
              (some (.block (fPre ++ [.assign (.var nm) none fVal] ++
                emitLiveTempCleanups fTemps)))
          ]
        let rhs' ← lowerCopyValArg spec.clsCanon rhs
        registerCopyLocal nm ty
        return [.decl ty nm (.expr rhs')]
      if !ty.isAnyRef && stdTyIsCopyableRaii st.sym ty then
        if let .var srcNm := rhs then
          if srcNm.endsWith "__mvin" || st.lastMarkDead? == some srcNm then
            registerCopyLocal nm ty
            return [.decl ty nm (.expr (.var srcNm))]
        let rhs' ← lowerCopyStdValArg ty rhs
        registerCopyLocal nm ty
        return [.decl ty nm (.expr rhs')]
      let rhs' ← lowerCopyExpr false rhs
      registerCopyLocal nm ty
      pure [.decl ty nm (.expr rhs')]
    | .assign lv none rhs =>
      let lv' ← lowerCopyLVal lv
      let stPre ← get
      if let some lvTy :=
          inferMoveLValTyIn stPre.sym stPre.enclosingClass? stPre.thisIsConst
            stPre.localTys lv' then
        if let some cls := classNameOfQualType? stPre.sym lvTy.stripRef then
          if let some spec := stPre.ct.specs.get? cls then
            if spec.copyAssignDecl.isSome || spec.delegatesCopyAssign then
              let clsTy := QualType.plain (.structTag [cls] false)
              let rhsIsLVal := !(rhs matches .ternary _ _ _) && isCopyableValExprLVal stPre rhs
              let (rhsVal, rhsIsMemLVal) ←
                if rhsIsLVal then
                  let r' ← lowerCopyExpr false rhs
                  let stAfterR ← get
                  pure (r', isCopyExprMemLVal stAfterR r')
                else
                  let r' ← lowerCopyValArg cls rhs
                  let tmp ← freshCopyTmp "rhs"
                  registerCopyLocal tmp clsTy
                  emitCopyPre (.decl clsTy tmp (.expr r'))
                  if let some dm := (stPre.sym.classes.get? cls).bind (·.dtorMangledName) then
                    recordLiveCopyTemp tmp dm
                  pure (.var tmp, false)
              let stNow ← get
              let markDstLive : List CppStmt := match lv' with
                | .var dNm =>
                  match stNow.localTys.get? dNm with
                  | some lty => if lty.isAnyRef then [] else [mkMarkLive dNm]
                  | none => []
                | _ => []
              match lv' with
              | .var dNm =>
                if !isCopyVarMemBacked stNow dNm then
                  let isSame := (rhsVal == .var dNm)
                  let args :=
                    if spec.usesSelfCmp then [.var dNm, rhsVal, .boolLit (!isSame)]
                    else [.var dNm, rhsVal]
                  return [.assign (.var dNm) none (.call [spec.copyAssignValName] true args)] ++
                    markDstLive
              | _ => pure ()
              let dstPtrTy := QualType.plain (.ptr clsTy)
              let dstP ← freshCopyTmp "dst"
              let dstAddr := match lv' with
                | .deref p => p
                | _ => .unary .addrOf (moveLValToExpr lv')
              let bindDst := CppStmt.decl dstPtrTy dstP (.expr dstAddr)
              if spec.usesSelfCmp && rhsIsMemLVal then
                let srcPtrTy := QualType.plain (.ptr { clsTy with isConst := true })
                let srcP ← freshCopyTmp "src"
                let srcAddr := match rhsVal with
                  | .unary .deref p => p
                  | _ => .unary .addrOf rhsVal
                let bindSrc := CppStmt.decl srcPtrTy srcP (.expr srcAddr)
                return [
                  bindDst, bindSrc,
                  .callStmt [] [spec.copyAssignMemName] true
                    [.var dstP, .unary .deref (.var srcP), .binary .ne (.var dstP) (.var srcP)]
                ] ++ markDstLive
              else if spec.usesSelfCmp && rhsIsLVal && rhsVal == moveLValToExpr lv' then
                return [
                  bindDst,
                  .callStmt [] [spec.copyAssignMemName] true
                    [.var dstP, rhsVal, .boolLit false]
                ] ++ markDstLive
              else if spec.usesSelfCmp && rhsIsLVal && sharesRootVar lv' rhsVal then
                let srcPtrTy := QualType.plain (.ptr { clsTy with isConst := true })
                let srcP ← freshCopyTmp "src"
                let bindSrc := CppStmt.decl srcPtrTy srcP (.expr (.unary .addrOf rhsVal))
                return [
                  bindDst, bindSrc,
                  .callStmt [] [spec.copyAssignMemName] true
                    [.var dstP, .unary .deref (.var srcP), .binary .ne (.var dstP) (.var srcP)]
                ] ++ markDstLive
              else
                let args :=
                  if spec.usesSelfCmp then [.var dstP, rhsVal, .boolLit true]
                  else [.var dstP, rhsVal]
                return [bindDst, .callStmt [] [spec.copyAssignMemName] true args] ++ markDstLive
      pure [.assign lv' none (← lowerCopyExpr false rhs)]
    | .assign lv op? rhs =>
      pure [.assign (← lowerCopyLVal lv) op? (← lowerCopyExpr false rhs)]
    | .incDec lv isInc => pure [.incDec (← lowerCopyLVal lv) isInc]
    | .exprStmt e => pure [.exprStmt (← lowerCopyExpr false e)]
    | .callStmt tgts fn isG args =>
      if tgts.isEmpty then
        if let ([fn1], [arg]) := (fn, args) then
          if let some spec := st.origCopyCtorValMap.get? fn1 then
            let arg' ← lowerCopyExpr false arg
            let clsTy := QualType.plain (.structTag [spec.clsCanon] false)
            let tmp ← freshCopyTmp "disc"
            registerCopyLocal tmp clsTy
            if let some dm := (st.sym.classes.get? spec.clsCanon).bind (·.dtorMangledName) then
              recordLiveCopyTemp tmp dm
            return [.decl clsTy tmp (.expr (.call [spec.copyCtorValName] true [arg']))]
      let args' ← match fn with
        | [fn1] =>
          if st.synthFns.contains fn1 || isDtorCallName st.sym fn1 then
            args.mapM (lowerCopyExpr false)
          else
            let tgtParams? := lookupCallTargetParams st.sym st.enclosingClass? st.thisIsConst
              st.localTys fn1 args
            match tgtParams? with
            | some (skipFirst, params) => lowerCallArgsWithParams params skipFirst args
            | none =>
              if fn1.startsWith fnCallSentinelPfx then
                throw "cannot resolve function-pointer call signature for copy lowering"
              args.mapM (lowerCopyExpr false)
        | _ => args.mapM (lowerCopyExpr false)
      let tgts' ← tgts.mapM fun
        | .discard => pure CppCallTarget.discard
        | .decl dty nm => do
          registerCopyLocal nm dty
          pure (.decl dty nm)
        | .lval lv => .lval <$> lowerCopyLVal lv
      pure [.callStmt tgts' fn isG args']
    | .retStmt [v] =>
      if let some spec := copySpecOfQualType? st st.retTy then
        if let .var nm := v then
          if st.lastMarkDead? == some nm || nm == "c0_this__cpin" then
            return [.retStmt [.var nm]]
        let v' ← lowerCopyValArg spec.clsCanon v
        return [.retStmt [v']]
      if !st.retTy.isAnyRef && stdTyIsCopyableRaii st.sym st.retTy then
        if let .var nm := v then
          if st.lastMarkDead? == some nm then
            return [.retStmt [.var nm]]
        let v' ← lowerCopyStdValArg st.retTy v
        return [.retStmt [v']]
      pure [.retStmt [← lowerCopyExpr false v]]
    | .retStmt vs =>
      pure [.retStmt (← vs.mapM (lowerCopyExpr false))]
    | .ifStmt c t e? =>
      let (cPre, cTemps, c') ← withIsolatedCopyPre (lowerCopyExpr false c)
      let t' ← lowerCopySingleBlock t
      let e'? ← e?.mapM lowerCopySingleBlock
      if cPre.isEmpty && cTemps.isEmpty then pure [.ifStmt c' t' e'?]
      else if cTemps.isEmpty then
        for p in cPre do emitCopyPre p
        pure [.ifStmt c' t' e'?]
      else
        let cv ← freshCopyTmp "ifc"
        pure [
          .decl (QualType.plain .bool) cv (.expr (.boolLit false)),
          .block (cPre ++ [.assign (.var cv) none c'] ++ emitLiveTempCleanups cTemps),
          .ifStmt (.var cv) t' e'?
        ]
    | .whileStmt c b =>
      let (cPre, cTemps, c') ← withIsolatedCopyPre (lowerCopyExpr false c)
      let b' ← lowerCopySingleBlock b
      pure [← buildCopyHoistedWhile cPre cTemps c' b']
    | .doWhileStmt b c =>
      let b' ← lowerCopySingleBlock b
      let (cPre, cTemps, c') ← withIsolatedCopyPre (lowerCopyExpr false c)
      pure [← buildCopyHoistedDoWhile b' cPre cTemps c']
    | .forStmt i? c? st? b =>
      let saved := st.localTys
      let i'? ← match i? with
        | none => pure none
        | some (.block ss) =>
          let ss' ← lowerCopyStmtList ss
          pure (some (match ss' with | [one] => one | many => .block many))
        | some s0 =>
          let ss' ← lowerCopyStmtList [s0]
          pure (some (match ss' with | [one] => one | many => .block many))
      let (cPre, cTemps, c'?) ← withIsolatedCopyPre (c?.mapM (lowerCopyExpr false))
      let st'? ← match st? with
        | none => pure none
        | some stS =>
          let (p, ts, xs) ← withIsolatedCopyPre (lowerCopyStmt stS)
          let all := p ++ xs ++ emitLiveTempCleanups (filterNonExtendedTemps stS xs ts)
          pure (some (match all with | [one] => one | many => .block many))
      let b' ← lowerCopySingleBlock b
      modify fun s0 => { s0 with localTys := saved, lastMarkDead? := none }
      pure [← buildCopyHoistedFor i'? cPre cTemps c'? st'? b']
    | .switchStmt sc arms =>
      let (scPre, scTemps, sc') ← withIsolatedCopyPre (lowerCopyExpr false sc)
      let arms' ← arms.mapM fun a => do
        pure { a with body := ← lowerCopyStmtList a.body }
      if scPre.isEmpty && scTemps.isEmpty then pure [.switchStmt sc' arms']
      else if scTemps.isEmpty then
        for p in scPre do emitCopyPre p
        pure [.switchStmt sc' arms']
      else
        let sv ← freshCopyTmp "swv"
        pure [
          .decl (QualType.plain CppType.i64) sv (.expr (.intLit 0 .ll true)),
          .block (scPre ++ [.assign (.var sv) none
            (.staticCast (QualType.plain CppType.i64) sc')] ++ emitLiveTempCleanups scTemps),
          .switchStmt (.var sv) arms'
        ]
    | .labelStmt l inner =>
      let (pre, temps, ss) ← withIsolatedCopyPre (lowerCopyStmt inner)
      let post := emitLiveTempCleanups (filterNonExtendedTemps inner ss temps)
      match pre ++ ss ++ post with
      | [] => pure [.labelStmt l .empty]
      | h :: tl => pure (.labelStmt l h :: tl)
    | .assumeStmt c => pure [.assumeStmt (← lowerCopyExpr false c)]
    | .checkStmt c ln => pure [.checkStmt (← lowerCopyExpr false c) ln]
    | .assertStmt c ln => pure [.assertStmt (← lowerCopyExpr false c) ln]
    | .staticAssertStmt c msg => pure [.staticAssertStmt (← lowerCopyExpr false c) msg]
    | other => pure [other]
end

private def lowerOneCopyMemberInit (ci? : Option ClassInfo) (mi : MemberInit) :
    CopyLowerM MemberInit := do
  let st ← get
  match mi.args with
  | [.call [cm] isG [arg]] =>
    if let some spec := st.origCopyCtorMap.get? cm then
      let arg' ← lowerCopyExpr false arg
      return { mi with args := [.call [spec.copyCtorValName] true [arg']] }
    let arg' ← lowerCopyExpr false (.call [cm] isG [arg])
    pure { mi with args := [arg'] }
  | [arg] =>
    let fieldCopySpec? := ci?.bind fun ci =>
      (ci.fields.find? (·.name == mi.fieldName)).bind fun fi =>
        copySpecOfQualType? st fi.ty
    match fieldCopySpec? with
    | some spec => pure { mi with args := [← lowerCopyValArg spec.clsCanon arg] }
    | none => pure { mi with args := [← lowerCopyExpr false arg] }
  | args =>
    pure { mi with args := ← args.mapM (lowerCopyExpr false) }

private def lowerCopyCtorInits (ci? : Option ClassInfo)
    (fieldDefs : List (String × CppExpr)) (inits : List MemberInit) :
    CopyLowerM (List CppStmt × List MemberInit) := do
  let st ← get
  let lowered ← inits.mapM fun mi => do
    let (pre, temps, mi') ← withIsolatedCopyPre (lowerOneCopyMemberInit ci? mi)
    pure (mi', pre, temps)
  let anyHoisted := lowered.any fun (_, pre, temps) => !pre.isEmpty || !temps.isEmpty
  if !anyHoisted then
    return ([], lowered.map (·.1))
  let some ci := ci? | return ([], lowered.map (·.1))
  let mut initStmts : List CppStmt := []
  let mut markers : List MemberInit := []
  for fi in ci.fields do
    if fi.name == "__vtag" then
      continue
    markers := markers ++ [{ fieldName := fi.name, args := [] }]
    let entry? := lowered.find? (·.1.fieldName == fi.name)
    let (preI, tempsI, mi'?) := match entry? with
      | some (mi', pre, temps) => (pre, temps, some mi')
      | none => ([], [], none)
    let defE? := (fieldDefs.find? (·.1 == fi.name)).map (·.2)
    let dstLv := CppLVal.arrow .thisExpr fi.name
    let dstE := CppExpr.arrow .thisExpr fi.name
    initStmts := initStmts ++ preI
    match nonUnionClassOfQualType? st.sym fi.ty with
    | some subCls =>
      let some subCi := st.sym.classes.get? subCls
        | throw s!"unknown member class '{subCls}'"
      let ctorCall? : Option (String × List CppExpr) := match mi'? with
        | some mi =>
          match mi.args with
          | [.call [cm] _ cargs] =>
            if (findCtorByMangled st.sym cm).isSome || cm == s!"{subCls}__ctor" then
              some (cm, cargs)
            else none
          | _ => none
        | none =>
          match subCi.ctors.find? (fun c => !c.isDeleted && c.params.all (·.defaultVal.isSome)) with
          | some defC => some (defC.mangledName, [])
          | none =>
            if subCi.ctors.isEmpty && (subCi.needsDtor || subCi.isPolymorphic) then
              some (s!"{subCls}__ctor", [])
            else none
      if let some (cm, cargs) := ctorCall? then
        if ci.kind == .memOnly || subCi.kind == .memOnly then
          initStmts := initStmts ++
            [.callStmt [] [s!"{cm}__mem"] true (.unary .addrOf dstE :: cargs)]
        else if subCi.kind matches .sroa _ then
          let subTmp ← freshCopyTmp "sub"
          let subTy := QualType.plain (.structTag [subCls] false)
          registerCopyLocal subTmp subTy
          initStmts := initStmts ++
            [.decl subTy subTmp (.ctorArgs [.call [cm] true cargs])] ++
            emitMemberwiseTransfer st.sym dstLv (.var subTmp) subCls ++
            [mkMarkDead subTmp]
        else
          initStmts := initStmts ++ [.assign dstLv none (.call [s!"{cm}__val"] true cargs)]
      else if let some ie := (mi'?.bind (·.args.head?)).orElse fun () => defE? then
        initStmts := initStmts ++ [.assign dstLv none ie]
      if fi.name == "__base" then
        if let some tagVal := ci.vtag then
          if ci.kind == .memOnly then
            initStmts := initStmts ++
              [.assign (.arrow .thisExpr "__vtag") none (.intLit (Int.ofNat tagVal) .u true)]
    | none =>
      if let some ie := (mi'?.bind (·.args.head?)).orElse fun () => defE? then
        initStmts := initStmts ++ [.assign dstLv none ie]
    initStmts := initStmts ++ emitLiveTempCleanups tempsI
  pure (initStmts, markers)

private def lowerCopyBody (sym : SymbolTable) (ct : CopyTable)
    (synthFns : Std.HashSet String)
    (origCopyCtorMap origCopyCtorValMap : Std.HashMap String ClassCopySpec)
    (params : List ParamDecl) (body : List CppStmt)
    (enclosingClass? : Option String) (thisIsConst : Bool) (retTy : QualType)
    (ctorInits? : Option (Option ClassInfo × List (String × CppExpr) × List MemberInit) := none)
    (fnName? : Option String := none) :
    Except String (List CppStmt × List MemberInit) := do
  let mut initLocs : Std.HashMap String QualType := {}
  for p in params do
    if let some nm := p.name then
      initLocs := initLocs.insert nm p.ty
  let sc : PrepScope := match enclosingClass?.bind sym.classes.get? with
    | some ci => prepScopeForClass sym ci
    | none => match fnName? with | some fn => prepScopeForFn sym fn | none => {}
  let addrTaken := collectAddrTakenInStmts sym body true sc initLocs
  let st0 : CopyLowerState := {
    sym, ct, synthFns, origCopyCtorMap, origCopyCtorValMap
    enclosingClass?, thisIsConst, retTy
    localTys := initLocs, addrTakenLocals := addrTaken
  }
  let ((inits', body'), _) ← (do
    let (initStmts, inits') ← match ctorInits? with
      | some (ci?, fDefs, inits) => lowerCopyCtorInits ci? fDefs inits
      | none => pure ([], [])
    let b' ← lowerCopyStmtList body
    pure (inits', initStmts ++ b')).run st0
  pure (body', inits')

/-- Synthesize `<cls>__copy_ctor__val`, `<cls>__copy_assign__val`, and `<cls>__copy_assign__mem`
helpers and lower all copy sites across `unit0`. Runs after `MoveSem` and before Pass 4
(`insertRaiiDtors`). No-op when `ct.specs` is empty. -/
def synthesizeAndLowerCopies (sym0 : SymbolTable) (ct : CopyTable) (unit0 : CppUnit) :
    Except String (CppUnit × SymbolTable) := do
  if ct.specs.isEmpty then
    return (unit0, sym0)
  let (synthDecls0, sym, synthFns, skipLowerFns) ← synthesizeCopyHelpers sym0 ct
  let mut origCopyCtorMap : Std.HashMap String ClassCopySpec := {}
  let mut origCopyCtorValMap : Std.HashMap String ClassCopySpec := {}
  for (_, spec) in ct.specs.toList do
    if let some cm := spec.origCopyCtorMangled then
      origCopyCtorMap := origCopyCtorMap.insert cm spec
      origCopyCtorValMap := origCopyCtorValMap.insert s!"{cm}__val" spec
  let synthDecls ← synthDecls0.mapM fun d =>
    match d with
    | .fnDecl fd =>
      if skipLowerFns.contains fd.name then pure d
      else match fd.body with
        | none => pure d
        | some body => do
          let (body', _) ← lowerCopyBody sym ct synthFns origCopyCtorMap origCopyCtorValMap
            fd.params body none false fd.retTy none (some fd.name)
          pure (.fnDecl { fd with body := some body' })
    | other => pure other
  let mut loweredDecls : List CppDecl := []
  for d in unit0.decls do
    match d with
    | .fnDecl fd =>
      if synthFns.contains fd.name then
        loweredDecls := loweredDecls ++ [d]
      else match fd.body with
        | none => loweredDecls := loweredDecls ++ [d]
        | some body =>
          let (body', _) ← lowerCopyBody sym ct synthFns origCopyCtorMap origCopyCtorValMap
            fd.params body none false fd.retTy none (some fd.name)
          loweredDecls := loweredDecls ++ [.fnDecl { fd with body := some body' }]
    | .classDecl cd =>
      if cd.isForwardDecl then
        loweredDecls := loweredDecls ++ [d]
      else
        let ci? := sym.classes.get? cd.name
        let ctors' ← cd.ctors.mapM fun c => do
          if ct.specs.contains cd.name && isUserCopyCtorDecl cd.name c then
            pure c
          else match c.body with
            | none => pure c
            | some body =>
              let (body', inits') ← lowerCopyBody sym ct synthFns origCopyCtorMap
                origCopyCtorValMap c.params body (some cd.name) false (QualType.plain .void)
                (some (ci?, cd.fieldDefaults, c.inits))
              pure { c with inits := inits', body := some body' }
        let meths' ← cd.methods.mapM fun m => do
          match m.body with
          | none => pure m
          | some body =>
            let enc? := if m.isStatic then none else some cd.name
            let thisC := !m.isStatic && m.isConst
            let (body', _) ← lowerCopyBody sym ct synthFns origCopyCtorMap origCopyCtorValMap
              m.params body enc? thisC m.retTy
            pure { m with body := some body' }
        let dtor' ← cd.dtor.mapM fun dt => do
          match dt.body with
          | none => pure dt
          | some body =>
            let (body', _) ← lowerCopyBody sym ct synthFns origCopyCtorMap origCopyCtorValMap
              [] body (some cd.name) false (QualType.plain .void)
            pure { dt with body := some body' }
        loweredDecls := loweredDecls ++ [.classDecl {
          cd with ctors := ctors', methods := meths', dtor := dtor'
        }]
    | other =>
      loweredDecls := loweredDecls ++ [other]
  let lastClsIdx? := (loweredDecls.foldl (fun (acc : Nat × Option Nat) d =>
    let (i, last?) := acc
    match d with
    | .classDecl _ => (i + 1, some i)
    | _ => (i + 1, last?)) (0, none)).2
  let finalDecls := match lastClsIdx? with
    | some idx => loweredDecls.take (idx + 1) ++ synthDecls ++ loweredDecls.drop (idx + 1)
    | none => synthDecls ++ loweredDecls
  pure ({ decls := finalDecls }, sym)

end LeanQbe.T.Frontend.C0.Cpp
