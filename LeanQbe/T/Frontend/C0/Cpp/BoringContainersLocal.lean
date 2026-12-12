/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import LeanQbe.T.Frontend.C0.Cpp.ConstRef
public import LeanQbe.T.Frontend.C0.Cpp.StdTypes
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# Stack-Local `InplaceVector<T, N>` Zero-Heap SSA Unrolling (`BoringContainersLocal`)

Unrolls stack-local `InplaceVector<T, N>` variables with trivially-copyable, trivially-constructed
elements (`N ≤ 64`) into zero-heap SSA registers (`<nm>__iv_sz`, `<nm>__iv_e0 .. <nm>__iv_e{N-1}`).
Non-trivial elements (RAII, move-only, user constructors, non-zero field defaults) fall through to
memory-backed `InplaceVector` monomorphization in `BoringContainers`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

private structure LocalIVecSpec where
  elemTy : QualType
  cap : Nat
  elemIsConst : Bool := false
  vecIsConst : Bool := false

private structure IVecLowerState where
  sym : SymbolTable
  rawClasses : Std.HashMap String ClassDecl := {}
  curNs : List String := []
  usings : ScopeUsings := {}
  freshId : Nat := 0
  locals : Std.HashMap String LocalIVecSpec := {}
  shadowed : Std.HashSet String := {}
  preStmts : List CppStmt := []

private abbrev IVecM := StateT IVecLowerState (Except String)

private def freshIVecTmp (pfx : String) : IVecM String := do
  let st ← get
  set { st with freshId := st.freshId + 1 }
  pure s!"__cpp_iv_{pfx}_{st.freshId}"

private def emitIVecPre (s : CppStmt) : IVecM Unit :=
  modify fun st => { st with preStmts := st.preStmts ++ [s] }

private def withIsolatedIVecPre {α : Type} (act : IVecM α) : IVecM (List CppStmt × α) := do
  let saved := (← get).preStmts
  modify fun st => { st with preStmts := [] }
  let res ← act
  let pre := (← get).preStmts
  modify fun st => { st with preStmts := saved }
  pure (pre, res)

private def lookupLocalIVec? (st : IVecLowerState) (nm : String) : Option LocalIVecSpec :=
  if st.shadowed.contains nm then none else st.locals.get? nm

private def ivecSzVar (nm : String) : String := s!"{nm}__iv_sz"
private def ivecElemVar (nm : String) (i : Nat) : String := s!"{nm}__iv_e{i}"

/-- Build a balanced binary ternary tree reading `nm__iv_e{lo .. hi-1}` indexed by `idxVar`. -/
private partial def buildBalancedIVecRead (nm idxVar : String) (lo hi : Nat) : CppExpr :=
  if hi ≤ lo + 1 then
    .var (ivecElemVar nm lo)
  else
    let mid := (lo + hi) / 2
    let cond := CppExpr.binary .lt (.var idxVar) (.intLit (Int.ofNat mid) .ull true)
    .ternary cond (buildBalancedIVecRead nm idxVar lo mid)
      (buildBalancedIVecRead nm idxVar mid hi)

private def buildIVecWriteSwitch (nm idxVar : String) (cap : Nat)
    (mkArmBody : String → CppStmt) : CppStmt :=
  let arms := (List.range cap).map fun k => {
    vals := [.intLit (Int.ofNat k) .ull true]
    hasDefault := false
    body := [mkArmBody (ivecElemVar nm k), .breakStmt] : CppSwitchArm
  }
  .switchStmt (.var idxVar) arms

private def resolveInIVecCtx (qt : QualType) : IVecM QualType := do
  let st ← get
  match resolveTypeInScope st.sym st.curNs st.usings qt with
  | .ok r => pure r
  | .error _ => pure qt

private partial def isNonTrivialLocalIVecElem (sym : SymbolTable)
    (rawClasses : Std.HashMap String ClassDecl) (seen : List String)
    (qt : QualType) : Bool :=
  match qt.ty with
  | .uniquePtr _ | .boringArray _ => true
  | .inplaceVector sub _ | .array sub _ | .optional sub =>
    isNonTrivialLocalIVecElem sym rawClasses seen sub
  | .expected ok err =>
    isNonTrivialLocalIVecElem sym rawClasses seen ok ||
    isNonTrivialLocalIVecElem sym rawClasses seen err
  | .tuple ts => ts.any (isNonTrivialLocalIVecElem sym rawClasses seen)
  | .structTag [nm] _ | .unionTag [nm] _ | .named [nm] _ =>
    if seen.contains nm then false
    else match rawClasses.get? nm with
      | some cd => cd.dtor.isSome || cd.baseClass.isSome || !cd.bases.isEmpty ||
          !cd.ctors.isEmpty || !cd.fieldDefaults.isEmpty ||
          cd.assignOps.any (fun a => a.isDeleted || a.param.ty.isRValRef) ||
          cd.fields.any (fun f => isNonTrivialLocalIVecElem sym rawClasses (nm :: seen) f.ty)
      | none => (sym.classes.get? nm).any fun ci =>
          !ci.ctors.isEmpty || ci.isNonTriviallyCopyable
  | _ => false

private def isLocalIVecDeclType? (qt : QualType) : IVecM (Option LocalIVecSpec) := do
  if qt.isAnyRef then return none
  let rty ← resolveInIVecCtx qt
  match rty.ty with
  | .inplaceVector elem cap =>
    let st ← get
    let relem ← resolveInIVecCtx elem
    if isNonTrivialLocalIVecElem st.sym st.rawClasses [] relem then return none
    if cap > 64 then
      throw s!"stack-local InplaceVector capacity {cap} exceeds inline SSA limit of 64"
    pure (some {
      elemTy := { elem with isConst := false }, cap
      elemIsConst := relem.isConst, vecIsConst := rty.isConst
    })
  | _ => pure none

private def lowerLocalIVecMethodCall (nm : String) (spec : LocalIVecSpec) (meth : String)
    (args' : List CppExpr) : IVecM CppExpr := do
  let u64Ty := QualType.plain CppType.u64
  let szVar := ivecSzVar nm
  let szE := CppExpr.var szVar
  let zeroElem : IVecM CppExpr := do
    let zTmp ← freshIVecTmp "zero"
    emitIVecPre (.decl spec.elemTy zTmp .zeroInit)
    pure (.var zTmp)
  let emitCapWrite (boundE : CppExpr) (initK : CppExpr) (pfxStmts : List CppStmt)
      (mkBody : String → String → CppStmt) (okTmp : String) : IVecM Unit := do
    if spec.cap > 0 then
      let kVar ← freshIVecTmp "k"
      let sw := buildIVecWriteSwitch nm kVar spec.cap (fun ev => mkBody kVar ev)
      let lp := CppStmt.forStmt (some (.decl u64Ty kVar (.expr initK)))
        (some (.binary .lt (.var kVar) boundE)) (some (.incDec (.var kVar) true)) (.block [sw])
      let blk := CppStmt.block (pfxStmts ++ [
        lp, .assign (.var szVar) none boundE, .assign (.var okTmp) none (.boolLit true)
      ])
      let cond := CppExpr.binary .le boundE (.intLit (Int.ofNat spec.cap) .ull true)
      emitIVecPre (.ifStmt cond blk none)
    else
      let cond := CppExpr.binary .eq boundE (.intLit 0 .ull true)
      emitIVecPre (.ifStmt cond (.block [
        .assign (.var szVar) none (.intLit 0 .ull true),
        .assign (.var okTmp) none (.boolLit true)
      ]) none)
  match meth, args' with
  | "size", [] => emitIVecPre (.exprStmt szE); pure szE
  | "capacity", [] => emitIVecPre (.exprStmt szE); pure (.intLit (Int.ofNat spec.cap) .ull true)
  | "empty", [] => pure (.binary .eq szE (.intLit 0 .ull true))
  | "clear", [] =>
    if spec.vecIsConst then throw s!"cannot call mutating 'InplaceVector::clear' on const '{nm}'"
    emitIVecPre (.assign (.var szVar) none (.intLit 0 .ull true))
    pure (.intLit 0 .none true)
  | "front", [] =>
    emitIVecPre (.checkStmt (.binary .gt szE (.intLit 0 .ull true)) 0)
    if spec.cap == 0 then zeroElem else pure (.var (ivecElemVar nm 0))
  | "back", [] =>
    emitIVecPre (.checkStmt (.binary .gt szE (.intLit 0 .ull true)) 0)
    if spec.cap == 0 then zeroElem
    else
      let lastTmp ← freshIVecTmp "last"
      emitIVecPre (.decl u64Ty lastTmp (.expr (.binary .sub szE (.intLit 1 .ull true))))
      pure (buildBalancedIVecRead nm lastTmp 0 spec.cap)
  | "PopBack", [] | "pop_back", [] =>
    if spec.vecIsConst then
      throw s!"cannot call mutating 'InplaceVector::{meth}' on const '{nm}'"
    emitIVecPre (.checkStmt (.binary .gt szE (.intLit 0 .ull true)) 0)
    emitIVecPre (.assign (.var szVar) (some .sub) (.intLit 1 .ull true))
    pure (.intLit 0 .none true)
  | "Shrink", [nE] | "shrink", [nE] =>
    if spec.vecIsConst then
      throw s!"cannot call mutating 'InplaceVector::{meth}' on const '{nm}'"
    let nTmp ← freshIVecTmp "shrn"
    let chkN := CppExpr.stdCall "__cpp_ivec_idx_chk" [] [nE]
    emitIVecPre (.decl u64Ty nTmp (.expr (.staticCast u64Ty chkN)))
    emitIVecPre (.checkStmt (.binary .le (.var nTmp) szE) 0)
    emitIVecPre (.assign (.var szVar) none (.var nTmp))
    pure (.intLit 0 .none true)
  | "TryPushBack", [valE] | "try_push_back", [valE] =>
    if spec.vecIsConst then
      throw s!"cannot call mutating 'InplaceVector::{meth}' on const '{nm}'"
    let okTmp ← freshIVecTmp "ok"
    let vTmp ← freshIVecTmp "val"
    emitIVecPre (.decl (QualType.plain .bool) okTmp (.expr (.boolLit false)))
    emitIVecPre (.decl spec.elemTy vTmp (.expr valE))
    if spec.cap > 0 then
      let sw := buildIVecWriteSwitch nm szVar spec.cap fun ev => .assign (.var ev) none (.var vTmp)
      let blk := CppStmt.block [
        sw,
        .assign (.var szVar) (some .add) (.intLit 1 .ull true),
        .assign (.var okTmp) none (.boolLit true)
      ]
      emitIVecPre (.ifStmt (.binary .lt szE (.intLit (Int.ofNat spec.cap) .ull true)) blk none)
    else emitIVecPre (.exprStmt szE)
    pure (.var okTmp)
  | "TryResize", [nE] | "try_resize", [nE] =>
    if spec.vecIsConst then
      throw s!"cannot call mutating 'InplaceVector::{meth}' on const '{nm}'"
    let nTmp ← freshIVecTmp "rszn"
    let okTmp ← freshIVecTmp "ok"
    let zTmp ← freshIVecTmp "zero"
    let chkN := CppExpr.stdCall "__cpp_ivec_idx_chk" [] [nE]
    emitIVecPre (.decl u64Ty nTmp (.expr (.staticCast u64Ty chkN)))
    emitIVecPre (.decl (QualType.plain .bool) okTmp (.expr (.boolLit false)))
    emitCapWrite (.var nTmp) szE [.decl spec.elemTy zTmp .zeroInit]
      (fun _ ev => .assign (.var ev) none (.var zTmp)) okTmp
    pure (.var okTmp)
  | "TryCopyFrom", [spE] | "try_copy_from", [spE] =>
    if spec.vecIsConst then
      throw s!"cannot call mutating 'InplaceVector::{meth}' on const '{nm}'"
    let srcTmp ← freshIVecTmp "src"
    let nTmp ← freshIVecTmp "cpyn"
    let okTmp ← freshIVecTmp "ok"
    emitIVecPre (.autoDecl (QualType.plain .auto) srcTmp spE)
    emitIVecPre (.decl u64Ty nTmp (.expr (.methodCall (.var srcTmp) "size" [])))
    emitIVecPre (.decl (QualType.plain .bool) okTmp (.expr (.boolLit false)))
    emitCapWrite (.var nTmp) (.intLit 0 .ull true) []
      (fun kVar ev => .assign (.var ev) none (.index (.var srcTmp) (.var kVar))) okTmp
    pure (.var okTmp)
  | "data", [] =>
    throw ("InplaceVector::data() on stack-local variable requires memory-backed storage " ++
      "(store InplaceVector in a struct/UniquePtr or pass via pointer/ref, " ++
      "or iterate with operator[] / range-based for)")
  | _, _ => throw s!"unknown or wrong-arity method 'InplaceVector::{meth}'"

mutual
  private partial def lowerIVecExpr (e : CppExpr) : IVecM CppExpr := do
    let st ← get
    let ge := lowerIVecExpr
    match e with
    | .methodCall (.var nm) meth args =>
      if let some spec := lookupLocalIVec? st nm then
        return ← lowerLocalIVecMethodCall nm spec meth (← args.mapM ge)
      pure (.methodCall (← ge (.var nm)) meth (← args.mapM ge))
    | .index (.var nm) idxRaw =>
      if let some spec := lookupLocalIVec? st nm then
        let idxE ← ge idxRaw
        let chkIdx := CppExpr.stdCall "__cpp_ivec_idx_chk" [] [idxE]
        let iTmp ← freshIVecTmp "idx"
        let u64Ty := QualType.plain CppType.u64
        emitIVecPre (.decl u64Ty iTmp (.expr (.staticCast u64Ty chkIdx)))
        emitIVecPre (.checkStmt (.binary .lt (.var iTmp) (.var (ivecSzVar nm))) 0)
        if spec.cap == 0 then
          let zTmp ← freshIVecTmp "zero"
          emitIVecPre (.decl spec.elemTy zTmp .zeroInit)
          return .var zTmp
        else return buildBalancedIVecRead nm iTmp 0 spec.cap
      pure (.index (.var nm) (← ge idxRaw))
    | .stdMove (.var nm) =>
      if (lookupLocalIVec? st nm).isSome then
        throw (s!"std::move({nm}) on stack-local InplaceVector is only supported " ++
          "in variable initialization or assignment")
      pure (.stdMove (.var nm))
    | .var nm =>
      if (lookupLocalIVec? st nm).isSome then
        throw (s!"stack-local InplaceVector '{nm}' cannot be passed by value/reference " ++
          "directly (allocate in struct/UniquePtr or access elements via operator[])")
      pure (.var nm)
    | .cast t s => pure (.cast t (← ge s))
    | .staticCast t s => pure (.staticCast t (← ge s))
    | .reinterpretCast t s => pure (.reinterpretCast t (← ge s))
    | .sizeofExpr s => pure (.sizeofExpr (← ge s))
    | .unary op s => pure (.unary op (← ge s))
    | .binary .logand l r =>
      let l' ← ge l
      let (rPre, r') ← withIsolatedIVecPre (ge r)
      if rPre.isEmpty then pure (.binary .logand l' r')
      else
        let sc ← freshIVecTmp "sc"
        emitIVecPre (.decl (QualType.plain .bool) sc (.expr (.boolLit false)))
        emitIVecPre (.ifStmt l' (.block (rPre ++ [.assign (.var sc) none r'])) none)
        pure (.var sc)
    | .binary .logor l r =>
      let l' ← ge l
      let (rPre, r') ← withIsolatedIVecPre (ge r)
      if rPre.isEmpty then pure (.binary .logor l' r')
      else
        let sc ← freshIVecTmp "sc"
        emitIVecPre (.decl (QualType.plain .bool) sc (.expr (.boolLit true)))
        emitIVecPre (.ifStmt (.unary .lognot l')
          (.block (rPre ++ [.assign (.var sc) none r'])) none)
        pure (.var sc)
    | .binary op l r => pure (.binary op (← ge l) (← ge r))
    | .ternary c t f =>
      let c' ← ge c
      let (tPre, t') ← withIsolatedIVecPre (ge t)
      let (fPre, f') ← withIsolatedIVecPre (ge f)
      if tPre.isEmpty && fPre.isEmpty then pure (.ternary c' t' f')
      else throw "InplaceVector mutating call inside '?:' branch must be bound to a local first"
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
    | .optSome t v => pure (.optSome t (← ge v))
    | .expOk t1 t2 v? => pure (.expOk t1 t2 (← v?.mapM ge))
    | .expErr t1 t2 v => pure (.expErr t1 t2 (← ge v))
    | .spanMake t p n => pure (.spanMake t (← ge p) (← ge n))
    | .tupleLit es => pure (.tupleLit (← es.mapM ge))
    | other => pure other

  private partial def lowerIVecLVal (lv : CppLVal) : IVecM CppLVal := do
    match lv with
    | .var nm => pure (.var nm)
    | .deref p => pure (.deref (← lowerIVecExpr p))
    | .arrow p f => pure (.arrow (← lowerIVecExpr p) f)
    | .index a i => pure (.index (← lowerIVecExpr a) (← lowerIVecExpr i))
    | .dot b f => pure (.dot (← lowerIVecLVal b) f)
    | .exprDot b f => pure (.exprDot (← lowerIVecExpr b) f)

  private partial def emitLocalIVecDecls (nm : String) (spec : LocalIVecSpec)
      (copyFrom? : Option (String × Bool)) : IVecM (List CppStmt) := do
    let u64Ty := QualType.plain CppType.u64
    match copyFrom? with
    | none =>
      let szDecl := CppStmt.decl u64Ty (ivecSzVar nm) (.expr (.intLit 0 .ull true))
      let elemDecls := (List.range spec.cap).map fun i =>
        CppStmt.decl spec.elemTy (ivecElemVar nm i) .zeroInit
      pure (szDecl :: elemDecls)
    | some (srcNm, isMove) =>
      let st ← get
      let some srcSpec := lookupLocalIVec? st srcNm
        | throw s!"InplaceVector initializer '{srcNm}' is not a matching local InplaceVector"
      if srcSpec.cap != spec.cap || !canonTypeEq st.sym srcSpec.elemTy.ty spec.elemTy.ty then
        throw s!"InplaceVector type mismatch initializing '{nm}' from '{srcNm}'"
      let szDecl := CppStmt.decl u64Ty (ivecSzVar nm) (.expr (.var (ivecSzVar srcNm)))
      let elemDecls := (List.range spec.cap).map fun i =>
        let ev := if isMove then CppExpr.stdMove (.var (ivecElemVar srcNm i))
          else .var (ivecElemVar srcNm i)
        CppStmt.decl spec.elemTy (ivecElemVar nm i) (.expr ev)
      let clrSrc := if isMove then
          [CppStmt.exprStmt (.stdCall "__cpp_ivec_moved" [] [.var (ivecSzVar srcNm)])]
        else []
      pure ((szDecl :: elemDecls) ++ clrSrc)

  private partial def lowerIVecStmtList (stmts : List CppStmt) : IVecM (List CppStmt) := do
    let savedLocs := (← get).locals
    let savedShad := (← get).shadowed
    let mut out : List CppStmt := []
    for s in stmts do
      let (pre, ss) ← withIsolatedIVecPre (lowerIVecStmt s)
      out := out ++ pre ++ ss
    modify fun st => { st with locals := savedLocs, shadowed := savedShad }
    pure out

  private partial def lowerIVecSingleBlock (s : CppStmt) : IVecM CppStmt := do
    match s with
    | .block ss => pure (.block (← lowerIVecStmtList ss))
    | _ =>
      let ss ← lowerIVecStmtList [s]
      match ss with
      | [one] => pure one
      | many => pure (.block many)

  private partial def lowerIVecStmt (s : CppStmt) : IVecM (List CppStmt) := do
    let st ← get
    match s with
    | .empty => pure [.empty]
    | .block ss => pure [.block (← lowerIVecStmtList ss)]
    | .decl ty nm init =>
      if let some spec ← isLocalIVecDeclType? ty then
        let copyFrom? ← match init with
          | .zeroInit | .ctorArgs [] => pure none
          | .expr (.ctorCall _ []) => pure none
          | .expr (.var srcNm) => pure (some (srcNm, false))
          | .expr (.stdMove (.var srcNm)) => pure (some (srcNm, true))
          | _ => throw s!"unsupported initializer for stack-local InplaceVector '{nm}'"
        let ds ← emitLocalIVecDecls nm spec copyFrom?
        modify fun s0 => {
          s0 with
          locals := s0.locals.insert nm spec
          shadowed := s0.shadowed.erase nm
        }
        return ds
      let init' ← match init with
        | .zeroInit => pure CppInitVal.zeroInit
        | .expr e => pure (CppInitVal.expr (← lowerIVecExpr e))
        | .ctorArgs as => pure (CppInitVal.ctorArgs (← as.mapM lowerIVecExpr))
      if st.locals.contains nm then
        modify fun s0 => { s0 with shadowed := s0.shadowed.insert nm }
      pure [.decl ty nm init']
    | .ctorDecl ty nm args =>
      if let some spec ← isLocalIVecDeclType? ty then
        let copyFrom? ← match args with
          | [] => pure none
          | [.var srcNm] => pure (some (srcNm, false))
          | [.stdMove (.var srcNm)] => pure (some (srcNm, true))
          | _ => throw s!"InplaceVector '{nm}' constructor accepts 0 or 1 InplaceVector argument"
        let ds ← emitLocalIVecDecls nm spec copyFrom?
        modify fun s0 => {
          s0 with
          locals := s0.locals.insert nm spec
          shadowed := s0.shadowed.erase nm
        }
        return ds
      let args' ← args.mapM lowerIVecExpr
      if st.locals.contains nm then
        modify fun s0 => { s0 with shadowed := s0.shadowed.insert nm }
      pure [.ctorDecl ty nm args']
    | .autoDecl ty nm init =>
      match init with
      | .ctorCall cty [] =>
        if let some spec ← isLocalIVecDeclType? cty then
          let ds ← emitLocalIVecDecls nm spec none
          modify fun s0 => {
            s0 with locals := s0.locals.insert nm spec, shadowed := s0.shadowed.erase nm
          }
          return ds
      | .var srcNm =>
        if let some spec := lookupLocalIVec? st srcNm then
          if !ty.isAnyRef then
            let ds ← emitLocalIVecDecls nm spec (some (srcNm, false))
            modify fun s0 => {
              s0 with locals := s0.locals.insert nm spec, shadowed := s0.shadowed.erase nm
            }
            return ds
      | .stdMove (.var srcNm) =>
        if let some spec := lookupLocalIVec? st srcNm then
          if !ty.isAnyRef then
            let ds ← emitLocalIVecDecls nm spec (some (srcNm, true))
            modify fun s0 => {
              s0 with locals := s0.locals.insert nm spec, shadowed := s0.shadowed.erase nm
            }
            return ds
      | _ => pure ()
      let init' ← lowerIVecExpr init
      if st.locals.contains nm then
        modify fun s0 => { s0 with shadowed := s0.shadowed.insert nm }
      pure [.autoDecl ty nm init']
    | .assign (.var nm) none rhs =>
      if let some spec := lookupLocalIVec? st nm then
        let (srcNm, isMove) ← match rhs with
          | .var sNm => pure (sNm, false)
          | .stdMove (.var sNm) => pure (sNm, true)
          | .ctorCall _ [] =>
            return [.assign (.var (ivecSzVar nm)) none (.intLit 0 .ull true)]
          | _ => throw s!"invalid right-hand side in assignment to InplaceVector '{nm}'"
        let some srcSpec := lookupLocalIVec? st srcNm
          | throw s!"cannot assign non-local InplaceVector '{srcNm}' to '{nm}'"
        if srcSpec.cap != spec.cap || !canonTypeEq st.sym srcSpec.elemTy.ty spec.elemTy.ty then
          throw s!"InplaceVector type mismatch assigning '{srcNm}' to '{nm}'"
        if nm == srcNm then
          return []
        let mut stmts : List CppStmt :=
          [.assign (.var (ivecSzVar nm)) none (.var (ivecSzVar srcNm))]
        for i in [:spec.cap] do
          let ev := if isMove then CppExpr.stdMove (.var (ivecElemVar srcNm i))
            else .var (ivecElemVar srcNm i)
          stmts := stmts ++ [.assign (.var (ivecElemVar nm i)) none ev]
        if isMove then
          let moved := CppExpr.stdCall "__cpp_ivec_moved" [] [.var (ivecSzVar srcNm)]
          stmts := stmts ++ [.exprStmt moved]
        return stmts
      pure [.assign (.var nm) none (← lowerIVecExpr rhs)]
    | .assign (.index (.var nm) idxRaw) op? rhsRaw =>
      if let some spec := lookupLocalIVec? st nm then
        if spec.elemIsConst || spec.vecIsConst then
          throw s!"cannot modify element of const InplaceVector '{nm}'"
        let idxE ← lowerIVecExpr idxRaw
        let chkIdx := CppExpr.stdCall "__cpp_ivec_idx_chk" [] [idxE]
        let rhsE ← lowerIVecExpr rhsRaw
        let iTmp ← freshIVecTmp "widx"
        let vTmp ← freshIVecTmp "wval"
        let u64Ty := QualType.plain CppType.u64
        let sw := buildIVecWriteSwitch nm iTmp spec.cap fun ev =>
          .assign (.var ev) op? (.var vTmp)
        return [
          .decl u64Ty iTmp (.expr (.staticCast u64Ty chkIdx)),
          .checkStmt (.binary .lt (.var iTmp) (.var (ivecSzVar nm))) 0,
          .decl spec.elemTy vTmp (.expr rhsE),
          sw
        ]
      pure [.assign (← lowerIVecLVal (.index (.var nm) idxRaw)) op? (← lowerIVecExpr rhsRaw)]
    | .incDec (.index (.var nm) idxRaw) isInc =>
      if let some spec := lookupLocalIVec? st nm then
        if spec.elemIsConst || spec.vecIsConst then
          throw s!"cannot modify element of const InplaceVector '{nm}'"
        let idxE ← lowerIVecExpr idxRaw
        let chkIdx := CppExpr.stdCall "__cpp_ivec_idx_chk" [] [idxE]
        let iTmp ← freshIVecTmp "iidx"
        let u64Ty := QualType.plain CppType.u64
        let sw := buildIVecWriteSwitch nm iTmp spec.cap fun ev =>
          .incDec (.var ev) isInc
        return [
          .decl u64Ty iTmp (.expr (.staticCast u64Ty chkIdx)),
          .checkStmt (.binary .lt (.var iTmp) (.var (ivecSzVar nm))) 0,
          sw
        ]
      pure [.incDec (← lowerIVecLVal (.index (.var nm) idxRaw)) isInc]
    | .assign lv op? rhs =>
      pure [.assign (← lowerIVecLVal lv) op? (← lowerIVecExpr rhs)]
    | .incDec lv isInc =>
      pure [.incDec (← lowerIVecLVal lv) isInc]
    | .exprStmt e =>
      let e' ← lowerIVecExpr e
      match e' with
      | .intLit 0 .none true => pure []
      | _ => pure [.exprStmt e']
    | .callStmt tgts fn isG args =>
      let args' ← args.mapM lowerIVecExpr
      let tgts' ← tgts.mapM fun
        | .lval lv => do pure (CppCallTarget.lval (← lowerIVecLVal lv))
        | other => pure other
      pure [.callStmt tgts' fn isG args']
    | .rangeFor elemTy varName (.var nm) body =>
      if let some spec := lookupLocalIVec? st nm then
        if elemTy.isRef && !elemTy.stripRef.isConst then
          throw (s!"mutable reference range-for 'for (auto & {varName} : {nm})' on " ++
            "stack-local InplaceVector is unsupported (use indexed assignment nm[i] = ...)")
        let kVar ← freshIVecTmp "for"
        let u64Ty := QualType.plain CppType.u64
        let elemRead :=
          if spec.cap == 0 then CppExpr.intLit 0 .none true
          else buildBalancedIVecRead nm kVar 0 spec.cap
        let bindElem :=
          if elemTy.hasAuto then CppStmt.autoDecl { elemTy.stripRef with isConst := elemTy.isConst }
            varName elemRead
          else CppStmt.decl elemTy.stripRef varName (.expr elemRead)
        let bodyBlk ← lowerIVecSingleBlock body
        let bodySs := match bodyBlk with | .block xs => xs | one => [one]
        let loop := CppStmt.forStmt
          (some (.decl u64Ty kVar (.expr (.intLit 0 .ull true))))
          (some (.binary .lt (.var kVar) (.var (ivecSzVar nm))))
          (some (.incDec (.var kVar) true))
          (.block (bindElem :: bodySs))
        return [loop]
      pure [.rangeFor elemTy varName (.var nm) (← lowerIVecSingleBlock body)]
    | .rangeFor elemTy varName rng body =>
      pure [.rangeFor elemTy varName (← lowerIVecExpr rng) (← lowerIVecSingleBlock body)]
    | .ifStmt c t e? =>
      let c' ← lowerIVecExpr c
      let t' ← lowerIVecSingleBlock t
      let e'? ← e?.mapM lowerIVecSingleBlock
      pure [.ifStmt c' t' e'?]
    | .whileStmt c b =>
      let (cPre, c') ← withIsolatedIVecPre (lowerIVecExpr c)
      let b' ← lowerIVecSingleBlock b
      if cPre.isEmpty then pure [.whileStmt c' b']
      else
        let guard := CppStmt.ifStmt (.unary .lognot c') (.block [.breakStmt]) none
        let bSs := match b' with | .block xs => xs | one => [one]
        pure [.whileStmt (.boolLit true) (.block (cPre ++ [guard] ++ bSs))]
    | .doWhileStmt b c =>
      let b' ← lowerIVecSingleBlock b
      let (cPre, c') ← withIsolatedIVecPre (lowerIVecExpr c)
      let dw ← buildHoistedDoWhileStmt freshIVecTmp b' cPre c'
      pure [dw]
    | .forStmt i? c? st? b =>
      let savedLocs := st.locals
      let savedShad := st.shadowed
      let i'? ← match i? with
        | none => pure none
        | some (.block ss) =>
          let mut iOut : List CppStmt := []
          for s0 in ss do
            let (p, xs) ← withIsolatedIVecPre (lowerIVecStmt s0)
            iOut := iOut ++ p ++ xs
          pure (some (match iOut with | [one] => one | many => .block many))
        | some s0 =>
          let (p, xs) ← withIsolatedIVecPre (lowerIVecStmt s0)
          let all := p ++ xs
          pure (some (match all with | [one] => one | many => .block many))
      let (cPre, c'?) ← withIsolatedIVecPre (c?.mapM lowerIVecExpr)
      let (stPre, st'?) ← match st? with
        | none => pure ([], none)
        | some stS =>
          let (p, xs) ← withIsolatedIVecPre (lowerIVecStmt stS)
          pure (p, some (match xs with | [one] => one | many => .block many))
      let b' ← lowerIVecSingleBlock b
      modify fun s0 => { s0 with locals := savedLocs, shadowed := savedShad }
      if cPre.isEmpty && stPre.isEmpty then
        pure [.forStmt i'? c'? st'? b']
      else
        let guard := match c'? with
          | some ce => cPre ++ [CppStmt.ifStmt (.unary .lognot ce) (.block [.breakStmt]) none]
          | none => []
        let stepAll := match st'? with
          | some ste => some (match stPre ++ [ste] with | [one] => one | many => .block many)
          | none => none
        let bSs := match b' with | .block xs => xs | one => [one]
        pure [.forStmt i'? none stepAll (.block (guard ++ bSs))]
    | .switchStmt sc arms =>
      let sc' ← lowerIVecExpr sc
      let arms' ← arms.mapM fun a => do
        pure { a with body := ← lowerIVecStmtList a.body }
      pure [.switchStmt sc' arms']
    | .retStmt vs => pure [.retStmt (← vs.mapM lowerIVecExpr)]
    | .labelStmt l inner =>
      let ss ← lowerIVecStmtList [inner]
      match ss with
      | [] => pure [.labelStmt l .empty]
      | h :: tl => pure (.labelStmt l h :: tl)
    | .assumeStmt c => pure [.assumeStmt (← lowerIVecExpr c)]
    | .checkStmt c ln => pure [.checkStmt (← lowerIVecExpr c) ln]
    | .assertStmt c ln => pure [.assertStmt (← lowerIVecExpr c) ln]
    | .staticAssertStmt c msg => pure [.staticAssertStmt (← lowerIVecExpr c) msg]
    | .tryStmt ty nm e => pure [.tryStmt ty nm (← lowerIVecExpr e)]
    | .tryVoidStmt e => pure [.tryVoidStmt (← lowerIVecExpr e)]
    | other => pure [other]
end

/-- Unroll eligible stack-local `InplaceVector<T, N>` variables across all bodies in `unit`. -/
def unrollLocalIVecsInUnit (sym : SymbolTable)
    (rawClasses : Std.HashMap String ClassDecl) (unit : CppUnit) :
    Except String CppUnit := do
  let runBody (curNs : List String) (usings : ScopeUsings) (body : List CppStmt) :
      Except String (List CppStmt) := do
    let (body', _) ← (lowerIVecStmtList body).run { sym, rawClasses, curNs, usings }
    pure body'
  let decls' ← unit.decls.mapM fun d =>
    match d with
    | .fnDecl fd => do
      let curNs :=
        if let some [clsCanon] := fd.qualClass then
          (sym.classes.get? clsCanon).map (·.nsPath) |>.getD []
        else sym.fnEnclosingNs.getD fd.name []
      let usings := sym.fnScopeUsings.getD fd.name (sym.activeUsings curNs)
      match fd.body with
      | none => pure d
      | some b => pure (.fnDecl { fd with body := some (← runBody curNs usings b) })
    | .classDecl cd => do
      if cd.isForwardDecl then return d
      let ci? := sym.classes.get? cd.name
      let curNs := ci?.map (·.nsPath) |>.getD []
      let usings :=
        (sym.activeUsings curNs).merge { typeAliases := ci?.map (·.typeAliases) |>.getD {} }
      let mapB {α : Type} (getB : α → Option (List CppStmt))
          (setB : α → Option (List CppStmt) → α) (xs : List α) : Except String (List α) :=
        xs.mapM fun x => do pure (setB x (← (getB x).mapM (runBody curNs usings)))
      let meths' ← mapB (·.body) (fun m b => { m with body := b }) cd.methods
      let ctors' ← mapB (·.body) (fun c b => { c with body := b }) cd.ctors
      let aops' ← mapB (·.body) (fun a b => { a with body := b }) cd.assignOps
      let ops' ← mapB (·.body) (fun o b => { o with body := b }) cd.operators
      let dtor' ← cd.dtor.mapM fun dt => do
        pure { dt with body := ← dt.body.mapM (runBody curNs usings) }
      pure (.classDecl {
        cd with
        methods := meths', ctors := ctors', assignOps := aops', operators := ops', dtor := dtor'
      })
    | .outOfLineCtor qc c => do
      let ci? := sym.classes.get? (qc.headD "")
      let curNs := ci?.map (·.nsPath) |>.getD []
      let usings := sym.activeUsings curNs
      pure (.outOfLineCtor qc { c with body := ← c.body.mapM (runBody curNs usings) })
    | .outOfLineAssignOp qc a => do
      let ci? := sym.classes.get? (qc.headD "")
      let curNs := ci?.map (·.nsPath) |>.getD []
      let usings := sym.activeUsings curNs
      pure (.outOfLineAssignOp qc { a with body := ← a.body.mapM (runBody curNs usings) })
    | other => pure other
  pure { decls := decls' }

end LeanQbe.T.Frontend.C0.Cpp
