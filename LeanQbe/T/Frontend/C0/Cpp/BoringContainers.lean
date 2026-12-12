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
public import LeanQbe.T.Frontend.C0.Cpp.ClassRaiiLower
public import LeanQbe.T.Frontend.C0.Cpp.ClassRaii
public import LeanQbe.T.Frontend.C0.Cpp.StdTypes
public import LeanQbe.T.Frontend.C0.Cpp.OverloadStd
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# BoringSSL Non-Throwing Move-Only Containers (`LeanQbe.T.Frontend.C0.Cpp.BoringContainers`)

Strictly additive `-fno-exceptions -fno-rtti` container primitives matching BoringSSL (`bssl::*`)
and compatible end-to-end with verified `C0Alloc` (`C0Heap *`):
* `UniquePtr<T>` & `MakeUnique<T>(heap, ...)`: move-only 2-register SROA owning pointer with
  `get()`, `release()`, `reset()`, `explicit operator bool() const`, `*p`, `p->...`,
  `== nullptr` / `!= nullptr`, and automatic RAII deleter (`T::~T` + `c0_free`) on scope exit
  unless moved-from.
* `Array<T>`: move-only 3-register SROA `(T * data, u64 size, void * heap)` owning buffer with
  `Init(n)`, `Init(heap, n)`, `Reset()`, `data()`, `size()`, `empty()`, bounds-checked
  `operator[]`, `MakeSpan()`, `MakeConstSpan()`, range-based `for`, and automatic RAII `c0_free`
  on scope exit unless moved-from.
* `InplaceVector<T, N>`: fixed-capacity inline `(T data[N], u64 size)` vector with `TryPushBack`,
  `PopBack`, `size`, `capacity`, `empty`, `data`, bounds-checked `operator[]`, `clear`, and
  range-based `for` — unrolled to zero-heap SSA registers for local stack variables of arbitrary
  capacity `N`, and laid out as a contiguous C0 struct when stored in memory.
* Byte-span helpers `MakeSpan(ptr, len)`, `MakeSpan(container)`, `MakeConstSpan(ptr, len)`,
  `MakeConstSpan(container)`, plus `span::first(n)` and `span::last(n)`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## Metadata for Synthesized BoringSSL Container Classes -/

/-- Kind of monomorphized BoringSSL container class. -/
inductive BoringKind : Type
  | uniquePtr (elem : QualType)
  | array (elem : QualType)
  | inplaceVec (elem : QualType) (cap : Nat)
  deriving BEq, Inhabited

/-- Registry mapping synthesized container struct names (`bssl_UniquePtr_*`, `bssl_Array_*`,
`bssl_InplaceVector_*`) back to their element types and capacities. -/
structure BoringRegistry : Type where
  byClass : Std.HashMap String BoringKind := {}
  deriving Inhabited

/-- Canonical synthesized class name for `UniquePtr<elem>`. -/
def uniquePtrClassName (elem : QualType) : String :=
  let plain := { elem with isConst := false }
  let cTag := if elem.isConst then "c_" else ""
  s!"bssl_UniquePtr_{cTag}{mangleType plain}"

/-- Canonical synthesized class name for `Array<elem>`. -/
def boringArrayClassName (elem : QualType) : String :=
  let plain := { elem with isConst := false }
  s!"bssl_Array_{mangleType plain}"

/-- Canonical synthesized class name for memory-backed `InplaceVector<elem, cap>`. -/
def inplaceVecClassName (elem : QualType) (cap : Nat) : String :=
  let plain := { elem with isConst := false }
  s!"bssl_InplaceVector_{cap}_{mangleType plain}"

/-! ## Stack-Local `InplaceVector<T, N>` Zero-Heap SSA Unrolling -/

private structure LocalIVecSpec where
  elemTy : QualType
  cap : Nat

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
  | .inplaceVector sub _ | .array sub _ => isNonTrivialLocalIVecElem sym rawClasses seen sub
  | .structTag [nm] _ | .named [nm] _ =>
    if seen.contains nm then false
    else match rawClasses.get? nm with
      | some cd => cd.dtor.isSome || cd.baseClass.isSome || !cd.bases.isEmpty ||
          cd.ctors.any (fun c => c.isDeleted || c.params.any (·.ty.isRValRef)) ||
          cd.assignOps.any (fun a => a.isDeleted || a.param.ty.isRValRef) ||
          cd.fields.any (fun f => isNonTrivialLocalIVecElem sym rawClasses (nm :: seen) f.ty)
      | none => (sym.classes.get? nm).any fun ci =>
          ci.hasUserDtor || ci.hasSubobjDtor || ci.hasVirtualDtor || ci.isMoveOnly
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
    pure (some { elemTy := { elem with isConst := false }, cap })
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
    emitIVecPre (.checkStmt (.binary .gt szE (.intLit 0 .ull true)) 0)
    emitIVecPre (.assign (.var szVar) (some .sub) (.intLit 1 .ull true))
    pure (.intLit 0 .none true)
  | "Shrink", [nE] | "shrink", [nE] =>
    let nTmp ← freshIVecTmp "shrn"
    emitIVecPre (.decl u64Ty nTmp (.expr (.staticCast u64Ty nE)))
    emitIVecPre (.checkStmt (.binary .le (.var nTmp) szE) 0)
    emitIVecPre (.assign (.var szVar) none (.var nTmp))
    pure (.intLit 0 .none true)
  | "TryPushBack", [valE] | "try_push_back", [valE] =>
    let okTmp ← freshIVecTmp "ok"
    emitIVecPre (.decl (QualType.plain .bool) okTmp (.expr (.boolLit false)))
    if spec.cap > 0 then
      let vTmp ← freshIVecTmp "val"
      let sw := buildIVecWriteSwitch nm szVar spec.cap fun ev => .assign (.var ev) none (.var vTmp)
      let blk := CppStmt.block [
        .decl spec.elemTy vTmp (.expr valE), sw,
        .assign (.var szVar) (some .add) (.intLit 1 .ull true),
        .assign (.var okTmp) none (.boolLit true)
      ]
      emitIVecPre (.ifStmt (.binary .lt szE (.intLit (Int.ofNat spec.cap) .ull true)) blk none)
    else emitIVecPre (.exprStmt szE)
    pure (.var okTmp)
  | "TryResize", [nE] | "try_resize", [nE] =>
    let nTmp ← freshIVecTmp "rszn"
    let okTmp ← freshIVecTmp "ok"
    let zTmp ← freshIVecTmp "zero"
    emitIVecPre (.decl u64Ty nTmp (.expr (.staticCast u64Ty nE)))
    emitIVecPre (.decl (QualType.plain .bool) okTmp (.expr (.boolLit false)))
    emitCapWrite (.var nTmp) szE [.decl spec.elemTy zTmp .zeroInit]
      (fun _ ev => .assign (.var ev) none (.var zTmp)) okTmp
    pure (.var okTmp)
  | "TryCopyFrom", [spE] | "try_copy_from", [spE] =>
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
        let iTmp ← freshIVecTmp "idx"
        let u64Ty := QualType.plain CppType.u64
        emitIVecPre (.decl u64Ty iTmp (.expr (.staticCast u64Ty idxE)))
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
        let idxE ← lowerIVecExpr idxRaw
        let rhsE ← lowerIVecExpr rhsRaw
        let iTmp ← freshIVecTmp "widx"
        let vTmp ← freshIVecTmp "wval"
        let u64Ty := QualType.plain CppType.u64
        let sw := buildIVecWriteSwitch nm iTmp spec.cap fun ev =>
          .assign (.var ev) op? (.var vTmp)
        return [
          .decl u64Ty iTmp (.expr (.staticCast u64Ty idxE)),
          .checkStmt (.binary .lt (.var iTmp) (.var (ivecSzVar nm))) 0,
          .decl spec.elemTy vTmp (.expr rhsE),
          sw
        ]
      pure [.assign (← lowerIVecLVal (.index (.var nm) idxRaw)) op? (← lowerIVecExpr rhsRaw)]
    | .incDec (.index (.var nm) idxRaw) isInc =>
      if let some spec := lookupLocalIVec? st nm then
        let idxE ← lowerIVecExpr idxRaw
        let iTmp ← freshIVecTmp "iidx"
        let u64Ty := QualType.plain CppType.u64
        let sw := buildIVecWriteSwitch nm iTmp spec.cap fun ev =>
          .incDec (.var ev) isInc
        return [
          .decl u64Ty iTmp (.expr (.staticCast u64Ty idxE)),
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

private def unrollLocalIVecsInUnit (sym : SymbolTable)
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

/-! ## Monomorphization of `UniquePtr<T>`, `Array<T>`, and Memory-Backed `InplaceVector<T, N>` -/

private structure MonoState where
  sym : SymbolTable
  rawClasses : Std.HashMap String ClassDecl := {}
  reg : BoringRegistry := {}
  synthOrder : List String := []
  synthClasses : Std.HashMap String ClassDecl := {}
  needsAllocExterns : Bool := false
  spanElems : List QualType := []
  spanElemTags : Std.HashSet String := {}
  needSpanBack : Bool := false
  needSpanLast : Bool := false
  localTys : Std.HashMap String QualType := {}

private abbrev MonoM := StateT MonoState (Except String)

private def c0HeapArgExpr (sym : SymbolTable) (fnName : String) (voidPtrExpr : CppExpr) :
    CppExpr :=
  let paramTy? :=
    ((sym.fnByMangled.get? fnName).bind fun fi => fi.params.head?.map (·.ty)).orElse fun () =>
    ((sym.fnOverloads.get? fnName).bind fun ovs =>
      ovs.head?.bind fun fi => fi.params.head?.map (·.ty))
  match paramTy? with
  | some pty =>
    if pty.ty == .ptr (QualType.plain .void) then voidPtrExpr
    else .reinterpretCast pty voidPtrExpr
  | none => voidPtrExpr

private def classNameInMono? (st : MonoState) (qt : QualType) : Option String :=
  match qt.ty with
  | .structTag [nm] _ | .unionTag [nm] _ | .named [nm] _ =>
    if st.sym.classes.contains nm || st.synthClasses.contains nm || st.rawClasses.contains nm then
      some nm
    else none
  | _ => none

private def baseClassInMono? (st : MonoState) (cls : String) (cd : ClassDecl) :
    Option String := do
  let (isG, bPath) ← cd.baseClass.orElse fun () =>
    cd.bases.head?.map fun b => (b.isGlobal, b.basePath)
  let ci? := st.sym.classes.get? cls
  let curNs := ci?.map (·.nsPath) |>.getD []
  let usings := (st.sym.activeUsings curNs).merge
    { typeAliases := ci?.map (·.typeAliases) |>.getD {} }
  match resolveClassInScope st.sym curNs usings bPath isG with
  | .ok (some c) => some c
  | _ =>
    match resolveTypeInScope st.sym curNs usings (QualType.plain (.named bPath isG)) with
    | .ok rqt => classNameInMono? st rqt
    | .error _ =>
      let cand := manglePath bPath
      if st.rawClasses.contains cand || st.sym.classes.contains cand then some cand else none

private partial def clsHasDefCtorInMono (st : MonoState) (seen : List String)
    (cls : String) : Bool :=
  if seen.contains cls then true
  else match st.rawClasses.get? cls with
    | some cd =>
      if !cd.ctors.isEmpty then
        cd.ctors.any fun c => !c.isDeleted && c.params.all (·.defaultVal.isSome)
      else match baseClassInMono? st cls cd with
        | some b => clsHasDefCtorInMono st (cls :: seen) b
        | none => true
    | none =>
      match st.sym.classes.get? cls with
      | some ci => ci.ctors.isEmpty ||
        ci.ctors.any fun c => !c.isDeleted && c.params.all (·.defaultVal.isSome)
      | none => true

private partial def clsHasVirtualDtorInMono (st : MonoState) (seen : List String)
    (cls : String) : Bool :=
  if seen.contains cls then false
  else match st.rawClasses.get? cls with
    | some cd =>
      (cd.dtor.any fun dt =>
        dt.isVirtual || dt.isOverride || dt.isFinal || dt.isPureVirtual) ||
      ((baseClassInMono? st cls cd).any fun b => clsHasVirtualDtorInMono st (cls :: seen) b)
    | none =>
      match st.sym.classes.get? cls with
      | some ci => ci.hasVirtualDtor
      | none => false

mutual
  private partial def clsNeedsDestroyInMono (st : MonoState) (seen : List String)
      (cls : String) : Bool :=
    if seen.contains cls then false
    else match st.reg.byClass.get? cls with
      | some (.uniquePtr _) | some (.array _) => true
      | some (.inplaceVec sub _) => typeNeedsDestroyInMono st (cls :: seen) sub
      | none =>
        match st.rawClasses.get? cls with
        | some cd =>
          (cd.dtor.any fun d => !d.isDefaulted || d.isVirtual ||
            d.isOverride || d.isFinal || d.isPureVirtual) ||
          (!cd.isUnion && cd.fields.any fun f => typeNeedsDestroyInMono st (cls :: seen) f.ty) ||
          ((baseClassInMono? st cls cd).any fun b => clsNeedsDestroyInMono st (cls :: seen) b)
        | none =>
          match st.sym.classes.get? cls with
          | some ci => ci.hasUserDtor || ci.hasSubobjDtor || ci.hasVirtualDtor
          | none => false

  private partial def typeNeedsDestroyInMono (st : MonoState) (seen : List String)
      (qt : QualType) : Bool :=
    match qt.ty with
    | .uniquePtr _ | .boringArray _ => true
    | .inplaceVector sub _ | .array sub _ => typeNeedsDestroyInMono st seen sub
    | .structTag [nm] _ | .named [nm] _ =>
      let resolved := match resolveTypeInScope st.sym [] {} qt with
        | .ok rqt => match rqt.ty with
          | .uniquePtr _ | .boringArray _ => none
          | .structTag [rn] _ | .named [rn] _ => some rn
          | _ => some nm
        | .error _ => some nm
      match resolved with
      | some rn => clsNeedsDestroyInMono st seen rn
      | none => true
    | _ =>
      match resolveTypeInScope st.sym [] {} qt with
      | .ok rqt => if rqt.ty == qt.ty then false else typeNeedsDestroyInMono st seen rqt
      | .error _ => false
end

mutual
  private partial def clsNeedsInitInMono (st : MonoState) (seen : List String)
      (cls : String) : Bool :=
    if seen.contains cls then false
    else if st.reg.byClass.contains cls then true
    else match st.rawClasses.get? cls with
      | some cd =>
        let hasDefCtor := clsHasDefCtorInMono st seen cls
        let hasVirt := cd.methods.any fun m =>
          m.isVirtual || m.isOverride || m.isFinal || m.isPureVirtual
        hasDefCtor && (
          !cd.ctors.isEmpty || !cd.fieldDefaults.isEmpty || cd.dtor.isSome || hasVirt ||
          (!cd.isUnion && cd.fields.any fun f => typeNeedsInitInMono st (cls :: seen) f.ty) ||
          ((baseClassInMono? st cls cd).any fun b => clsNeedsInitInMono st (cls :: seen) b))
      | none =>
        match st.sym.classes.get? cls with
        | some ci =>
          let hasDefCtor := ci.ctors.isEmpty ||
            ci.ctors.any (fun c => !c.isDeleted && c.params.all (·.defaultVal.isSome))
          hasDefCtor && (!ci.ctors.isEmpty || ci.hasUserDtor || ci.hasSubobjDtor)
        | none => false

  private partial def typeNeedsInitInMono (st : MonoState) (seen : List String)
      (qt : QualType) : Bool :=
    match qt.ty with
    | .uniquePtr _ | .boringArray _ | .inplaceVector _ _ => true
    | .array sub _ => typeNeedsInitInMono st seen sub
    | .structTag [nm] _ | .named [nm] _ =>
      let resolved := match resolveTypeInScope st.sym [] {} qt with
        | .ok rqt => match rqt.ty with
          | .uniquePtr _ | .boringArray _ | .inplaceVector _ _ => none
          | .structTag [rn] _ | .named [rn] _ => some rn
          | _ => some nm
        | .error _ => some nm
      match resolved with
      | some rn => clsNeedsInitInMono st seen rn
      | none => true
    | _ =>
      match resolveTypeInScope st.sym [] {} qt with
      | .ok rqt => if rqt.ty == qt.ty then false else typeNeedsInitInMono st seen rqt
      | .error _ => false
end

private partial def clsIsNonCopyableInMono (st : MonoState) (seen : List String)
    (cls : String) : Bool :=
  if seen.contains cls then false
  else if st.reg.byClass.contains cls || clsNeedsDestroyInMono st [] cls then true
  else match st.rawClasses.get? cls with
    | some cd =>
      cd.ctors.any (fun c => c.isDeleted || c.params.any (·.ty.isRValRef)) ||
      cd.assignOps.any (fun a => a.isDeleted || a.param.ty.isRValRef) ||
      ((baseClassInMono? st cls cd).any fun b => clsIsNonCopyableInMono st (cls :: seen) b) ||
      cd.fields.any fun f =>
        match f.ty.ty with
        | .uniquePtr _ | .boringArray _ => true
        | .structTag [sub] _ | .named [sub] _ => clsIsNonCopyableInMono st (cls :: seen) sub
        | _ => false
    | none => false

private partial def clsHasMoveInMono (st : MonoState) (seen : List String)
    (cls : String) : Bool :=
  if seen.contains cls then false
  else if st.reg.byClass.contains cls then true
  else match st.rawClasses.get? cls with
    | some cd =>
      cd.ctors.any (fun c => !c.isDeleted && c.params.any (·.ty.isRValRef)) ||
      cd.assignOps.any (fun a => !a.isDeleted && a.param.ty.isRValRef) ||
      (cd.dtor.isNone && cd.fields.any fun f =>
        match classNameInMono? st f.ty with
        | some sub => clsHasMoveInMono st (cls :: seen) sub
        | none => false)
    | none => false

private def elemIsCopyableInMono (st : MonoState) (elem : QualType) : Bool :=
  !(elem.ty matches .array _ _ | .inplaceVector _ _ | .uniquePtr _ | .boringArray _) &&
  !(match classNameInMono? st elem with
    | some cls => clsIsNonCopyableInMono st [] cls
    | none => false)

private def canPassElemByValInMono (st : MonoState) (elem : QualType) : Bool :=
  elemIsCopyableInMono st elem &&
  match classNameInMono? st elem with
  | some subCls =>
    match st.sym.classes.get? subCls with
    | some subCi =>
      subCi.sizeBytes == 1 || subCi.sizeBytes == 2 ||
      subCi.sizeBytes == 4 || subCi.sizeBytes == 8
    | none => false
  | none => true

private def elemHasDestroy? (st : MonoState) (elem : QualType) : Option String :=
  match classNameInMono? st elem with
  | some cls => if clsNeedsDestroyInMono st [] cls then some cls else none
  | none => none

private def elemHasDefaultInit? (st : MonoState) (elem : QualType) : Option String :=
  match classNameInMono? st elem with
  | some cls => if clsNeedsInitInMono st [] cls then some cls else none
  | none => none

private def mkMoveOnlySpecials (clsNm : String) (constRefSelf rvalRefSelf retRefSelf : QualType)
    (extraCtors : List CtorDecl) (moveFields : List (String × CppExpr))
    (assignPfx : List CppStmt) : List CtorDecl × List AssignOpDecl :=
  let moveCtor : CtorDecl := {
    className := clsNm, params := [{ ty := rvalRefSelf, name := some "other" }]
    inits := moveFields.map fun (f, _) => { fieldName := f, args := [.field (.var "other") f] }
    body := some (moveFields.map fun (f, z) => .assign (.dot (.var "other") f) none z)
    isInline := true
  }
  let ctors := extraCtors ++ [
    { className := clsNm, params := [{ ty := constRefSelf, name := some "other" }],
      isDeleted := true },
    moveCtor
  ]
  let assignOps : List AssignOpDecl := [
    { className := clsNm, retTy := retRefSelf,
      param := { ty := constRefSelf, name := some "other" }, isDeleted := true },
    { className := clsNm, retTy := retRefSelf,
      param := { ty := rvalRefSelf, name := some "other" }
      body := some [
        .ifStmt (.binary .ne .thisExpr (.unary .addrOf (.var "other")))
          (.block (assignPfx ++
            moveFields.map (fun (f, _) => .assign (.var f) none (.field (.var "other") f)) ++
            moveFields.map (fun (f, z) => .assign (.dot (.var "other") f) none z))) none,
        .retStmt [.unary .deref .thisExpr]
      ]
      isInline := true }
  ]
  (ctors, assignOps)

private def synthesizeUniquePtrClass (st : MonoState) (elem : QualType) :
    Except String ClassDecl := do
  let sym := st.sym
  if elem.ty == .void then
    throw "UniquePtr<void> is unsupported in C++0 (use UniquePtr<u8> or typed pointer)"
  if elem.isAnyRef then
    throw "UniquePtr<T&> is invalid: UniquePtr cannot own a reference"
  let clsNm := uniquePtrClassName elem
  let ptrTy := QualType.plain (.ptr elem)
  let rawElem := { elem with isConst := false }
  let rawPtrTy := QualType.plain (.ptr rawElem)
  let voidPtrTy := QualType.plain (.ptr (QualType.plain .void))
  let u64Ty := QualType.plain CppType.u64
  let clsTy := QualType.plain (.structTag [clsNm] false)
  let constRefSelf := QualType.plain (.ref { clsTy with isConst := true })
  let rvalRefSelf := QualType.plain (.rvalRef clsTy)
  let retRefSelf := QualType.plain (.ref clsTy)

  let freeHeapArg := c0HeapArgExpr sym "c0_free" (.var "m_heap")
  let callocHeapArg := c0HeapArgExpr sym "c0_calloc" (.var "h")
  let elemDtorStmts : List CppStmt :=
    match elemHasDestroy? st rawElem with
    | some subCls =>
      let mutPtr := if elem.isConst then CppExpr.reinterpretCast rawPtrTy (.var "m_ptr")
        else .var "m_ptr"
      if clsHasVirtualDtorInMono st [] subCls then
        [.exprStmt (.stdCall "cpp0::destroy" [] [mutPtr])]
      else
        [.exprStmt (.call [subCls, "destroy"] true [mutPtr])]
    | none => []
  let freeBlock : CppStmt := .ifStmt (.binary .ne (.var "m_ptr") .nullptr)
    (.block (elemDtorStmts ++ [
      .ifStmt (.binary .ne (.var "m_heap") .nullptr)
        (.block [.exprStmt (.call ["c0_free"] true
          [freeHeapArg, .reinterpretCast u64Ty (.var "m_ptr")])])
        none
    ])) none
  let resetBody : List CppStmt := [
    .ifStmt (.binary .ne (.var "m_ptr") (.var "p")) (.block [
      freeBlock,
      .assign (.var "m_ptr") none (.var "p"),
      .assign (.var "m_heap") none .nullptr
    ]) none
  ]
  let resetHeapBody : List CppStmt := [
    .ifStmt (.binary .ne (.var "m_ptr") (.var "p")) (.block [freeBlock]) none,
    .assign (.var "m_ptr") none (.var "p"),
    .assign (.var "m_heap") none (.var "h")
  ]
  let mkAllocHead (failRet : CppExpr) : List CppStmt := [
    .ifStmt (.binary .eq (.var "h") .nullptr) (.block [.retStmt [failRet]]) none,
    .decl u64Ty "__raw" (.expr (.call ["c0_calloc"] true
      [callocHeapArg, .intLit 1 .ull true, .sizeofTy rawElem])),
    .ifStmt (.binary .eq (.var "__raw") (.intLit 0 .ull true))
      (.block [.retStmt [failRet]]) none
  ]
  let elemDefaultInit : List CppStmt :=
    match elemHasDefaultInit? st rawElem with
    | some subCls => [.exprStmt (.call [subCls, "init"] true [.var "__p"])]
    | none => []
  let retPtr := if elem.isConst then CppExpr.staticCast ptrTy (.var "__p") else .var "__p"
  let allocZeroBody : List CppStmt := mkAllocHead (.ctorCall clsTy []) ++ [
    .decl rawPtrTy "__p" (.expr (.reinterpretCast rawPtrTy (.var "__raw")))
  ] ++ elemDefaultInit ++ [.retStmt [.ctorCall clsTy [.var "h", retPtr]]]

  let mut staticAllocMethods : List MethodDecl := [
    { name := "__alloc_zero", retTy := clsTy
      params := [{ ty := voidPtrTy, name := some "h" }]
      body := some allocZeroBody, isStatic := true, isInline := true },
    { name := "__alloc_raw", retTy := rawPtrTy
      params := [{ ty := voidPtrTy, name := some "h" }]
      body := some (mkAllocHead .nullptr ++ [.retStmt [.reinterpretCast rawPtrTy (.var "__raw")]])
      isStatic := true, isInline := true }
  ]
  if canPassElemByValInMono st rawElem then
    staticAllocMethods := staticAllocMethods ++ [{
      name := "__alloc_val", retTy := clsTy
      params := [{ ty := voidPtrTy, name := some "h" }, { ty := rawElem, name := some "v" }]
      body := some (mkAllocHead (.ctorCall clsTy []) ++ [
        .decl rawPtrTy "__p" (.expr (.reinterpretCast rawPtrTy (.var "__raw"))),
        .assign (.deref (.var "__p")) none (.var "v"),
        .retStmt [.ctorCall clsTy [.var "h", retPtr]]
      ])
      isStatic := true, isInline := true
    }]

  let (uptrCtors, uptrAssignOps) := mkMoveOnlySpecials clsNm constRefSelf rvalRefSelf retRefSelf [
    { className := clsNm, params := []
      inits := [{ fieldName := "m_ptr", args := [.nullptr] },
                { fieldName := "m_heap", args := [.nullptr] }]
      body := some [], isInline := true },
    { className := clsNm, params := [{ ty := ptrTy, name := some "p" }]
      inits := [{ fieldName := "m_ptr", args := [.var "p"] },
                { fieldName := "m_heap", args := [.nullptr] }]
      body := some [], isExplicit := false, isInline := true },
    { className := clsNm
      params := [{ ty := voidPtrTy, name := some "h" }, { ty := ptrTy, name := some "p" }]
      inits := [{ fieldName := "m_ptr", args := [.var "p"] },
                { fieldName := "m_heap", args := [.var "h"] }]
      body := some [], isInline := true }
  ] [("m_ptr", .nullptr), ("m_heap", .nullptr)] [.exprStmt (.call ["reset"] false [])]
  pure {
    name := clsNm
    isClass := true
    fields := [
      { name := some "m_ptr", ty := ptrTy, access := .private_ },
      { name := some "m_heap", ty := voidPtrTy, access := .private_ }
    ]
    ctors := uptrCtors
    assignOps := uptrAssignOps
    dtor := some {
      className := clsNm
      body := some [.exprStmt (.call ["reset"] false [])]
      isInline := true
    }
    methods := [
      {
        name := "get", retTy := ptrTy, params := []
        body := some [.retStmt [.var "m_ptr"]], isConst := true, isInline := true
      },
      {
        name := "__deref_ptr", retTy := ptrTy, params := []
        body := some [
          .checkStmt (.binary .ne (.var "m_ptr") .nullptr) 0,
          .retStmt [.var "m_ptr"]
        ]
        isConst := true, isInline := true
      },
      {
        name := "release", retTy := ptrTy, params := []
        body := some [
          .decl ptrTy "__tmp" (.expr (.var "m_ptr")),
          .assign (.var "m_ptr") none .nullptr,
          .assign (.var "m_heap") none .nullptr,
          .retStmt [.var "__tmp"]
        ]
        isConst := false, isInline := true
      },
      {
        name := "reset", retTy := QualType.plain .void
        params := [{ ty := ptrTy, name := some "p", defaultVal := some .nullptr }]
        body := some resetBody, isConst := false, isInline := true
      },
      {
        name := "reset_heap", retTy := QualType.plain .void
        params := [{ ty := voidPtrTy, name := some "h" }, { ty := ptrTy, name := some "p" }]
        body := some resetHeapBody, isConst := false, isInline := true
      },
      {
        name := "swap", retTy := QualType.plain .void
        params := [{ ty := retRefSelf, name := some "other" }]
        body := some [
          .decl ptrTy "__tp" (.expr (.var "m_ptr")),
          .decl voidPtrTy "__th" (.expr (.var "m_heap")),
          .assign (.var "m_ptr") none (.field (.var "other") "m_ptr"),
          .assign (.var "m_heap") none (.field (.var "other") "m_heap"),
          .assign (.dot (.var "other") "m_ptr") none (.var "__tp"),
          .assign (.dot (.var "other") "m_heap") none (.var "__th")
        ]
        isConst := false, isInline := true
      }
    ] ++ staticAllocMethods
  }

private def destroyElemRangeStmts (st : MonoState) (elem : QualType) (fromE : CppExpr)
    (reinitVacated : Bool := false) : List CppStmt :=
  match elemHasDestroy? st elem with
  | some subCls =>
    let reinitSt :=
      if reinitVacated then
        match elemHasDefaultInit? st elem with
        | some initCls => [.exprStmt (.call [initCls, "init"] true
            [.unary .addrOf (.index (.var "m_data") (.var "m_size"))])]
        | none => []
      else []
    [ .whileStmt (.binary .gt (.var "m_size") fromE) (.block ([
        .assign (.var "m_size") (some .sub) (.intLit 1 .ull true),
        .exprStmt (.call [subCls, "destroy"] true
          [.unary .addrOf (.index (.var "m_data") (.var "m_size"))])
      ] ++ reinitSt))
    ]
  | none => [.assign (.var "m_size") none fromE]

private def copySpanLoopStmts : List CppStmt :=
  let u64Ty := QualType.plain CppType.u64
  [ .forStmt (some (.decl u64Ty "__k" (.expr (.intLit 0 .ull true))))
      (some (.binary .lt (.var "__k") (.var "__n")))
      (some (.incDec (.var "__k") true))
      (.block [.assign (.index (.var "m_data") (.var "__k")) none
        (.index (.var "src") (.var "__k"))]) ]

private def mkBoringMeth (name : String) (retTy : QualType) (params : List ParamDecl)
    (body : List CppStmt) (isConst : Bool := false) (access : Access := .public_) :
    MethodDecl :=
  { name, retTy, params, body := some body, isConst, isInline := true, access }

private def synthesizeBoringArrayClass (st : MonoState) (elem0 : QualType) :
    Except String ClassDecl := do
  let sym := st.sym
  let elem := { elem0 with isConst := false }
  if elem.ty == .void then
    throw "Array<void> is invalid in C++0 (use Array<u8>)"
  if elem.isAnyRef then
    throw "Array<T&> is invalid: Array cannot store references"
  let clsNm := boringArrayClassName elem
  let ptrTy := QualType.plain (.ptr elem)
  let voidPtrTy := QualType.plain (.ptr (QualType.plain .void))
  let u64Ty := QualType.plain CppType.u64
  let boolTy := QualType.plain .bool
  let clsTy := QualType.plain (.structTag [clsNm] false)
  let constRefSelf := QualType.plain (.ref { clsTy with isConst := true })
  let rvalRefSelf := QualType.plain (.rvalRef clsTy)
  let retRefSelf := QualType.plain (.ref clsTy)

  let freeHeapArg := c0HeapArgExpr sym "c0_free" (.var "m_heap")
  let callocHeapArg := c0HeapArgExpr sym "c0_calloc" (.var "m_heap")
  let elemLoopDestroy : List CppStmt :=
    match elemHasDestroy? st elem with
    | some subCls => [
        .decl u64Ty "__i" (.expr (.var "m_size")),
        .whileStmt (.binary .gt (.var "__i") (.intLit 0 .ull true)) (.block [
          .assign (.var "__i") (some .sub) (.intLit 1 .ull true),
          .exprStmt (.call [subCls, "destroy"] true
            [.unary .addrOf (.index (.var "m_data") (.var "__i"))])
        ])
      ]
    | none => []
  let resetStmts : List CppStmt := [
    .ifStmt (.binary .ne (.var "m_data") .nullptr)
      (.block (elemLoopDestroy ++ [
        .ifStmt (.binary .ne (.var "m_heap") .nullptr)
          (.block [.exprStmt (.call ["c0_free"] true
            [freeHeapArg, .reinterpretCast u64Ty (.var "m_data")])])
          none,
        .assign (.var "m_data") none .nullptr
      ])) none,
    .assign (.var "m_size") none (.intLit 0 .ull true)
  ]
  let mkElemInitLoop (arrNm limNm : String) : List CppStmt :=
    match elemHasDefaultInit? st elem with
    | some subCls =>
      [ .forStmt (some (.decl u64Ty "__k" (.expr (.intLit 0 .ull true))))
          (some (.binary .lt (.var "__k") (.var limNm)))
          (some (.incDec (.var "__k") true))
          (.block [.exprStmt (.call [subCls, "init"] true
            [.unary .addrOf (.index (.var arrNm) (.var "__k"))])]) ]
    | none => []
  let allocTailStmts : List CppStmt := [
    .ifStmt (.binary .eq (.var "n") (.intLit 0 .ull true)) (.block [.retStmt [.boolLit true]]) none,
    .ifStmt (.binary .eq (.var "m_heap") .nullptr) (.block [.retStmt [.boolLit false]]) none,
    .decl u64Ty "__raw"
      (.expr (.call ["c0_calloc"] true [callocHeapArg, .var "n", .sizeofTy elem])),
    .ifStmt (.binary .eq (.var "__raw") (.intLit 0 .ull true))
      (.block [.retStmt [.boolLit false]]) none,
    .assign (.var "m_data") none (.reinterpretCast ptrTy (.var "__raw")),
    .assign (.var "m_size") none (.var "n")
  ] ++ mkElemInitLoop "m_data" "n" ++ [.retStmt [.boolLit true]]

  let shrinkStmts := .checkStmt (.binary .le (.var "n") (.var "m_size")) 0 ::
    destroyElemRangeStmts st elem (.var "n")
  let copyFromMethods : List MethodDecl :=
    if !elemIsCopyableInMono st elem then []
    else
      let srcSpanTy := QualType.plain (.span { elem with isConst := true })
      let mkCopy (ps : List ParamDecl) (hE : CppExpr) (updH : List CppStmt) : MethodDecl :=
        let cHeap := c0HeapArgExpr sym "c0_calloc" hE
        let failTail :=
          [.exprStmt (.call ["Reset"] false [])] ++ updH ++ [.retStmt [.boolLit false]]
        let cpyLoop := .forStmt (some (.decl u64Ty "__k" (.expr (.intLit 0 .ull true))))
          (some (.binary .lt (.var "__k") (.var "__n"))) (some (.incDec (.var "__k") true))
          (.block [.assign (.index (.var "__nd") (.var "__k")) none
            (.index (.var "src") (.var "__k"))])
        mkBoringMeth "CopyFrom" boolTy ps ([
          .decl u64Ty "__n" (.expr (.methodCall (.var "src") "size" [])),
          .ifStmt (.binary .eq (.var "__n") (.intLit 0 .ull true))
            (.block ([.exprStmt (.call ["Reset"] false [])] ++ updH ++
              [.retStmt [.boolLit true]])) none,
          .ifStmt (.binary .eq hE .nullptr) (.block failTail) none,
          .decl u64Ty "__raw"
            (.expr (.call ["c0_calloc"] true [cHeap, .var "__n", .sizeofTy elem])),
          .ifStmt (.binary .eq (.var "__raw") (.intLit 0 .ull true)) (.block failTail) none,
          .decl ptrTy "__nd" (.expr (.reinterpretCast ptrTy (.var "__raw")))
        ] ++ mkElemInitLoop "__nd" "__n" ++ [
          cpyLoop,
          .exprStmt (.call ["Reset"] false []),
          .assign (.var "m_data") none (.var "__nd"),
          .assign (.var "m_size") none (.var "__n")
        ] ++ updH ++ [.retStmt [.boolLit true]])
      [ mkCopy [{ ty := srcSpanTy, name := some "src" }] (.var "m_heap") [],
        mkCopy [{ ty := voidPtrTy, name := some "h" }, { ty := srcSpanTy, name := some "src" }]
          (.var "h") [.assign (.var "m_heap") none (.var "h")] ]
  let cElem := { elem with isConst := true }
  let cptrTy := QualType.plain (.ptr cElem)
  let mkSpE := CppExpr.spanMake (some elem) (.var "m_data") (.var "m_size")
  let mkCSpE := CppExpr.spanMake (some cElem) (.cast cptrTy (.var "m_data")) (.var "m_size")
  let atBody : List CppStmt := [
    .checkStmt (.binary .lt (.var "idx") (.var "m_size")) 0,
    .retStmt [.unary .addrOf (.index (.var "m_data") (.var "idx"))]
  ]
  let backBody : List CppStmt := [
    .checkStmt (.binary .gt (.var "m_size") (.intLit 0 .ull true)) 0,
    .retStmt [.unary .addrOf (.index (.var "m_data")
      (.binary .sub (.var "m_size") (.intLit 1 .ull true)))]
  ]
  let (arrCtors, arrAssignOps) := mkMoveOnlySpecials clsNm constRefSelf rvalRefSelf retRefSelf [
    { className := clsNm, params := []
      inits := [{ fieldName := "m_data", args := [.nullptr] },
                { fieldName := "m_size", args := [.intLit 0 .ull true] },
                { fieldName := "m_heap", args := [.nullptr] }]
      body := some [], isInline := true },
    { className := clsNm, params := [{ ty := voidPtrTy, name := some "h" }]
      inits := [{ fieldName := "m_data", args := [.nullptr] },
                { fieldName := "m_size", args := [.intLit 0 .ull true] },
                { fieldName := "m_heap", args := [.var "h"] }]
      body := some [], isExplicit := true, isInline := true }
  ] [("m_data", .nullptr), ("m_size", .intLit 0 .ull true), ("m_heap", .nullptr)] resetStmts
  pure {
    name := clsNm, isClass := true
    fields := [
      { name := some "m_data", ty := ptrTy, access := .private_ },
      { name := some "m_size", ty := u64Ty, access := .private_ },
      { name := some "m_heap", ty := voidPtrTy, access := .private_ }
    ]
    ctors := arrCtors, assignOps := arrAssignOps
    dtor := some { className := clsNm, body := some resetStmts, isInline := true }
    methods := [
      mkBoringMeth "Reset" (QualType.plain .void) [] resetStmts,
      mkBoringMeth "Init" boolTy [{ ty := u64Ty, name := some "n" }] (resetStmts ++ allocTailStmts),
      mkBoringMeth "Init" boolTy
        [{ ty := voidPtrTy, name := some "h" }, { ty := u64Ty, name := some "n" }]
        (resetStmts ++ [.assign (.var "m_heap") none (.var "h")] ++ allocTailStmts),
      mkBoringMeth "__data_raw" ptrTy [] [.retStmt [.var "m_data"]] true .private_,
      mkBoringMeth "__at_ptr" ptrTy [{ ty := u64Ty, name := some "idx" }] atBody true .private_,
      mkBoringMeth "__cat_ptr" cptrTy [{ ty := u64Ty, name := some "idx" }] atBody true,
      mkBoringMeth "__back_ptr" ptrTy [] backBody true .private_,
      mkBoringMeth "__cback_ptr" cptrTy [] backBody true,
      mkBoringMeth "__make_span" (QualType.plain (.span elem)) [] [.retStmt [mkSpE]] true,
      mkBoringMeth "__make_cspan" (QualType.plain (.span cElem)) [] [.retStmt [mkCSpE]] true,
      mkBoringMeth "__last" (QualType.plain (.span elem)) [{ ty := u64Ty, name := some "cnt" }]
        [.retStmt [.methodCall mkSpE "subspan"
          [.binary .sub (.var "m_size") (.var "cnt"), .var "cnt"]]] true,
      mkBoringMeth "__clast" (QualType.plain (.span cElem)) [{ ty := u64Ty, name := some "cnt" }]
        [.retStmt [.methodCall mkCSpE "subspan"
          [.binary .sub (.var "m_size") (.var "cnt"), .var "cnt"]]] true,
      mkBoringMeth "size" u64Ty [] [.retStmt [.var "m_size"]] true,
      mkBoringMeth "empty" boolTy []
        [.retStmt [.binary .eq (.var "m_size") (.intLit 0 .ull true)]] true
    ] ++ (["Shrink", "shrink"].map fun nm =>
      mkBoringMeth nm (QualType.plain .void) [{ ty := u64Ty, name := some "n" }] shrinkStmts
    ) ++ copyFromMethods
  }

private def synthesizeInplaceVecClass (st : MonoState) (elem0 : QualType) (cap : Nat) :
    Except String ClassDecl := do
  let elem := { elem0 with isConst := false }
  if elem.ty == .void then throw "InplaceVector<void, N> is invalid in C++0"
  if elem.isAnyRef then throw "InplaceVector<T&, N> is invalid"
  let clsNm := inplaceVecClassName elem cap
  let arrLen := if cap == 0 then 1 else cap
  let ptrTy := QualType.plain (.ptr elem)
  let cptrTy := QualType.plain (.ptr { elem with isConst := true })
  let u64Ty := QualType.plain CppType.u64
  let boolTy := QualType.plain .bool
  let elemDtor? := elemHasDestroy? st elem
  let clearBody := destroyElemRangeStmts st elem (.intLit 0 .ull true) false
  let popBody : List CppStmt := [
    .checkStmt (.binary .gt (.var "m_size") (.intLit 0 .ull true)) 0,
    .assign (.var "m_size") (some .sub) (.intLit 1 .ull true)
  ] ++ match elemDtor? with
    | some subCls =>
      [.exprStmt (.call [subCls, "destroy"] true
        [.unary .addrOf (.index (.var "m_data") (.var "m_size"))])]
    | none => []
  let shrinkBody := .checkStmt (.binary .le (.var "n") (.var "m_size")) 0 ::
    destroyElemRangeStmts st elem (.var "n") false
  let growStmts : List CppStmt :=
    let mkLoop (pfx : List CppStmt) (step : CppStmt) : List CppStmt := pfx ++ [
      .forStmt (some (.decl u64Ty "__k" (.expr (.var "m_size"))))
        (some (.binary .lt (.var "__k") (.var "n")))
        (some (.incDec (.var "__k") true)) (.block [step]),
      .assign (.var "m_size") none (.var "n"), .retStmt [.boolLit true]
    ]
    match elemHasDefaultInit? st elem with
    | some subCls => mkLoop [] (.exprStmt (.call [subCls, "init"] true
        [.unary .addrOf (.index (.var "m_data") (.var "__k"))]))
    | none =>
      if !elemIsCopyableInMono st elem then [.retStmt [.boolLit false]]
      else mkLoop [.decl elem "__z" .zeroInit]
        (.assign (.index (.var "m_data") (.var "__k")) none (.var "__z"))
  let tryResizeBody : List CppStmt := [
    .ifStmt (.binary .gt (.var "n") (.intLit (Int.ofNat cap) .ull true))
      (.block [.retStmt [.boolLit false]]) none,
    .ifStmt (.binary .le (.var "n") (.var "m_size"))
      (.block (destroyElemRangeStmts st elem (.var "n") false ++ [.retStmt [.boolLit true]])) none
  ] ++ growStmts
  let slotInitAt (idxE : CppExpr) : List CppStmt :=
    if elemDtor?.isNone then []
    else match elemHasDefaultInit? st elem with
      | some initCls => [.exprStmt (.call [initCls, "init"] true
          [.unary .addrOf (.index (.var "m_data") idxE)])]
      | none => []
  let pushMethods : List MethodDecl :=
    let mkPush (pTy : QualType) (rhsE : CppExpr) : List MethodDecl :=
      ["TryPushBack", "try_push_back"].map fun nm =>
        mkBoringMeth nm boolTy [{ ty := pTy, name := some "v" }] ([
          .ifStmt (.binary .ge (.var "m_size") (.intLit (Int.ofNat cap) .ull true))
            (.block [.retStmt [.boolLit false]]) none
        ] ++ slotInitAt (.var "m_size") ++ [
          .assign (.index (.var "m_data") (.var "m_size")) none rhsE,
          .assign (.var "m_size") (some .add) (.intLit 1 .ull true),
          .retStmt [.boolLit true]
        ])
    if canPassElemByValInMono st elem then mkPush elem (.var "v")
    else if elemIsCopyableInMono st elem then
      mkPush (QualType.plain (.ref { elem with isConst := true })) (.var "v")
    else if (classNameInMono? st elem).any (clsHasMoveInMono st []) then
      mkPush (QualType.plain (.rvalRef elem)) (.stdMove (.var "v"))
    else []
  let copyMethods : List MethodDecl :=
    if !elemIsCopyableInMono st elem then []
    else
      let srcSpanTy := QualType.plain (.span { elem with isConst := true })
      let cpyBody : List CppStmt := [
        .decl u64Ty "__n" (.expr (.methodCall (.var "src") "size" [])),
        .ifStmt (.binary .gt (.var "__n") (.intLit (Int.ofNat cap) .ull true))
          (.block [.retStmt [.boolLit false]]) none
      ] ++ copySpanLoopStmts ++ [
        .assign (.var "m_size") none (.var "__n"), .retStmt [.boolLit true]
      ]
      ["TryCopyFrom", "try_copy_from"].map fun nm =>
        mkBoringMeth nm boolTy [{ ty := srcSpanTy, name := some "src" }] cpyBody
  let atBody : List CppStmt := [
    .checkStmt (.binary .lt (.var "idx") (.var "m_size")) 0,
    .retStmt [.unary .addrOf (.index (.var "m_data") (.var "idx"))]
  ]
  let backBody : List CppStmt := [
    .checkStmt (.binary .gt (.var "m_size") (.intLit 0 .ull true)) 0,
    .retStmt [.unary .addrOf (.index (.var "m_data")
      (.binary .sub (.var "m_size") (.intLit 1 .ull true)))]
  ]
  let dataPtrE := CppExpr.unary .addrOf (.index (.var "m_data") (.intLit 0 .ull true))
  let dataBody : List CppStmt := [.retStmt [dataPtrE]]
  let cElem := { elem with isConst := true }
  let mkSpE := CppExpr.spanMake (some elem) dataPtrE (.var "m_size")
  let mkCSpE := CppExpr.spanMake (some cElem)
    (.cast (QualType.plain (.ptr cElem)) dataPtrE) (.var "m_size")
  let clsTy := QualType.plain (.structTag [clsNm] false)
  let cRefSelf := QualType.plain (.ref { clsTy with isConst := true })
  let rvSelf := QualType.plain (.rvalRef clsTy)
  let retSelf := QualType.plain (.ref clsTy)
  let nonCopy := elemDtor?.isSome || !elemIsCopyableInMono st elem
  let elemCanMove := (classNameInMono? st elem).any (clsHasMoveInMono st [])
  let defCtor : CtorDecl := {
    className := clsNm, params := []
    inits := [{ fieldName := "m_size", args := [.intLit 0 .ull true] }]
    body := some [], isInline := true
  }
  let destroyOther := match elemDtor? with
    | some subCls => [.exprStmt (.call [subCls, "destroy"] true
        [.unary .addrOf (.index (.field (.var "other") "m_data") (.var "__k"))])]
    | none => []
  let moveElemLoop : List CppStmt := [
    .forStmt (some (.decl u64Ty "__k" (.expr (.intLit 0 .ull true))))
      (some (.binary .lt (.var "__k") (.field (.var "other") "m_size")))
      (some (.incDec (.var "__k") true))
      (.block (slotInitAt (.var "__k") ++ [
        .assign (.index (.var "m_data") (.var "__k")) none
          (.stdMove (.index (.field (.var "other") "m_data") (.var "__k")))
      ] ++ destroyOther)),
    .assign (.var "m_size") none (.field (.var "other") "m_size"),
    .assign (.dot (.var "other") "m_size") none (.intLit 0 .ull true)
  ]
  let (ivCtors, ivAssigns) : List CtorDecl × List AssignOpDecl :=
    if !nonCopy then ([defCtor], [])
    else
      let delC : CtorDecl := {
        className := clsNm, params := [{ ty := cRefSelf, name := some "other" }], isDeleted := true
      }
      let delA : AssignOpDecl := {
        className := clsNm, retTy := retSelf
        param := { ty := cRefSelf, name := some "other" }, isDeleted := true
      }
      if elemCanMove then
        let mvC : CtorDecl := {
          className := clsNm, params := [{ ty := rvSelf, name := some "other" }]
          inits := [{ fieldName := "m_size", args := [.intLit 0 .ull true] }]
          body := some moveElemLoop, isInline := true
        }
        let mvA : AssignOpDecl := {
          className := clsNm, retTy := retSelf, param := { ty := rvSelf, name := some "other" }
          body := some [.ifStmt (.binary .ne .thisExpr (.unary .addrOf (.var "other")))
            (.block (clearBody ++ moveElemLoop)) none, .retStmt [.unary .deref .thisExpr]]
          isInline := true
        }
        ([defCtor, delC, mvC], [delA, mvA])
      else ([defCtor, delC], [delA])
  pure {
    name := clsNm, isClass := false
    fields := [
      { name := some "m_data",
        ty := QualType.plain (.array elem (some arrLen)), access := .public_ },
      { name := some "m_size", ty := u64Ty, access := .public_ }
    ]
    ctors := ivCtors
    assignOps := ivAssigns
    -- Custom dtor destroys only live `[0 .. m_size)` slots (`ClassRaii` skips `m_data`).
    dtor := elemDtor?.map fun _ =>
      { className := clsNm, body := some clearBody, isInline := true }
    methods := [
      mkBoringMeth "__make_span" (QualType.plain (.span elem)) [] [.retStmt [mkSpE]],
      mkBoringMeth "__make_cspan" (QualType.plain (.span cElem)) [] [.retStmt [mkCSpE]] true,
      mkBoringMeth "size" u64Ty [] [.retStmt [.var "m_size"]] true,
      mkBoringMeth "capacity" u64Ty [] [.retStmt [.intLit (Int.ofNat cap) .ull true]] true,
      mkBoringMeth "empty" boolTy []
        [.retStmt [.binary .eq (.var "m_size") (.intLit 0 .ull true)]] true,
      mkBoringMeth "clear" (QualType.plain .void) [] clearBody,
      mkBoringMeth "data" ptrTy [] dataBody,
      mkBoringMeth "data" cptrTy [] dataBody true,
      mkBoringMeth "__at_ptr" ptrTy [{ ty := u64Ty, name := some "idx" }] atBody,
      mkBoringMeth "__cat_ptr" cptrTy [{ ty := u64Ty, name := some "idx" }] atBody true,
      mkBoringMeth "__back_ptr" ptrTy [] backBody,
      mkBoringMeth "__cback_ptr" cptrTy [] backBody true
    ] ++ (["PopBack", "pop_back"].map fun nm =>
      mkBoringMeth nm (QualType.plain .void) [] popBody
    ) ++ (["Shrink", "shrink"].map fun nm =>
      mkBoringMeth nm (QualType.plain .void) [{ ty := u64Ty, name := some "n" }] shrinkBody
    ) ++ (["TryResize", "try_resize"].map fun nm =>
      mkBoringMeth nm boolTy [{ ty := u64Ty, name := some "n" }] tryResizeBody
    ) ++ pushMethods ++ copyMethods
  }

private def spanElemTag (elem : QualType) : String :=
  let cTag := if elem.isConst then "c_" else ""
  s!"{cTag}{mangleType { elem with isConst := false }}"

private def spanBackHelperName (elem : QualType) : String :=
  s!"__bssl_span_back_ptr_{spanElemTag elem}"

private def spanLastHelperName (elem : QualType) : String :=
  s!"__bssl_span_last_{spanElemTag elem}"

private def recordSpanElem (qt : QualType) : MonoM Unit := do
  if qt.ty == .void || qt.isAnyRef then return ()
  let st ← get
  let isComplete := match qt.ty with
    | .structTag [nm] _ | .unionTag [nm] _ | .named [nm] _ =>
      st.rawClasses.contains nm || st.sym.classes.contains nm || st.synthClasses.contains nm
    | _ => true
  if !isComplete then return ()
  let tag := spanElemTag qt
  if !st.spanElemTags.contains tag then
    modify fun s => {
      s with
      spanElemTags := s.spanElemTags.insert tag
      spanElems := s.spanElems ++ [qt]
    }

private def inferMonoExprTy (st : MonoState) : CppExpr → Option QualType
  | .var nm => st.localTys.get? nm
  | .unary .addrOf (.var nm) => (st.localTys.get? nm).map fun t => QualType.plain (.ptr t)
  | .cast t _ | .staticCast t _ | .reinterpretCast t _ => some t
  | .call [fn] _ _ => (st.sym.fnByMangled.get? fn).map (·.retTy)
  | _ => none

private def registerSynthClass (clsNm : String) (kind : BoringKind)
    (mkCd : MonoState → Except String ClassDecl) (needsAlloc isConst : Bool) : MonoM QualType := do
  let stNow ← get
  if !stNow.synthClasses.contains clsNm then
    let cd ← MonadExcept.ofExcept (mkCd stNow)
    modify fun s => {
      s with
      needsAllocExterns := s.needsAllocExterns || needsAlloc
      reg := { byClass := s.reg.byClass.insert clsNm kind }
      synthOrder := s.synthOrder ++ [clsNm]
      synthClasses := s.synthClasses.insert clsNm cd
    }
  pure { ty := .structTag [clsNm] false, isConst }

mutual
  private partial def ensureBoringType (curNs : List String) (usings : ScopeUsings)
      (qt : QualType) : MonoM QualType := do
    match qt.ty with
    | .ptr e => pure { ty := .ptr (← ensureBoringType curNs usings e), isConst := qt.isConst }
    | .ref e => pure { ty := .ref (← ensureBoringType curNs usings e), isConst := false }
    | .rvalRef e => pure { ty := .rvalRef (← ensureBoringType curNs usings e), isConst := false }
    | .array e len? =>
      pure { ty := .array (← ensureBoringType curNs usings e) len?, isConst := qt.isConst }
    | .tuple ts =>
      pure { ty := .tuple (← ts.mapM (ensureBoringType curNs usings)), isConst := qt.isConst }
    | .optional e =>
      pure { ty := .optional (← ensureBoringType curNs usings e), isConst := qt.isConst }
    | .expected ok err =>
      pure {
        ty := .expected (← ensureBoringType curNs usings ok)
          (← ensureBoringType curNs usings err)
        isConst := qt.isConst
      }
    | .span e =>
      let e' ← ensureBoringType curNs usings e
      recordSpanElem e'
      recordSpanElem { e' with isConst := true }
      pure { ty := .span e', isConst := qt.isConst }
    | .fnPtr ret ps =>
      let ret' ← ensureBoringType curNs usings ret
      let ps' ← ps.mapM (ensureBoringType curNs usings)
      pure { ty := .fnPtr ret' ps', isConst := qt.isConst }
    | .uniquePtr elem0 =>
      let elem ← ensureBoringType curNs usings elem0
      registerSynthClass (uniquePtrClassName elem) (.uniquePtr elem)
        (fun s => synthesizeUniquePtrClass s elem) true qt.isConst
    | .boringArray elem0 =>
      let elem ← ensureBoringType curNs usings elem0
      let plainElem := { elem with isConst := false }
      recordSpanElem plainElem; recordSpanElem { plainElem with isConst := true }
      registerSynthClass (boringArrayClassName plainElem) (.array plainElem)
        (fun s => synthesizeBoringArrayClass s plainElem) true qt.isConst
    | .inplaceVector elem0 cap =>
      let elem ← ensureBoringType curNs usings elem0
      let plainElem := { elem with isConst := false }
      recordSpanElem plainElem; recordSpanElem { plainElem with isConst := true }
      registerSynthClass (inplaceVecClassName plainElem cap) (.inplaceVec plainElem cap)
        (fun s => synthesizeInplaceVecClass s plainElem cap) false qt.isConst
    | _ =>
      let st ← get
      match qt.ty with
      | .structTag [nm] _ | .named [nm] _ =>
        if st.synthClasses.contains nm then
          return { ty := .structTag [nm] false, isConst := qt.isConst }
      | _ => pure ()
      let rty ← MonadExcept.ofExcept (resolveTypeInScope st.sym curNs usings qt)
      if rty == qt then pure rty else ensureBoringType curNs usings rty

  private partial def monoExpr (curNs : List String) (usings : ScopeUsings) (e : CppExpr) :
      MonoM CppExpr := do
    let ge := monoExpr curNs usings
    let gt := ensureBoringType curNs usings
    match e with
    | .cast t s => pure (.cast (← gt t) (← ge s))
    | .staticCast t s => pure (.staticCast (← gt t) (← ge s))
    | .reinterpretCast t s => pure (.reinterpretCast (← gt t) (← ge s))
    | .sizeofTy t => pure (.sizeofTy (← gt t))
    | .alignofTy t => pure (.alignofTy (← gt t))
    | .sizeofExpr s => pure (.sizeofExpr (← ge s))
    | .offsetof t fld => pure (.offsetof (← gt t) fld)
    | .unary op s => pure (.unary op (← ge s))
    | .binary op l r => pure (.binary op (← ge l) (← ge r))
    | .ternary c t f => pure (.ternary (← ge c) (← ge t) (← ge f))
    | .field b fld => pure (.field (← ge b) fld)
    | .arrow p fld => pure (.arrow (← ge p) fld)
    | .index a i => pure (.index (← ge a) (← ge i))
    | .call fn isG as => pure (.call fn isG (← as.mapM ge))
    | .callExpr c as => pure (.callExpr (← ge c) (← as.mapM ge))
    | .methodCall o m as =>
      if m == "back" && as.isEmpty then modify fun s => { s with needSpanBack := true }
      if m == "last" && as.length == 1 then modify fun s => { s with needSpanLast := true }
      pure (.methodCall (← ge o) m (← as.mapM ge))
    | .arrowMethodCall p m as => pure (.arrowMethodCall (← ge p) m (← as.mapM ge))
    | .ctorCall ty as => pure (.ctorCall (← gt ty) (← as.mapM ge))
    | .stdMove s => pure (.stdMove (← ge s))
    | .stdCall "bssl_make_unique" [rawElem] as =>
      let elem ← gt rawElem
      let _ ← gt (QualType.plain (.uniquePtr elem))
      pure (.stdCall "bssl_make_unique" [elem] (← as.mapM ge))
    | .stdCall fn ts as =>
      let ts' ← ts.mapM gt
      let as' ← as.mapM ge
      if fn == "bssl_make_span" || fn == "bssl_make_const_span" then
        for et in ts' do recordSpanElem et; recordSpanElem { et with isConst := true }
        if ts'.isEmpty then
          if let some a0 := as'.head? then
            if let some ty0 := inferMonoExprTy (← get) a0 then
              match (← gt ty0).stripRef.ty with
              | .ptr e | .array e _ | .span e | .boringArray e | .inplaceVector e _ =>
                recordSpanElem e; recordSpanElem { e with isConst := true }
              | _ => pure ()
      pure (.stdCall fn ts' as')
    | .optSome t? v => pure (.optSome (← t?.mapM gt) (← ge v))
    | .optNone t? => pure (.optNone (← t?.mapM gt))
    | .expOk o? e? v? => pure (.expOk (← o?.mapM gt) (← e?.mapM gt) (← v?.mapM ge))
    | .expErr o? e? v => pure (.expErr (← o?.mapM gt) (← e?.mapM gt) (← ge v))
    | .spanMake t? p n =>
      let t'? ← t?.mapM gt
      if let some et := t'? then recordSpanElem et; recordSpanElem { et with isConst := true }
      pure (.spanMake t'? (← ge p) (← ge n))
    | .tupleLit es => pure (.tupleLit (← es.mapM ge))
    | other => pure other

  private partial def monoLVal (curNs : List String) (usings : ScopeUsings) (lv : CppLVal) :
      MonoM CppLVal := do
    match lv with
    | .var nm => pure (.var nm)
    | .deref p => pure (.deref (← monoExpr curNs usings p))
    | .arrow p f => pure (.arrow (← monoExpr curNs usings p) f)
    | .index a i => pure (.index (← monoExpr curNs usings a) (← monoExpr curNs usings i))
    | .dot b f => pure (.dot (← monoLVal curNs usings b) f)
    | .exprDot b f => pure (.exprDot (← monoExpr curNs usings b) f)

  private partial def applyUsingToScope (sym : SymbolTable) (curNs : List String)
      (curU : ScopeUsings) (u : UsingDecl) : MonoM ScopeUsings := do
    match u with
    | .namespaceDirective path isG =>
      let tgt :=
        if isG then path
        else
          let cand? := (enclosingNsPrefixes curNs).findSome? fun pfx =>
            let full := pfx ++ path
            let k := manglePath full
            if sym.nsFns.contains k || sym.nsTypes.contains k ||
               sym.nsClasses.contains k || sym.nsEnums.contains k ||
               sym.nsConsts.contains k then some full
            else none
          cand?.getD path
      let nsList := if curU.usingNamespaces.contains tgt then curU.usingNamespaces
        else curU.usingNamespaces ++ [tgt]
      pure { curU with usingNamespaces := nsList }
    | .symbolImport path isG =>
      let some shortNm := path.getLast? | throw "empty 'using' symbol import"
      let resolved := if isG then path else curNs ++ path
      pure { curU with symbolImports := curU.symbolImports.insert shortNm resolved }
    | .typeAlias alias target =>
      let rty ← ensureBoringType curNs curU target
      pure { curU with typeAliases := curU.typeAliases.insert alias rty }

  private partial def monoStmtList (curNs : List String) (usings : ScopeUsings)
      (ss : List CppStmt) : MonoM (List CppStmt) := do
    let savedLocs := (← get).localTys
    let mut curU := usings
    let mut out : List CppStmt := []
    for s in ss do
      match s with
      | .usingStmt u =>
        let sym := (← get).sym
        curU ← applyUsingToScope sym curNs curU u
        out := out ++ [s]
      | _ =>
        out := out ++ [← monoStmt curNs curU s]
    modify fun s => { s with localTys := savedLocs }
    pure out

  private partial def monoStmt (curNs : List String) (usings : ScopeUsings) (s : CppStmt) :
      MonoM CppStmt := do
    let ge := monoExpr curNs usings
    let gs := monoStmt curNs usings
    let gt := ensureBoringType curNs usings
    match s with
    | .block ss => pure (.block (← monoStmtList curNs usings ss))
    | .decl ty nm init =>
      let ty' ← gt ty
      modify fun s0 => { s0 with localTys := s0.localTys.insert nm ty' }
      let init' ← match init with
        | .zeroInit => pure CppInitVal.zeroInit
        | .expr e => pure (CppInitVal.expr (← ge e))
        | .ctorArgs as => pure (CppInitVal.ctorArgs (← as.mapM ge))
      pure (.decl ty' nm init')
    | .autoDecl ty nm e =>
      let ty' ← if ty.hasAuto then pure ty else gt ty
      pure (.autoDecl ty' nm (← ge e))
    | .ctorDecl ty nm as =>
      let ty' ← gt ty
      modify fun s0 => { s0 with localTys := s0.localTys.insert nm ty' }
      pure (.ctorDecl ty' nm (← as.mapM ge))
    | .structBindDecl c r vs e => pure (.structBindDecl c r vs (← ge e))
    | .assign lv op? rhs => pure (.assign (← monoLVal curNs usings lv) op? (← ge rhs))
    | .incDec lv isInc => pure (.incDec (← monoLVal curNs usings lv) isInc)
    | .exprStmt e => pure (.exprStmt (← ge e))
    | .callStmt tgts fn isG args =>
      let tgts' ← tgts.mapM fun
        | .decl dty nm => do pure (CppCallTarget.decl (← gt dty) nm)
        | .lval lv => do pure (CppCallTarget.lval (← monoLVal curNs usings lv))
        | .discard => pure .discard
      pure (.callStmt tgts' fn isG (← args.mapM ge))
    | .ifStmt c t e? => pure (.ifStmt (← ge c) (← gs t) (← e?.mapM gs))
    | .whileStmt c b => pure (.whileStmt (← ge c) (← gs b))
    | .doWhileStmt b c => pure (.doWhileStmt (← gs b) (← ge c))
    | .forStmt i? c? st? b =>
      pure (.forStmt (← i?.mapM gs) (← c?.mapM ge) (← st?.mapM gs) (← gs b))
    | .rangeFor ty v r b =>
      let ty' ← if ty.hasAuto then pure ty else gt ty
      pure (.rangeFor ty' v (← ge r) (← gs b))
    | .switchStmt sc arms =>
      let arms' ← arms.mapM fun a => do
        pure { a with vals := ← a.vals.mapM ge, body := ← a.body.mapM gs }
      pure (.switchStmt (← ge sc) arms')
    | .retStmt vs => pure (.retStmt (← vs.mapM ge))
    | .labelStmt l inner => pure (.labelStmt l (← gs inner))
    | .assumeStmt c => pure (.assumeStmt (← ge c))
    | .checkStmt c ln => pure (.checkStmt (← ge c) ln)
    | .assertStmt c ln => pure (.assertStmt (← ge c) ln)
    | .staticAssertStmt c msg => pure (.staticAssertStmt (← ge c) msg)
    | .tryStmt ty nm e =>
      let ty' ← if ty.hasAuto then pure ty else gt ty
      pure (.tryStmt ty' nm (← ge e))
    | .tryVoidStmt e => pure (.tryVoidStmt (← ge e))
    | other => pure other
end

private def monoBodyWithParams (curNs : List String) (usings : ScopeUsings)
    (ps : List ParamDecl) (body? : Option (List CppStmt)) : MonoM (Option (List CppStmt)) := do
  let saved := (← get).localTys
  let mut loc := saved
  for p in ps do
    if let some nm := p.name then loc := loc.insert nm p.ty
  modify fun s => { s with localTys := loc }
  let b ← body?.mapM (monoStmtList curNs usings)
  modify fun s => { s with localTys := saved }
  pure b

private def monoDecl (d : CppDecl) : MonoM CppDecl := do
  let sym := (← get).sym
  let monoP (curNs : List String) (usings : ScopeUsings) (withDef : Bool) (p : ParamDecl) :
      MonoM ParamDecl := do
    let d' ← if withDef then p.defaultVal.mapM (monoExpr curNs usings) else pure p.defaultVal
    pure { p with ty := ← ensureBoringType curNs usings p.ty, defaultVal := d' }
  let clsNsUs (cls : String) : List String × ScopeUsings :=
    let ci? := sym.classes.get? cls
    let curNs := ci?.map (·.nsPath) |>.getD []
    (curNs, (sym.activeUsings curNs).merge { typeAliases := ci?.map (·.typeAliases) |>.getD {} })
  match d with
  | .classDecl cd =>
    if cd.isForwardDecl then return d
    let (curNs, usings) := clsNsUs cd.name
    let fields' ← cd.fields.mapM fun f => do
      pure { f with ty := ← ensureBoringType curNs usings f.ty }
    let fDefs' ← cd.fieldDefaults.mapM fun (nm, e) => do
      pure (nm, ← monoExpr curNs usings e)
    let ctors' ← cd.ctors.mapM fun c => do
      let ps ← c.params.mapM (monoP curNs usings true)
      let ins ← c.inits.mapM fun mi => do
        pure { mi with args := ← mi.args.mapM (monoExpr curNs usings) }
      let b ← monoBodyWithParams curNs usings ps c.body
      pure { c with params := ps, inits := ins, body := b }
    let meths' ← cd.methods.mapM fun m => do
      let ps ← m.params.mapM (monoP curNs usings true)
      pure { m with retTy := ← ensureBoringType curNs usings m.retTy, params := ps,
                    body := ← monoBodyWithParams curNs usings ps m.body }
    let aops' ← cd.assignOps.mapM fun a => do
      let p' ← monoP curNs usings false a.param
      pure { a with retTy := ← ensureBoringType curNs usings a.retTy, param := p',
                    body := ← monoBodyWithParams curNs usings [p'] a.body }
    let ops' ← cd.operators.mapM fun o => do
      let ps ← o.params.mapM (monoP curNs usings false)
      pure { o with retTy := ← ensureBoringType curNs usings o.retTy, params := ps,
                    body := ← monoBodyWithParams curNs usings ps o.body }
    let dtor' ← cd.dtor.mapM fun dt => do
      pure { dt with body := ← monoBodyWithParams curNs usings [] dt.body }
    pure (.classDecl {
      cd with
      fields := fields', fieldDefaults := fDefs', ctors := ctors'
      methods := meths', assignOps := aops', operators := ops', dtor := dtor'
    })
  | .fnDecl fd =>
    let (curNs, usings) := match fd.qualClass with
      | some [clsCanon] => clsNsUs clsCanon
      | _ =>
        let ns := sym.fnEnclosingNs.getD fd.name []
        (ns, sym.fnScopeUsings.getD fd.name (sym.activeUsings ns))
    let ps ← fd.params.mapM (monoP curNs usings true)
    let b ← monoBodyWithParams curNs usings ps fd.body
    let restoredName := if fd.qualClass.isSome || fd.isExternC then fd.name
      else match sym.fnByMangled.get? fd.name with | some fi => fi.stem | none => fd.name
    pure (.fnDecl {
      fd with name := restoredName, retTy := ← ensureBoringType curNs usings fd.retTy,
              params := ps, body := b
    })
  | .operatorDecl od =>
    let usings := sym.activeUsings []
    let ps ← od.params.mapM (monoP [] usings false)
    pure (.operatorDecl {
      od with retTy := ← ensureBoringType [] usings od.retTy, params := ps,
              body := ← monoBodyWithParams [] usings ps od.body
    })
  | .outOfLineCtor qc c =>
    let (curNs, usings) := clsNsUs (qc.headD "")
    let ps ← c.params.mapM (monoP curNs usings false)
    let ins ← c.inits.mapM fun mi => do
      pure { mi with args := ← mi.args.mapM (monoExpr curNs usings) }
    pure (.outOfLineCtor qc {
      c with params := ps, inits := ins, body := ← monoBodyWithParams curNs usings ps c.body
    })
  | .outOfLineAssignOp qc a =>
    let (curNs, usings) := clsNsUs (qc.headD "")
    let p' ← monoP curNs usings false a.param
    pure (.outOfLineAssignOp qc {
      a with retTy := ← ensureBoringType curNs usings a.retTy, param := p',
             body := ← monoBodyWithParams curNs usings [p'] a.body
    })
  | other => pure other

/-- Unroll stack-local `InplaceVector<T, N>`s and monomorphize all `UniquePtr<T>`, `Array<T>`,
and memory-backed `InplaceVector<T, N>` occurrences into synthesized C++0 classes. -/
def lowerBoringContainers (sym : SymbolTable) (unit0 : CppUnit) :
    Except String (CppUnit × SymbolTable × BoringRegistry) := do
  let collectRaw (u : CppUnit) : Std.HashMap String ClassDecl := u.decls.foldl (fun m d =>
    match d with | .classDecl cd => if cd.isForwardDecl then m else m.insert cd.name cd | _ => m) {}
  let unit1 ← unrollLocalIVecsInUnit sym (collectRaw unit0) unit0
  let rawClasses := collectRaw unit1
  let runInterleaved : MonoM (List CppDecl) := do
    let mut emitted : Nat := 0
    let mut acc : List CppDecl := []
    for d in unit1.decls do
      let d' ← monoDecl d
      let stNow ← get
      let freshNames := stNow.synthOrder.drop emitted
      emitted := stNow.synthOrder.length
      let freshSynth := freshNames.filterMap fun nm =>
        (stNow.synthClasses.get? nm).map CppDecl.classDecl
      acc := acc ++ freshSynth ++ [d']
    pure acc
  let (interleavedDecls, st) ← runInterleaved.run { sym, rawClasses }
  let u64Ty := QualType.plain CppType.u64
  let spanHelpers : List CppDecl :=
    if !st.needSpanBack && !st.needSpanLast then []
    else st.spanElems.flatMap fun elem =>
      let spTy := QualType.plain (.span elem)
      let spParam : ParamDecl := { ty := spTy, name := some "s" }
      let szE := CppExpr.methodCall (.var "s") "size" []
      let bDecl := if !st.needSpanBack then [] else [.fnDecl {
        name := spanBackHelperName elem, isStatic := true, isInline := true
        retTy := QualType.plain (.ptr elem), params := [spParam]
        body := some [.retStmt [.unary .addrOf (.methodCall (.var "s") "at"
          [.binary .sub szE (.intLit 1 .ull true)])]]
      }]
      let lDecl := if !st.needSpanLast then [] else [.fnDecl {
        name := spanLastHelperName elem, isStatic := true, isInline := true
        retTy := spTy, params := [spParam, { ty := u64Ty, name := some "cnt" }]
        body := some [.retStmt [.methodCall (.var "s") "subspan"
          [.binary .sub szE (.var "cnt"), .var "cnt"]]]
      }]
      bDecl ++ lDecl
  if st.synthOrder.isEmpty && spanHelpers.isEmpty then
    return (unit1, sym, st.reg)
  let voidPtrTy := QualType.plain (.ptr (QualType.plain .void))
  let mut allocExterns : List CppDecl := []
  if st.needsAllocExterns then
    if !sym.fnByMangled.contains "c0_calloc" && !sym.fnOverloads.contains "c0_calloc" then
      allocExterns := allocExterns ++ [.fnDecl {
        name := "c0_calloc", isExternC := true, retTy := u64Ty
        params := [{ ty := voidPtrTy, name := some "h" }, { ty := u64Ty, name := some "nmemb" },
                   { ty := u64Ty, name := some "esz" }]
      }]
    if !sym.fnByMangled.contains "c0_free" && !sym.fnOverloads.contains "c0_free" then
      allocExterns := allocExterns ++ [.fnDecl {
        name := "c0_free", isExternC := true, retTy := QualType.plain .void
        params := [{ ty := voidPtrTy, name := some "h" }, { ty := u64Ty, name := some "p" }]
      }]
  let mkFwd (cd : ClassDecl) : Option CppDecl :=
    if cd.isForwardDecl then none
    else some (.classDecl {
      name := cd.name, isClass := cd.isClass, isUnion := cd.isUnion, isForwardDecl := true
    })
  let userFwds := unit1.decls.filterMap fun | .classDecl cd => mkFwd cd | _ => none
  let synthFwds := st.synthOrder.filterMap fun nm => (st.synthClasses.get? nm).bind mkFwd
  let fullUnit : CppUnit := {
    decls := allocExterns ++ userFwds ++ synthFwds ++ spanHelpers ++ interleavedDecls
  }
  let (resolvedUnit, sym2) ← resolveNamespacesAndCollect fullUnit
  let mergeNested {α : Type} (base extra : Std.HashMap String (Std.HashMap String α)) :
      Std.HashMap String (Std.HashMap String α) :=
    base.toList.foldl (fun acc (nsK, sub) =>
      let cur := acc.getD nsK {}
      let mergedSub := sub.toList.foldl (fun m (k, v) => m.insert k v) cur
      acc.insert nsK mergedSub) extra
  let mergedClasses := sym2.classes.toList.foldl (fun m (nm, ci2) =>
    match sym.classes.get? nm with
    | some ciOld => m.insert nm { ci2 with nsPath := ciOld.nsPath, rawName := ciOld.rawName }
    | none => m.insert nm ci2) ({} : Std.HashMap String ClassInfo)
  let mut mergedFnNs := sym.fnEnclosingNs
  let mut mergedFnUs := sym.fnScopeUsings
  for (mNm, fi) in sym2.fnByMangled.toList do
    if let some ns := sym.fnEnclosingNs.get? fi.stem then
      mergedFnNs := mergedFnNs.insert mNm ns
    if let some us := sym.fnScopeUsings.get? fi.stem then
      mergedFnUs := mergedFnUs.insert mNm us
  let sym' : SymbolTable := {
    sym2 with
    classes := mergedClasses
    enums := sym.enums.toList.foldl (fun m (k, v) => m.insert k v) sym2.enums
    typedefs := sym.typedefs.toList.foldl (fun m (k, v) => m.insert k v) sym2.typedefs
    consts := sym.consts.toList.foldl (fun m (k, v) => m.insert k v) sym2.consts
    nsTypes := mergeNested sym.nsTypes sym2.nsTypes
    nsClasses := mergeNested sym.nsClasses sym2.nsClasses
    nsEnums := mergeNested sym.nsEnums sym2.nsEnums
    nsConsts := mergeNested sym.nsConsts sym2.nsConsts
    nsFns := mergeNested sym.nsFns sym2.nsFns
    nsUsings := sym.nsUsings.toList.foldl (fun m (k, v) => m.insert k v) sym2.nsUsings
    fnEnclosingNs := mergedFnNs
    fnScopeUsings := mergedFnUs
  }
  pure (resolvedUnit, sym', st.reg)

/-! ## Pass-3 `ResolveHooks` for BoringSSL Containers & Byte-Span Helpers (`boringHooks`) -/

private def lookupBoringClass? (reg : BoringRegistry) (sym : SymbolTable) (qt : QualType) :
    Option (String × BoringKind) :=
  match classNameOfQualType? sym qt.stripRef with
  | some cls => (reg.byClass.get? cls).map fun k => (cls, k)
  | none => none

private def isIntScalarTy : CppType → Bool
  | .bool | .int _ _ => true
  | _ => false

private def mkContainerSpanCall (ci : ClassInfo) (recvE : CppExpr) (elem : QualType)
    (isArrow isConst : Bool) : Option TypedExpr := do
  let mNm := if isConst then "__make_cspan" else "__make_span"
  let [spMi] ← ci.methods.get? mNm | none
  let spElem := { elem with isConst }
  let callE :=
    if isArrow then CppExpr.arrowMethodCall recvE spMi.mangledName []
    else .methodCall recvE spMi.mangledName []
  pure { expr := callE, ty := QualType.plain (.span spElem) }

private partial def resolveBoringSpecialExpr (reg : BoringRegistry) (ctx : CheckCtx)
    (chk : CheckExprFn) (e : CppExpr) : Except String (Option TypedExpr) := do
  match e with
  | .cast ty sub | .staticCast ty sub =>
    let rty ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings ty
    if rty.ty == .bool then
      let tsub ← chk ctx sub
      if let some (clsNm, .uniquePtr _) := lookupBoringClass? reg ctx.sym tsub.ty then
        let some ci := ctx.sym.classes.get? clsNm | return none
        let some [getMi] := ci.methods.get? "get" | return none
        return some {
          expr := .binary .ne (.methodCall tsub.expr getMi.mangledName []) .nullptr
          ty := QualType.plain .bool
        }
    pure none
  | .stdCall "__cpp_ivec_moved" [] [v] =>
    let tv ← chk ctx v
    pure (some { expr := .stdCall "__cpp_ivec_moved" [] [tv.expr], ty := QualType.plain .void })
  | .stdCall "__cpp_to_span" [] [rngRaw] =>
    let trng ← chk ctx rngRaw
    let some (clsNm, bkind) := lookupBoringClass? reg ctx.sym trng.ty | return none
    let some ci := ctx.sym.classes.get? clsNm | return none
    let isC := trng.ty.stripRef.isConst
    match bkind with
    | .array elem | .inplaceVec elem _ => pure (mkContainerSpanCall ci trng.expr elem false isC)
    | _ => pure none
  | .stdCall "bssl_make_unique" [elem] args =>
    let clsNm := uniquePtrClassName elem
    let some ci := ctx.sym.classes.get? clsNm
      | throw s!"internal error: missing synthesized UniquePtr class '{clsNm}'"
    let clsTy := QualType.plain (.structTag [clsNm] false)
    let voidPtrTy := QualType.plain (.ptr (QualType.plain .void))
    match args with
    | [] => throw "MakeUnique<T>(heap, ...) requires a C0Heap * argument"
    | [hRaw] =>
      let th ← chk ctx hRaw
      checkAssignCompat ctx.sym voidPtrTy th "MakeUnique heap argument"
      let some [azMi] := ci.methods.get? "__alloc_zero"
        | throw "internal error: missing UniquePtr::__alloc_zero"
      pure (some {
        expr := .call [azMi.mangledName] true [.reinterpretCast voidPtrTy th.expr]
        ty := clsTy
      })
    | [hRaw, vRaw] =>
      let th ← chk ctx hRaw
      checkAssignCompat ctx.sym voidPtrTy th "MakeUnique heap argument"
      let tv ← chk ctx vRaw
      if let some [avMi] := ci.methods.get? "__alloc_val" then
        let rawElem := { elem with isConst := false }
        if (checkAssignCompat ctx.sym rawElem tv "MakeUnique value").isOk then
          return some {
            expr := .call [avMi.mangledName] true
              [.reinterpretCast voidPtrTy th.expr, tv.expr]
            ty := clsTy
          }
      throw ("MakeUnique<T>(heap, ctor_args...) for multi-arg/non-copyable class T: " ++
        "allocate with T::init or construct T first")
    | _ =>
      throw "MakeUnique<T>(heap, ...) supports 0 or 1 value initializer argument"
  | .stdCall "bssl_make_span" tyArgs args | .stdCall "bssl_make_const_span" tyArgs args =>
    let forceConst := (e matches .stdCall "bssl_make_const_span" _ _)
    if tyArgs.length > 1 then
      throw "MakeSpan/MakeConstSpan accepts at most 1 template type argument"
    let explicitElem? ← match tyArgs with
      | [et] => pure (some (← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings et))
      | _ => pure none
    match args with
    | [ptrRaw, lenRaw] =>
      let tp ← chk ctx ptrRaw
      let tn ← chk ctx lenRaw
      let inferredElem ← match tp.ty.stripRef.ty with
        | .ptr inner => pure inner
        | .array inner _ => pure inner
        | .nullptrTy =>
          match explicitElem? with
          | some et => pure et
          | none => throw "MakeSpan(nullptr, 0) requires explicit MakeSpan<T>(nullptr, 0)"
        | _ => throw s!"MakeSpan first argument must be a pointer, got '{ppQualType tp.ty}'"
      let baseElem := explicitElem?.getD inferredElem
      let elem := if forceConst then { baseElem with isConst := true } else baseElem
      let _ ← sroaComponents ctx.sym (QualType.plain (.span elem))
      let pe ← checkStdOrBaseCompat ctx.sym (QualType.plain (.ptr elem)) tp "MakeSpan pointer"
      let ne ← checkStdOrBaseCompat ctx.sym (QualType.plain CppType.u64) tn "MakeSpan length"
      pure (some {
        expr := .spanMake (some elem) pe ne
        ty := QualType.plain (.span elem)
      })
    | [cRaw] =>
      let tc ← chk ctx cRaw
      if let some (clsNm, bkind) := lookupBoringClass? reg ctx.sym tc.ty then
        let some ci := ctx.sym.classes.get? clsNm | return none
        let isC := forceConst || tc.ty.stripRef.isConst
        match bkind with
        | .array elem | .inplaceVec elem _ =>
          return mkContainerSpanCall ci tc.expr elem false isC
        | _ => throw "MakeSpan(x) requires Array<T>, InplaceVector<T, N>, span<T>, or T[N]"
      match tc.ty.stripRef.ty with
      | .span sElem =>
        let spElem := if forceConst then { sElem with isConst := true } else sElem
        let spTy := QualType.plain (.span spElem)
        let ce ← checkStdOrBaseCompat ctx.sym spTy tc "MakeSpan(span)"
        pure (some { expr := ce, ty := spTy })
      | .array aElem (some n) =>
        let spElem := if forceConst then { aElem with isConst := true } else aElem
        let _ ← checkStdOrBaseCompat ctx.sym (QualType.plain (.ptr spElem)) tc "MakeSpan(array)"
        pure (some {
          expr := .spanMake (some spElem) tc.expr (.intLit (Int.ofNat n) .ull true)
          ty := QualType.plain (.span spElem)
        })
      | _ =>
        throw s!"MakeSpan(x) unsupported for argument of type '{ppQualType tc.ty}'"
    | _ =>
      throw "MakeSpan/MakeConstSpan expects 1 (container) or 2 (ptr, len) arguments"
  | _ => pure none

private def checkBoringAssignTarget (sym : SymbolTable) (dstTy : QualType) (op? : Option BinOp)
    (tr : TypedExpr) (ctxDesc : String) : Except String Unit := do
  if let some cls := classNameOfQualType? sym dstTy.stripRef then
    if let some ci := sym.classes.get? cls then
      let cpAss := (ci.kind matches .regHandle _) && ci.hasCopyAssign
      if ci.isMoveOnly || ci.hasDeletedCopyAssign || ci.needsDtor || ci.hasMoveAssign || cpAss then
        if op?.isSome then throw s!"{ctxDesc}: compound assignment is disallowed on '{cls}'"
        if tr.isLVal then
          if !cpAss && (ci.isMoveOnly || ci.hasDeletedCopyAssign || ci.needsDtor) then
            throw (s!"{ctxDesc}: cannot copy-assign move-only type '{ppQualType dstTy}' " ++
              "(copy assignment is deleted; use std::move(...))")
        else if !cpAss then
          if (ci.isMoveOnly || ci.needsDtor) && tr.ty.stripRef.isConst then
            throw s!"{ctxDesc}: cannot move-assign from const '{ppQualType tr.ty}'"
          if (ci.isMoveOnly || ci.needsDtor) && !ci.hasMoveAssign then
            throw s!"{ctxDesc}: move assignment is deleted or unavailable for '{cls}'"

private def checkUniquePtrArrowFieldMut (reg : BoringRegistry) (ctx : CheckCtx)
    (tp : TypedExpr) (fld : String) : Except String (Option (MethodInfo × FieldInfo)) := do
  let some (clsNm, .uniquePtr elem) := lookupBoringClass? reg ctx.sym tp.ty | return none
  if elem.isConst then
    throw s!"cannot modify field '{fld}' through UniquePtr<const T>"
  let some ci := ctx.sym.classes.get? clsNm | return none
  let some [derefMi] := ci.methods.get? "__deref_ptr" | return none
  let subCls ← match classNameOfQualType? ctx.sym elem with
    | some c => pure c
    | none => throw s!"'->{fld}' on UniquePtr of non-aggregate type"
  let some subCi := ctx.sym.classes.get? subCls | return none
  let some fi := subCi.fields.find? (·.name == fld)
    | throw s!"field '{fld}' not found in '{subCls}'"
  checkMemberAccess ctx.sym ctx.enclosingClass subCls fi.access s!"field '{subCls}::{fld}'"
  if fi.ty.isConst then
    throw s!"cannot modify const field '{fld}'"
  pure (some (derefMi, fi))

private def resolveContainerIndexMut (reg : BoringRegistry) (ctx : CheckCtx)
    (chk : CheckExprFn) (arr idx : CppExpr) :
    Except String (Option (QualType × CppExpr)) := do
  let ta ← chk ctx arr
  let some (clsNm, bkind) := lookupBoringClass? reg ctx.sym ta.ty | return none
  let some ci := ctx.sym.classes.get? clsNm | return none
  if ta.ty.stripRef.isConst then throw s!"cannot modify element of const '{ppQualType ta.ty}'"
  let ti ← chk ctx idx
  if !isIntScalarTy ti.ty.stripRef.ty then
    throw "container subscript index must be an integer type"
  let idxCast := CppExpr.cast (QualType.plain CppType.u64) ti.expr
  match bkind with
  | .array elem | .inplaceVec elem _ =>
    let some [atMi] := ci.methods.get? "__at_ptr" | return none
    pure (some (elem, .methodCall ta.expr atMi.mangledName [idxCast]))
  | _ => pure none

private partial def resolveBoringSpecialStmt (reg : BoringRegistry) (ctx : CheckCtx)
    (chk : CheckExprFn) (s : CppStmt) :
    Except String (Option (CppStmt × List LocalVarInfo)) := do
  match s with
  | .assign (.deref pRaw) op? rhs =>
    let tp ← chk ctx pRaw
    let some (clsNm, .uniquePtr elem) := lookupBoringClass? reg ctx.sym tp.ty | return none
    if elem.isConst then throw "cannot write through UniquePtr<const T>"
    let some ci := ctx.sym.classes.get? clsNm | return none
    let some [derefMi] := ci.methods.get? "__deref_ptr" | return none
    let tr ← chk ctx rhs
    checkBoringAssignTarget ctx.sym elem op? tr "UniquePtr dereference assignment"
    let re ← checkStdOrBaseCompat ctx.sym elem tr "UniquePtr dereference assignment"
    pure (some (.assign (.deref (.methodCall tp.expr derefMi.mangledName [])) op? re, []))
  | .incDec (.deref pRaw) isInc =>
    let tp ← chk ctx pRaw
    let some (clsNm, .uniquePtr elem) := lookupBoringClass? reg ctx.sym tp.ty | return none
    if elem.isConst then throw "cannot modify pointee through UniquePtr<const T>"
    let some ci := ctx.sym.classes.get? clsNm | return none
    let some [derefMi] := ci.methods.get? "__deref_ptr" | return none
    pure (some (.incDec (.deref (.methodCall tp.expr derefMi.mangledName [])) isInc, []))
  | .assign (.arrow pRaw fld) op? rhs =>
    let tp ← chk ctx pRaw
    let some (derefMi, fi) ← checkUniquePtrArrowFieldMut reg ctx tp fld | return none
    let tr ← chk ctx rhs
    checkBoringAssignTarget ctx.sym fi.ty op? tr s!"assignment to '->{fld}'"
    let re ← checkStdOrBaseCompat ctx.sym fi.ty tr s!"assignment to '->{fld}'"
    let ptrCall := CppExpr.methodCall tp.expr derefMi.mangledName []
    pure (some (.assign (.arrow ptrCall fld) op? re, []))
  | .incDec (.arrow pRaw fld) isInc =>
    let tp ← chk ctx pRaw
    let some (derefMi, fi) ← checkUniquePtrArrowFieldMut reg ctx tp fld | return none
    let fty := unwrapUnscopedEnum ctx.sym fi.ty.stripRef.ty
    if !(isIntScalarTy fty || (fty matches .ptr _)) then
      throw s!"cannot increment/decrement non-scalar field '{fld}'"
    let ptrCall := CppExpr.methodCall tp.expr derefMi.mangledName []
    pure (some (.incDec (.arrow ptrCall fld) isInc, []))
  | .assign (.var nm) none .nullptr =>
    if let some loc := ctx.lookupLocal nm then
      if let some (clsNm, .uniquePtr _) := lookupBoringClass? reg ctx.sym loc.ty then
        if loc.ty.isConst || (loc.ty.isRef && loc.ty.stripRef.isConst) then
          throw s!"cannot modify const UniquePtr '{nm}'"
        let some ci := ctx.sym.classes.get? clsNm | return none
        let some [rstMi] := ci.methods.get? "reset" | return none
        return some (.exprStmt (.methodCall (.var nm) rstMi.mangledName [.nullptr]), [])
    pure none
  | .assign (.index arr idx) op? rhs =>
    let some (elem, ptrDeref) ← resolveContainerIndexMut reg ctx chk arr idx | return none
    let tr ← chk ctx rhs
    checkBoringAssignTarget ctx.sym elem op? tr "container element assignment"
    let re ← checkStdOrBaseCompat ctx.sym elem tr "container element assignment"
    pure (some (.assign (.deref ptrDeref) op? re, []))
  | .incDec (.index arr idx) isInc =>
    let some (_, ptrDeref) ← resolveContainerIndexMut reg ctx chk arr idx | return none
    pure (some (.incDec (.deref ptrDeref) isInc, []))
  | .exprStmt (.methodCall recvRaw "swap" [argRaw])
  | .exprStmt (.arrowMethodCall recvRaw "swap" [argRaw]) =>
    let isArrow := (s matches .exprStmt (.arrowMethodCall _ _ _))
    let tr ← chk ctx recvRaw
    let recvVal ← if isArrow then
      match tr.ty.stripRef.ty with
      | .ptr inner =>
        pure { expr := .unary .deref tr.expr, ty := inner, isLVal := true, isMemBacked := true }
      | _ => return none
    else pure tr
    let some (_, .uniquePtr lElem) := lookupBoringClass? reg ctx.sym recvVal.ty | return none
    if recvVal.ty.stripRef.isConst then
      throw "cannot call mutating 'UniquePtr::swap' on const UniquePtr"
    if !isArrow && !tr.isLVal then
      throw "cannot call 'UniquePtr::swap' on rvalue"
    if !isArrow then ctx.checkNotFrozenExpr tr.expr
    let ta ← chk ctx argRaw
    let some (_, .uniquePtr rElem) := lookupBoringClass? reg ctx.sym ta.ty
      | throw "UniquePtr::swap argument must be a matching UniquePtr"
    if ta.ty.stripRef.isConst then
      throw "cannot swap with const UniquePtr"
    if !ta.isLVal then
      throw "UniquePtr::swap argument must be an lvalue"
    ctx.checkNotFrozenExpr ta.expr
    if lElem.isConst != rElem.isConst || !canonTypeEq ctx.sym lElem.ty rElem.ty then
      throw s!"UniquePtr::swap type mismatch: '{ppQualType recvVal.ty}' vs '{ppQualType ta.ty}'"
    let mkSide (pfx : String) (isArr : Bool) (te : TypedExpr) :
        Except String (List CppStmt × (String → CppExpr) × (String → CppLVal)) := do
      if isArr then
        if te.expr matches .var _ then
          pure ([], fun f => .arrow te.expr f, fun f => .arrow te.expr f)
        else
          let pNm := s!"__cpp_ups_{pfx}"
          pure ([.decl te.ty.stripRef pNm (.expr te.expr)],
            fun f => .arrow (.var pNm) f, fun f => .arrow (.var pNm) f)
      else
        if te.expr matches .var _ | .field (.var _) _ | .arrow .thisExpr _ then
          let some lv := resolvedExprToLVal? te.expr
            | throw "UniquePtr::swap receiver must be an assignable lvalue"
          pure ([], fun f => .field te.expr f, fun f => .dot lv f)
        else
          let pNm := s!"__cpp_ups_{pfx}"
          let pTy := QualType.plain (.ptr te.ty.stripRef)
          pure ([.decl pTy pNm (.expr (.unary .addrOf te.expr))],
            fun f => .arrow (.var pNm) f, fun f => .arrow (.var pNm) f)
    let (preL, getL, setL) ← mkSide "l" isArrow tr
    let (preR, getR, setR) ← mkSide "r" false ta
    let ptrTy := QualType.plain (.ptr lElem)
    let voidPtrTy := QualType.plain (.ptr (QualType.plain .void))
    return some (.block (preL ++ preR ++ [
      .decl ptrTy "__cpp_swp_p" (.expr (getL "m_ptr")),
      .decl voidPtrTy "__cpp_swp_h" (.expr (getL "m_heap")),
      .assign (setL "m_ptr") none (getR "m_ptr"),
      .assign (setL "m_heap") none (getR "m_heap"),
      .assign (setR "m_ptr") none (.var "__cpp_swp_p"),
      .assign (setR "m_heap") none (.var "__cpp_swp_h")
    ]), [])
  | _ => pure none

private def resolveSpanSlice? (ctx : CheckCtx) (elem : QualType) (spE : CppExpr)
    (meth : String) (targs : List TypedExpr) (allowSubspan : Bool) :
    Except String (Option TypedExpr) := do
  let u64t := QualType.plain CppType.u64
  let spTy := QualType.plain (.span elem)
  let chkInt (te : TypedExpr) (lbl : String) : Except String CppExpr := do
    if !isIntScalarTy (unwrapUnscopedEnum ctx.sym te.ty.stripRef.ty) then
      throw s!"{lbl} must be an integer type"
    pure (.cast u64t te.expr)
  match meth, targs with
  | "first", [cnt] =>
    let cntCast ← chkInt cnt "span::first count"
    pure (some { expr := .stdCall "__cpp_span_sub" [elem] [spE, .intLit 0 .ull true, cntCast],
                 ty := spTy })
  | "last", [cnt] =>
    let cntCast ← chkInt cnt "span::last count"
    let hNm := spanLastHelperName elem
    if ctx.sym.fnByMangled.contains hNm then
      pure (some { expr := .call [hNm] true [spE, cntCast], ty := spTy })
    else if (spE matches .var _) && (cnt.expr matches .var _ | .intLit _ _ _) then
      let szE := CppExpr.stdCall "__cpp_span_size" [elem] [spE]
      pure (some { expr := .stdCall "__cpp_span_sub" [elem]
                     [spE, .binary .sub szE cntCast, cntCast], ty := spTy })
    else
      throw s!"span::last on complex expression requires helper '{hNm}'"
  | "subspan", [off] =>
    if !allowSubspan then return none
    pure (some { expr := .stdCall "__cpp_span_sub" [elem] [spE, ← chkInt off "subspan offset"],
                 ty := spTy })
  | "subspan", [off, cnt] =>
    if !allowSubspan then return none
    let offCast ← chkInt off "subspan offset"
    let cntCast ← chkInt cnt "subspan count"
    pure (some { expr := .stdCall "__cpp_span_sub" [elem] [spE, offCast, cntCast], ty := spTy })
  | _, _ => pure none

/-- Build Pass-3 `ResolveHooks` implementing `*uptr`, `uptr->...`, `uptr == nullptr`,
`MakeUnique<T>`, `Array<T>::data`/`[]`/`MakeSpan`/`MakeConstSpan`, memory-backed
`InplaceVector<T, N>::[]`/`MakeSpan`, `MakeSpan(...)`, `MakeConstSpan(...)`, and
`span::first`/`span::last`. -/
partial def buildBoringHooks (reg : BoringRegistry) : ResolveHooks := {
  checkFieldAccess := fun ctx tb fld isArrow => do
    if !isArrow then return none
    let some (clsNm, .uniquePtr elem) := lookupBoringClass? reg ctx.sym tb.ty | return none
    let some ci := ctx.sym.classes.get? clsNm | return none
    let some [derefMi] := ci.methods.get? "__deref_ptr" | return none
    let ptrCall : CppExpr := .methodCall tb.expr derefMi.mangledName []
    let ptrTe : TypedExpr := {
      expr := ptrCall, ty := QualType.plain (.ptr elem)
    }
    let subCls ← match elem.ty with
      | .structTag [nm] _ | .unionTag [nm] _ | .named [nm] _ => pure nm
      | other => throw s!"'->{fld}' on UniquePtr of non-aggregate type {repr other}"
    let some subCi := ctx.sym.classes.get? subCls
      | throw s!"unknown aggregate '{subCls}' in UniquePtr '->{fld}'"
    let some fi := subCi.fields.find? (·.name == fld)
      | throw s!"field '{fld}' not found in '{subCls}'"
    if fi.access == .private_ && !hasClassAccess ctx.sym ctx.enclosingClass subCls then
      throw s!"cannot access private field '{subCls}::{fld}' outside class '{subCls}'"
    let fty := { fi.ty with isConst := elem.isConst || fi.ty.isConst }
    pure (some {
      expr := .arrow ptrTe.expr fld, ty := fty, isLVal := true, isMemBacked := true
    })

  resolveMethodCall := fun ctx recv meth isArrow targs => do
    -- 1. `uptr->method(args...)` forwards through `uptr.__deref_ptr()->method(args...)`
    if isArrow then
      if let some (clsNm, .uniquePtr elem) := lookupBoringClass? reg ctx.sym recv.ty then
        let some ci := ctx.sym.classes.get? clsNm | return none
        let some [derefMi] := ci.methods.get? "__deref_ptr" | return none
        let ptrExpr : CppExpr := .methodCall recv.expr derefMi.mangledName []
        let subCls ← match classNameOfQualType? ctx.sym elem with
          | some c => pure c
          | none => throw s!"'->{meth}(...)' requires UniquePtr to class/struct"
        let ptrRecv : TypedExpr := {
          expr := ptrExpr
          ty := QualType.plain (.ptr { ty := .structTag [subCls] false, isConst := elem.isConst })
        }
        return ← (classHooks.compose overloadHooks).resolveMethodCall
          ctx ptrRecv meth true targs
    -- 2. `span<T>::first(cnt)`, `span<T>::last(cnt)`, `span<T>::front()`, `span<T>::back()`
    if !isArrow then
      if let some tmplQt := stdTemplateOfQual? recv.ty then
        if let .span elem := tmplQt.ty then
          if meth == "front" && targs.isEmpty then
            return some {
              expr := .stdCall "__cpp_span_at" [elem] [recv.expr, .intLit 0 .ull true]
              ty := elem, isLVal := true, isMemBacked := true
            }
          if meth == "back" && targs.isEmpty then
            let hNm := spanBackHelperName elem
            let expr :=
              if ctx.sym.fnByMangled.contains hNm then
                CppExpr.unary .deref (.call [hNm] true [recv.expr])
              else if recv.expr matches .var _ then
                let szE := CppExpr.stdCall "__cpp_span_size" [elem] [recv.expr]
                .stdCall "__cpp_span_at" [elem] [recv.expr, .binary .sub szE (.intLit 1 .ull true)]
              else .intLit 0 .none true
            if expr == .intLit 0 .none true then
              throw s!"span::back on complex expression requires helper '{hNm}'"
            return some { expr, ty := elem, isLVal := true, isMemBacked := true }
          if let some sl ← resolveSpanSlice? ctx elem recv.expr meth targs false then
            return some sl
    -- 3. `Array<T>` and `InplaceVector<T, N>` special deep-const & span methods
    let recvVal : TypedExpr ←
      if isArrow then
        match recv.ty.stripRef.ty with
        | .ptr inner =>
          pure {
            expr := .unary .deref recv.expr, ty := inner, isLVal := true, isMemBacked := true
          }
        | _ => return none
      else pure recv
    let some (clsNm, bkind) := lookupBoringClass? reg ctx.sym recvVal.ty | return none
    let some ci := ctx.sym.classes.get? clsNm | return none
    let recvIsConst := recvVal.ty.stripRef.isConst
    match bkind with
    | .uniquePtr elem =>
      -- Support 2-arg `uptr.reset(heap, ptr)` overload convenience
      if meth == "reset" && targs.length == 2 then
        if recvIsConst then
          throw "cannot call mutating 'UniquePtr::reset' on const UniquePtr"
        let some [rhMi] := ci.methods.get? "reset_heap" | return none
        let hArg := targs[0]!
        let pArg := targs[1]!
        let voidPtrTy := QualType.plain (.ptr (QualType.plain .void))
        let ptrTy := QualType.plain (.ptr elem)
        checkAssignCompat ctx.sym voidPtrTy hArg "UniquePtr::reset heap"
        checkAssignCompat ctx.sym ptrTy pArg "UniquePtr::reset pointer"
        let callE := if isArrow then
            CppExpr.arrowMethodCall recv.expr rhMi.mangledName [hArg.expr, pArg.expr]
          else .methodCall recv.expr rhMi.mangledName [hArg.expr, pArg.expr]
        return some { expr := callE, ty := QualType.plain .void }
      pure none
    | .array elem =>
      let mkCall (mNm : String) (args : List CppExpr) : CppExpr :=
        if isArrow then .arrowMethodCall recv.expr mNm args else .methodCall recv.expr mNm args
      let spElem := { elem with isConst := recvIsConst }
      let mkPtrDeref (mNm : String) (args : List CppExpr) : Except String (Option TypedExpr) := do
        let some [mi] := ci.methods.get? mNm | return none
        pure (some { expr := .unary .deref (mkCall mi.mangledName args),
                     ty := spElem, isLVal := true, isMemBacked := true })
      match meth, targs with
      | "data", [] =>
        let some [dataMi] := ci.methods.get? "__data_raw" | return none
        let dE := mkCall dataMi.mangledName []
        if recvIsConst then
          let cptrTy := QualType.plain (.ptr { elem with isConst := true })
          return some { expr := .cast cptrTy dE, ty := cptrTy }
        else return some { expr := dE, ty := QualType.plain (.ptr elem) }
      | "MakeSpan", [] => return mkContainerSpanCall ci recv.expr elem isArrow recvIsConst
      | "MakeConstSpan", [] => return mkContainerSpanCall ci recv.expr elem isArrow true
      | "front", [] =>
        return ← mkPtrDeref (if recvIsConst then "__cat_ptr" else "__at_ptr") [.intLit 0 .ull true]
      | "back", [] => return ← mkPtrDeref (if recvIsConst then "__cback_ptr" else "__back_ptr") []
      | "last", [cnt] =>
        if !isIntScalarTy (unwrapUnscopedEnum ctx.sym cnt.ty.stripRef.ty) then
          throw "Array::last count must be an integer type"
        let lNm := if recvIsConst then "__clast" else "__last"
        let some [lMi] := ci.methods.get? lNm | return none
        let cntCast := CppExpr.cast (QualType.plain CppType.u64) cnt.expr
        return some { expr := mkCall lMi.mangledName [cntCast],
                      ty := QualType.plain (.span spElem) }
      | _, _ =>
        let some spTe := mkContainerSpanCall ci recv.expr elem isArrow recvIsConst | return none
        return ← resolveSpanSlice? ctx spElem spTe.expr meth targs true
    | .inplaceVec elem _ =>
      let mkCall (mNm : String) (args : List CppExpr) : CppExpr :=
        if isArrow then .arrowMethodCall recv.expr mNm args else .methodCall recv.expr mNm args
      let mkPtrDeref (mNm : String) (args : List CppExpr) : Except String (Option TypedExpr) := do
        let some [mi] := ci.methods.get? mNm | return none
        pure (some { expr := .unary .deref (mkCall mi.mangledName args),
                     ty := { elem with isConst := recvIsConst },
                     isLVal := true, isMemBacked := true })
      if meth == "front" && targs.isEmpty then
        return ← mkPtrDeref (if recvIsConst then "__cat_ptr" else "__at_ptr") [.intLit 0 .ull true]
      if meth == "back" && targs.isEmpty then
        return ← mkPtrDeref (if recvIsConst then "__cback_ptr" else "__back_ptr") []
      if (meth == "MakeSpan" || meth == "MakeConstSpan") && targs.isEmpty then
        let spConst := recvIsConst || meth == "MakeConstSpan"
        return mkContainerSpanCall ci recv.expr elem isArrow spConst
      pure none

  resolveUnaryOp := fun ctx op ts => do
    if op == .deref then
      if let some (clsNm, .uniquePtr elem) := lookupBoringClass? reg ctx.sym ts.ty then
        let some ci := ctx.sym.classes.get? clsNm | return none
        let some [derefMi] := ci.methods.get? "__deref_ptr" | return none
        let ptrCall := CppExpr.methodCall ts.expr derefMi.mangledName []
        return some {
          expr := .unary .deref ptrCall
          ty := elem, isLVal := true, isMemBacked := true
        }
    if op == .lognot then
      if let some (clsNm, .uniquePtr _) := lookupBoringClass? reg ctx.sym ts.ty then
        let some ci := ctx.sym.classes.get? clsNm | return none
        let some [getMi] := ci.methods.get? "get" | return none
        return some {
          expr := .binary .eq (.methodCall ts.expr getMi.mangledName []) .nullptr
          ty := QualType.plain .bool
        }
    pure none

  resolveCondConv := fun ctx te => do
    if let some (clsNm, .uniquePtr _) := lookupBoringClass? reg ctx.sym te.ty then
      let some ci := ctx.sym.classes.get? clsNm | return none
      let some [getMi] := ci.methods.get? "get" | return none
      return some {
        expr := .binary .ne (.methodCall te.expr getMi.mangledName []) .nullptr
        ty := QualType.plain .bool
      }
    pure none

  resolveBinaryOp := fun ctx op tl tr => do
    let uptrGet? (te : TypedExpr) : Option (QualType × CppExpr) := do
      let (clsNm, .uniquePtr elem) ← lookupBoringClass? reg ctx.sym te.ty | none
      let ci ← ctx.sym.classes.get? clsNm
      let [getMi] ← ci.methods.get? "get" | none
      pure (elem, .methodCall te.expr getMi.mangledName [])
    if op == .eq || op == .ne then
      match uptrGet? tl, uptrGet? tr with
      | some (lElem, lGet), some (rElem, rGet) =>
        if !canonTypeEq ctx.sym lElem.ty rElem.ty then
          throw s!"cannot compare '{ppQualType tl.ty}' with '{ppQualType tr.ty}'"
        let cmpL := if !lElem.isConst && rElem.isConst then
          CppExpr.cast (QualType.plain (.ptr rElem)) lGet else lGet
        let cmpR := if lElem.isConst && !rElem.isConst then
          CppExpr.cast (QualType.plain (.ptr lElem)) rGet else rGet
        return some { expr := .binary op cmpL cmpR, ty := QualType.plain .bool }
      | some (_, lGet), none =>
        if tr.ty.stripRef.ty == .nullptrTy then
          return some { expr := .binary op lGet .nullptr, ty := QualType.plain .bool }
      | none, some (_, rGet) =>
        if tl.ty.stripRef.ty == .nullptrTy then
          return some { expr := .binary op .nullptr rGet, ty := QualType.plain .bool }
      | none, none => pure ()
    pure none

  resolveIndex := fun ctx ta ti => do
    let some (clsNm, bkind) := lookupBoringClass? reg ctx.sym ta.ty | return none
    let some ci := ctx.sym.classes.get? clsNm | return none
    if !isIntScalarTy ti.ty.stripRef.ty then
      throw s!"container subscript index must be an integer type, got '{ppQualType ti.ty}'"
    let idxCast := CppExpr.cast (QualType.plain CppType.u64) ti.expr
    let isC := ta.ty.stripRef.isConst
    let idxInfo? : Option (String × QualType) := match bkind with
      | .array elem | .inplaceVec elem _ => some (if isC then "__cat_ptr" else "__at_ptr", elem)
      | _ => none
    let some (mNm, elem) := idxInfo? | return none
    let some [atMi] := ci.methods.get? mNm | return none
    let ptrCall := CppExpr.methodCall ta.expr atMi.mangledName [idxCast]
    pure (some {
      expr := .unary .deref ptrCall, ty := { elem with isConst := isC }
      isLVal := true, isMemBacked := true
    })

  resolveSpecialExpr := resolveBoringSpecialExpr reg
  resolveSpecialStmt := resolveBoringSpecialStmt reg
}

end LeanQbe.T.Frontend.C0.Cpp
