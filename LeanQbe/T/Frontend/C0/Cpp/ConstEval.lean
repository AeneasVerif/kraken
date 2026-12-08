/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Layout
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import Std.Data.HashMap

/-!
# Unified Compile-Time Constant Evaluator (`LeanQbe.T.Frontend.C0.Cpp.ConstEval`)

Pure (non-`meta`) compile-time evaluator shared by `ParseBase`, `TemplateMangle`,
`TemplateDeduce`, and `MonoTemplates`:
* Exact `SOUND-P0-9` (`S3-31`/`S3-34`) integer arithmetic, signed `Int.fdiv` right-shift,
  unsigned width wrapping, and typed constant normalization.
* SysV LP64 `sizeof(T)`, `alignof(T)`, and `offsetof(T, fld)` delegated directly to
  `C0.Layout.typeSizeAlign` / `fieldByteOffset` / `layoutAggregate`.
* Bounded-fuel (`fuel := 2048`) `constexpr` function evaluation supporting branches,
  `if constexpr`, `while`/`do`/`for` loops, `switch`, casts, and recursion.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-- Stored `constexpr` function entry for compile-time evaluation. -/
structure ConstEvalFn : Type where
  name : String
  retTy : QualType
  params : List ParamDecl
  body : List CppStmt
  deriving Inhabited

/-- Environment for compile-time constant expression evaluation. -/
structure ConstEvalEnv : Type where
  consts : Std.HashMap String Int := {}
  constTys : Std.HashMap String QualType := {}
  fns : Std.HashMap String ConstEvalFn := {}
  layoutEnv : LayoutEnv := {}
  typeAliases : Std.HashMap String QualType := {}
  enumBases : Std.HashMap String QualType := {}
  deriving Inhabited

/-- Resolve type aliases stored in `env.typeAliases` with bounded fuel. -/
partial def resolveConstAlias (env : ConstEvalEnv) (qt : QualType) (fuel : Nat := 32) : QualType :=
  if fuel == 0 then qt
  else
    let mergeC (c : Bool) (t : QualType) : QualType :=
      if t.isAnyRef then t else { t with isConst := c || t.isConst }
    match qt.ty with
    | .named path _ =>
      let keys := [manglePath path, String.intercalate "::" path] ++
        (match path with | [s] => [s] | _ => [])
      match keys.findSome? env.typeAliases.get? with
      | some sub =>
        let merged := mergeC qt.isConst sub
        if merged == qt then qt else resolveConstAlias env merged (fuel - 1)
      | none => qt
    | _ => qt

/-- Lookup the integer underlying type of an enum in `env.enumBases`. -/
def lookupConstEnumBase? (env : ConstEvalEnv) (path : List String) : Option QualType :=
  let keys := [manglePath path, String.intercalate "::" path] ++
    (match path with | [s] => [s] | _ => [])
  keys.findSome? env.enumBases.get?

/-- Normalize integer constant `v` to the width and signedness of `qt` under `env`. -/
partial def normalizeConstForTy (env : ConstEvalEnv) (qt : QualType) (v : Int) : Int :=
  let rqt := resolveConstAlias env qt
  match rqt.ty with
  | .bool => if v != 0 then 1 else 0
  | .int isSigned w =>
    if w == 8 || w == 16 || w == 32 || w == 64 then
      let m : Int := Int.ofNat (2 ^ w)
      let r := v % m
      let u := if r < 0 then r + m else r
      if !isSigned then u
      else
        let half : Int := Int.ofNat (2 ^ (w - 1))
        if u >= half then u - m else u
    else v
  | .ptr _ | .nullptrTy =>
    let m : Int := Int.ofNat (2 ^ 64)
    let r := v % m
    if r < 0 then r + m else r
  | .fnPtr _ _ =>
    let m : Int := Int.ofNat (2 ^ 32)
    let r := v % m
    if r < 0 then r + m else r
  | .enumTag path _ | .named path _ =>
    match lookupConstEnumBase? env path with
    | some bty => normalizeConstForTy env bty v
    | none => v
  | _ => v

/-- Construct a typed literal/cast expression for compile-time constant `v` of type `qt`. -/
partial def mkTypedConstExpr (env : ConstEvalEnv) (qt : QualType) (v : Int) : CppExpr :=
  let rqt := resolveConstAlias env qt
  let nv := normalizeConstForTy env rqt v
  match rqt.ty with
  | .bool => .boolLit (nv != 0)
  | .int false 64 => .intLit nv .ull true
  | .int true 64 => .intLit nv .ll true
  | .int false 32 => .intLit nv .u true
  | .int true 32 => .intLit nv .none true
  | .int s w =>
    if w == 8 || w == 16 then
      .cast (QualType.plain (.int s w)) (.intLit nv .none true)
    else .intLit nv .none true
  | .enumTag path _ | .named path _ =>
    match lookupConstEnumBase? env path with
    | some bty => mkTypedConstExpr env bty nv
    | none => .intLit nv .none true
  | _ => .intLit nv .none true

/-- Convert a resolved `QualType` to `C0Type` for SysV LP64 layout queries. -/
partial def constQualTypeToC0Type (env : ConstEvalEnv) (qt : QualType) :
    Except String C0Type := do
  let rqt := resolveConstAlias env qt
  match rqt.ty with
  | .void => pure .void
  | .bool => pure .bool
  | .int false 8 => pure .u8
  | .int false 16 => pure .u16
  | .int false 32 => pure .u32
  | .int false 64 => pure .u64
  | .int true 8 => pure .i8
  | .int true 16 => pure .i16
  | .int true 32 => pure .i32
  | .int true 64 => pure .i64
  | .f64 => pure .f64
  | .nullptrTy => pure (.ptr .void)
  | .ptr e => pure (.ptr (← constQualTypeToC0Type env e))
  | .ref e | .rvalRef e => constQualTypeToC0Type env e
  | .array e len? => pure (.array (← constQualTypeToC0Type env e) len?)
  | .structTag p _ | .named p _ =>
    let k := manglePath p
    if env.layoutEnv.structs.contains k then pure (.structRef k)
    else if env.layoutEnv.unions.contains k then pure (.unionRef k)
    else if let some bty := lookupConstEnumBase? env p then
      constQualTypeToC0Type env bty
    else if let some last := p.getLast? then
      if env.layoutEnv.structs.contains last then pure (.structRef last)
      else if env.layoutEnv.unions.contains last then pure (.unionRef last)
      else pure (.structRef k)
    else pure (.structRef k)
  | .unionTag p _ =>
    let k := manglePath p
    if env.layoutEnv.unions.contains k then pure (.unionRef k)
    else pure (.unionRef (p.getLastD k))
  | .enumTag p _ =>
    match lookupConstEnumBase? env p with
    | some bty => constQualTypeToC0Type env bty
    | none => pure .i32
  | .anonAggregate isU flds =>
    let c0Flds ← flds.mapM fun f => do
      pure { name := f.name, ty := ← constQualTypeToC0Type env f.ty, bitWidth := f.bitWidth }
    pure (.anonAggregate isU c0Flds)
  | .tuple ts => pure (.tuple (← ts.mapM (constQualTypeToC0Type env)))
  | .optional e =>
    let et ← constQualTypeToC0Type env e
    pure (.anonAggregate false [{ name := some "has_val", ty := .u8 },
      { name := some "val", ty := et }])
  | .expected ok err =>
    let ot ← constQualTypeToC0Type env ok
    let et ← constQualTypeToC0Type env err
    if ot == .void then
      pure (.anonAggregate false [{ name := some "ok", ty := .u8 },
        { name := some "err", ty := et }])
    else
      pure (.anonAggregate false [{ name := some "ok", ty := .u8 },
        { name := some "val", ty := ot }, { name := some "err", ty := et }])
  | .span e =>
    let et ← constQualTypeToC0Type env e
    pure (.anonAggregate false [{ name := some "data", ty := .ptr et },
      { name := some "len", ty := .u64 }])
  | .uniquePtr e =>
    let et ← constQualTypeToC0Type env e
    pure (.anonAggregate false [{ name := some "m_ptr", ty := .ptr et },
      { name := some "m_heap", ty := .ptr .void }])
  | .boringArray e =>
    let et ← constQualTypeToC0Type env e
    pure (.anonAggregate false [{ name := some "m_data", ty := .ptr et },
      { name := some "m_size", ty := .u64 },
      { name := some "m_heap", ty := .ptr .void }])
  | .inplaceVector e cap =>
    let et ← constQualTypeToC0Type env e
    let n := if cap == 0 then 1 else cap
    pure (.anonAggregate false [{ name := some "m_data", ty := .array et (some n) },
      { name := some "m_size", ty := .u64 }])
  | .fnPtr _ _ => pure .u32
  | other => throw s!"cannot compute layout for unresolved type {repr other}"

/-- Compute SysV LP64 `(size, align)` of `qt` under `env`. -/
def evalTypeSizeAlign (env : ConstEvalEnv) (qt : QualType) : Except String (Nat × Nat) := do
  let c0ty ← constQualTypeToC0Type env qt
  typeSizeAlign env.layoutEnv c0ty

/-- Compute byte offset of field `fld` inside aggregate type `qt` under `env`. -/
def evalFieldOffset (env : ConstEvalEnv) (qt : QualType) (fld : String) : Except String Nat := do
  let c0ty ← constQualTypeToC0Type env qt
  fieldByteOffset env.layoutEnv c0ty fld

/-- Compute and register SysV LP64 layout for concrete `ClassDecl` `cd` under `canonName`. -/
def ConstEvalEnv.registerClassLayout (env : ConstEvalEnv) (canonName : String)
    (cd : ClassDecl) : ConstEvalEnv := Id.run do
  if cd.isForwardDecl then return env
  let mut c0Fields : List FieldDecl := []
  for f in cd.fields do
    match constQualTypeToC0Type env f.ty with
    | .ok cty => c0Fields := c0Fields ++ [{ name := f.name, ty := cty, bitWidth := f.bitWidth }]
    | .error _ => return env
  let lay : AggregateLayout ←
    if c0Fields.isEmpty then
      pure { isUnion := cd.isUnion, size := 1, align := 1, fields := [] }
    else
      match layoutAggregate env.layoutEnv cd.isUnion c0Fields with
      | .ok l => pure l
      | .error _ => return env
  let le :=
    if cd.isUnion then
      { env.layoutEnv with unions := env.layoutEnv.unions.insert canonName lay }
    else
      { env.layoutEnv with structs := env.layoutEnv.structs.insert canonName lay }
  return { env with layoutEnv := le }

private partial def constIntOfEnvQualType (env : ConstEvalEnv) (qt : QualType) (v : Int) :
    ConstInt :=
  let rqt := resolveConstAlias env qt
  match rqt.ty with
  | .bool => constIntOfBool (v != 0)
  | .int s w =>
    if w == 8 || w == 16 || w == 32 || w == 64 then constIntOfSignedBits s w v
    else constIntOfLit v .none true
  | .ptr _ | .nullptrTy => constIntOfSignedBits false 64 v
  | .fnPtr _ _ => constIntOfSignedBits false 32 v
  | .enumTag path _ | .named path _ =>
    match lookupConstEnumBase? env path with
    | some bty => constIntOfEnvQualType env bty v
    | none => constIntOfLit v .none true
  | _ => constIntOfLit v .none true

private def topDeclNamesOfStmts (ss : List CppStmt) : List String :=
  ss.filterMap fun
    | .decl _ nm _ | .autoDecl _ nm _ | .ctorDecl _ nm _ => some nm
    | _ => none

private def popScopedTypedLocals (outer after : Std.HashMap String ConstInt)
    (declared : List String) : Std.HashMap String ConstInt :=
  outer.toList.foldl (fun m (k, v) =>
    m.insert k (if declared.contains k then v else after.getD k v)) {}

inductive EvalFlow : Type
  | next
  | brk
  | cont
  | ret (val : Int)
  deriving BEq

private def lookupConstKey? (consts : Std.HashMap String Int) (path : List String) : Option Int :=
  let joined := String.intercalate "::" path
  let mangled := manglePath path
  (consts.get? joined).orElse fun () =>
    (consts.get? mangled).orElse fun () =>
      match path with
      | [s] => consts.get? s
      | _ => none

private def lookupConstTyKey? (constTys : Std.HashMap String QualType) (path : List String) :
    Option QualType :=
  let joined := String.intercalate "::" path
  let mangled := manglePath path
  (constTys.get? joined).orElse fun () =>
    (constTys.get? mangled).orElse fun () =>
      match path with
      | [s] => constTys.get? s
      | _ => none

private def lookupEvalFn? (fns : Std.HashMap String ConstEvalFn) (path : List String) :
    Option ConstEvalFn :=
  let joined := String.intercalate "::" path
  let mangled := manglePath path
  (fns.get? joined).orElse fun () =>
    (fns.get? mangled).orElse fun () =>
      path.getLast?.bind fns.get?

mutual
  private partial def evalConstTyped (env : ConstEvalEnv)
      (locals : Std.HashMap String ConstInt := {})
      (fuel : Nat := 2048) (e : CppExpr) : Except String ConstInt := do
    if fuel == 0 then
      throw "constexpr evaluation exceeded step budget"
    match e with
    | .intLit v suf isDec => pure (constIntOfLit v suf isDec)
    | .boolLit b => pure (constIntOfBool b)
    | .var nm =>
      if let some c := locals.get? nm then pure c
      else if let some v := env.consts.get? nm then
        match env.constTys.get? nm with
        | some qt => pure (constIntOfEnvQualType env qt v)
        | none => pure (constIntOfLit v .none true)
      else throw s!"'{nm}' is not a compile-time constant"
    | .qualVar path _ =>
      match lookupConstKey? env.consts path with
      | some v =>
        match lookupConstTyKey? env.constTys path with
        | some qt => pure (constIntOfEnvQualType env qt v)
        | none => pure (constIntOfLit v .none true)
      | none => throw s!"'{String.intercalate "::" path}' is not a compile-time constant"
    | .cast ty s | .staticCast ty s =>
      let c ← evalConstTyped env locals (fuel - 1) s
      pure (constIntOfEnvQualType env ty c.val)
    | .reinterpretCast ty s =>
      let c ← evalConstTyped env locals (fuel - 1) s
      pure (constIntOfEnvQualType env ty c.val)
    | .sizeofTy ty =>
      let (sz, _) ← evalTypeSizeAlign env ty
      pure (constIntOfSignedBits false 64 (Int.ofNat sz))
    | .alignofTy ty =>
      let (_, al) ← evalTypeSizeAlign env ty
      pure (constIntOfSignedBits false 64 (Int.ofNat al))
    | .offsetof ty fld =>
      let off ← evalFieldOffset env ty fld
      pure (constIntOfSignedBits false 64 (Int.ofNat off))
    | .sizeofExpr sub =>
      let qt? : Option QualType := match sub with
        | .boolLit _ => some (QualType.plain .bool)
        | .intLit v suf isDec =>
          match intLitType v suf isDec with
          | .int s w => some (QualType.plain (.int s w))
          | _ => some (QualType.plain CppType.i32)
        | .cast t _ | .staticCast t _ | .reinterpretCast t _ => some t
        | .var nm =>
          match locals.get? nm with
          | some c => some (qualTypeOfConstInt c)
          | none => env.constTys.get? nm
        | .qualVar p _ => lookupConstTyKey? env.constTys p
        | _ => none
      match qt? with
      | some qt =>
        let (sz, _) ← evalTypeSizeAlign env qt
        pure (constIntOfSignedBits false 64 (Int.ofNat sz))
      | none => throw s!"unsupported 'sizeof(expr)' in compile-time constant: {repr sub}"
    | .unary op s =>
      evalConstIntUnary op (← evalConstTyped env locals (fuel - 1) s)
    | .binary .logand l r =>
      let vl ← evalConstTyped env locals (fuel - 1) l
      if vl.val == 0 then pure (constIntOfBool false)
      else
        let vr ← evalConstTyped env locals (fuel - 1) r
        pure (constIntOfBool (vr.val != 0))
    | .binary .logor l r =>
      let vl ← evalConstTyped env locals (fuel - 1) l
      if vl.val != 0 then pure (constIntOfBool true)
      else
        let vr ← evalConstTyped env locals (fuel - 1) r
        pure (constIntOfBool (vr.val != 0))
    | .binary op l r =>
      let cl ← evalConstTyped env locals (fuel - 1) l
      let cr ← evalConstTyped env locals (fuel - 1) r
      evalConstIntBinary op cl cr
    | .ternary c t f =>
      let vc ← evalConstTyped env locals (fuel - 1) c
      let (chosen, other) := if vc.val != 0 then (t, f) else (f, t)
      let res ← evalConstTyped env locals (fuel - 1) chosen
      match evalConstTyped env locals (fuel - 1) other with
      | .ok otherRes =>
        if res.isBool && otherRes.isBool then pure res
        else
          let pr := res.promote
          let po := otherRes.promote
          let (cs, cw) := usualArithSignedBits pr.signed pr.bits po.signed po.bits
          pure (constIntOfSignedBits cs cw pr.val)
      | .error _ => pure res
    | .call path _ args =>
      let some ent := lookupEvalFn? env.fns path
        | throw s!"call to non-constexpr function '{String.intercalate "::" path}'"
      if args.length > ent.params.length then
        throw s!"too many arguments to constexpr function '{ent.name}'"
      let argVals ← args.mapM (evalConstTyped env locals (fuel - 1))
      let mut callLocs : Std.HashMap String ConstInt := {}
      for i in [:ent.params.length] do
        let p := ent.params[i]!
        let rawC ← match argVals[i]? with
          | some av => pure av
          | none =>
            match p.defaultVal with
            | some defE => evalConstTyped env callLocs (fuel - 1) defE
            | none => throw s!"too few arguments to constexpr function '{ent.name}'"
        if let some pnm := p.name then
          callLocs := callLocs.insert pnm (constIntOfEnvQualType env p.ty rawC.val)
      let (fl, _) ← evalConstStmtList env callLocs (fuel - 1) ent.body
      match fl with
      | .ret rv => pure (constIntOfEnvQualType env ent.retTy rv)
      | _ => throw s!"constexpr function '{ent.name}' did not return a value"
    | other =>
      throw s!"expression is not a compile-time constant: {repr other}"

  private partial def evalConstStmtList (env : ConstEvalEnv)
      (locals : Std.HashMap String ConstInt) (fuel : Nat) (stmts : List CppStmt) :
      Except String (EvalFlow × Std.HashMap String ConstInt) := do
    if fuel == 0 then throw "constexpr evaluation exceeded step budget"
    let mut cur := locals
    for s in stmts do
      let (fl, next) ← evalConstStmt env cur (fuel - 1) s
      cur := next
      if fl != .next then return (fl, cur)
    pure (.next, cur)

  private partial def evalConstStmt (env : ConstEvalEnv) (locals : Std.HashMap String ConstInt)
      (fuel : Nat) (s : CppStmt) : Except String (EvalFlow × Std.HashMap String ConstInt) := do
    if fuel == 0 then throw "constexpr evaluation exceeded step budget"
    let recastLocal (nm : String) (v : Int) : ConstInt :=
      match locals.get? nm with
      | some old =>
        if old.isBool then constIntOfBool (v != 0)
        else constIntOfSignedBits old.signed old.bits v
      | none => constIntOfLit v .none true
    match s with
    | .empty | .usingStmt _ => pure (.next, locals)
    | .staticAssertStmt c msg =>
      let vc ← evalConstTyped env locals (fuel - 1) c
      if vc.val == 0 then throw s!"static assertion failed: \"{msg}\""
      pure (.next, locals)
    | .block ss =>
      let (fl, after) ← evalConstStmtList env locals (fuel - 1) ss
      pure (fl, popScopedTypedLocals locals after (topDeclNamesOfStmts ss))
    | .decl ty nm (.expr e) =>
      let c ← evalConstTyped env locals (fuel - 1) e
      pure (.next, locals.insert nm (constIntOfEnvQualType env ty c.val))
    | .decl ty nm .zeroInit =>
      pure (.next, locals.insert nm (constIntOfEnvQualType env ty 0))
    | .autoDecl _ nm e =>
      let c ← evalConstTyped env locals (fuel - 1) e
      pure (.next, locals.insert nm c)
    | .assign (.var nm) op? rhs =>
      let rc ← evalConstTyped env locals (fuel - 1) rhs
      let nv ← match op? with
        | none => pure rc.val
        | some bop =>
          let prev := locals.getD nm (constIntOfSignedBits true 32 0)
          pure (← evalConstIntBinary bop prev rc).val
      pure (.next, locals.insert nm (recastLocal nm nv))
    | .incDec (.var nm) isInc =>
      let prev := (locals.getD nm (constIntOfSignedBits true 32 0)).val
      pure (.next, locals.insert nm (recastLocal nm (if isInc then prev + 1 else prev - 1)))
    | .ifStmt c t e? | .ifConstexprStmt c t e? =>
      let vc ← evalConstTyped env locals (fuel - 1) c
      if vc.val != 0 then evalConstStmt env locals (fuel - 1) t
      else match e? with
        | some els => evalConstStmt env locals (fuel - 1) els
        | none => pure (.next, locals)
    | .whileStmt c b =>
      let mut cur := locals
      let mut bud := fuel
      while bud > 0 do
        bud := bud - 1
        let vc ← evalConstTyped env cur bud c
        if vc.val == 0 then return (.next, cur)
        let (fl, next) ← evalConstStmt env cur bud b
        cur := next
        match fl with
        | .next | .cont => pure ()
        | .brk => return (.next, cur)
        | .ret rv => return (.ret rv, cur)
      throw "constexpr while loop exceeded step budget"
    | .doWhileStmt b c =>
      let mut cur := locals
      let mut bud := fuel
      while bud > 0 do
        bud := bud - 1
        let (fl, next) ← evalConstStmt env cur bud b
        cur := next
        match fl with
        | .brk => return (.next, cur)
        | .ret rv => return (.ret rv, cur)
        | .next | .cont =>
          let vc ← evalConstTyped env cur bud c
          if vc.val == 0 then return (.next, cur)
      throw "constexpr do-while loop exceeded step budget"
    | .forStmt i? c? st? b =>
      let initDecls := match i? with
        | some (.block ss) => topDeclNamesOfStmts ss
        | some initS => topDeclNamesOfStmts [initS]
        | none => []
      let (_, cur0) ← match i? with
        | some initS => evalConstStmt env locals (fuel - 1) initS
        | none => pure (.next, locals)
      let mut cur := cur0
      let mut bud := fuel
      while bud > 0 do
        bud := bud - 1
        if let some ce := c? then
          let vc ← evalConstTyped env cur bud ce
          if vc.val == 0 then return (.next, popScopedTypedLocals locals cur initDecls)
        let (fl, next1) ← evalConstStmt env cur bud b
        match fl with
        | .brk => return (.next, popScopedTypedLocals locals next1 initDecls)
        | .ret rv => return (.ret rv, popScopedTypedLocals locals next1 initDecls)
        | .next | .cont =>
          let (_, next2) ← match st? with
            | some stS => evalConstStmt env next1 bud stS
            | none => pure (.next, next1)
          cur := next2
      throw "constexpr for loop exceeded step budget"
    | .switchStmt scrut arms =>
      let sc ← evalConstTyped env locals (fuel - 1) scrut
      let sv := sc.val
      let mut hitIdx? : Option Nat := none
      let mut defIdx? : Option Nat := none
      for k in [:arms.length] do
        let arm := arms[k]!
        if arm.hasDefault && defIdx?.isNone then defIdx? := some k
        for ve in arm.vals do
          let av ← evalConstTyped env locals (fuel - 1) ve
          let avNorm := if sc.isBool then (if av.val != 0 then 1 else 0)
            else normConstSignedBits sc.signed sc.bits av.val
          if avNorm == sv && hitIdx?.isNone then hitIdx? := some k
      let some startIdx := hitIdx?.orElse (fun () => defIdx?) | return (.next, locals)
      let mut cur := locals
      for k in [startIdx:arms.length] do
        let (fl, next) ← evalConstStmtList env cur (fuel - 1) arms[k]!.body
        cur := next
        match fl with
        | .brk => return (.next, cur)
        | .ret rv => return (.ret rv, cur)
        | .cont => return (.cont, cur)
        | .next => pure ()
      pure (.next, cur)
    | .breakStmt => pure (.brk, locals)
    | .continueStmt => pure (.cont, locals)
    | .retStmt [e] =>
      let c ← evalConstTyped env locals (fuel - 1) e
      pure (.ret c.val, locals)
    | other =>
      throw s!"unsupported statement in constexpr function evaluation: {repr other}"
end

/-- Evaluate a compile-time integer/boolean constant expression under `env`. -/
partial def evalConstInt (env : ConstEvalEnv) (locals : Std.HashMap String Int := {})
    (fuel : Nat := 2048) (e : CppExpr) : Except String Int := do
  let typedLocs := locals.toList.foldl (fun m (k, v) =>
    let ci := match env.constTys.get? k with
      | some qt => constIntOfEnvQualType env qt v
      | none => constIntOfLit v .none true
    m.insert k ci) ({} : Std.HashMap String ConstInt)
  pure (← evalConstTyped env typedLocs fuel e).val

/-- Evaluate `e` as a non-negative compile-time `Nat` dimension/capacity. -/
def evalConstNat (env : ConstEvalEnv) (e : CppExpr) (fuel : Nat := 2048) : Except String Nat := do
  let v ← evalConstInt env {} fuel e
  if v >= 0 then pure v.toNat
  else throw s!"negative compile-time dimension ({v})"

/-! ## Intrinsic C++17 Type Traits (`std::is_*_v`, `cpp0::is_*_v`, `is_*::value`) -/

/-- Structural canonical equality on resolved `QualType`s for `is_same` / `is_same_v`. -/
partial def constQualEq (env : ConstEvalEnv) (a b : QualType) : Bool :=
  let ra := resolveConstAlias env a
  let rb := resolveConstAlias env b
  ra.isConst == rb.isConst &&
  match ra.ty, rb.ty with
  | .void, .void | .bool, .bool | .f64, .f64 | .auto, .auto | .nullptrTy, .nullptrTy => true
  | .int s1 w1, .int s2 w2 => s1 == s2 && w1 == w2
  | .ptr e1, .ptr e2 | .ref e1, .ref e2 | .rvalRef e1, .rvalRef e2
  | .optional e1, .optional e2 | .span e1, .span e2
  | .uniquePtr e1, .uniquePtr e2 | .boringArray e1, .boringArray e2 => constQualEq env e1 e2
  | .expected o1 e1, .expected o2 e2 => constQualEq env o1 o2 && constQualEq env e1 e2
  | .array e1 n1, .array e2 n2 => n1 == n2 && constQualEq env e1 e2
  | .inplaceVector e1 c1, .inplaceVector e2 c2 => c1 == c2 && constQualEq env e1 e2
  | .tuple ts1, .tuple ts2 =>
    ts1.length == ts2.length && (ts1.zip ts2).all fun (x, y) => constQualEq env x y
  | .fnPtr r1 ps1, .fnPtr r2 ps2 =>
    let nr1 := if r1.isAnyRef then r1 else { r1 with isConst := false }
    let nr2 := if r2.isAnyRef then r2 else { r2 with isConst := false }
    constQualEq env nr1 nr2 && ps1.length == ps2.length &&
      (ps1.zip ps2).all fun (p1, p2) =>
        let np1 := if p1.isAnyRef then p1 else { p1 with isConst := false }
        let np2 := if p2.isAnyRef then p2 else { p2 with isConst := false }
        constQualEq env np1 np2
  | .structTag p1 _, .structTag p2 _
  | .structTag p1 _, .named p2 _
  | .named p1 _, .structTag p2 _
  | .named p1 _, .named p2 _
  | .unionTag p1 _, .unionTag p2 _
  | .unionTag p1 _, .named p2 _
  | .named p1 _, .unionTag p2 _
  | .enumTag p1 _, .enumTag p2 _
  | .enumTag p1 _, .named p2 _
  | .named p1 _, .enumTag p2 _ =>
    manglePath p1 == manglePath p2
  | _, _ => ra.ty == rb.ty

private def builtinTraitBaseName? (raw : String) (isVarForm : Bool) : Option String :=
  let stem? :=
    if isVarForm then
      if raw.endsWith "_v" then some (raw.dropEnd 2).toString else none
    else some raw
  stem?.bind fun s =>
    match s with
    | "is_same" | "is_const" | "is_pointer" | "is_reference"
    | "is_lvalue_reference" | "is_rvalue_reference" | "is_integral"
    | "is_unsigned" | "is_signed" | "is_void" | "is_floating_point" | "is_array" => some s
    | _ => none

/-- True if `parts` names a C++17 `*_v` variable-template type trait (`std::is_same_v`,
`cpp0::is_pointer_v`, or unqualified `is_const_v`). -/
def isBuiltinTypeTraitVPath (parts : List String) : Option String :=
  match parts with
  | [nm] | ["std", nm] | ["cpp0", nm] => builtinTraitBaseName? nm true
  | _ => none

/-- Recognize either `std::is_*_v<...>` (`tail == []`) or `std::is_*<...>::value`
(`tail == ["value"]`). -/
def matchBuiltinTypeTraitPath (parts : List String) (tail : List String) : Option String :=
  if tail.isEmpty then isBuiltinTypeTraitVPath parts
  else if tail == ["value"] then
    match parts with
    | [nm] | ["std", nm] | ["cpp0", nm] => builtinTraitBaseName? nm false
    | _ => none
  else none

/-- Evaluate an intrinsic C++17 type trait `traitName` on normalized `QualType` arguments. -/
def evalBuiltinTypeTrait (env : ConstEvalEnv) (traitName : String) (args : List QualType) :
    Except String Bool := do
  match traitName, args with
  | "is_same", [a, b] => pure (constQualEq env a b)
  | "is_same", _ =>
    throw s!"type trait 'is_same' expects exactly 2 type arguments, got {args.length}"
  | _, [t] =>
    let rt := resolveConstAlias env t
    match traitName with
    | "is_const" => pure (rt.isConst && !rt.isAnyRef)
    | "is_pointer" => pure (rt.isPtr || (rt.ty matches .fnPtr _ _))
    | "is_reference" => pure rt.isAnyRef
    | "is_lvalue_reference" => pure rt.isRef
    | "is_rvalue_reference" => pure rt.isRValRef
    | "is_integral" =>
      match rt.ty with
      | .bool | .int _ _ => pure true
      | _ => pure false
    | "is_unsigned" =>
      match rt.ty with
      | .bool | .int false _ => pure true
      | _ => pure false
    | "is_signed" =>
      match rt.ty with
      | .int true _ => pure true
      | _ => pure false
    | "is_void" => pure (rt.ty == .void)
    | "is_floating_point" => pure (rt.ty == .f64)
    | "is_array" =>
      match rt.ty with
      | .array _ _ => pure true
      | _ => pure false
    | _ => throw s!"unknown builtin type trait '{traitName}'"
  | _, _ =>
    throw s!"type trait '{traitName}' expects exactly 1 type argument, got {args.length}"

end LeanQbe.T.Frontend.C0.Cpp
