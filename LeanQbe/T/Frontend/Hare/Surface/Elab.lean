/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Types
public import LeanQbe.T.Frontend.Hare.Ops
public import LeanQbe.T.Frontend.Hare.Syntax
public import LeanQbe.T.Frontend.Hare.Wf
public meta import Lean.Elab.Command
public meta import LeanQbe.T.Frontend.Hare.Types
public meta import LeanQbe.T.Frontend.Hare.Ops
public meta import LeanQbe.T.Frontend.Hare.Syntax
public meta import LeanQbe.T.Frontend.Hare.Wf
public meta import LeanQbe.T.Frontend.Hare.Surface.Ast
public meta import LeanQbe.T.Frontend.Hare.Surface.Lexer
public meta import LeanQbe.T.Frontend.Hare.Surface.Parser

/-!
# Hare Surface Typechecker, SSA Lowerer & `hare_module!` Elaborator (`Hare.Surface.Elab`)

Elaborates real Hare `.ha` source modules into typed `Hare.ClosedModule` definitions plus
automatic `ClosedModule.Wf` proofs (`hare_wf`), feeding `ClosedModule.toT`, `ClosedModule.toT_ok`
(acyclic modules), and `ClosedModule.toT_rec_ok` (self- and mutually-recursive modules):
- Type resolution (`type`, `enum`, `struct [@packed]`, tagged unions, `nomem`, `!T`, slices, ptrs).
- Flexible integer promotion (§6.11), integer width promotion (§6.8), assignability (§6.7.47.6),
  and result type reduction (§6.10).
- Order-independent top-level declarations (§6.4) via Tarjan SCC condensation: acyclic singletons
  emit `Module.letFn`, while self-recursive and mutually recursive SCCs emit `Module.letMutRec`.
- SSA state-threading for mutable `let` variables across `if`, `switch`, `match`, labeled blocks,
  and all 6 `for` loop forms (`cond`, `init; cond`, `cond; step`, `init; cond; step`, `..`, `=>`).
- Exact `?` (`ErrPartition` / `Expr.tryProp`), `!` (`AssertPartition` / `Expr.tryAssert`),
  `: T` casts, `as T` checked assertions, `is T` type tests, and lexical block-scoped LIFO `defer`.
- Command syntax `hare_module! <name> "<source>"` (alias `hare_mod!`) emitting `def <name>` and
  `theorem <name>_wf : <name>.Wf := by hare_wf`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.Hare.Surface

/-- Elaborate a Hare `.ha` source string into `<name> : Hare.ClosedModule [...]` and
`<name>_wf : <name>.Wf`. -/
syntax (name := hareModuleCmd) "hare_module! " ident str : command

/-- Shorthand alias for `hare_module!`. -/
syntax (name := hareModCmd) "hare_mod! " ident str : command

end LeanQbe.T.Frontend.Hare.Surface

end

meta section

namespace LeanQbe.T.Frontend.Hare.Surface

open Lean Elab Command Term Meta
open LeanQbe.T (Member Tup)
open LeanQbe.T.Frontend.Hare

private local instance : Inhabited HareTy := ⟨.void⟩

private def liftEx {α : Type} : Except String α → MetaM α
  | .ok a => pure a
  | .error e => throwError e

/-! ## 1. Kernel `Lean.Expr` Builders for `Hare` Core Types & Operators -/

private def mkListLit (elemTy : Lean.Expr) (elems : List Lean.Expr) : Lean.Expr :=
  elems.foldr (fun x acc => mkApp3 (Lean.mkConst ``List.cons [.zero]) elemTy x acc)
    (mkApp (Lean.mkConst ``List.nil [.zero]) elemTy)

private def mkBvLit (w n : Nat) : Lean.Expr :=
  mkApp2 (Lean.mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit n)
private def unitExpr : Lean.Expr := Lean.mkConst ``Unit.unit
private def hareTyConst : Lean.Expr := Lean.mkConst ``HareTy
private def fnSigConst : Lean.Expr := Lean.mkConst ``FnSig
private def strFieldConst : Lean.Expr :=
  mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) (Lean.mkConst ``String) hareTyConst

private def intTyToExpr : IntTy → Lean.Expr
  | .u8 => Lean.mkConst ``IntTy.u8 | .u16 => Lean.mkConst ``IntTy.u16
  | .u32 => Lean.mkConst ``IntTy.u32 | .u64 => Lean.mkConst ``IntTy.u64
  | .uint => Lean.mkConst ``IntTy.uint | .size => Lean.mkConst ``IntTy.size
  | .uintptr => Lean.mkConst ``IntTy.uintptr | .i8 => Lean.mkConst ``IntTy.i8
  | .i16 => Lean.mkConst ``IntTy.i16 | .i32 => Lean.mkConst ``IntTy.i32
  | .i64 => Lean.mkConst ``IntTy.i64 | .int => Lean.mkConst ``IntTy.int

private partial def hareTyToExpr : HareTy → Lean.Expr
  | .int it => mkApp (Lean.mkConst ``HareTy.int) (intTyToExpr it)
  | .bool => Lean.mkConst ``HareTy.bool | .rune => Lean.mkConst ``HareTy.rune
  | .void => Lean.mkConst ``HareTy.void | .done => Lean.mkConst ``HareTy.done
  | .never => Lean.mkConst ``HareTy.never | .null => Lean.mkConst ``HareTy.null
  | .ptr t => mkApp (Lean.mkConst ``HareTy.ptr) (hareTyToExpr t)
  | .nullablePtr t => mkApp (Lean.mkConst ``HareTy.nullablePtr) (hareTyToExpr t)
  | .slice t => mkApp (Lean.mkConst ``HareTy.slice) (hareTyToExpr t)
  | .err t => mkApp (Lean.mkConst ``HareTy.err) (hareTyToExpr t)
  | .alias nm u => mkApp2 (Lean.mkConst ``HareTy.alias) (mkStrLit nm) (hareTyToExpr u)
  | .tuple ts => mkApp (Lean.mkConst ``HareTy.tuple) (mkListLit hareTyConst (ts.map hareTyToExpr))
  | .struct nm pk fs =>
    let fEs := fs.map fun (fnm, ft) => mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero])
      (Lean.mkConst ``String) hareTyConst (mkStrLit fnm) (hareTyToExpr ft)
    mkApp3 (Lean.mkConst ``HareTy.struct) (mkStrLit nm) (toExpr pk) (mkListLit strFieldConst fEs)
  | .tagged ms =>
    mkApp (Lean.mkConst ``HareTy.tagged) (mkListLit hareTyConst (ms.map hareTyToExpr))

private def mkProdE (aTy bTy a b : Lean.Expr) : Lean.Expr :=
  mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) aTy bTy a b

private def mkFieldPairE (nm : String) (t : HareTy) : Lean.Expr :=
  mkProdE (Lean.mkConst ``String) hareTyConst (mkStrLit nm) (hareTyToExpr t)

private def hareTyListExpr (ts : List HareTy) : Lean.Expr :=
  mkListLit hareTyConst (ts.map hareTyToExpr)

private def structFieldsExpr (fs : StructFields) : Lean.Expr :=
  mkListLit strFieldConst (fs.map fun (nm, t) => mkFieldPairE nm t)

private def fnSigExpr (sig : FnSig) : Lean.Expr :=
  mkProdE (mkApp (Lean.mkConst ``List [.zero]) hareTyConst) hareTyConst
    (hareTyListExpr sig.1) (hareTyToExpr sig.2)

private def mkMemberExpr (αE : Lean.Expr) : Nat → List Lean.Expr → MetaM Lean.Expr
  | 0, a :: as => pure <| mkApp3 (Lean.mkConst ``Member.here) αE a (mkListLit αE as)
  | i + 1, b :: as => do
    let some a := as[i]? | throwError "internal: Member index out of range"
    pure <| mkApp5 (Lean.mkConst ``Member.there) αE a b (mkListLit αE as) (← mkMemberExpr αE i as)
  | _, [] => throwError "internal: Member index out of range"

private def mkTyMember (i : Nat) (ts : List HareTy) :=
  mkMemberExpr hareTyConst i (ts.map hareTyToExpr)
private def mkFieldMember (i : Nat) (fs : StructFields) :=
  mkMemberExpr strFieldConst i (fs.map fun (nm, t) => mkFieldPairE nm t)
private def mkHareCmpExpr : HareCmp → Lean.Expr
  | .eq => Lean.mkConst ``HareCmp.eq | .ne => Lean.mkConst ``HareCmp.ne
  | .lt => Lean.mkConst ``HareCmp.lt | .le => Lean.mkConst ``HareCmp.le
  | .gt => Lean.mkConst ``HareCmp.gt | .ge => Lean.mkConst ``HareCmp.ge
private def mkAbortReasonExpr : AbortReason → Lean.Expr
  | .assertFail => Lean.mkConst ``AbortReason.assertFail
  | .abortCall => Lean.mkConst ``AbortReason.abortCall
  | .indexOob => Lean.mkConst ``AbortReason.indexOob
  | .sliceOob => Lean.mkConst ``AbortReason.sliceOob
  | .typeAssertFail => Lean.mkConst ``AbortReason.typeAssertFail
  | .nullCastFail => Lean.mkConst ``AbortReason.nullCastFail
  | .errorAssertFail => Lean.mkConst ``AbortReason.errorAssertFail
  | .staticCapOverflow => Lean.mkConst ``AbortReason.staticCapOverflow
private def mkBoolRefl (b : Bool) : Lean.Expr :=
  mkApp2 (Lean.mkConst ``Eq.refl [.one]) (Lean.mkConst ``Bool)
    (Lean.mkConst (if b then ``Bool.true else ``Bool.false))

private def constValToValExpr (t : HareTy) (cv : ConstVal) : MetaM Lean.Expr := do
  match t, cv with
  | .int it, .flexInt v => return mkBvLit it.width (← liftEx (checkFlexIntFit it v)).toNat
  | .int it, .typedInt it' v =>
    if it == it' || (it.isSigned == it'.isSigned && it'.width ≤ it.width) then
      return mkBvLit it.width (truncIntBits it v).toNat
    else throwError "constant '{it'.tagName}' is not assignable to '{it.tagName}'"
  | .bool, .bool b => pure (Lean.mkConst (if b then ``Bool.true else ``Bool.false))
  | .rune, .rune c => pure (mkBvLit 32 c.toNat)
  | .rune, .flexInt v =>
    if 0 ≤ v && v ≤ 0xFFFFFFFF then pure (mkBvLit 32 v.toNat)
    else throwError "constant {v} out of range for 'rune'"
  | .void, .unit | .done, .unit | .null, .unit => pure unitExpr
  | .alias _ u, cv | .err u, cv => constValToValExpr u cv
  | _, _ => throwError "constant does not match expected type '{hareTyDesc t}'"

private partial def defaultValExpr : HareTy → MetaM Lean.Expr
  | .int it => pure (mkBvLit it.width 0)
  | .bool => pure (Lean.mkConst ``Bool.false) | .rune => pure (mkBvLit 32 0)
  | .void | .done | .null => pure unitExpr
  | .nullablePtr _ => pure (mkApp (Lean.mkConst ``Option.none [.zero]) (Lean.mkConst ``NonNullPtr))
  | .slice _ => pure (Lean.mkConst ``SliceVal.empty)
  | .err t | .alias _ t => defaultValExpr t
  | .tuple ts => goList ts
  | .struct _ _ fs => goFields fs
  | .tagged (t :: ts) => do
    pure <| mkApp3 (Lean.mkConst ``Sum.inl [.zero, .zero])
      (mkApp (Lean.mkConst ``Val) (hareTyToExpr t))
      (mkApp (Lean.mkConst ``ValTagged) (hareTyListExpr ts)) (← defaultValExpr t)
  | t => throwError "type '{hareTyDesc t}' has no default zero value"
where
  goList : List HareTy → MetaM Lean.Expr
    | [] => pure unitExpr
    | t :: ts => do
      pure <| mkProdE (mkApp (Lean.mkConst ``Val) (hareTyToExpr t))
        (mkApp (Lean.mkConst ``ValTuple) (hareTyListExpr ts)) (← defaultValExpr t) (← goList ts)
  goFields : StructFields → MetaM Lean.Expr
    | [] => pure unitExpr
    | (_, t) :: fs => do
      let fTy := mkApp (Lean.mkConst ``Val) (hareTyToExpr t)
      let rTy := mkApp (Lean.mkConst ``ValStruct) (structFieldsExpr fs)
      pure <| mkProdE fTy rTy (← defaultValExpr t) (← goFields fs)

/-! ## 2. Elaboration Context & `Hare.Expr` Constructors -/

private structure VarBind where
  ty : HareTy
  fvar : Lean.Expr
  isConst : Bool
private inductive LabelKind where | block | loop deriving DecidableEq
private structure LabelTarget where
  kind : LabelKind
  label? : Option String
  resTy : HareTy
  mutVars : List (String × HareTy)
  brkFVar : Lean.Expr
  cont? : Option (List (String × HareTy) × Lean.Expr) := none
private structure ModEnv where
  types : Std.HashMap String HareTy := {}
  consts : Std.HashMap String (Option HareTy × ConstVal) := {}
  fns : Std.HashMap String (List HareTy × HareTy × Lean.Expr) := {}
private structure ElabCtx where
  vFVar : Lean.Expr
  lFVar : Lean.Expr
  fFVar : Lean.Expr
  retTy : HareTy
  retTyE : Lean.Expr
  inDefer : Bool := false
  mod : ModEnv
  vars : Std.HashMap String VarBind := {}
  localDefs : Std.HashMap String (Option HareTy × ConstVal) := {}
  labels : List LabelTarget := []

private abbrev ElabCont := HareTy → Lean.Expr → ElabCtx → MetaM (HareTy × Lean.Expr)
private abbrev ElabFn := ElabCtx → Option HareTy → SExpr → ElabCont → MetaM (HareTy × Lean.Expr)
private abbrev ElabBlkFn :=
  ElabCtx → Option HareTy → Option String → List SStmt → ElabCont → MetaM (HareTy × Lean.Expr)
private abbrev ElabBindsFn :=
  ElabCtx → List SBinding → (ElabCtx → MetaM (HareTy × Lean.Expr)) → MetaM (HareTy × Lean.Expr)

private def ElabCtx.setVar (c : ElabCtx) (nm : String) (ty : HareTy) (fv : Lean.Expr)
    (isConst : Bool := false) : ElabCtx :=
  { c with vars := c.vars.insert nm { ty, fvar := fv, isConst } }
private def ElabCtx.allConsts (c : ElabCtx) :=
  c.localDefs.fold (fun m k v => m.insert k v) c.mod.consts
private def ElabCtx.forDefer (c : ElabCtx) : ElabCtx :=
  { c with retTy := .never, retTyE := hareTyToExpr .never, inDefer := true, labels := [] }
private def ElabCtx.liveMutVars (c : ElabCtx) (ns : List String) : List (String × HareTy) :=
  ns.filterMap fun nm => match c.vars[nm]? with
    | some vb => if vb.isConst then none else some (nm, vb.ty) | none => none

private def mkHead (c : ElabCtx) (nm : Name) : Lean.Expr :=
  mkApp4 (Lean.mkConst nm) c.vFVar c.lFVar c.fFVar c.retTyE
private def mkVTy (c : ElabCtx) (t : HareTy) := mkApp c.vFVar (hareTyToExpr t)
private def mkLTy (c : ElabCtx) (t : HareTy) := mkApp c.lFVar (hareTyToExpr t)
private def mkE1 (c : ElabCtx) (nm : Name) (t : HareTy) (a : Lean.Expr) :=
  mkApp2 (mkHead c nm) (hareTyToExpr t) a
private def mkVarE (c : ElabCtx) (t : HareTy) (v : Lean.Expr) := mkE1 c ``Hare.Expr.var t v
private def mkConstE (c : ElabCtx) (t : HareTy) (v : Lean.Expr) := mkE1 c ``Hare.Expr.const t v
private def mkVoidE (c : ElabCtx) := mkConstE c .void unitExpr
private def mkAbsurdE (c : ElabCtx) (t : HareTy) (e : Lean.Expr) := mkE1 c ``Hare.Expr.absurd t e
private def mkRetE (c : ElabCtx) (t : HareTy) (v : Lean.Expr) := mkE1 c ``Hare.Expr.ret t v
private def mkBlockE (c : ElabCtx) (t : HareTy) (l : Lean.Expr) := mkE1 c ``Hare.Expr.block t l
private def mkAbortE (c : ElabCtx) (t : HareTy) (r : AbortReason) :=
  mkE1 c ``Hare.Expr.abort t (mkAbortReasonExpr r)
private def mkLetE (c : ElabCtx) (tx r : HareTy) (e b : Lean.Expr) :=
  mkApp4 (mkHead c ``Hare.Expr.let_) (hareTyToExpr tx) (hareTyToExpr r) e b
private def mkUnOpE (c : ElabCtx) (a b : HareTy) (op e : Lean.Expr) :=
  mkApp4 (mkHead c ``Hare.Expr.unop) (hareTyToExpr a) (hareTyToExpr b) op e
private def mkBinOpE (c : ElabCtx) (a b r : HareTy) (op l rE : Lean.Expr) :=
  mkApp6 (mkHead c ``Hare.Expr.binop) (hareTyToExpr a) (hareTyToExpr b) (hareTyToExpr r) op l rE
private def mkCastE (c : ElabCtx) (a b : HareTy) (op e : Lean.Expr) :=
  mkApp4 (mkHead c ``Hare.Expr.cast) (hareTyToExpr a) (hareTyToExpr b) op e
private def mkJumpE (c : ElabCtx) (u t : HareTy) (l v : Lean.Expr) :=
  mkApp4 (mkHead c ``Hare.Expr.jump) (hareTyToExpr u) (hareTyToExpr t) l v
private def mkIfE (c : ElabCtx) (t : HareTy) (ce te ee : Lean.Expr) :=
  mkApp4 (mkHead c ``Hare.Expr.if_) (hareTyToExpr t) ce te ee
private def mkLoopE (c : ElabCtx) (st t : HareTy) (i l : Lean.Expr) :=
  mkApp4 (mkHead c ``Hare.Expr.loop) (hareTyToExpr st) (hareTyToExpr t) i l
private def mkDeferE (c : ElabCtx) (t : HareTy) (ce be : Lean.Expr) :=
  mkApp3 (mkHead c ``Hare.Expr.defer_) (hareTyToExpr t) ce be

private def mkExprListE (ctx : ElabCtx) : List (HareTy × Lean.Expr) → Lean.Expr
  | [] => mkHead ctx ``ExprList.nil
  | (t, e) :: rest =>
    mkApp4 (mkHead ctx ``ExprList.cons) (hareTyToExpr t) (hareTyListExpr (rest.map Prod.fst))
      e (mkExprListE ctx rest)

private def mkExprFieldsE (ctx : ElabCtx) : List (String × HareTy × Lean.Expr) → Lean.Expr
  | [] => mkHead ctx ``ExprFields.nil
  | (nm, t, e) :: rest =>
    mkApp5 (mkHead ctx ``ExprFields.cons) (mkStrLit nm) (hareTyToExpr t)
      (structFieldsExpr (rest.map fun (n, ty, _) => (n, ty))) e (mkExprFieldsE ctx rest)

private def mkTupleE (ctx : ElabCtx) (items : List (HareTy × Lean.Expr)) : Lean.Expr :=
  mkApp2 (mkHead ctx ``Hare.Expr.mkTuple) (hareTyListExpr (items.map Prod.fst))
    (mkExprListE ctx items)

private def mkProjTupleE (ctx : ElabCtx) (ts : List HareTy) (idx : Nat) (elemTy : HareTy)
    (eE : Lean.Expr) : MetaM Lean.Expr := do
  pure <| mkApp4 (mkHead ctx ``Hare.Expr.projTuple) (hareTyListExpr ts) (hareTyToExpr elemTy)
    (← mkTyMember idx ts) eE

private def mkProjStructE (ctx : ElabCtx) (name : String) (packed : Bool) (fs : StructFields)
    (idx : Nat) (fnm : String) (ft : HareTy) (eE : Lean.Expr) : MetaM Lean.Expr := do
  pure <| mkAppN (mkHead ctx ``Hare.Expr.projStruct)
    #[mkStrLit name, toExpr packed, structFieldsExpr fs, mkStrLit fnm, hareTyToExpr ft,
      ← mkFieldMember idx fs, eE]

private def mkMatchArmsE (ctx : ElabCtx) (resTy : HareTy) : List (HareTy × Lean.Expr) → Lean.Expr
  | [] => mkApp (mkHead ctx ``MatchArms.nil) (hareTyToExpr resTy)
  | (t, lam) :: rest =>
    mkApp5 (mkHead ctx ``MatchArms.cons) (hareTyToExpr resTy) (hareTyToExpr t)
      (hareTyListExpr (rest.map Prod.fst)) lam (mkMatchArmsE ctx resTy rest)

private def mkMatchE (ctx : ElabCtx) (ts : List HareTy) (resTy : HareTy)
    (scrutE : Lean.Expr) (arms : List (HareTy × Lean.Expr)) : Lean.Expr :=
  mkApp4 (mkHead ctx ``Hare.Expr.match_) (hareTyListExpr ts) (hareTyToExpr resTy)
    scrutE (mkMatchArmsE ctx resTy arms)

private def withLetBind (ctx : ElabCtx) (nm : String) (tx : HareTy) (eE : Lean.Expr)
    (k : Lean.Expr → MetaM (HareTy × Lean.Expr)) : MetaM (HareTy × Lean.Expr) :=
  withLocalDeclD (Name.mkSimple nm) (mkVTy ctx tx) fun fv => do
    let (resTy, bodyE) ← k fv
    pure (resTy, mkLetE ctx tx resTy eE (← mkLambdaFVars #[fv] bodyE))

/-! ## 3. Coercions, Explicit Casts, `?`/`!` Partitions & State Packing -/

private def mkCast1 (ctx : ElabCtx) (src dst : HareTy) (opNm : Name) (arg eE : Lean.Expr) :
    Lean.Expr :=
  mkCastE ctx src dst (mkApp (Lean.mkConst opNm) arg) eE

private def wrapAliasErr (recFn : HareTy → HareTy → Lean.Expr → MetaM Lean.Expr) (ctx : ElabCtx)
    (srcTy dstTy : HareTy) (eE : Lean.Expr) (errMsg : String) : MetaM Lean.Expr := do
  match dstTy with
  | .alias nm u =>
    let op := mkApp2 (Lean.mkConst ``CastOp.aliasWrap) (mkStrLit nm) (hareTyToExpr u)
    return mkCastE ctx u dstTy op (← recFn srcTy u eE)
  | .err u => return mkCast1 ctx u dstTy ``CastOp.errWrap (hareTyToExpr u) (← recFn srcTy u eE)
  | _ => pure ()
  match srcTy with
  | .alias nm u =>
    let op := mkApp2 (Lean.mkConst ``CastOp.aliasUnwrap) (mkStrLit nm) (hareTyToExpr u)
    recFn u dstTy (mkCastE ctx srcTy u op eE)
  | .err u => recFn u dstTy (mkCast1 ctx srcTy u ``CastOp.errUnwrap (hareTyToExpr u) eE)
  | _ => throwError errMsg

private partial def coerceExpr (ctx : ElabCtx) (srcTy dstTy : HareTy) (eE : Lean.Expr) :
    MetaM Lean.Expr := do
  if srcTy == dstTy then return eE
  if srcTy == .never then return mkAbsurdE ctx dstTy eE
  match srcTy, dstTy with
  | .int s, .int d =>
    if (s.isSigned == d.isSigned && s.width ≤ d.width) || (s == .size && d == .uintptr) then
      return mkCastE ctx srcTy dstTy
        (mkApp2 (Lean.mkConst ``CastOp.intCast) (intTyToExpr s) (intTyToExpr d)) eE
  | .null, .nullablePtr u =>
    return mkCast1 ctx srcTy dstTy ``CastOp.nullToNullable (hareTyToExpr u) eE
  | .ptr u, .nullablePtr u' =>
    if u == u' then return mkCast1 ctx srcTy dstTy ``CastOp.ptrToNullable (hareTyToExpr u) eE
  | _, .tagged dts =>
    if let some i := findMemberIdx srcTy dts then
      let op := mkApp3 (Lean.mkConst ``CastOp.taggedWiden) (hareTyToExpr srcTy)
        (hareTyListExpr dts) (← mkTyMember i dts)
      return mkCastE ctx srcTy dstTy op eE
    if let .tagged sts := srcTy then
      let arms ← sts.mapM fun st => withLocalDeclD `u (mkVTy ctx st) fun fv =>
        return (st, ← mkLambdaFVars #[fv] (← coerceExpr ctx st dstTy (mkVarE ctx st fv)))
      return mkMatchE ctx sts dstTy eE arms
    let mut hits : List (Nat × HareTy × Lean.Expr) := []
    for (dt, i) in dts.zipIdx do
      try hits := hits ++ [(i, dt, ← coerceExpr ctx srcTy dt eE)] catch _ => pure ()
    if let [(i, dt, ce)] := hits then
      let op := mkApp3 (Lean.mkConst ``CastOp.taggedWiden) (hareTyToExpr dt)
        (hareTyListExpr dts) (← mkTyMember i dts)
      return mkCastE ctx dt dstTy op ce
  | _, _ => pure ()
  wrapAliasErr (coerceExpr ctx) ctx srcTy dstTy eE
    s!"cannot coerce '{hareTyDesc srcTy}' to '{hareTyDesc dstTy}'"

private partial def explicitCastExpr (ctx : ElabCtx) (srcTy dstTy : HareTy) (eE : Lean.Expr) :
    MetaM Lean.Expr := do
  if srcTy == dstTy then return eE
  if srcTy == .never then return mkAbsurdE ctx dstTy eE
  match srcTy, dstTy with
  | .int s, .int d =>
    return mkCastE ctx srcTy dstTy
      (mkApp2 (Lean.mkConst ``CastOp.intCast) (intTyToExpr s) (intTyToExpr d)) eE
  | .rune, .int .u32 => return mkCastE ctx .rune .u32 (Lean.mkConst ``CastOp.runeToU32) eE
  | .rune, .int d =>
    return ← explicitCastExpr ctx .u32 (.int d)
      (mkCastE ctx .rune .u32 (Lean.mkConst ``CastOp.runeToU32) eE)
  | .int .u32, .rune => return mkCastE ctx .u32 .rune (Lean.mkConst ``CastOp.u32ToRune) eE
  | .int s, .rune =>
    return mkCastE ctx .u32 .rune (Lean.mkConst ``CastOp.u32ToRune)
      (← explicitCastExpr ctx (.int s) .u32 eE)
  | .ptr u, .int .uintptr =>
    return mkCast1 ctx srcTy .uintptr ``CastOp.ptrToUintptr (hareTyToExpr u) eE
  | .nullablePtr u, .int .uintptr =>
    return mkCast1 ctx srcTy .uintptr ``CastOp.nullablePtrToUintptr (hareTyToExpr u) eE
  | .null, .int .uintptr =>
    return mkLetE ctx .null .uintptr eE
      (Lean.Expr.lam `_ (mkVTy ctx .null) (mkConstE ctx .uintptr (mkBvLit 64 0)) .default)
  | .int .uintptr, .ptr u =>
    return mkCast1 ctx .uintptr dstTy ``CastOp.uintptrToPtr (hareTyToExpr u) eE
  | .int .uintptr, .nullablePtr u =>
    return mkCast1 ctx .uintptr dstTy ``CastOp.uintptrToNullablePtr (hareTyToExpr u) eE
  | .ptr u, .nullablePtr u' =>
    if u == u' then return mkCast1 ctx srcTy dstTy ``CastOp.ptrToNullable (hareTyToExpr u) eE
  | .null, .nullablePtr u =>
    return mkCast1 ctx srcTy dstTy ``CastOp.nullToNullable (hareTyToExpr u) eE
  | _, .tagged _ => try return ← coerceExpr ctx srcTy dstTy eE catch _ => pure ()
  | _, _ => pure ()
  wrapAliasErr (explicitCastExpr ctx) ctx srcTy dstTy eE
    s!"invalid cast from '{hareTyDesc srcTy}' to '{hareTyDesc dstTy}'"

private def unwrapAliasExpr (ctx : ElabCtx) : HareTy → Lean.Expr → HareTy × Lean.Expr
  | .alias nm u, eE =>
    unwrapAliasExpr ctx u <| mkCastE ctx (.alias nm u) u
      (mkApp2 (Lean.mkConst ``CastOp.aliasUnwrap) (mkStrLit nm) (hareTyToExpr u)) eE
  | t, eE => (t, eE)

private def buildErrInject (et retTy : HareTy) : MetaM Lean.Expr := do
  if et == retTy then return mkApp (Lean.mkConst ``ErrInject.refl) (hareTyToExpr et)
  match retTy with
  | .tagged rts =>
    match findMemberIdx et rts with
    | some i =>
      return mkApp3 (Lean.mkConst ``ErrInject.union) (hareTyToExpr et)
        (hareTyListExpr rts) (← mkTyMember i rts)
    | none => throwError "error '{hareTyDesc et}' cannot propagate into '{hareTyDesc retTy}'"
  | _ => throwError "error '{hareTyDesc et}' cannot propagate into '{hareTyDesc retTy}'"

private def buildErrPartition (retTy : HareTy) : List HareTy → MetaM (List HareTy × Lean.Expr)
  | [] => pure ([], mkApp (Lean.mkConst ``ErrPartition.nil) (hareTyToExpr retTy))
  | t :: ts => do
    let (okTs, restE) ← buildErrPartition retTy ts
    let b := #[hareTyToExpr t, hareTyListExpr ts, hareTyListExpr okTs, hareTyToExpr retTy]
    if t.isError then
      let inj ← buildErrInject t retTy
      pure (okTs, mkAppN (Lean.mkConst ``ErrPartition.err) (b ++ #[mkBoolRefl true, inj, restE]))
    else pure (t :: okTs, mkAppN (Lean.mkConst ``ErrPartition.ok) (b ++ #[mkBoolRefl false, restE]))

private def buildAssertPartition : List HareTy → MetaM (List HareTy × Lean.Expr)
  | [] => pure ([], Lean.mkConst ``AssertPartition.nil)
  | t :: ts => do
    let (okTs, restE) ← buildAssertPartition ts
    let b := #[hareTyToExpr t, hareTyListExpr ts, hareTyListExpr okTs]
    if t.isError then
      pure (okTs, mkAppN (Lean.mkConst ``AssertPartition.err) (b ++ #[mkBoolRefl true, restE]))
    else
      pure (t :: okTs, mkAppN (Lean.mkConst ``AssertPartition.ok) (b ++ #[mkBoolRefl false, restE]))

private def stateTupleTy : List (String × HareTy) → HareTy
  | [] => .void | [(_, t)] => t | vs => .tuple (vs.map Prod.snd)

private def packResTy (resTy : HareTy) (mutVars : List (String × HareTy)) : HareTy :=
  if mutVars.isEmpty then resTy else .tuple (resTy :: mutVars.map Prod.snd)

private def lookupStateItems (ctx : ElabCtx) (mutVars : List (String × HareTy)) :
    MetaM (List (HareTy × Lean.Expr)) :=
  mutVars.mapM fun (nm, t) =>
    match ctx.vars[nm]? with
    | some vb => pure (t, mkVarE ctx t vb.fvar)
    | none => throwError "internal: missing state var '{nm}'"

private def packStateExpr (ctx : ElabCtx) (mutVars : List (String × HareTy)) : MetaM Lean.Expr := do
  match ← lookupStateItems ctx mutVars with
  | [] => pure (mkVoidE ctx)
  | [(_, e)] => pure e
  | items => pure (mkTupleE ctx items)

private def packResAndState (ctx : ElabCtx) (resTy : HareTy) (resE : Lean.Expr)
    (mutVars : List (String × HareTy)) : MetaM Lean.Expr := do
  if mutVars.isEmpty then return resE
  pure (mkTupleE ctx ((resTy, resE) :: (← lookupStateItems ctx mutVars)))

private def packArmCont (resTy : HareTy) (mutVars : List (String × HareTy)) : ElabCont :=
  let pTy := packResTy resTy mutVars
  fun ty e ctxA => do
    let c ← coerceExpr ctxA ty resTy e
    pure (pTy, ← packResAndState ctxA resTy c mutVars)

private def unpackStateInto (ctx : ElabCtx) (mutVars : List (String × HareTy))
    (stFVar : Lean.Expr) (k : ElabCtx → MetaM (HareTy × Lean.Expr)) : MetaM (HareTy × Lean.Expr) :=
  match mutVars with
  | [] => k ctx
  | [(nm, t)] => k (ctx.setVar nm t stFVar false)
  | vs =>
    let ts := vs.map Prod.snd
    let rec go (idx : Nat) (cur : ElabCtx) : List (String × HareTy) → MetaM (HareTy × Lean.Expr)
      | [] => k cur
      | (nm, t) :: rest => do
        let prj ← mkProjTupleE cur ts idx t (mkVarE cur (.tuple ts) stFVar)
        withLetBind cur nm t prj fun fv => go (idx + 1) (cur.setVar nm t fv false) rest
    go 0 ctx vs

private def unpackResAndState (ctx : ElabCtx) (resTy : HareTy) (mutVars : List (String × HareTy))
    (packedE : Lean.Expr) (k : ElabCont) : MetaM (HareTy × Lean.Expr) := do
  if mutVars.isEmpty then k resTy packedE ctx
  else
    let allTs := resTy :: mutVars.map Prod.snd
    withLetBind ctx "_res_st" (.tuple allTs) packedE fun tupFv => do
      let resPrj ← mkProjTupleE ctx allTs 0 resTy (mkVarE ctx (.tuple allTs) tupFv)
      withLetBind ctx "_res" resTy resPrj fun resFv => do
        let rec go (idx : Nat) (cur : ElabCtx) :
            List (String × HareTy) → MetaM (HareTy × Lean.Expr)
          | [] => k resTy (mkVarE cur resTy resFv) cur
          | (nm, t) :: rest => do
            let prj ← mkProjTupleE cur allTs idx t (mkVarE cur (.tuple allTs) tupFv)
            withLetBind cur nm t prj fun fv => go (idx + 1) (cur.setVar nm t fv false) rest
        go 1 ctx mutVars

private def resolveLabel (ctx : ElabCtx) (kind : LabelKind) (lbl? : Option String) :
    MetaM LabelTarget := do
  match lbl? with
  | none =>
    let some t := ctx.labels.find? (·.kind == kind)
      | throwError s!"no enclosing {if kind == .loop then "loop" else "block"} in scope"
    pure t
  | some nm =>
    let some t := ctx.labels.find? (·.label? == some nm) | throwError "unknown label ':{nm}'"
    if t.kind != kind then throwError "label ':{nm}' has wrong target kind"
    pure t

/-! ## 4. Standalone Expression Form Elaborators (Decoupled from `mutual`) -/

private def asFlexInt? (ctx : ElabCtx) : SExpr → Option Int
  | .intLit v none => some v
  | .unop .neg e => (asFlexInt? ctx e).map (- ·)
  | .var nm =>
    if ctx.vars.contains nm then none
    else match ctx.allConsts[nm]? with | some (none, .flexInt v) => some v | _ => none
  | _ => none

private partial def buildBinOpCore (ctx : ElabCtx) (op : BinOpKind)
    (lt rt : HareTy) (lE rE : Lean.Expr) : MetaM (HareTy × Lean.Expr) := do
  let (lu, lE) := unwrapAliasExpr ctx lt lE
  let (ru, rE) := unwrapAliasExpr ctx rt rE
  match op with
  | .shl | .shr =>
    let (.int lit, .int rit) := (lu, ru) | throwError "shift requires integer operands"
    let opE := mkApp2 (Lean.mkConst (if op == .shl then ``BinOp.shl else ``BinOp.shr))
      (intTyToExpr lit) (intTyToExpr rit)
    return (.int lit, mkBinOpE ctx (.int lit) (.int rit) (.int lit) opE lE rE)
  | .logAnd | .logOr | .logXor =>
    if lu != .bool || ru != .bool then throwError "logical op requires bool operands"
    if op == .logAnd then return (.bool, mkApp2 (mkHead ctx ``Hare.Expr.and_) lE rE)
    if op == .logOr then return (.bool, mkApp2 (mkHead ctx ``Hare.Expr.or_) lE rE)
    return (.bool, mkBinOpE ctx .bool .bool .bool (Lean.mkConst ``BinOp.boolXor) lE rE)
  | _ => pure ()
  let mkPtrCmp (eqNm neNm : Name) (u u' : HareTy) := do
    if u != u' then throwError "pointer comparison requires matching element types"
    let nm ← match op with
      | .eq => pure eqNm | .ne => pure neNm | _ => throwError "pointers only support '=='/'!='"
    pure (.bool, mkBinOpE ctx lu ru .bool (mkApp (Lean.mkConst nm) (hareTyToExpr u)) lE rE)
  match lu, ru with
  | .int a, .int b =>
    let common ←
      if a == b then pure a
      else if a.isSigned == b.isSigned then pure (if a.width ≥ b.width then a else b)
      else if (a == .size && b == .uintptr) || (a == .uintptr && b == .size) then pure .uintptr
      else throwError "incompatible integer types '{a.tagName}' and '{b.tagName}'"
    let lC ← coerceExpr ctx (.int a) (.int common) lE
    let rC ← coerceExpr ctx (.int b) (.int common) rE
    let ct := HareTy.int common
    let mkA (nm : Name) :=
      pure (ct, mkBinOpE ctx ct ct ct (mkApp (Lean.mkConst nm) (intTyToExpr common)) lC rC)
    let mkC (c : HareCmp) := pure (.bool, mkBinOpE ctx ct ct .bool
      (mkApp2 (Lean.mkConst ``BinOp.intCmp) (mkHareCmpExpr c) (intTyToExpr common)) lC rC)
    match op with
    | .add => mkA ``BinOp.add | .sub => mkA ``BinOp.sub | .mul => mkA ``BinOp.mul
    | .div => mkA ``BinOp.div | .rem => mkA ``BinOp.rem
    | .bitAnd => mkA ``BinOp.bitAnd | .bitOr => mkA ``BinOp.bitOr | .bitXor => mkA ``BinOp.bitXor
    | .eq => mkC .eq | .ne => mkC .ne | .lt => mkC .lt | .le => mkC .le
    | .gt => mkC .gt | .ge => mkC .ge | _ => throwError "unreachable binop"
  | .bool, .bool =>
    let nm ← match op with
      | .eq => pure ``BinOp.boolEq | .ne => pure ``BinOp.boolNe
      | _ => throwError "invalid operator on bool"
    pure (.bool, mkBinOpE ctx .bool .bool .bool (Lean.mkConst nm) lE rE)
  | .rune, .rune =>
    let c ← match op with
      | .eq => pure HareCmp.eq | .ne => pure .ne | .lt => pure .lt
      | .le => pure .le | .gt => pure .gt | .ge => pure .ge
      | _ => throwError "invalid operator on rune"
    pure (.bool, mkBinOpE ctx .rune .rune .bool
      (mkApp (Lean.mkConst ``BinOp.runeCmp) (mkHareCmpExpr c)) lE rE)
  | .ptr u, .ptr u' => mkPtrCmp ``BinOp.ptrEq ``BinOp.ptrNe u u'
  | .nullablePtr u, .nullablePtr u' => mkPtrCmp ``BinOp.nullablePtrEq ``BinOp.nullablePtrNe u u'
  | .nullablePtr u, .null =>
    buildBinOpCore ctx op (.nullablePtr u) (.nullablePtr u) lE
      (← coerceExpr ctx .null (.nullablePtr u) rE)
  | .null, .nullablePtr u =>
    buildBinOpCore ctx op (.nullablePtr u) (.nullablePtr u)
      (← coerceExpr ctx .null (.nullablePtr u) lE) rE
  | _, _ => throwError "unsupported binary op on '{hareTyDesc lt}' and '{hareTyDesc rt}'"

private def elabBinOpK (elabK : ElabFn) (ctx : ElabCtx) (hint? : Option HareTy)
    (op : BinOpKind) (l r : SExpr) (k : ElabCont) : MetaM (HareTy × Lean.Expr) := do
  let finish (lt : HareTy) (lE : Lean.Expr) (rt : HareTy) (rE : Lean.Expr) (c : ElabCtx) := do
    let (resTy, e') ← buildBinOpCore c op lt rt lE rE
    k resTy e' c
  if op == .shl || op == .shr then
    return ← elabK ctx hint? l fun lt lE c1 => elabK c1 none r (finish lt lE)
  if op == .logAnd || op == .logOr || op == .logXor then
    return ← elabK ctx (some .bool) l fun lt lE c1 => elabK c1 (some .bool) r (finish lt lE)
  let opHint := if op.isCmp then none else hint?
  match asFlexInt? ctx l, asFlexInt? ctx r with
  | some lv, some _ =>
    let it := flexHintIntTy opHint
    let lE := mkConstE ctx (.int it) (mkBvLit it.width (← liftEx (checkFlexIntFit it lv)).toNat)
    elabK ctx (some (.int it)) r (finish (.int it) lE)
  | some lv, none =>
    elabK ctx opHint r fun rt rE c1 => do
      let .int it := dealiasTy rt | throwError "cannot combine int literal with '{hareTyDesc rt}'"
      let lE := mkConstE c1 (.int it) (mkBvLit it.width (← liftEx (checkFlexIntFit it lv)).toNat)
      finish (.int it) lE rt rE c1
  | none, some _ => elabK ctx opHint l fun lt lE c1 => elabK c1 (some lt) r (finish lt lE)
  | none, none => elabK ctx opHint l fun lt lE c1 => elabK c1 none r (finish lt lE)

private def elabStructLitK (elabK : ElabFn) (ctx : ElabCtx) (hint? : Option HareTy)
    (tyName? : Option String) (fields : List (String × SExpr)) (fillDef : Bool) (k : ElabCont) :
    MetaM (HareTy × Lean.Expr) := do
  let stTy ← match tyName? with
    | some nm =>
      match ctx.mod.types[nm]? with | some t => pure t | none => throwError "unknown struct '{nm}'"
    | none =>
      match hint? with | some t => pure t | none => throwError "anonymous struct needs type hint"
  match stTy with
  | .struct nm pk declFs =>
    let rec evalFields (cur : ElabCtx) (src : List (String × SExpr))
        (vals : Std.HashMap String (HareTy × Lean.Expr)) : MetaM (HareTy × Lean.Expr) := do
      match src with
      | [] =>
        let ordered ← declFs.mapM fun (fnm, ft) => do
          match vals[fnm]? with
          | some (_, fvE) => pure (fnm, ft, fvE)
          | none =>
            if fillDef then pure (fnm, ft, mkConstE cur ft (← defaultValExpr ft))
            else throwError "missing field '{fnm}' in struct literal '{nm}'"
        let mkE := mkApp4 (mkHead cur ``Hare.Expr.mkStruct) (mkStrLit nm) (toExpr pk)
          (structFieldsExpr declFs) (mkExprFieldsE cur ordered)
        k (.struct nm pk declFs) mkE cur
      | (fnm, fExpr) :: rest =>
        let some (_, ft) := declFs.find? (fun (n, _) => n == fnm)
          | throwError "struct '{nm}' has no field '{fnm}'"
        elabK cur (some ft) fExpr fun actualTy fE ctx1 => do
          let fC ← coerceExpr ctx1 actualTy ft fE
          withLetBind ctx1 ("_f_" ++ fnm) ft fC fun fv =>
            evalFields ctx1 rest (vals.insert fnm (ft, mkVarE ctx1 ft fv))
    evalFields ctx fields {}
  | _ => throwError "struct literal target '{hareTyDesc stTy}' is not a struct"

private def elabAssignK (elabK : ElabFn) (ctx : ElabCtx) (tgt : SAssignTarget)
    (op : AssignOpKind) (rhs : SExpr) (k : ElabCont) : MetaM (HareTy × Lean.Expr) := do
  match tgt with
  | .discard =>
    if op != .assign then throwError "compound assignment is not valid on '_'"
    elabK ctx none rhs fun rTy rE c1 =>
      withLetBind c1 "_disc" rTy rE fun _ => k .void (mkVoidE c1) c1
  | .var nm =>
    let some vb := ctx.vars[nm]? | throwError "unknown assignment target '{nm}'"
    if vb.isConst then throwError "cannot assign to const binding '{nm}'"
    let rhsK : ElabCont := fun rTy rE c1 => do
      withLetBind c1 nm vb.ty (← coerceExpr c1 rTy vb.ty rE) fun fv =>
        k .void (mkVoidE c1) (c1.setVar nm vb.ty fv false)
    match op.toBinOp? with
    | none => elabK ctx (some vb.ty) rhs rhsK
    | some bop => elabBinOpK elabK ctx (some vb.ty) bop (.var nm) rhs rhsK
  | .deref ptrExpr =>
    elabK ctx none ptrExpr fun pTy pE c1 => do
      let (.ptr et, pE') := unwrapAliasExpr c1 pTy pE
        | throwError "pointer store requires non-nullable ptr, got '{hareTyDesc pTy}'"
      match op.toBinOp? with
      | none => elabK c1 (some et) rhs fun rTy rE c2 => do
          k .void (mkApp3 (mkHead c2 ``Hare.Expr.store) (hareTyToExpr et)
            pE' (← coerceExpr c2 rTy et rE)) c2
      | some bop =>
        withLetBind c1 "_ptr" (.ptr et) pE' fun pFv => do
          let pRef := mkVarE c1 (.ptr et) pFv
          let curE := mkApp2 (mkHead c1 ``Hare.Expr.deref) (hareTyToExpr et) pRef
          elabK c1 (some et) rhs fun rTy rE c2 => do
            let (vTy, vE) ← buildBinOpCore c2 bop et rTy curE rE
            k .void (mkApp3 (mkHead c2 ``Hare.Expr.store) (hareTyToExpr et)
              pRef (← coerceExpr c2 vTy et vE)) c2
  | .index sExpr iExpr =>
    elabK ctx none sExpr fun sTy sE c1 => do
      let (.slice et, sE') := unwrapAliasExpr c1 sTy sE
        | throwError "indexed store requires slice, got '{hareTyDesc sTy}'"
      elabK c1 (some .size) iExpr fun iTy iE c2 => do
        let iC ← coerceExpr c2 iTy .size iE
        match op.toBinOp? with
        | none =>
          let (rTy, rE) ← elabK c2 (some et) rhs fun ty e _ => pure (ty, e)
          k .void (mkApp4 (mkHead c2 ``Hare.Expr.sliceStore) (hareTyToExpr et)
            sE' iC (← coerceExpr c2 rTy et rE)) c2
        | some bop =>
          withLetBind c2 "_sl" (.slice et) sE' fun sFv =>
          withLetBind c2 "_ix" .size iC fun iFv => do
            let (sRef, iRef) := (mkVarE c2 (.slice et) sFv, mkVarE c2 .size iFv)
            let curE := mkApp3 (mkHead c2 ``Hare.Expr.sliceIndex) (hareTyToExpr et) sRef iRef
            elabK c2 (some et) rhs fun rTy rE c3 => do
              let (vTy, vE) ← buildBinOpCore c3 bop et rTy curE rE
              k .void (mkApp4 (mkHead c3 ``Hare.Expr.sliceStore) (hareTyToExpr et)
                sRef iRef (← coerceExpr c3 vTy et vE)) c3
  | .field (.var nm) fname =>
    let some vb := ctx.vars[nm]? | throwError "unknown struct target '{nm}'"
    if vb.isConst then throwError "cannot assign to field of const '{nm}'"
    let .struct snm pk fs := vb.ty
      | throwError "field assign needs struct, got '{hareTyDesc vb.ty}'"
    let some idx := fs.findIdx? (fun (f, _) => f == fname)
      | throwError "struct '{snm}' has no field '{fname}'"
    let (_, ft) := fs[idx]!
    let valE := match op.toBinOp? with
      | none => rhs | some bop => .binop bop (.field (.var nm) fname) rhs
    elabK ctx (some ft) valE fun rTy rE c1 => do
      let rC ← coerceExpr c1 rTy ft rE
      let baseRef := mkVarE c1 vb.ty vb.fvar
      let newFs ← fs.zipIdx.mapM fun ((fnm, fty), j) =>
        if j == idx then pure (fnm, fty, rC)
        else return (fnm, fty, ← mkProjStructE c1 snm pk fs j fnm fty baseRef)
      let mkE := mkApp4 (mkHead c1 ``Hare.Expr.mkStruct) (mkStrLit snm) (toExpr pk)
        (structFieldsExpr fs) (mkExprFieldsE c1 newFs)
      withLetBind c1 nm vb.ty mkE fun fv => k .void (mkVoidE c1) (c1.setVar nm vb.ty fv false)
  | _ => throwError "unsupported nested assignment target"

private def elabIfK (elabK : ElabFn) (ctx : ElabCtx) (hint? : Option HareTy) (cond thn : SExpr)
    (els? : Option SExpr) (k : ElabCont) : MetaM (HareTy × Lean.Expr) := do
  let els := els?.getD .voidLit
  elabK ctx (some .bool) cond fun cTy cE ctx1 => do
    let cC ← coerceExpr ctx1 cTy .bool cE
    let mutNames := addUniqAll (collectAssignedExpr [] thn) (collectAssignedExpr [] els)
    let mutVars := ctx1.liveMutVars mutNames
    let (tTy, _) ← elabK ctx1 hint? thn fun ty e _ => pure (ty, e)
    let elsHint := hint?.orElse fun () => if tTy == .never then none else some tTy
    let (eTy, _) ← elabK ctx1 elsHint els fun ty e _ => pure (ty, e)
    let resTy ← match hint? with | some h => pure h | none => liftEx (reduceTypes [tTy, eTy])
    let (_, tPack) ← elabK ctx1 (some resTy) thn (packArmCont resTy mutVars)
    let (_, ePack) ← elabK ctx1 (some resTy) els (packArmCont resTy mutVars)
    unpackResAndState ctx1 resTy mutVars (mkIfE ctx1 (packResTy resTy mutVars) cC tPack ePack) k

private def elabSwitchK (elabK : ElabFn) (elabBlkK : ElabBlkFn) (ctx : ElabCtx)
    (hint? : Option HareTy) (lbl? : Option String) (scrut : SExpr) (cases : List SSwitchCase)
    (k : ElabCont) : MetaM (HareTy × Lean.Expr) := do
  elabK ctx none scrut fun sTy sE ctx1 => do
    let (su, sE') := unwrapAliasExpr ctx1 sTy sE
    match su with
    | .int _ | .bool | .rune => pure ()
    | _ => throwError "switch scrutinee must be int/bool/rune, got '{hareTyDesc sTy}'"
    let mutNames := cases.foldl (fun acc (.mk _ b) => addUniqAll acc (collectAssignedStmts [] b)) []
    let mutVars := ctx1.liveMutVars mutNames
    let armTys ← cases.mapM fun (.mk _ b) =>
      return (← elabBlkK ctx1 hint? lbl? b fun ty e _ => pure (ty, e)).1
    let resTy ← match hint? with | some h => pure h | none => liftEx (reduceTypes armTys)
    let pTy := packResTy resTy mutVars
    let mut defBody? : Option (List SStmt) := none
    let mut flatPats : List (Lean.Expr × List SStmt) := []
    for (.mk pats body) in cases do
      if pats.isEmpty then
        if defBody?.isSome then throwError "duplicate default case in switch"
        defBody? := some body
      else
        for pExpr in pats do
          let cv ← liftEx (evalConstExpr ctx1.mod.types ctx1.allConsts pExpr)
          flatPats := flatPats ++ [(← constValToValExpr su cv, body)]
    let elabArm (b : List SStmt) : MetaM Lean.Expr :=
      return (← elabBlkK ctx1 (some resTy) lbl? b (packArmCont resTy mutVars)).2
    let defE ← match defBody? with
      | some b => elabArm b
      | none =>
        if su == .bool && flatPats.length == 2 then pure (mkAbortE ctx1 pTy .assertFail)
        else throwError "switch expression requires a default 'case =>' arm"
    let mut swCasesE := mkApp3 (mkHead ctx1 ``SwitchCases.default)
      (hareTyToExpr su) (hareTyToExpr pTy) defE
    for (patE, body) in flatPats.reverse do
      swCasesE := mkApp5 (mkHead ctx1 ``SwitchCases.case)
        (hareTyToExpr su) (hareTyToExpr pTy) patE (← elabArm body) swCasesE
    let swE := mkApp4 (mkHead ctx1 ``Hare.Expr.switch_)
      (hareTyToExpr su) (hareTyToExpr pTy) sE' swCasesE
    unpackResAndState ctx1 resTy mutVars swE k

private def elabMatchK (elabK : ElabFn) (elabBlkK : ElabBlkFn) (ctx : ElabCtx)
    (hint? : Option HareTy) (lbl? : Option String) (scrut : SExpr) (cases : List SMatchCase)
    (k : ElabCont) : MetaM (HareTy × Lean.Expr) := do
  elabK ctx none scrut fun sTy sE ctx1 => do
    let (su, sE') := unwrapAliasExpr ctx1 sTy sE
    let mutNames := cases.foldl (fun acc (.mk pat b) =>
      let bnd := match pat with | .typed (some nm) _ => [nm] | _ => []
      addUniqAll acc (collectAssignedStmts bnd b)) []
    let mutVars := ctx1.liveMutVars mutNames
    match su with
    | .nullablePtr u =>
      let mut nullArm? : Option (List SStmt) := none
      let mut ptrArm? : Option (Option String × List SStmt) := none
      let mut defArm? : Option (List SStmt) := none
      for (.mk pat body) in cases do
        match pat with
        | .default => defArm? := some body
        | .typed nm? st =>
          let pt ← liftEx (resolveType ctx1.mod.types st)
          if pt == .null then nullArm? := some body
          else if pt == .ptr u then ptrArm? := some (nm?, body)
          else throwError "match arm '{hareTyDesc pt}' incompatible with '{hareTyDesc su}'"
      let some onNull := nullArm?.orElse (fun () => defArm?)
        | throwError "match on nullable pointer missing 'case null'"
      let (ptrBind?, onPtr) ← match ptrArm? with
        | some x => pure x
        | none => match defArm? with
          | some b => pure (none, b)
          | none => throwError "match on nullable pointer missing non-null pointer arm"
      let runPtr (h? : Option HareTy) (cont : ElabCont) :=
        withLocalDeclD (Name.mkSimple (ptrBind?.getD "_p")) (mkVTy ctx1 (.ptr u)) fun pFv => do
          let cP := ptrBind?.map (ctx1.setVar · (.ptr u) pFv false) |>.getD ctx1
          let (t, e) ← elabBlkK cP h? lbl? onPtr cont
          pure (t, ← mkLambdaFVars #[pFv] e)
      let (t1, _) ← elabBlkK ctx1 hint? lbl? onNull fun ty e _ => pure (ty, e)
      let (t2, _) ← runPtr hint? fun ty e _ => pure (ty, e)
      let resTy ← match hint? with | some h => pure h | none => liftEx (reduceTypes [t1, t2])
      let pTy := packResTy resTy mutVars
      let (_, nullE) ← elabBlkK ctx1 (some resTy) lbl? onNull (packArmCont resTy mutVars)
      let (_, ptrLam) ← runPtr (some resTy) (packArmCont resTy mutVars)
      let mE := mkApp5 (mkHead ctx1 ``Hare.Expr.matchNull)
        (hareTyToExpr u) (hareTyToExpr pTy) sE' nullE ptrLam
      unpackResAndState ctx1 resTy mutVars mE k
    | .tagged ts =>
      let resCases ← cases.mapM fun (.mk pat body) =>
        match pat with
        | .default => pure (none, body)
        | .typed nm? st => return (some (nm?, ← liftEx (resolveType ctx1.mod.types st)), body)
      let defBody? := resCases.findSome? fun (p?, b) => if p?.isNone then some b else none
      let findArm (mt : HareTy) : MetaM (Option String × HareTy × List SStmt) := do
        let mut hit? : Option (Option String × HareTy × List SStmt) := none
        for (p?, body) in resCases do
          if let some (nm?, pt) := p? then
            let subHit := match pt with | .tagged pts => pts.any (· == mt) | _ => false
            if pt == mt || subHit then
              if hit?.isSome then throwError "duplicate match arm for '{hareTyDesc mt}'"
              hit? := some (nm?, pt, body)
        match hit? with
        | some h => pure h
        | none => match defBody? with
          | some b => pure (none, mt, b)
          | none => throwError "non-exhaustive match: missing case for '{hareTyDesc mt}'"
      let armSpecs ← ts.mapM findArm
      let inferTys ← (ts.zip armSpecs).mapM fun (mt, (nm?, pt, body)) =>
        withLocalDeclD (Name.mkSimple (nm?.getD "_m")) (mkVTy ctx1 mt) fun fv => do
          let cA := nm?.map (ctx1.setVar · (if pt == mt then mt else pt) fv false) |>.getD ctx1
          return (← elabBlkK cA hint? lbl? body fun ty e _ => pure (ty, e)).1
      let resTy ← match hint? with | some h => pure h | none => liftEx (reduceTypes inferTys)
      let pTy := packResTy resTy mutVars
      let armLams ← (ts.zip armSpecs).mapM fun (mt, (nm?, pt, body)) =>
        withLocalDeclD (Name.mkSimple (nm?.getD "_m")) (mkVTy ctx1 mt) fun fv => do
          let pack := packArmCont resTy mutVars
          let (_, armE) ← match nm? with
            | some nm =>
              if pt == mt then elabBlkK (ctx1.setVar nm mt fv false) (some resTy) lbl? body pack
              else
                withLetBind ctx1 nm pt (← coerceExpr ctx1 mt pt (mkVarE ctx1 mt fv)) fun wFv =>
                  elabBlkK (ctx1.setVar nm pt wFv false) (some resTy) lbl? body pack
            | none => elabBlkK ctx1 (some resTy) lbl? body pack
          pure (mt, ← mkLambdaFVars #[fv] armE)
      unpackResAndState ctx1 resTy mutVars (mkMatchE ctx1 ts pTy sE' armLams) k
    | _ => throwError "match requires tagged union or nullable ptr, got '{hareTyDesc sTy}'"

private def mkForBodyBlock (elabK : ElabFn) (ctx : ElabCtx) (lbl? : Option String)
    (resTy stTy : HareTy) (outerMuts loopMuts : List (String × HareTy)) (lBrkFv : Lean.Expr)
    (body : SExpr) : MetaM Lean.Expr := do
  let runBody (ctxB : ElabCtx) : MetaM Lean.Expr := do
    let (_, bE) ← elabK ctxB none body fun bTy bE ctxAB => do
      if containsErrorTy bTy then throwError "unhandled error '{hareTyDesc bTy}' in for body"
      let stOut ← packStateExpr ctxAB loopMuts
      if bTy == .never then pure (stTy, mkAbsurdE ctxAB stTy bE)
      else withLetBind ctxAB "_lb" bTy bE fun _ => pure (stTy, stOut)
    pure bE
  if !hasTargetContExpr lbl? false body then
    let lTgt : LabelTarget :=
      { kind := .loop, label? := lbl?, resTy, mutVars := outerMuts, brkFVar := lBrkFv }
    runBody { ctx with labels := lTgt :: ctx.labels }
  else
    let lam ← withLocalDeclD `_cBlk (mkLTy ctx stTy) fun cBlkFv => do
      let lTgt : LabelTarget :=
        { kind := .loop, label? := lbl?, resTy, mutVars := outerMuts
        , brkFVar := lBrkFv, cont? := some (loopMuts, cBlkFv) }
      mkLambdaFVars #[cBlkFv] (← runBody { ctx with labels := lTgt :: ctx.labels })
    pure (mkBlockE ctx stTy lam)

private def mkForElseJump (elabK : ElabFn) (ctx : ElabCtx) (resTy stTy : HareTy)
    (outerMuts : List (String × HareTy)) (lBrkFv : Lean.Expr) (els : SExpr) : MetaM Lean.Expr := do
  let brkPackTy := packResTy resTy outerMuts
  let (_, eJ) ← elabK ctx (some resTy) els fun eTy eE ctxEls => do
    let packed ← packResAndState ctxEls resTy (← coerceExpr ctxEls eTy resTy eE) outerMuts
    pure (stTy, mkJumpE ctxEls brkPackTy stTy lBrkFv packed)
  pure eJ

private def mkLoopWrap (ctx : ElabCtx) (resTy : HareTy)
    (outerMuts loopMuts : List (String × HareTy))
    (mkBody : Lean.Expr → ElabCtx → MetaM (HareTy × Lean.Expr)) (k : ElabCont) :
    MetaM (HareTy × Lean.Expr) := do
  let stTy := stateTupleTy loopMuts
  let brkPackTy := packResTy resTy outerMuts
  let loopLam ←
    withLocalDeclD `_lCont (mkLTy ctx stTy) fun lContFv =>
    withLocalDeclD `_lBrk (mkLTy ctx brkPackTy) fun lBrkFv =>
    withLocalDeclD `_st (mkVTy ctx stTy) fun stFv => do
      let (_, bE) ← unpackStateInto ctx loopMuts stFv (mkBody lBrkFv)
      mkLambdaFVars #[lContFv, lBrkFv, stFv] bE
  let loopE := mkLoopE ctx stTy brkPackTy (← packStateExpr ctx loopMuts) loopLam
  unpackResAndState ctx resTy outerMuts loopE k

private def inferForResTy (elabK : ElabFn) (ctx : ElabCtx) (hint? : Option HareTy)
    (lbl? : Option String) (body : SExpr) (els? : Option SExpr) : MetaM HareTy := do
  match hint? with
  | some h => pure h
  | none =>
    let mut candTys : List HareTy := []
    if let some e := els? then
      try candTys := candTys ++ [(← elabK ctx none e fun ty ex _ => pure (ty, ex)).1]
      catch _ => pure ()
    else candTys := [.void]
    for bv? in collectBreakValExprs lbl? false body do
      match bv? with
      | none => candTys := candTys ++ [.void]
      | some ve =>
        try candTys := candTys ++ [(← elabK ctx none ve fun ty ex _ => pure (ty, ex)).1]
        catch _ => pure ()
    if candTys.isEmpty then pure .void else liftEx (reduceTypes candTys)

private def elabForLoop (elabK : ElabFn) (elabBindsK : ElabBindsFn) (ctx : ElabCtx)
    (hint? : Option HareTy) (lbl? : Option String) (pred : SForPred) (initBs : List SBinding)
    (condE : SExpr) (step? : Option SExpr) (body : SExpr) (els? : Option SExpr) (k : ElabCont) :
    MetaM (HareTy × Lean.Expr) := do
  let els := els?.getD .voidLit
  let (predMuts, predBound) := collectAssignedForPred [] pred
  let outerMutNames := addUniqAll predMuts
    (addUniqAll (collectAssignedExpr predBound body) (collectAssignedExpr predBound els))
  let outerMuts := ctx.liveMutVars outerMutNames
  let resTy ← inferForResTy elabK ctx hint? lbl? body els?
  elabBindsK ctx initBs fun ctxInit => do
    let initNames := initBs.foldl (fun acc (.mk _ pat _ _) => acc ++ patBoundNames pat) []
    let loopMuts := ctxInit.liveMutVars (addUniqAll initNames outerMutNames)
    let stTy := stateTupleTy loopMuts
    mkLoopWrap ctxInit resTy outerMuts loopMuts (fun lBrkFv ctxIter =>
      elabK ctxIter (some .bool) condE fun cTy cE ctxC => do
        let cC ← coerceExpr ctxC cTy .bool cE
        let blkE ← mkForBodyBlock elabK ctxC lbl? resTy stTy outerMuts loopMuts lBrkFv body
        let (_, thnE) ← withLetBind ctxC "_stB" stTy blkE fun stBFv =>
          unpackStateInto ctxC loopMuts stBFv fun ctxAB =>
            match step? with
            | none => return (stTy, ← packStateExpr ctxAB loopMuts)
            | some sExpr =>
              elabK ctxAB none sExpr fun sTy sE ctxAS => do
                if containsErrorTy sTy then throwError "for afterthought cannot have error"
                let nxt ← packStateExpr ctxAS loopMuts
                withLetBind ctxAS "_step" sTy sE fun _ => pure (stTy, nxt)
        let elsE ← mkForElseJump elabK ctxC resTy stTy outerMuts lBrkFv els
        pure (stTy, mkIfE ctxC stTy cC thnE elsE)) k

private def elabForSlice (elabK : ElabFn) (elabBindsK : ElabBindsFn) (ctx : ElabCtx)
    (hint? : Option HareTy) (lbl? : Option String) (isConst : Bool) (pat : BindingPat)
    (ty? : Option SType) (sliceExpr body : SExpr) (els? : Option SExpr) (k : ElabCont) :
    MetaM (HareTy × Lean.Expr) := do
  elabK ctx none sliceExpr fun sTy sE ctx1 => do
    let (.slice et, sE') := unwrapAliasExpr ctx1 sTy sE
      | throwError "'for (let x .. s)' needs slice, got '{hareTyDesc sTy}'"
    withLetBind ctx1 "_fsl" (.slice et) sE' fun slFv => do
      let ctxSl := ctx1.setVar "_fsl" (.slice et) slFv true
      let elemB := SBinding.mk isConst pat ty? (.index (.var "_fsl") (.var "_fidx"))
      let initBs := [SBinding.mk false (.var "_fidx") (some (.int .size)) (.intLit 0 (some .size))]
      let condE := SExpr.binop .lt (.var "_fidx") (.lenExpr (.var "_fsl"))
      let stepE := SExpr.assign (.var "_fidx") .addEq (.intLit 1 (some .size))
      let fullP := SForPred.full initBs condE stepE
      elabForLoop elabK elabBindsK ctxSl hint? lbl? fullP initBs condE (some stepE)
        (.block none [.binding [elemB], .expr body]) els? k

private def elabForIter (elabK : ElabFn) (ctx : ElabCtx) (hint? : Option HareTy)
    (lbl? : Option String) (pred : SForPred) (isConst : Bool) (pat : BindingPat)
    (ty? : Option SType) (iterExpr body : SExpr) (els? : Option SExpr) (k : ElabCont) :
    MetaM (HareTy × Lean.Expr) := do
  let els := els?.getD .voidLit
  let (predMuts, predBound) := collectAssignedForPred [] pred
  let outerMutNames := addUniqAll predMuts
    (addUniqAll (collectAssignedExpr predBound body) (collectAssignedExpr predBound els))
  let outerMuts := ctx.liveMutVars outerMutNames
  let resTy ← inferForResTy elabK ctx hint? lbl? body els?
  let stTy := stateTupleTy outerMuts
  mkLoopWrap ctx resTy outerMuts outerMuts (fun lBrkFv ctxIter =>
    elabK ctxIter none iterExpr fun itTy itE ctxAI => do
      let (itu, itE') := unwrapAliasExpr ctxAI itTy itE
      let .tagged ms := itu | throwError "'for (let x => iter)' needs tagged union"
      if !ms.any (fun m => dealiasTy m == .done) then
        throwError "'for (let x => iter)' requires 'done' variant"
      let okMs := ms.filter (fun m => dealiasTy m != .done)
      let bindTy ← match ty? with
        | some st => liftEx (resolveType ctxAI.mod.types st)
        | none => pure (HareTy.unwrapTy okMs)
      let arms ← ms.mapM fun mt =>
        withLocalDeclD `_itArm (mkVTy ctxAI mt) fun armFv => do
          let armE ←
            if dealiasTy mt == .done then
              mkForElseJump elabK ctxAI resTy stTy outerMuts lBrkFv els
            else
              let valC ← coerceExpr ctxAI mt bindTy (mkVarE ctxAI mt armFv)
              let (_, e) ← withLetBind ctxAI "_itVal" bindTy valC fun valFv => do
                let ctxEl := match pat with
                  | .var nm => ctxAI.setVar nm bindTy valFv isConst | _ => ctxAI
                return (stTy, ← mkForBodyBlock elabK ctxEl lbl? resTy stTy
                  outerMuts outerMuts lBrkFv body)
              pure e
          pure (mt, ← mkLambdaFVars #[armFv] armE)
      pure (stTy, mkMatchE ctxAI ms stTy itE' arms)) k

private def elabForK (elabK : ElabFn) (elabBindsK : ElabBindsFn) (ctx : ElabCtx)
    (hint? : Option HareTy) (lbl? : Option String) (pred : SForPred) (body : SExpr)
    (els? : Option SExpr) (k : ElabCont) : MetaM (HareTy × Lean.Expr) :=
  match pred with
  | .cond c => elabForLoop elabK elabBindsK ctx hint? lbl? pred [] c none body els? k
  | .condStep c s => elabForLoop elabK elabBindsK ctx hint? lbl? pred [] c (some s) body els? k
  | .initCond bs c => elabForLoop elabK elabBindsK ctx hint? lbl? pred bs c none body els? k
  | .full bs c s => elabForLoop elabK elabBindsK ctx hint? lbl? pred bs c (some s) body els? k
  | .eachVal isConst pat ty? sliceExpr =>
    elabForSlice elabK elabBindsK ctx hint? lbl? isConst pat ty? sliceExpr body els? k
  | .eachIter isConst pat ty? iterExpr =>
    elabForIter elabK ctx hint? lbl? pred isConst pat ty? iterExpr body els? k

private def elabUnOpK (elabK : ElabFn) (ctx : ElabCtx) (hint? : Option HareTy)
    (op : UnOpKind) (sub : SExpr) (k : ElabCont) : MetaM (HareTy × Lean.Expr) := do
  if op == .neg then
    if let some v := asFlexInt? ctx (.unop .neg sub) then
      let it := flexHintIntTy hint?
      let bv ← liftEx (checkFlexIntFit it v)
      return ← k (.int it) (mkConstE ctx (.int it) (mkBvLit it.width bv.toNat)) ctx
  let subH := match op with
    | .boolNot => some .bool | .deref => hint?.map HareTy.ptr | _ => hint?
  elabK ctx subH sub fun sTy sE ctx1 => do
    let (su, sE') := unwrapAliasExpr ctx1 sTy sE
    match op, su with
    | .neg, .int it =>
      k (.int it) (mkUnOpE ctx1 (.int it) (.int it)
        (mkApp (Lean.mkConst ``UnOp.intNeg) (intTyToExpr it)) sE') ctx1
    | .bitNot, .int it =>
      k (.int it) (mkUnOpE ctx1 (.int it) (.int it)
        (mkApp (Lean.mkConst ``UnOp.bitNot) (intTyToExpr it)) sE') ctx1
    | .boolNot, .bool =>
      k .bool (mkUnOpE ctx1 .bool .bool (Lean.mkConst ``UnOp.boolNot) sE') ctx1
    | .deref, .ptr et =>
      k et (mkApp2 (mkHead ctx1 ``Hare.Expr.deref) (hareTyToExpr et) sE') ctx1
    | _, _ => throwError "invalid unary op on '{hareTyDesc sTy}'"

private def elabAssertOrIsTyK (elabK : ElabFn) (ctx : ElabCtx) (isTest : Bool)
    (sub : SExpr) (st : SType) (k : ElabCont) : MetaM (HareTy × Lean.Expr) := do
  let dstTy ← liftEx (resolveType ctx.mod.types st)
  elabK ctx none sub fun sTy sE c1 => do
    let (su, sE') := unwrapAliasExpr c1 sTy sE
    match su, dstTy, isTest with
    | .nullablePtr u, .ptr u', false =>
      if u != u' then throwError "type assertion mismatch"
      k (.ptr u) (mkCast1 c1 su (.ptr u) ``CastOp.nullableToPtr (hareTyToExpr u) sE') c1
    | .nullablePtr u, .null, false =>
      let isN := mkApp2 (mkHead c1 ``Hare.Expr.isNull) (hareTyToExpr u) sE'
      k .null (mkIfE c1 .null isN (mkConstE c1 .null unitExpr)
        (mkAbortE c1 .null .nullCastFail)) c1
    | .tagged ts, _, false =>
      let some i := findMemberIdx dstTy ts | throwError "not a member of tagged union"
      let opE := mkApp3 (Lean.mkConst ``CastOp.taggedNarrow)
        (hareTyToExpr dstTy) (hareTyListExpr ts) (← mkTyMember i ts)
      k dstTy (mkCastE c1 su dstTy opE sE') c1
    | .nullablePtr u, .null, true =>
      k .bool (mkApp2 (mkHead c1 ``Hare.Expr.isNull) (hareTyToExpr u) sE') c1
    | .nullablePtr u, .ptr u', true =>
      if u != u' then throwError "type test mismatch"
      let isN := mkApp2 (mkHead c1 ``Hare.Expr.isNull) (hareTyToExpr u) sE'
      k .bool (mkUnOpE c1 .bool .bool (Lean.mkConst ``UnOp.boolNot) isN) c1
    | .tagged ts, _, true =>
      let some i := findMemberIdx dstTy ts | throwError "not a member of tagged union"
      k .bool (mkApp4 (mkHead c1 ``Hare.Expr.isType) (hareTyToExpr dstTy)
        (hareTyListExpr ts) (← mkTyMember i ts) sE') c1
    | _, _, _ => throwError "'as'/'is' requires tagged union or nullable pointer"

private def elabTryK (elabK : ElabFn) (ctx : ElabCtx) (isProp : Bool) (sub : SExpr)
    (k : ElabCont) : MetaM (HareTy × Lean.Expr) := do
  if isProp && ctx.inDefer then throwError "'?' is forbidden inside 'defer'"
  elabK ctx none sub fun sTy sE ctx1 => do
    let (.tagged ts, sE') := unwrapAliasExpr ctx1 sTy sE | throwError "'?'/'!' needs tagged union"
    if !ts.any HareTy.isError then throwError "'?'/'!' requires at least one error variant"
    let (okTs, partE) ←
      if isProp then buildErrPartition ctx1.retTy ts else buildAssertPartition ts
    let nm := if isProp then ``Hare.Expr.tryProp else ``Hare.Expr.tryAssert
    k (HareTy.unwrapTy okTs)
      (mkApp4 (mkHead ctx1 nm) (hareTyListExpr ts) (hareTyListExpr okTs) partE sE') ctx1

private def elabSubsliceK (elabK : ElabFn) (ctx : ElabCtx) (sExpr : SExpr)
    (lo? hi? : Option SExpr) (k : ElabCont) : MetaM (HareTy × Lean.Expr) :=
  elabK ctx none sExpr fun sTy sE ctx1 => do
    let (.slice et, sE') := unwrapAliasExpr ctx1 sTy sE | throwError "subslicing requires slice"
    withLetBind ctx1 "_sl" (.slice et) sE' fun sFv => do
      let sRef := mkVarE ctx1 (.slice et) sFv
      elabK ctx1 (some .size) (lo?.getD (.intLit 0 (some .size))) fun loTy loE ctx2 => do
        let loC ← coerceExpr ctx2 loTy .size loE
        let finish (ctx3 : ElabCtx) (hiC : Lean.Expr) :=
          k (.slice et) (mkApp4 (mkHead ctx3 ``Hare.Expr.subslice)
            (hareTyToExpr et) sRef loC hiC) ctx3
        match hi? with
        | some h => elabK ctx2 (some .size) h fun hiTy hiE ctx3 => do
            finish ctx3 (← coerceExpr ctx3 hiTy .size hiE)
        | none => finish ctx2 (mkApp2 (mkHead ctx2 ``Hare.Expr.sliceLen) (hareTyToExpr et) sRef)

/-! ## 5. Core Mutual CPS Elaborator (`elabExprK`, `elabBlockK`, `elabSeqStmtsK`) -/

mutual
  private partial def elabExprTerm (ctx : ElabCtx) (hint? : Option HareTy) (e : SExpr) :
      MetaM (HareTy × Lean.Expr) :=
    elabExprK ctx hint? e fun ty eE _ => pure (ty, eE)

  private partial def elabExprK (ctx : ElabCtx) (hint? : Option HareTy) (e : SExpr)
      (k : ElabCont) : MetaM (HareTy × Lean.Expr) := do
    match e with
    | .var nm =>
      if let some vb := ctx.vars[nm]? then return ← k vb.ty (mkVarE ctx vb.ty vb.fvar) ctx
      if let some (ty?, cv) := ctx.allConsts[nm]? then
        let t := match ty?, cv with
          | some t, _ => t | none, .flexInt _ => .int (flexHintIntTy hint?)
          | none, .typedInt it _ => .int it | none, .bool _ => .bool
          | none, .rune _ => .rune | none, .unit => .void
        return ← k t (mkConstE ctx t (← constValToValExpr t cv)) ctx
      if let some t := ctx.mod.types[nm]? then
        if stripErrAlias t == .void then return ← k t (mkConstE ctx t unitExpr) ctx
      throwError "unknown Hare identifier '{nm}'"
    | .intLit v none =>
      let it := flexHintIntTy hint?
      let bv ← liftEx (checkFlexIntFit it v)
      k (.int it) (mkConstE ctx (.int it) (mkBvLit it.width bv.toNat)) ctx
    | .intLit v (some it) =>
      k (.int it) (mkConstE ctx (.int it) (mkBvLit it.width (truncIntBits it v).toNat)) ctx
    | .boolLit b =>
      k .bool (mkConstE ctx .bool (Lean.mkConst (if b then ``Bool.true else ``Bool.false))) ctx
    | .runeLit c =>
      match hint? with
      | some (.int it) =>
        let bv ← liftEx (checkFlexIntFit it (Int.ofNat c.toNat))
        k (.int it) (mkConstE ctx (.int it) (mkBvLit it.width bv.toNat)) ctx
      | _ => k .rune (mkConstE ctx .rune (mkBvLit 32 c.toNat)) ctx
    | .voidLit => k .void (mkVoidE ctx) ctx
    | .doneLit => k .done (mkConstE ctx .done unitExpr) ctx
    | .nullLit => k .null (mkConstE ctx .null unitExpr) ctx
    | .nomemLit => k nomemTy (mkConstE ctx nomemTy unitExpr) ctx
    | .sizeExpr st | .alignExpr st =>
      let t ← liftEx (resolveType ctx.mod.types st)
      let n := match e with | .sizeExpr _ => t.byteSize | _ => t.align
      k .size (mkConstE ctx .size (mkBvLit 64 n)) ctx
    | .abortExpr => let rt := hint?.getD .never; k rt (mkAbortE ctx rt .abortCall) ctx
    | .assertExpr cond =>
      elabExprK ctx (some .bool) cond fun cTy cE ctx1 => do
        k .void (mkApp (mkHead ctx1 ``Hare.Expr.assert_) (← coerceExpr ctx1 cTy .bool cE)) ctx1
    | .lenExpr se =>
      elabExprK ctx none se fun sTy sE ctx1 => do
        let (.slice et, sE') := unwrapAliasExpr ctx1 sTy sE
          | throwError "'len(...)' expects a slice, got '{hareTyDesc sTy}'"
        k .size (mkApp2 (mkHead ctx1 ``Hare.Expr.sliceLen) (hareTyToExpr et) sE') ctx1
    | .unop op sub => elabUnOpK elabExprK ctx hint? op sub k
    | .binop op l r => elabBinOpK elabExprK ctx hint? op l r k
    | .cast sub st =>
      let dstTy ← liftEx (resolveType ctx.mod.types st)
      if let some v := asFlexInt? ctx sub then
        match dealiasTy dstTy with
        | .int it =>
          let e0 := mkConstE ctx (.int it) (mkBvLit it.width (truncIntBits it v).toNat)
          return ← k dstTy (← explicitCastExpr ctx (.int it) dstTy e0) ctx
        | .rune =>
          let e0 := mkConstE ctx .rune (mkBvLit 32 (v.toNat % 2^32))
          return ← k dstTy (← explicitCastExpr ctx .rune dstTy e0) ctx
        | _ => pure ()
      elabExprK ctx (some dstTy) sub fun sTy sE ctx1 => do
        k dstTy (← explicitCastExpr ctx1 sTy dstTy sE) ctx1
    | .assertTy sub st => elabAssertOrIsTyK elabExprK ctx false sub st k
    | .isTy sub st => elabAssertOrIsTyK elabExprK ctx true sub st k
    | .tryProp sub => elabTryK elabExprK ctx true sub k
    | .tryAssert sub => elabTryK elabExprK ctx false sub k
    | .tupleLit elems =>
      let hs := match hint? with
        | some (.tuple hts) =>
          if hts.length == elems.length then hts.map some else elems.map fun _ => none
        | _ => elems.map fun _ => none
      elabExprListK ctx (elems.zip hs) [] fun items ctx1 =>
        k (.tuple (items.map Prod.fst)) (mkTupleE ctx1 items) ctx1
    | .structLit tn? fs fd => elabStructLitK elabExprK ctx hint? tn? fs fd k
    | .field sub fname =>
      elabExprK ctx none sub fun sTy sE ctx1 => do
        let (su, sE') := unwrapAliasExpr ctx1 sTy sE
        let (nm, pk, fs, stE) ← match su with
          | .ptr (.struct nm pk fs) =>
            pure (nm, pk, fs,
              mkApp2 (mkHead ctx1 ``Hare.Expr.deref) (hareTyToExpr (.struct nm pk fs)) sE')
          | .struct nm pk fs => pure (nm, pk, fs, sE')
          | _ => throwError "field access '.{fname}' requires struct"
        let some idx := fs.findIdx? (fun (f, _) => f == fname)
          | throwError "struct '{nm}' has no field '{fname}'"
        let (_, ft) := fs[idx]!
        k ft (← mkProjStructE ctx1 nm pk fs idx fname ft stE) ctx1
    | .tupleProj sub idx =>
      elabExprK ctx none sub fun sTy sE ctx1 => do
        let (.tuple ts, sE') := unwrapAliasExpr ctx1 sTy sE | throwError "'.{idx}' requires tuple"
        let some ft := ts[idx]? | throwError "tuple index {idx} out of bounds"
        k ft (← mkProjTupleE ctx1 ts idx ft sE') ctx1
    | .index sExpr iExpr =>
      elabExprK ctx none sExpr fun sTy sE ctx1 => do
        let (.slice et, sE') := unwrapAliasExpr ctx1 sTy sE | throwError "indexing requires slice"
        elabExprK ctx1 (some .size) iExpr fun iTy iE ctx2 => do
          let e' := mkApp3 (mkHead ctx2 ``Hare.Expr.sliceIndex) (hareTyToExpr et)
            sE' (← coerceExpr ctx2 iTy .size iE)
          k et e' ctx2
    | .subslice sExpr lo? hi? => elabSubsliceK elabExprK ctx sExpr lo? hi? k
    | .call fnName args =>
      let some (pTys, rTy, fnFv) := ctx.mod.fns[fnName]?
        | throwError "unknown Hare function '{fnName}'"
      if args.length != pTys.length then
        throwError "call '{fnName}' expects {pTys.length} arg(s), got {args.length}"
      elabExprListK ctx (args.zip (pTys.map some)) [] fun items ctx1 => do
        let cs ← (items.zip pTys).mapM fun ((aTy, aE), pTy) =>
          return (pTy, ← coerceExpr ctx1 aTy pTy aE)
        let e' := mkApp4 (mkHead ctx1 ``Hare.Expr.call)
          (hareTyListExpr pTys) (hareTyToExpr rTy) fnFv (mkExprListE ctx1 cs)
        k rTy e' ctx1
    | .ifExpr c t el? => elabIfK elabExprK ctx hint? c t el? k
    | .ifLet _ nm st sc t el? =>
      elabMatchK elabExprK elabBlockK ctx hint? none sc
        [.mk (.typed (some nm) st) [.expr (.yieldExpr none (some t))],
         .mk .default [.expr (.yieldExpr none el?)]] k
    | .block lbl? stmts => elabBlockK ctx hint? lbl? stmts k
    | .switchExpr lbl? sc cs => elabSwitchK elabExprK elabBlockK ctx hint? lbl? sc cs k
    | .matchExpr lbl? sc cs => elabMatchK elabExprK elabBlockK ctx hint? lbl? sc cs k
    | .forLoop lbl? pred b el? => elabForK elabExprK elabBindingsK ctx hint? lbl? pred b el? k
    | .assign tgt op rhs => elabAssignK elabExprK ctx tgt op rhs k
    | .ret val? =>
      if ctx.inDefer then throwError "'return' is forbidden inside 'defer'"
      let rt := hint?.getD .never
      match val? with
      | none => k rt (mkRetE ctx rt (← coerceExpr ctx .void ctx.retTy (mkVoidE ctx))) ctx
      | some ve => elabExprK ctx (some ctx.retTy) ve fun vTy vE ctx1 => do
          k rt (mkRetE ctx1 rt (← coerceExpr ctx1 vTy ctx1.retTy vE)) ctx1
    | .yieldExpr lbl? val? | .breakExpr lbl? val? =>
      let kind := match e with | .yieldExpr _ _ => LabelKind.block | _ => .loop
      let tgt ← resolveLabel ctx kind lbl?
      let rt := hint?.getD .never
      elabExprK ctx (some tgt.resTy) (val?.getD .voidLit) fun vTy vE ctx1 => do
        let packed ← packResAndState ctx1 tgt.resTy (← coerceExpr ctx1 vTy tgt.resTy vE) tgt.mutVars
        k rt (mkJumpE ctx1 (packResTy tgt.resTy tgt.mutVars) rt tgt.brkFVar packed) ctx1
    | .continueExpr lbl? =>
      let tgt ← resolveLabel ctx .loop lbl?
      let some (loopMuts, contFv) := tgt.cont? | throwError "internal: loop missing continue"
      let rt := hint?.getD .never
      k rt (mkJumpE ctx (stateTupleTy loopMuts) rt contFv (← packStateExpr ctx loopMuts)) ctx

  private partial def elabExprListK (ctx : ElabCtx) :
      List (SExpr × Option HareTy) → List (HareTy × Lean.Expr) →
      (List (HareTy × Lean.Expr) → ElabCtx → MetaM (HareTy × Lean.Expr)) →
      MetaM (HareTy × Lean.Expr)
    | [], acc, k => k acc.reverse ctx
    | (e, h?) :: rest, acc, k =>
      elabExprK ctx h? e fun ty eE ctx1 => elabExprListK ctx1 rest ((ty, eE) :: acc) k

  private partial def elabBlockK (ctx : ElabCtx) (hint? : Option HareTy) (lbl? : Option String)
      (stmts : List SStmt) (k : ElabCont) : MetaM (HareTy × Lean.Expr) := do
    if !needsExplicitBlock lbl? stmts then return ← elabSeqStmtsK ctx hint? lbl? stmts k
    let mutVars := ctx.liveMutVars (collectAssignedStmts [] stmts)
    let resTy ← match hint? with
      | some h => pure h
      | none =>
        let out ← collectYieldTys ctx lbl? false stmts
        if out.isEmpty then pure .void else liftEx (reduceTypes out)
    let pTy := packResTy resTy mutVars
    let blkLam ← withLocalDeclD (Name.mkSimple (lbl?.getD "_blk")) (mkLTy ctx pTy) fun lFv => do
      let tgt : LabelTarget := { kind := .block, label? := lbl?, resTy, mutVars, brkFVar := lFv }
      let (_, bodyE) ← elabSeqStmtsK { ctx with labels := tgt :: ctx.labels } (some resTy) lbl?
        stmts (packArmCont resTy mutVars)
      mkLambdaFVars #[lFv] bodyE
    unpackResAndState ctx resTy mutVars (mkBlockE ctx pTy blkLam) k

  private partial def collectYieldTys (ctx : ElabCtx) (lbl? : Option String) (inInner : Bool)
      (stmts : List SStmt) : MetaM (List HareTy) := do
    let rec scanExpr (c : ElabCtx) (inn : Bool) : SExpr → MetaM (List HareTy)
      | .yieldExpr yl? v? =>
        if (yl?.isNone && !inn) || (yl?.isSome && yl? == lbl?) then
          match v? with
          | none => pure [.void]
          | some ve => try return [(← elabExprTerm c none ve).1] catch _ => pure []
        else pure []
      | .ifExpr _ t el? | .ifLet _ _ _ _ t el? => do
        let b ← match el? with | some e => scanExpr c inn e | none => pure []
        pure ((← scanExpr c inn t) ++ b)
      | .block sub? ss =>
        if sub?.isSome && sub? == lbl? then pure [] else collectYieldTys c lbl? true ss
      | _ => pure []
    let mut cur := ctx
    let mut out : List HareTy := []
    for s in stmts do
      match s with
      | .expr e => out := out ++ (← scanExpr cur inInner e)
      | .binding bs =>
        for (.mk isC pat ty? init) in bs do
          try
            let ann? ← ty?.mapM (fun st => liftEx (resolveType cur.mod.types st))
            let (it, _) ← elabExprTerm cur ann? init
            if let .var nm := pat then cur := cur.setVar nm (ann?.getD it) unitExpr isC
          catch _ => pure ()
      | _ => pure ()
    pure out

  private partial def elabSeqStmtsK (ctx : ElabCtx) (hint? : Option HareTy) (lbl? : Option String)
      (stmts : List SStmt) (k : ElabCont) : MetaM (HareTy × Lean.Expr) := do
    match stmts with
    | [] => k .void (mkVoidE ctx) ctx
    | [.expr (.yieldExpr yl? val?)] =>
      if yl?.isNone || yl? == lbl? then
        match val? with | none => k .void (mkVoidE ctx) ctx | some ve => elabExprK ctx hint? ve k
      else elabExprK ctx hint? (.yieldExpr yl? val?) k
    | [.expr e] =>
      elabExprK ctx none e fun eTy eE ctx1 => do
        if eTy == .never then k .never eE ctx1
        else
          if containsErrorTy eTy then
            throwError "unhandled error '{hareTyDesc eTy}' discarded in block"
          if eTy == .void then k .void eE ctx1
          else withLetBind ctx1 "_ign" eTy eE fun _ => k .void (mkVoidE ctx1) ctx1
    | .expr e :: rest =>
      elabExprK ctx none e fun eTy eE ctx1 => do
        if containsErrorTy eTy then
          throwError "unhandled error '{hareTyDesc eTy}' discarded in stmt"
        withLetBind ctx1 "_stmt" eTy eE fun _ => elabSeqStmtsK ctx1 hint? lbl? rest k
    | .binding bs :: rest => elabBindingsK ctx bs fun ctx1 => elabSeqStmtsK ctx1 hint? lbl? rest k
    | .defBind nm ty? val :: rest =>
      let resTy? ← ty?.mapM (fun s => liftEx (resolveType ctx.mod.types s))
      let cv ← liftEx (evalConstExpr ctx.mod.types ctx.allConsts val)
      elabSeqStmtsK { ctx with localDefs := ctx.localDefs.insert nm (resTy?, cv) } hint? lbl? rest k
    | .deferStmt cleanup :: rest =>
      let (cTy, cE) ← elabExprTerm ctx.forDefer (some .void) cleanup
      if containsErrorTy cTy then throwError "deferred expression cannot have error type"
      let cleanupVoidE ← if cTy == .void then pure cE else
        withLocalDeclD `_def (mkVTy ctx.forDefer cTy) fun fv =>
          return mkLetE ctx.forDefer cTy .void cE (← mkLambdaFVars #[fv] (mkVoidE ctx.forDefer))
      let (bodyTy, bodyE) ← elabSeqStmtsK ctx hint? lbl? rest k
      pure (bodyTy, mkDeferE ctx bodyTy cleanupVoidE bodyE)

  private partial def elabBindingsK (ctx : ElabCtx) (bs : List SBinding)
      (k : ElabCtx → MetaM (HareTy × Lean.Expr)) : MetaM (HareTy × Lean.Expr) := do
    match bs with
    | [] => k ctx
    | .mk isConst pat ty? init :: rest =>
      let annTy? ← ty?.mapM (fun s => liftEx (resolveType ctx.mod.types s))
      elabExprK ctx annTy? init fun iTy iE ctx1 => do
        let finalTy := annTy?.getD iTy
        let iC ← coerceExpr ctx1 iTy finalTy iE
        match pat with
        | .discard => withLetBind ctx1 "_disc" finalTy iC fun _ => elabBindingsK ctx1 rest k
        | .var nm =>
          withLetBind ctx1 nm finalTy iC fun fv =>
            elabBindingsK (ctx1.setVar nm finalTy fv isConst) rest k
        | .tuple names =>
          let .tuple elemTys := dealiasTy finalTy
            | throwError "tuple binding requires tuple value, got '{hareTyDesc finalTy}'"
          if names.length != elemTys.length then throwError "tuple binding arity mismatch"
          withLetBind ctx1 "_tup" finalTy iC fun tupFv => do
            let rec bindElems (idx : Nat) (cur : ElabCtx) :
                List (Option String × HareTy) → MetaM (HareTy × Lean.Expr)
              | [] => elabBindingsK cur rest k
              | (none, _) :: tl => bindElems (idx + 1) cur tl
              | (some nm, et) :: tl => do
                let prj ← mkProjTupleE cur elemTys idx et (mkVarE cur finalTy tupFv)
                withLetBind cur nm et prj fun fv =>
                  bindElems (idx + 1) (cur.setVar nm et fv isConst) tl
            bindElems 0 ctx1 (names.zip elemTys)
end

/-! ## 6. Module Elaboration & `hare_module!` Command Macro -/

private def mkTupVType (vFVar : Lean.Expr) (ts : List HareTy) : Lean.Expr :=
  mkApp3 (Lean.mkConst ``Tup) hareTyConst vFVar (hareTyListExpr ts)

private def mkTupProj (vFVar : Lean.Expr) : List HareTy → Nat → Lean.Expr → MetaM Lean.Expr
  | t :: ts, 0, tupE =>
    pure <| mkApp3 (Lean.mkConst ``Prod.fst [.zero, .zero])
      (mkApp vFVar (hareTyToExpr t)) (mkTupVType vFVar ts) tupE
  | t :: ts, i + 1, tupE =>
    mkTupProj vFVar ts i <| mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero])
      (mkApp vFVar (hareTyToExpr t)) (mkTupVType vFVar ts) tupE
  | [], _, _ => throwError "internal: Tup projection out of range"

private def mkFnTupType (fFVar : Lean.Expr) (sigs : List FnSig) : Lean.Expr :=
  mkApp2 (Lean.mkConst ``Hare.FnTup) fFVar (mkListLit fnSigConst (sigs.map fnSigExpr))

private def mkFnTupProj (fFVar : Lean.Expr) : List FnSig → Nat → Lean.Expr → MetaM Lean.Expr
  | (as, r) :: rest, 0, tupE =>
    pure <| mkApp3 (Lean.mkConst ``Prod.fst [.zero, .zero])
      (mkApp2 fFVar (hareTyListExpr as) (hareTyToExpr r)) (mkFnTupType fFVar rest) tupE
  | (as, r) :: rest, i + 1, tupE =>
    mkFnTupProj fFVar rest i <| mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero])
      (mkApp2 fFVar (hareTyListExpr as) (hareTyToExpr r)) (mkFnTupType fFVar rest) tupE
  | [], _, _ => throwError "internal: FnTup projection out of range"

private def mkNamesTupTy (sigs : List FnSig) : Lean.Expr :=
  let strLam := Lean.Expr.lam `_ fnSigConst (Lean.mkConst ``String) .default
  mkApp3 (Lean.mkConst ``Tup) fnSigConst strLam (mkListLit fnSigConst (sigs.map fnSigExpr))

private def mkNamesTup : List (FnSig × String) → Lean.Expr
  | [] => unitExpr
  | (_, nm) :: rest =>
    mkProdE (Lean.mkConst ``String) (mkNamesTupTy (rest.map Prod.fst))
      (mkStrLit nm) (mkNamesTup rest)

private def mkFnBodiesE (vFv lFv fFv : Lean.Expr) : List (FnSig × Lean.Expr) → Lean.Expr
  | [] => mkApp3 (Lean.mkConst ``Hare.FnBodies.nil) vFv lFv fFv
  | ((as, r), bodyLam) :: rest =>
    mkAppN (Lean.mkConst ``Hare.FnBodies.cons)
      #[vFv, lFv, fFv, hareTyListExpr as, hareTyToExpr r,
        mkListLit fnSigConst (rest.map (fnSigExpr ∘ Prod.fst)), bodyLam,
        mkFnBodiesE vFv lFv fFv rest]

private def mkExportTup (fFVar : Lean.Expr) : List (FnSig × Lean.Expr) → Lean.Expr
  | [] => unitExpr
  | ((as, r), fFv) :: rest =>
    let restTys := rest.map Prod.fst
    let fnTy := mkApp2 fFVar (hareTyListExpr as) (hareTyToExpr r)
    let restTy := mkFnTupType fFVar restTys
    mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) fnTy restTy fFv (mkExportTup fFVar rest)

private def elabResolvedFnBody (vFv lFv fFv : Lean.Expr) (modEnv : ModEnv) (pfn : ResolvedFn) :
    MetaM Lean.Expr := do
  let paramTys := pfn.params.map (·.2.1)
  let retTyE := hareTyToExpr pfn.retTy
  withLocalDeclD `xs (mkTupVType vFv paramTys) fun xsFv => do
    let mut varMap : Std.HashMap String VarBind := {}
    for ((pnm?, pty, isC), i) in pfn.params.zipIdx do
      if let some pnm := pnm? then
        varMap := varMap.insert pnm
          { ty := pty, fvar := ← mkTupProj vFv paramTys i xsFv, isConst := isC }
    let ctx : ElabCtx :=
      { vFVar := vFv, lFVar := lFv, fFVar := fFv, retTy := pfn.retTy, retTyE
      , mod := modEnv, vars := varMap }
    let (bTy, bE) ← elabExprTerm ctx (some pfn.retTy) pfn.body
    mkLambdaFVars #[xsFv] (← coerceExpr ctx bTy pfn.retTy bE)

private def elabHareModuleToExpr (src : String) : MetaM (Lean.Expr × Lean.Expr) := do
  let smod ← liftEx (parseHareModule src)
  let (tyMap, consts, fns) ← liftEx (resolveModuleDecls smod)
  let sccs ← liftEx (computeFnSccs fns)
  let exportFns := fns.filter (·.exported)
  if exportFns.isEmpty then throwError "Hare module must declare at least one 'export fn'"
  let exportSigs : List FnSig := exportFns.map fun f => (f.params.map (·.2.1), f.retTy)
  let exportsE := mkListLit fnSigConst (exportSigs.map fnSigExpr)
  let vTy := Lean.Expr.forallE `_ hareTyConst (Lean.Expr.sort .one) .default
  let fTy := Lean.Expr.forallE `_ (mkApp (Lean.mkConst ``List [.zero]) hareTyConst) vTy .default
  let modVal ←
    withLocalDeclD `V vTy fun vFv =>
    withLocalDeclD `L vTy fun lFv =>
    withLocalDeclD `F fTy fun fFv => do
      let insertScc (baseEnv : ModEnv) (sccFns : List ResolvedFn)
          (sccSigs : List FnSig) (fsFv : Lean.Expr) : MetaM ModEnv := do
        let mut fnsMap := baseEnv.fns
        for (pfn, i) in sccFns.zipIdx do
          let fnFv ← mkFnTupProj fFv sccSigs i fsFv
          fnsMap := fnsMap.insert pfn.name (pfn.params.map (·.2.1), pfn.retTy, fnFv)
        pure { baseEnv with fns := fnsMap }
      let rec buildMod (modEnv : ModEnv) : List FnScc → MetaM Lean.Expr
        | [] => do
          let exportedList ← exportFns.mapM fun ef => do
            let some (pTys, rTy, fnFv) := modEnv.fns[ef.name]?
              | throwError "internal: missing exported function '{ef.name}'"
            pure ((pTys, rTy), fnFv)
          pure <| mkApp5 (Lean.mkConst ``Hare.Module.export_) vFv lFv fFv exportsE
            (mkExportTup fFv exportedList)
        | { fns := [pfn], isRecursive := false } :: rest => do
          let paramTys := pfn.params.map (·.2.1)
          let (paramTysE, retTyE) := (hareTyListExpr paramTys, hareTyToExpr pfn.retTy)
          let bodyLam ← elabResolvedFnBody vFv lFv fFv modEnv pfn
          let restLam ← withLocalDeclD (Name.mkSimple ("f_" ++ pfn.name))
              (mkApp2 fFv paramTysE retTyE) fun fnFv => do
            let fns' := modEnv.fns.insert pfn.name (paramTys, pfn.retTy, fnFv)
            mkLambdaFVars #[fnFv] (← buildMod { modEnv with fns := fns' } rest)
          pure <| mkAppN (Lean.mkConst ``Hare.Module.letFn)
            #[vFv, lFv, fFv, exportsE, paramTysE, retTyE, mkStrLit pfn.emitName, bodyLam, restLam]
        | { fns := sccFns, isRecursive := _ } :: rest => do
          let sccSigs : List FnSig := sccFns.map fun f => (f.params.map (·.2.1), f.retTy)
          let sigsE := mkListLit fnSigConst (sccSigs.map fnSigExpr)
          let namesE := mkNamesTup (sccFns.zip sccSigs |>.map fun (f, sig) => (sig, f.emitName))
          let fsTy := mkFnTupType fFv sccSigs
          let bodiesLam ← withLocalDeclD `fs fsTy fun fsFv => do
            let envScc ← insertScc modEnv sccFns sccSigs fsFv
            let bodyItems ← (sccFns.zip sccSigs).mapM fun (pfn, sig) =>
              return (sig, ← elabResolvedFnBody vFv lFv fFv envScc pfn)
            mkLambdaFVars #[fsFv] (mkFnBodiesE vFv lFv fFv bodyItems)
          let restLam ← withLocalDeclD `fs fsTy fun fsFv => do
            let envScc ← insertScc modEnv sccFns sccSigs fsFv
            mkLambdaFVars #[fsFv] (← buildMod envScc rest)
          pure <| mkAppN (Lean.mkConst ``Hare.Module.letMutRec)
            #[vFv, lFv, fFv, exportsE, sigsE, namesE, bodiesLam, restLam]
      mkLambdaFVars #[vFv, lFv, fFv] (← buildMod { types := tyMap, consts } sccs)
  pure (mkApp (Lean.mkConst ``Hare.ClosedModule) exportsE, modVal)

private partial def proveListMemGoal (g : MVarId) : MetaM Unit :=
  g.withContext do
    let ty ← whnfR (← g.getType)
    let args := ty.getAppArgs
    if ty.getAppFn.constName? != some ``Membership.mem || args.size < 5 then
      throwError "hare_wf: expected Membership.mem, got {ty}"
    let (l, a) := (args[3]!, args[4]!)
    let rec walk (cur : MVarId) (lst : Lean.Expr) : MetaM Unit := do
      let some (_, hd, tl) := (← whnf lst).app3? ``List.cons
        | throwError "hare_wf: element {a} not found in context {l}"
      if ← isDefEq a hd then
        let [] ← cur.apply (Lean.mkConst ``List.Mem.head [.zero]) | throwError "List.Mem.head"
      else
        let [nxt] ← cur.apply (Lean.mkConst ``List.Mem.tail [.zero]) | throwError "List.Mem.tail"
        walk nxt tl
    walk g l

private def applyCtorName (g : MVarId) (pfx : Name) (e : Lean.Expr) : MetaM (List MVarId) := do
  match e.getAppFn.constName? with
  | some ``Hare.Expr.tryProp => g.apply (Lean.mkConst ``Hare.Expr.tryProp_wf)
  | some ``Hare.Expr.tryAssert =>
    if pfx == ``Hare.Expr.NoRet then g.apply (Lean.mkConst ``Hare.Expr.tryAssert_noRet)
    else g.apply (Lean.mkConst ``Hare.Expr.tryAssert_wf)
  | _ =>
    let eW ← whnf e
    let some nm := eW.getAppFn.constName? | throwError "hare_wf: non-const head {eW}"
    let .str _ leaf := nm | throwError "hare_wf: bad ctor name {nm}"
    g.apply (Lean.mkConst (pfx ++ Name.mkSimple leaf))

private def wfArgIdxTable : List (Name × Nat) :=
  [ (``Hare.Module.Wf, 8), (``Hare.FnBodies.Wf, 8), (``Hare.Expr.Wf, 11)
  , (``Hare.ExprList.Wf, 11), (``Hare.ExprFields.Wf, 11), (``Hare.MatchArms.Wf, 12)
  , (``Hare.SwitchCases.Wf, 12), (``Hare.Expr.NoRet, 5), (``Hare.ExprList.NoRet, 5)
  , (``Hare.ExprFields.NoRet, 5), (``Hare.MatchArms.NoRet, 6), (``Hare.SwitchCases.NoRet, 6) ]

private partial def proveWfGoal (g : MVarId) : MetaM Unit :=
  g.withContext do
    let ty ← whnfR (← g.getType)
    if ty.isForall then
      let (_, g') ← g.intro1P
      return ← proveWfGoal g'
    let some hd := ty.getAppFn.constName? | throwError "hare_wf: unsupported goal {ty}"
    match hd with
    | ``Hare.ClosedModule.Wf => let (_, g') ← g.intro1P; proveWfGoal g'
    | ``Membership.mem => proveListMemGoal g
    | ``LeanQbe.T.TRel =>
      let args := ty.getAppArgs
      match (← whnf args[4]!).app3? ``List.cons with
      | some (_, a, asTail) =>
        let some (_, _, x, xs) := (← whnf args[5]!).app4? ``Prod.mk
          | throwError "hare_wf: expected Prod.mk in TRel lhs"
        let some (_, _, y, ys) := (← whnf args[6]!).app4? ``Prod.mk
          | throwError "hare_wf: expected Prod.mk in TRel rhs"
        let hM ← mkFreshExprMVar (mkApp3 args[3]! a x y)
        let hsM ← mkFreshExprMVar (mkAppN (Lean.mkConst ``LeanQbe.T.TRel)
          #[args[0]!, args[1]!, args[2]!, args[3]!, asTail, xs, ys])
        g.assign (mkAppN (Lean.mkConst ``LeanQbe.T.TRel.cons)
          #[args[0]!, args[1]!, args[2]!, args[3]!, a, asTail, x, y, xs, ys, hM, hsM])
        proveWfGoal hM.mvarId!
        proveWfGoal hsM.mvarId!
      | none =>
        g.assign (mkApp4 (Lean.mkConst ``LeanQbe.T.TRel.nil) args[0]! args[1]! args[2]! args[3]!)
    | _ =>
      match wfArgIdxTable.find? (fun (nm, _) => nm == hd) with
      | some (_, idx) =>
        let args := ty.getAppArgs
        for sg in (← applyCtorName g hd args[idx]!) do proveWfGoal sg
      | none => throwError "hare_wf: unsupported goal {ty}"

private def elabHareModuleCmd (modId : Ident) (srcLit : TSyntax `str) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let modName := ns ++ modId.getId
  let (modTy, modVal) ← liftTermElabM (elabHareModuleToExpr srcLit.getString)
  let decl := .defnDecl { name := modName, levelParams := [], type := modTy, value := modVal
                        , hints := .regular 0, safety := .safe }
  liftCoreM do
    addDecl decl (forceExpose := true)
    compileDecl decl
    enableRealizationsForConst modName
  let wfName := ns ++ modId.getId.appendAfter "_wf"
  let (wfTy, wfPf) ← liftTermElabM do
    let some exportsE := modTy.app1? ``Hare.ClosedModule | throwError "expected ClosedModule"
    let wfTy := mkApp2 (Lean.mkConst ``Hare.ClosedModule.Wf) exportsE (Lean.mkConst modName)
    let mv ← mkFreshExprMVar wfTy
    proveWfGoal mv.mvarId!
    pure (wfTy, ← instantiateMVars mv)
  liftCoreM <| addDecl (.thmDecl { name := wfName, levelParams := [], type := wfTy, value := wfPf })

@[command_elab hareModuleCmd]
public def elabHareModule : CommandElab := fun stx => do
  let `(hareModuleCmd| hare_module! $id:ident $src:str) := stx | throwUnsupportedSyntax
  elabHareModuleCmd id src

@[command_elab hareModCmd]
public def elabHareMod : CommandElab := fun stx => do
  let `(hareModCmd| hare_mod! $id:ident $src:str) := stx | throwUnsupportedSyntax
  elabHareModuleCmd id src

end LeanQbe.T.Frontend.Hare.Surface

end
