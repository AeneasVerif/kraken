module

public import LeanQbe.T.LeanLCNF.Basic
public meta import Lean
public meta import LeanQbe.T.LeanLCNF.Basic

/-!
# Elaboration-Time `impureExt` LCNF Extraction & Splicing (`LeanLCNF.BasicElab`)

Meta-only compiler half split from `LeanQbe.T.LeanLCNF.Basic`:
* Reads `Lean.Compiler.LCNF.Decl .impure` from `impureExt` (`getLocalImpureDecl?`),
  discovers transitive `fap`/`pap` callees, synthesizes `_boxed` wrappers from persisted
  impure signatures, and provides the `lcnf_of_lean!` command elaborator.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false

namespace LeanQbe.T.LeanLCNF

/-! ## Meta extraction from `impureExt` -/

meta section
open Lean Compiler LCNF

/-- Extraction monad carrying `(FVarId ↦ Nat, next)`. -/
private abbrev XM := StateT (FVarIdMap Nat × Nat) (Except String)

/-- Number an `FVarId`. -/
private def xVar (f : FVarId) : XM Nat := do
  let (ids, next) ← get
  match ids.get? f with
  | some n => pure n
  | none =>
    set (ids.insert f next, next + 1)
    pure next

/-- Convert an `ImpureType`. -/
public def xTy (e : Lean.Expr) : Except String LcTy :=
  if e == ImpureType.object then pure .object
  else if e == ImpureType.tobject then pure .tobject
  else if e == ImpureType.tagged then pure .tagged
  else if e == ImpureType.erased then pure .erased
  else if e == ImpureType.void then pure .void
  else if e == ImpureType.uint8 then pure .uint8
  else if e == ImpureType.uint16 then pure .uint16
  else if e == ImpureType.uint32 then pure .uint32
  else if e == ImpureType.uint64 then pure .uint64
  else if e == ImpureType.usize then pure .usize
  else if e == ImpureType.float then pure .float
  else throw s!"LeanLCNF: unsupported impure type {e}"

/-- Lift an `Except` into `XM`. -/
private def liftX {α : Type} (x : Except String α) : XM α := StateT.lift x

/-- Convert an `Arg .impure`. -/
private def xArg (a : Lean.Compiler.LCNF.Arg .impure) : XM LcArg := do
  match a with
  | .fvar f => pure (LcArg.var (← xVar f))
  | _ => pure LcArg.erased

/-- Convert a `CtorInfo`. -/
private def xCtor (i : CtorInfo) : LcCtor :=
  { name := i.name.toString, cidx := i.cidx, size := i.size, usize := i.usize, ssize := i.ssize }

/-- Convert a `LitValue`. -/
private def xLit : LitValue → LcLit
  | .nat n => .nat n
  | .str s => .str s
  | .uint8 v => .scalar v.toNat
  | .uint16 v => .scalar v.toNat
  | .uint32 v => .scalar v.toNat
  | .uint64 v => .scalar v.toNat
  | .usize v => .scalar v.toNat

/-- Convert a `LetValue .impure`. -/
private def xVal (v : LetValue .impure) : XM LcVal := do
  match v with
  | .lit l => pure (.lit (xLit l))
  | .erased => pure .erased
  | .fvar f as => pure (.ap (← xVar f) (← as.toList.mapM xArg))
  | .ctor i as _ => pure (.ctor (xCtor i) (← as.toList.mapM xArg))
  | .oproj i x _ => pure (.oproj i (← xVar x))
  | .uproj i x _ => pure (.uproj i (← xVar x))
  | .sproj n o x _ => pure (.sproj n o (← xVar x))
  | .fap f as _ => pure (.fap f.toString (← as.toList.mapM xArg))
  | .pap f as _ => pure (.pap f.toString (← as.toList.mapM xArg))
  | .reset n x _ => pure (.reset n (← xVar x))
  | .reuse x i u as _ => pure (.reuse (← xVar x) (xCtor i) u (← as.toList.mapM xArg))
  | .box ty x _ => pure (.box (← liftX (xTy ty)) (← xVar x))
  | .unbox x _ => pure (.unbox (← xVar x))
  | .isShared x _ => pure (.isShared (← xVar x))
  | _ => liftX (throw "LeanLCNF: pure-only LetValue in impure code")

/-- Convert a `Param .impure`. -/
private def xParam (p : Param .impure) : XM LcParam := do
  pure { id := ← xVar p.fvarId, ty := ← liftX (xTy p.type), borrow := p.borrow }

/-- Convert `Code .impure`. -/
private partial def xCode (c : Code .impure) : XM LcCode := do
  match c with
  | .let d k =>
    let x ← xVar d.fvarId
    pure (.let_ x (← liftX (xTy d.type)) (← xVal d.value) (← xCode k))
  | .jp d k =>
    let j ← xVar d.fvarId
    let ps ← d.params.toList.mapM xParam
    pure (.jp j ps (← xCode d.value) (← xCode k))
  | .jmp f as => pure (.jmp (← xVar f) (← as.toList.mapM xArg))
  | .cases cs =>
    let x ← xVar cs.discr
    let alts ← cs.alts.toList.mapM fun a => do
      match a with
      | .ctorAlt i k _ => pure (.ctor i.cidx i.name.toString, ← xCode k)
      | .default k => pure (.dflt, ← xCode k)
      | _ => liftX (throw "LeanLCNF: pure-only Alt in impure decl")
    pure (.cases x alts)
  | .return f => pure (.ret (.var (← xVar f)))
  | .unreach _ => pure .unreach
  | .oset x i y k _ => pure (.oset (← xVar x) i (← xArg y) (← xCode k))
  | .uset x i y k _ => pure (.uset (← xVar x) i (← xVar y) (← xCode k))
  | .sset x i o y ty k _ =>
    pure (.sset (← xVar x) i o (← xVar y) (← liftX (xTy ty)) (← xCode k))
  | .setTag x c k _ => pure (.setTag (← xVar x) c (← xCode k))
  | .inc x n chk pers k _ =>
    if pers then xCode k else pure (.inc (← xVar x) n chk (← xCode k))
  | .dec x n chk pers _ k _ =>
    if pers then xCode k else pure (.dec (← xVar x) n chk (← xCode k))
  | .del x k _ => pure (.del (← xVar x) (← xCode k))
  | _ => liftX (throw "LeanLCNF: pure-only Code in impure decl")

/-- Convert a real `Decl .impure` with code. -/
public def xDecl (d : Decl .impure) : Except String LcDecl := do
  let body ← match d.value with
    | .code c => pure c
    | .extern _ => throw s!"LeanLCNF: '{d.name}' is extern"
  let act : XM LcDecl := do
    let ps ← d.params.toList.mapM xParam
    pure { name := d.name.toString, params := ps, retTy := ← liftX (xTy d.type),
           body := ← xCode body }
  (act.run ({}, 1)).map (·.1)

/-- Meta copy of `LcTy.isScalar`. -/
private def mIsScalar : LcTy → Bool
  | .uint8 | .uint16 | .uint32 | .uint64 | .usize | .float => true
  | _ => false

/-- `ImpureType.boxed`. -/
private def mBoxed : LcTy → LcTy
  | .object | .uint64 | .float => .object
  | .void | .tagged | .uint8 | .uint16 => .tagged
  | _ => .tobject

/-- Is the boxed form of `t` a definite heap object? -/
private def mBoxedIsObj : LcTy → Bool
  | .uint64 | .usize | .float => true
  | _ => false

/-- Meta collection of `fap`/`pap` targets. -/
private partial def mRefsGo (acc : List String) : LcCode → List String
  | .let_ _ _ (.fap g _) k | .let_ _ _ (.pap g _) k => mRefsGo (g :: acc) k
  | .let_ _ _ _ k => mRefsGo acc k
  | .jp _ _ b k => mRefsGo (mRefsGo acc b) k
  | .cases _ alts => alts.foldl (fun a (_, b) => mRefsGo a b) acc
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => mRefsGo acc k
  | .jmp _ _ | .ret _ | .unreach => acc

public def mRefs (c : LcCode) : List String := (mRefsGo [] c).reverse

/-- Synthesize `X._boxed` from the persisted impure signature of an imported `X`
(mirrors `ExplicitBoxing.mkBoxedVersion` + `ExplicitRC`'s decs of borrowed params). -/
public def synthBoxed (sig : Signature .impure) : Except String LcDecl := do
  let ps ← sig.params.toList.mapM fun p => do pure (← xTy p.type, p.borrow)
  let rTy ← xTy sig.type
  let n := ps.length
  let idx := (List.range n).zip ps
  let params := idx.map fun (i, (t, _)) => ({ id := i + 1, ty := mBoxed t } : LcParam)
  -- ids: params 1..n, unboxed n+1..2n, result 2n+1, boxed result 2n+2
  let args := idx.map fun (i, (t, _)) =>
    if mIsScalar t then LcArg.var (n + 1 + i) else LcArg.var (i + 1)
  let res := 2 * n + 1
  let tail : LcCode :=
    if mIsScalar rTy then .let_ (res + 1) (mBoxed rTy) (.box rTy res) (.ret (.var (res + 1)))
    else .ret (.var res)
  let decs := idx.foldr (fun (i, (t, b)) acc =>
    if mBoxedIsObj t || (b && !mIsScalar t) then .dec (i + 1) 1 true acc else acc) tail
  let call : LcCode := .let_ res rTy (.fap sig.name.toString args) decs
  let body := idx.foldr (fun (i, (t, _)) acc =>
    if mIsScalar t then .let_ (n + 1 + i) t (.unbox (i + 1)) acc else acc) call
  pure { name := (mkBoxedName sig.name).toString, params, retTy := mBoxed rTy, body }

/-! ### `Expr` encoders -/

/-- `List` literal. -/
public def eList (ty : Lean.Expr) (xs : List Lean.Expr) : Lean.Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [.zero]) ty x acc)
    (mkApp (mkConst ``List.nil [.zero]) ty)

private def eBool (b : Bool) : Lean.Expr :=
  mkConst (if b then ``Bool.true else ``Bool.false)

/-- Pair literal. -/
private def ePair (a b : Lean.Expr) (x y : Lean.Expr) : Lean.Expr :=
  mkApp4 (mkConst ``Prod.mk [.zero, .zero]) a b x y

private def eTy (t : LcTy) : Lean.Expr :=
  mkConst <| match t with
    | .object => ``LcTy.object | .tobject => ``LcTy.tobject | .tagged => ``LcTy.tagged
    | .erased => ``LcTy.erased | .void => ``LcTy.void | .uint8 => ``LcTy.uint8
    | .uint16 => ``LcTy.uint16 | .uint32 => ``LcTy.uint32 | .uint64 => ``LcTy.uint64
    | .usize => ``LcTy.usize | .float => ``LcTy.float

private def eArg : LcArg → Lean.Expr
  | .erased => mkConst ``LcArg.erased
  | .var i => mkApp (mkConst ``LcArg.var) (mkNatLit i)

private def eArgs (as : List LcArg) : Lean.Expr := eList (mkConst ``LcArg) (as.map eArg)

private def eLit : LcLit → Lean.Expr
  | .nat n => mkApp (mkConst ``LcLit.nat) (mkNatLit n)
  | .str s => mkApp (mkConst ``LcLit.str) (mkStrLit s)
  | .scalar n => mkApp (mkConst ``LcLit.scalar) (mkNatLit n)

private def eCtor (c : LcCtor) : Lean.Expr :=
  mkAppN (mkConst ``LcCtor.mk) #[mkStrLit c.name, mkNatLit c.cidx, mkNatLit c.size,
    mkNatLit c.usize, mkNatLit c.ssize]

private def eVal : LcVal → Lean.Expr
  | .lit l => mkApp (mkConst ``LcVal.lit) (eLit l)
  | .erased => mkConst ``LcVal.erased
  | .ap f as => mkApp2 (mkConst ``LcVal.ap) (mkNatLit f) (eArgs as)
  | .ctor c as => mkApp2 (mkConst ``LcVal.ctor) (eCtor c) (eArgs as)
  | .oproj i x => mkApp2 (mkConst ``LcVal.oproj) (mkNatLit i) (mkNatLit x)
  | .uproj i x => mkApp2 (mkConst ``LcVal.uproj) (mkNatLit i) (mkNatLit x)
  | .sproj n o x => mkApp3 (mkConst ``LcVal.sproj) (mkNatLit n) (mkNatLit o) (mkNatLit x)
  | .fap f as => mkApp2 (mkConst ``LcVal.fap) (mkStrLit f) (eArgs as)
  | .pap f as => mkApp2 (mkConst ``LcVal.pap) (mkStrLit f) (eArgs as)
  | .reset n x => mkApp2 (mkConst ``LcVal.reset) (mkNatLit n) (mkNatLit x)
  | .reuse x c u as =>
    mkApp4 (mkConst ``LcVal.reuse) (mkNatLit x) (eCtor c) (eBool u) (eArgs as)
  | .box t x => mkApp2 (mkConst ``LcVal.box) (eTy t) (mkNatLit x)
  | .unbox x => mkApp (mkConst ``LcVal.unbox) (mkNatLit x)
  | .isShared x => mkApp (mkConst ``LcVal.isShared) (mkNatLit x)

private def eParam (p : LcParam) : Lean.Expr :=
  mkApp3 (mkConst ``LcParam.mk) (mkNatLit p.id) (eTy p.ty) (eBool p.borrow)

private def ePat : LcPat → Lean.Expr
  | .ctor i n => mkApp2 (mkConst ``LcPat.ctor) (mkNatLit i) (mkStrLit n)
  | .dflt => mkConst ``LcPat.dflt

private partial def eCode : LcCode → Lean.Expr
  | .let_ x t v k => mkApp4 (mkConst ``LcCode.let_) (mkNatLit x) (eTy t) (eVal v) (eCode k)
  | .jp j ps b k => mkApp4 (mkConst ``LcCode.jp) (mkNatLit j)
    (eList (mkConst ``LcParam) (ps.map eParam)) (eCode b) (eCode k)
  | .jmp j as => mkApp2 (mkConst ``LcCode.jmp) (mkNatLit j) (eArgs as)
  | .cases x alts =>
    let pt := mkConst ``LcPat
    let ct := mkConst ``LcCode
    let pr := mkApp2 (mkConst ``Prod [.zero, .zero]) pt ct
    mkApp2 (mkConst ``LcCode.cases) (mkNatLit x)
      (eList pr (alts.map fun (p, b) => ePair pt ct (ePat p) (eCode b)))
  | .ret a => mkApp (mkConst ``LcCode.ret) (eArg a)
  | .unreach => mkConst ``LcCode.unreach
  | .oset x i y k => mkApp4 (mkConst ``LcCode.oset) (mkNatLit x) (mkNatLit i) (eArg y) (eCode k)
  | .uset x i y k =>
    mkApp4 (mkConst ``LcCode.uset) (mkNatLit x) (mkNatLit i) (mkNatLit y) (eCode k)
  | .sset x n o y t k => mkAppN (mkConst ``LcCode.sset)
    #[mkNatLit x, mkNatLit n, mkNatLit o, mkNatLit y, eTy t, eCode k]
  | .setTag x c k => mkApp3 (mkConst ``LcCode.setTag) (mkNatLit x) (mkNatLit c) (eCode k)
  | .inc x n c k =>
    mkApp4 (mkConst ``LcCode.inc) (mkNatLit x) (mkNatLit n) (eBool c) (eCode k)
  | .dec x n c k =>
    mkApp4 (mkConst ``LcCode.dec) (mkNatLit x) (mkNatLit n) (eBool c) (eCode k)
  | .del x k => mkApp2 (mkConst ``LcCode.del) (mkNatLit x) (eCode k)

public def eDecl (d : LcDecl) : Lean.Expr :=
  mkApp4 (mkConst ``LcDecl.mk) (mkStrLit d.name)
    (eList (mkConst ``LcParam) (d.params.map eParam)) (eTy d.retTy) (eCode d.body)

public def eExtern (e : LcExtern) : Lean.Expr :=
  mkApp3 (mkConst ``LcExtern.mk) (mkStrLit e.name)
    (eList (mkConst ``LcTy) (e.params.map eTy)) (eTy e.retTy)

public def eSnap (s : LcSnap) : Lean.Expr :=
  mkApp3 (mkConst ``LcSnap.mk) (mkStrLit s.name) (mkStrLit s.mono) (mkStrLit s.impure)

/-! ### Transitive discovery -/

private partial def readLcLoop (seen : NameSet) (decls : Array LcDecl) (exts : Array LcExtern)
    (snaps : Array LcSnap) : List Name → CoreM (List LcDecl × List LcExtern × List LcSnap)
  | [] => pure (decls.toList, exts.toList, snaps.toList)
  | nm :: rest => do
    if seen.contains nm then return ← readLcLoop seen decls exts snaps rest
    let seen := seen.insert nm
    let (found, snaps) ←
      if let some d ← getLocalImpureDecl? nm then
        let ld ← ofExcept (xDecl d)
        let imp := toString (← ppDecl' d .impure)
        let mono ← match ← getMonoDecl? nm with
          | some m => pure (toString (← ppDecl' m .mono))
          | none => pure ""
        pure (some ld, snaps.push { name := nm.toString, mono, impure := imp })
      else if let .str base "_boxed" := nm then
        match ← getImpureSignature? base with
        | some sig => pure (some (← ofExcept (synthBoxed sig)), snaps)
        | none => pure (none, snaps)
      else pure (none, snaps)
    match found with
    | some ld =>
      let add := (mRefs ld.body).filterMap fun c =>
        let cn := c.toName; if seen.contains cn then none else some cn
      readLcLoop seen (decls.push ld) exts snaps (rest ++ add)
    | none =>
      match ← getImpureSignature? nm with
      | some sig =>
        let ps ← sig.params.toList.mapM fun p => ofExcept (xTy p.type)
        let rTy ← ofExcept (xTy sig.type)
        let e : LcExtern := { name := nm.toString, params := ps, retTy := rTy }
        readLcLoop seen decls (exts.push e) snaps rest
      | none => throwError m!"LeanLCNF: no impure LCNF decl or signature for '{nm}'"

/-- Read a transitively closed `LcModule` rooted at `roots` from the current environment. -/
public def readLcModule (modName : String) (roots : List Name) : CoreM LcModule := do
  let (decls, externs, snaps) ← readLcLoop {} #[] #[] #[] roots
  pure { name := modName, roots := roots.map (·.toString), decls, externs, snaps }

open Elab Command in
/-- Add a closed, exposed, compiled definition `nm : ty := val`. -/
public def addLcConst (nm : Name) (ty val : Lean.Expr) : CoreM Unit := do
  let decl := .defnDecl {
    name := nm, levelParams := [], type := ty, value := val
    hints := .regular 0, safety := .safe }
  addDecl decl (forceExpose := true)
  compileDecl decl

private def addLcList {α : Type} (fullNm : Name) (pfx : String) (ty : Lean.Expr)
    (enc : α → Lean.Expr) (xs : List α) : CoreM (List Lean.Expr) := do
  let (acc, _) ← xs.foldlM (init := (#[], 0)) fun (acc, i) x => do
    let nm := fullNm.str s!"{pfx}{i}"
    addLcConst nm ty (enc x)
    pure (acc.push (mkConst nm), i + 1)
  pure acc.toList

end

public meta section
open Lean Elab Command in
/-- `lcnf_of_lean! m [f, g, ...]` defines `m : LcModule` from the real impure LCNF of the given
roots (and their transitive `fap`/`pap` callees); every declaration and snapshot becomes its own
auxiliary constant `m.d<i>` / `m.s<i>` so that no single term is deeply nested. -/
elab "lcnf_of_lean! " modId:ident "[" roots:ident,* "]" : command => do
  let fullNm := (← getCurrNamespace) ++ modId.getId
  let rootSyns := roots.getElems.toList
  liftCoreM do
    let rs ← rootSyns.mapM fun r => Lean.realizeGlobalConstNoOverload r.raw
    let m ← readLcModule modId.getId.toString rs
    let dNames ← addLcList fullNm "d" (mkConst ``LcDecl) eDecl m.decls
    let sNames ← addLcList fullNm "s" (mkConst ``LcSnap) eSnap m.snaps
    let strT := mkConst ``String
    let val := mkAppN (mkConst ``LcModule.mk) #[mkStrLit m.name,
      eList strT (m.roots.map mkStrLit), eList (mkConst ``LcDecl) dNames,
      eList (mkConst ``LcExtern) (m.externs.map eExtern), eList (mkConst ``LcSnap) sNames]
    addLcConst fullNm (mkConst ``LcModule) val
    enableRealizationsForConst fullNm

end

end LeanQbe.T.LeanLCNF
