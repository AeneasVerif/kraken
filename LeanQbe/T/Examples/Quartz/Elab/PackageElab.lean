/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Wf
public meta import Lean
public meta import LeanQbe.T.Examples.Quartz.Syntax
public meta import LeanQbe.T.Examples.Quartz.Wf

/-!
# Zero-TCB Lean 4 `MetaM` Quartz Monomorphizer & Package Elaborator (`quartz_package!`)

Elaborates higher-order modular Quartz functions (`QFn`) — including polymorphic,
record-projected, and `let`-bound callees — into first-order `QFns` packages and
`QSeqModule` sequential hardware modules with zero added TCB:

1. Combinational / function package form:
   ```lean
   quartz_package! my_pkg from my_qfn_term
   quartz_package! my_param_pkg (t : QType) from my_param_qfn t
   ```
   Generates:
   - `my_pkg` (`@[expose]` in public sections) : `∀ var fn, QFns var fn A B`
   - `my_pkg_interp` (never `@[expose]`) : `QFns.interp (my_pkg ..) x = QFn.interp (orig ..) x`
   - `my_pkg_wf` (never `@[expose]`) : `QFns.Wf my_pkg` (direct zero-axiom `QFnsRel` proof).

2. Sequential hardware module form:
   ```lean
   quartz_package! module MyMod where
     init := myResetTree
     step := myStepFn
     bads := [myBadFn]   -- optional
   ```
   Generates `MyMod_step` (+ `_interp`, `_wf`), optional `MyMod_bad_i` (+ `_interp`, `_wf`),
   `MyMod : QSeqModule In State Out`, and `MyMod_wf : MyMod.Wf`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Quartz.Elab

/-- Optional `| bads := [...]` clause inside `quartz_package! module`. -/
syntax qpkgBadsClause := "| " &"bads" " := " "[" term,* "]"

/-- Monomorphize a higher-order `QFn` term into a verified first-order `QFns` package
with kernel-checked `<name>_interp` and `<name>_wf` theorems. -/
syntax (name := quartzPackageFnCmd)
  "quartz_package! " ident (bracketedBinder)* &"from" term : command

/-- Monomorphize a sequential hardware module (`init`, `step`, optional `bads`) into a
verified `QSeqModule` with kernel-checked `_interp` and `_wf` theorems. -/
syntax (name := quartzPackageModCmd)
  "quartz_package! " &"module" ident (bracketedBinder)* " where "
    "| " &"init" " := " term
    "| " &"step" " := " term
    (qpkgBadsClause)? : command

end LeanQbe.T.Examples.Quartz.Elab

end

public meta section

namespace LeanQbe.T.Examples.Quartz.Elab

open Lean Meta Elab Command

/-! ### 1. Monomorphizer State & WHNF Configuration -/

private structure SpecEntry where
  name : String
  argHint : String
  argTy : Expr
  retTy : Expr
  bodyLam : Expr
  fnFVar : Expr

private structure MonoState where
  varFVar : Expr
  fnFVar : Expr
  entries : Array SpecEntry := #[]
  usedNames : Std.HashSet String := {}

private abbrev MonoM := StateRefT MonoState MetaM

private def withQuartzWhnf {α : Type} (m : MetaM α) : MetaM α :=
  withConfig (fun cfg => { cfg with
    beta := true
    zeta := true
    zetaDelta := true
    iota := true
    proj := .yesWithDelta
  }) (withTransparency .default m)

private partial def whnfQ (e : Expr) : MetaM Expr := do
  let e ← withQuartzWhnf (whnf e)
  match e with
  | .proj sName idx structExpr =>
    let structW ← whnfQ structExpr
    if let some reduced ← withQuartzWhnf (reduceProj? (.proj sName idx structW)) then
      whnfQ reduced
    else
      return .proj sName idx structW
  | _ => return e

private def allocUniqueName (base : String) : MonoM String := do
  let clean := if base.isEmpty then "fn" else base
  let st ← get
  if !st.usedNames.contains clean then
    modify fun s => { s with usedNames := s.usedNames.insert clean }
    return clean
  let mut idx := 1
  while (← get).usedNames.contains s!"{clean}_{idx}" do
    idx := idx + 1
  let chosen := s!"{clean}_{idx}"
  modify fun s => { s with usedNames := s.usedNames.insert chosen }
  return chosen

private partial def deriveFnNameHint (e : Expr) : MetaM String := do
  match e with
  | .mdata _ inner => deriveFnNameHint inner
  | .letE _ _ _ body _ => deriveFnNameHint body
  | .proj structName idx _ =>
    let env ← getEnv
    if let some sinfo := getStructureInfo? env structName then
      if h : idx < sinfo.fieldNames.size then
        return sinfo.fieldNames[idx].toString
    return "proj_fn"
  | _ =>
    let fn := e.getAppFn
    match fn with
    | .const nm _ =>
      match nm with
      | .str _ s => return s
      | _ => return nm.toString
    | .proj structName idx _ =>
      let env ← getEnv
      if let some sinfo := getStructureInfo? env structName then
        if h : idx < sinfo.fieldNames.size then
          return sinfo.fieldNames[idx].toString
      return "proj_fn"
    | .fvar fid =>
      if let some ldecl := (← getLCtx).find? fid then
        return ldecl.userName.toString
      return "fn"
    | _ => return "fn"

private def binderNameHint (lam : Expr) (fallback : String) : String :=
  match lam with
  | .lam nm _ _ _ =>
    let s := nm.eraseMacroScopes.toString
    if s.isEmpty || s == "_" || s == "[anonymous]" then fallback else s
  | _ => fallback

/-! ### 2. Recursive Higher-Order `QFn` → First-Order `QFns` Translation -/

mutual
  private partial def trQFnExpr (e : Expr) : MonoM Expr := do
    let st ← get
    let eW ← whnfQ e
    match_expr eW with
    | QFnExpr.const _ t c =>
      return mkApp4 (mkConst ``QExpr.const) st.varFVar st.fnFVar t c
    | QFnExpr.var _ t x =>
      return mkApp4 (mkConst ``QExpr.var) st.varFVar st.fnFVar t x
    | QFnExpr.get _ t p r idx =>
      let r' ← trQFnExpr r
      let idx' ← trQFnExpr idx
      return mkApp6 (mkConst ``QExpr.get) st.varFVar st.fnFVar t p r' idx'
    | QFnExpr.unop _ t1 t op e1 =>
      let e1' ← trQFnExpr e1
      return mkApp6 (mkConst ``QExpr.unop) st.varFVar st.fnFVar t1 t op e1'
    | QFnExpr.binop _ t1 t2 t op e1 e2 =>
      let e1' ← trQFnExpr e1
      let e2' ← trQFnExpr e2
      return mkApp8 (mkConst ``QExpr.binop) st.varFVar st.fnFVar t1 t2 t op e1' e2'
    | QFnExpr.ite _ t c a b =>
      let c' ← trQFnExpr c
      let a' ← trQFnExpr a
      let b' ← trQFnExpr b
      return mkApp6 (mkConst ``QExpr.ite) st.varFVar st.fnFVar t c' a' b'
    | QFnExpr.call _ a t fExpr argExpr =>
      let hint ← deriveFnNameHint fExpr
      let arg' ← trQFnExpr argExpr
      let calleeFVar ← specializeQFn hint fExpr
      return mkApp6 (mkConst ``QExpr.call) st.varFVar st.fnFVar a t calleeFVar arg'
    | _ =>
      throwError "quartz_package!: expected `QFnExpr` constructor after WHNF, got:\n{eW}"

  private partial def trQFnEExpr (e : Expr) : MonoM Expr := do
    let st ← get
    let eW ← whnfQ e
    match_expr eW with
    | QFnEExpr.ret _ t e1 =>
      let e1' ← trQFnExpr e1
      return mkApp4 (mkConst ``QEExpr.ret) st.varFVar st.fnFVar t e1'
    | QFnEExpr.letE _ hint tx t a body =>
      let a' ← trQFnExpr a
      let body' ← trBinder tx body
      return mkApp7 (mkConst ``QEExpr.letE) st.varFVar st.fnFVar hint tx t a' body'
    | QFnEExpr.bind _ hint tx t a body =>
      let a' ← trQFnEExpr a
      let body' ← trBinder tx body
      return mkApp7 (mkConst ``QEExpr.bind) st.varFVar st.fnFVar hint tx t a' body'
    | QFnEExpr.ite _ t c a b =>
      let c' ← trQFnExpr c
      let a' ← trQFnEExpr a
      let b' ← trQFnEExpr b
      return mkApp6 (mkConst ``QEExpr.ite) st.varFVar st.fnFVar t c' a' b'
    | QFnEExpr.case _ l r t scrut onL onR =>
      let scrut' ← trQFnExpr scrut
      let onL' ← trBinder l onL
      let onR' ← trBinder r onR
      return mkApp8 (mkConst ``QEExpr.case) st.varFVar st.fnFVar l r t scrut' onL' onR'
    | QFnEExpr.upd _ t p idx s v =>
      let idx' ← trQFnExpr idx
      let s' ← trQFnExpr s
      let v' ← trQFnExpr v
      return mkApp7 (mkConst ``QEExpr.upd) st.varFVar st.fnFVar t p idx' s' v'
    | _ =>
      throwError "quartz_package!: expected `QFnEExpr` constructor after WHNF, got:\n{eW}"

  private partial def trBinder (tx : Expr) (k : Expr) : MonoM Expr := do
    let st ← get
    let kW ← whnfQ k
    let bName :=
      match kW with
      | .lam nm _ _ _ => nm.eraseMacroScopes
      | _ => `x
    let varTx := mkApp st.varFVar tx
    withLocalDeclD bName varTx fun xFVar => do
      let appBody :=
        match kW with
        | .lam _ _ body _ => body.instantiate1 xFVar
        | _ => mkApp kW xFVar
      let body' ← trQFnEExpr appBody
      mkLambdaFVars #[xFVar] body'

  private partial def specializeQFn (hint : String) (fExpr : Expr) : MonoM Expr := do
    let fW ← whnfQ fExpr
    match_expr fW with
    | QFn.mk _ argTy retTy bodyLam =>
      let argHint := binderNameHint bodyLam "x"
      let body' ← trBinder argTy bodyLam
      -- Deduplicate by `(argTy, retTy, monomorphizedBodyExpr)` (Catch C7)
      let st ← get
      for entry in st.entries do
        if entry.bodyLam == body' then
          if (← isDefEq entry.argTy argTy) && (← isDefEq entry.retTy retTy) then
            return entry.fnFVar
      let specName ← allocUniqueName hint
      let fid ← mkFreshFVarId
      let fnVar := Expr.fvar fid
      modify fun s => {
        s with
        entries := s.entries.push {
          name := specName
          argHint
          argTy
          retTy
          bodyLam := body'
          fnFVar := fnVar
        }
      }
      return fnVar
    | _ =>
      throwError "quartz_package!: expected `QFn.mk` callee after WHNF, got:\n{fW}"
end

/-- Fold collected specializations into a `QFns var fn argTy retTy` telescope. -/
private def buildQFnsTelescope (varFVar fnFVar : Expr) (topName topArgHint : String)
    (topArgTy topRetTy topBodyLam : Expr) (entries : Array SpecEntry) : Expr :=
  let init := mkApp7 (mkConst ``QFns.retFn)
    varFVar fnFVar topArgTy topRetTy (mkStrLit topName) (mkStrLit topArgHint) topBodyLam
  entries.foldr
    (fun entry cont =>
      let fnDom := mkApp2 fnFVar entry.argTy entry.retTy
      let contLam := Expr.lam (Name.mkSimple entry.name) fnDom
        (cont.abstract #[entry.fnFVar]) .default
      mkApp10 (mkConst ``QFns.letFn)
        varFVar fnFVar topArgTy topRetTy entry.argTy entry.retTy
        (mkStrLit entry.name) (mkStrLit entry.argHint) entry.bodyLam contLam)
    init

/-! ### 3. Direct Zero-Axiom `QFns.Wf` Proof Synthesis -/

private structure WfCtx where
  varTemplate : Expr
  fnTemplate : Expr
  var1 : Expr
  var2 : Expr
  fn1 : Expr
  fn2 : Expr

private def qVarPairTy (ctx : WfCtx) : Expr :=
  let qtypeE := mkConst ``QType
  let body := mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
    (mkApp ctx.var1 (.bvar 0)) (mkApp ctx.var2 (.bvar 0))
  mkApp2 (mkConst ``Sigma [Level.zero, Level.zero]) qtypeE
    (Expr.lam `t qtypeE body .default)

private def qFnPairTy (ctx : WfCtx) : Expr :=
  let qtypeE := mkConst ``QType
  let sigTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) qtypeE qtypeE
  let s0 := Expr.bvar 0
  let s1 := mkProj ``Prod 0 s0
  let s2 := mkProj ``Prod 1 s0
  let body := mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
    (mkApp2 ctx.fn1 s1 s2) (mkApp2 ctx.fn2 s1 s2)
  mkApp2 (mkConst ``Sigma [Level.zero, Level.zero]) sigTy
    (Expr.lam `sig sigTy body .default)

private def mkVarEntry (ctx : WfCtx) (t x1 x2 : Expr) : Expr :=
  let qtypeE := mkConst ``QType
  let pred := Expr.lam `t qtypeE
    (mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
      (mkApp ctx.var1 (.bvar 0)) (mkApp ctx.var2 (.bvar 0))) .default
  let pair := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero])
    (mkApp ctx.var1 t) (mkApp ctx.var2 t) x1 x2
  mkApp4 (mkConst ``Sigma.mk [Level.zero, Level.zero]) qtypeE pred t pair

private def mkFnEntry (ctx : WfCtx) (fa fb f1 f2 : Expr) : Expr :=
  let qtypeE := mkConst ``QType
  let sigTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) qtypeE qtypeE
  let s0 := Expr.bvar 0
  let pred := Expr.lam `sig sigTy
    (mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
      (mkApp2 ctx.fn1 (mkProj ``Prod 0 s0) (mkProj ``Prod 1 s0))
      (mkApp2 ctx.fn2 (mkProj ``Prod 0 s0) (mkProj ``Prod 1 s0))) .default
  let sigVal := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) qtypeE qtypeE fa fb
  let pair := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero])
    (mkApp2 ctx.fn1 fa fb) (mkApp2 ctx.fn2 fa fb) f1 f2
  mkApp4 (mkConst ``Sigma.mk [Level.zero, Level.zero]) sigTy pred sigVal pair

private def mkCtxList (elemTy : Expr) (elems : List Expr) : Expr :=
  elems.foldr
    (fun hd tl => mkApp3 (mkConst ``List.cons [Level.zero]) elemTy hd tl)
    (mkApp (mkConst ``List.nil [Level.zero]) elemTy)

private def mkListMemProofExact (elemTy : Expr) :
    (elems : List Expr) → (idx : Nat) → MetaM Expr
  | a :: tl, 0 =>
    return mkApp3 (mkConst ``List.Mem.head [Level.zero]) elemTy a (mkCtxList elemTy tl)
  | b :: tl, k + 1 => do
    let some target := tl[k]?
      | throwError "quartz_package!: internal Wf stack index out of bounds"
    let sub ← mkListMemProofExact elemTy tl k
    return mkApp5 (mkConst ``List.Mem.tail [Level.zero])
      elemTy target b (mkCtxList elemTy tl) sub
  | [], _ => throwError "quartz_package!: internal Wf empty stack lookup"

private structure WfEntryV where
  key : Expr
  t : Expr
  x1 : Expr
  x2 : Expr

private structure WfEntryF where
  key : Expr
  fa : Expr
  fb : Expr
  f1 : Expr
  f2 : Expr

private def varCtxExpr (ctx : WfCtx) (vs : List WfEntryV) : Expr :=
  mkCtxList (qVarPairTy ctx) (vs.map fun v => mkVarEntry ctx v.t v.x1 v.x2)

private def fnCtxExpr (ctx : WfCtx) (fs : List WfEntryF) : Expr :=
  mkCtxList (qFnPairTy ctx) (fs.map fun f => mkFnEntry ctx f.fa f.fb f.f1 f.f2)

private def findVarIdx? (vs : List WfEntryV) (key : Expr) : Option (Nat × WfEntryV) :=
  let rec go (i : Nat) : List WfEntryV → Option (Nat × WfEntryV)
    | [] => none
    | v :: rest => if v.key == key then some (i, v) else go (i + 1) rest
  go 0 vs

private def findFnIdx? (fs : List WfEntryF) (key : Expr) : Option (Nat × WfEntryF) :=
  let rec go (i : Nat) : List WfEntryF → Option (Nat × WfEntryF)
    | [] => none
    | f :: rest => if f.key == key then some (i, f) else go (i + 1) rest
  go 0 fs

private def instSide (ctx : WfCtx) (vs : List WfEntryV) (fs : List WfEntryF)
    (side2 : Bool) (e : Expr) : Expr :=
  let vF := if side2 then ctx.var2 else ctx.var1
  let fF := if side2 then ctx.fn2 else ctx.fn1
  let keys : Array Expr :=
    #[ctx.varTemplate, ctx.fnTemplate] ++
    (vs.map (·.key)).toArray ++
    (fs.map (·.key)).toArray
  let vals : Array Expr :=
    #[vF, fF] ++
    (vs.map fun v => if side2 then v.x2 else v.x1).toArray ++
    (fs.map fun f => if side2 then f.f2 else f.f1).toArray
  (e.abstract keys).instantiateRev vals

private partial def synthQExprRel (ctx : WfCtx) (vs : List WfEntryV) (fs : List WfEntryF)
    (e : Expr) : MetaM Expr := do
  let gv := varCtxExpr ctx vs
  let gf := fnCtxExpr ctx fs
  match_expr e with
  | QExpr.const _ _ t c =>
    return mkApp8 (mkConst ``QExprRel.const)
      ctx.var1 ctx.var2 ctx.fn1 ctx.fn2 gv gf t c
  | QExpr.var _ _ t x =>
    let some (idx, entry) := findVarIdx? vs x
      | throwError "quartz_package!: Wf synthesis failed to find variable `{x}`"
    let memPf ← mkListMemProofExact (qVarPairTy ctx)
      (vs.map fun v => mkVarEntry ctx v.t v.x1 v.x2) idx
    return mkApp10 (mkConst ``QExprRel.var)
      ctx.var1 ctx.var2 ctx.fn1 ctx.fn2 gv gf t entry.x1 entry.x2 memPf
  | QExpr.get _ _ t p r idxE =>
    let hr ← synthQExprRel ctx vs fs r
    let hi ← synthQExprRel ctx vs fs idxE
    let r1 := instSide ctx vs fs false r
    let r2 := instSide ctx vs fs true r
    let i1 := instSide ctx vs fs false idxE
    let i2 := instSide ctx vs fs true idxE
    return mkAppN (mkConst ``QExprRel.get)
      #[ctx.var1, ctx.var2, ctx.fn1, ctx.fn2, gv, gf, t, p, r1, r2, i1, i2, hr, hi]
  | QExpr.unop _ _ t1 t op e1 =>
    let he ← synthQExprRel ctx vs fs e1
    let e1_1 := instSide ctx vs fs false e1
    let e1_2 := instSide ctx vs fs true e1
    return mkAppN (mkConst ``QExprRel.unop)
      #[ctx.var1, ctx.var2, ctx.fn1, ctx.fn2, gv, gf, t1, t, op, e1_1, e1_2, he]
  | QExpr.binop _ _ t1 t2 t op a b =>
    let ha ← synthQExprRel ctx vs fs a
    let hb ← synthQExprRel ctx vs fs b
    let a1 := instSide ctx vs fs false a
    let a2 := instSide ctx vs fs true a
    let b1 := instSide ctx vs fs false b
    let b2 := instSide ctx vs fs true b
    return mkAppN (mkConst ``QExprRel.binop)
      #[ctx.var1, ctx.var2, ctx.fn1, ctx.fn2, gv, gf, t1, t2, t, op, a1, a2, b1, b2, ha, hb]
  | QExpr.ite _ _ t c a b =>
    let hc ← synthQExprRel ctx vs fs c
    let ha ← synthQExprRel ctx vs fs a
    let hb ← synthQExprRel ctx vs fs b
    let c1 := instSide ctx vs fs false c
    let c2 := instSide ctx vs fs true c
    let a1 := instSide ctx vs fs false a
    let a2 := instSide ctx vs fs true a
    let b1 := instSide ctx vs fs false b
    let b2 := instSide ctx vs fs true b
    return mkAppN (mkConst ``QExprRel.ite)
      #[ctx.var1, ctx.var2, ctx.fn1, ctx.fn2, gv, gf, t, c1, c2, a1, a2, b1, b2, hc, ha, hb]
  | QExpr.call _ _ a t f arg =>
    let some (idx, entry) := findFnIdx? fs f
      | throwError "quartz_package!: Wf synthesis failed to find callee `{f}`"
    let memPf ← mkListMemProofExact (qFnPairTy ctx)
      (fs.map fun fe => mkFnEntry ctx fe.fa fe.fb fe.f1 fe.f2) idx
    let he ← synthQExprRel ctx vs fs arg
    let e1 := instSide ctx vs fs false arg
    let e2 := instSide ctx vs fs true arg
    return mkAppN (mkConst ``QExprRel.call)
      #[ctx.var1, ctx.var2, ctx.fn1, ctx.fn2, gv, gf, a, t,
        entry.f1, entry.f2, e1, e2, memPf, he]
  | _ =>
    throwError "quartz_package!: Wf synthesis encountered non-constructor `QExpr`:\n{e}"

private partial def synthQEExprRel (ctx : WfCtx) (vs : List WfEntryV) (fs : List WfEntryF)
    (e : Expr) : MetaM Expr := do
  let gv := varCtxExpr ctx vs
  let gf := fnCtxExpr ctx fs
  match_expr e with
  | QEExpr.ret _ _ t e1 =>
    let he ← synthQExprRel ctx vs fs e1
    let e1_1 := instSide ctx vs fs false e1
    let e1_2 := instSide ctx vs fs true e1
    return mkAppN (mkConst ``QEExprRel.ret)
      #[ctx.var1, ctx.var2, ctx.fn1, ctx.fn2, gv, gf, t, e1_1, e1_2, he]
  | QEExpr.letE _ _ hint tx t a body =>
    let ha ← synthQExprRel ctx vs fs a
    let a1 := instSide ctx vs fs false a
    let a2 := instSide ctx vs fs true a
    let b1 := instSide ctx vs fs false body
    let b2 := instSide ctx vs fs true body
    let hb ← withLocalDeclD `x1 (mkApp ctx.var1 tx) fun x1 =>
      withLocalDeclD `x2 (mkApp ctx.var2 tx) fun x2 => do
        let keyFid ← mkFreshFVarId
        let key := Expr.fvar keyFid
        let bodyInst :=
          match body with
          | .lam _ _ b _ => b.instantiate1 key
          | _ => mkApp body key
        let sub ← synthQEExprRel ctx ({ key, t := tx, x1, x2 } :: vs) fs bodyInst
        mkLambdaFVars #[x1, x2] sub
    return mkAppN (mkConst ``QEExprRel.letE)
      #[ctx.var1, ctx.var2, ctx.fn1, ctx.fn2, gv, gf, hint, tx, t, a1, a2, b1, b2, ha, hb]
  | QEExpr.bind _ _ hint tx t a body =>
    let ha ← synthQEExprRel ctx vs fs a
    let a1 := instSide ctx vs fs false a
    let a2 := instSide ctx vs fs true a
    let b1 := instSide ctx vs fs false body
    let b2 := instSide ctx vs fs true body
    let hb ← withLocalDeclD `x1 (mkApp ctx.var1 tx) fun x1 =>
      withLocalDeclD `x2 (mkApp ctx.var2 tx) fun x2 => do
        let keyFid ← mkFreshFVarId
        let key := Expr.fvar keyFid
        let bodyInst :=
          match body with
          | .lam _ _ b _ => b.instantiate1 key
          | _ => mkApp body key
        let sub ← synthQEExprRel ctx ({ key, t := tx, x1, x2 } :: vs) fs bodyInst
        mkLambdaFVars #[x1, x2] sub
    return mkAppN (mkConst ``QEExprRel.bind)
      #[ctx.var1, ctx.var2, ctx.fn1, ctx.fn2, gv, gf, hint, tx, t, a1, a2, b1, b2, ha, hb]
  | QEExpr.ite _ _ t c a b =>
    let hc ← synthQExprRel ctx vs fs c
    let ha ← synthQEExprRel ctx vs fs a
    let hb ← synthQEExprRel ctx vs fs b
    let c1 := instSide ctx vs fs false c
    let c2 := instSide ctx vs fs true c
    let a1 := instSide ctx vs fs false a
    let a2 := instSide ctx vs fs true a
    let b1 := instSide ctx vs fs false b
    let b2 := instSide ctx vs fs true b
    return mkAppN (mkConst ``QEExprRel.ite)
      #[ctx.var1, ctx.var2, ctx.fn1, ctx.fn2, gv, gf, t, c1, c2, a1, a2, b1, b2, hc, ha, hb]
  | QEExpr.case _ _ l r t scrut onL onR =>
    let hs ← synthQExprRel ctx vs fs scrut
    let s1 := instSide ctx vs fs false scrut
    let s2 := instSide ctx vs fs true scrut
    let onL1 := instSide ctx vs fs false onL
    let onL2 := instSide ctx vs fs true onL
    let onR1 := instSide ctx vs fs false onR
    let onR2 := instSide ctx vs fs true onR
    let hL ← withLocalDeclD `l1 (mkApp ctx.var1 l) fun x1 =>
      withLocalDeclD `l2 (mkApp ctx.var2 l) fun x2 => do
        let keyFid ← mkFreshFVarId
        let key := Expr.fvar keyFid
        let bodyInst :=
          match onL with
          | .lam _ _ b _ => b.instantiate1 key
          | _ => mkApp onL key
        let sub ← synthQEExprRel ctx ({ key, t := l, x1, x2 } :: vs) fs bodyInst
        mkLambdaFVars #[x1, x2] sub
    let hR ← withLocalDeclD `r1 (mkApp ctx.var1 r) fun x1 =>
      withLocalDeclD `r2 (mkApp ctx.var2 r) fun x2 => do
        let keyFid ← mkFreshFVarId
        let key := Expr.fvar keyFid
        let bodyInst :=
          match onR with
          | .lam _ _ b _ => b.instantiate1 key
          | _ => mkApp onR key
        let sub ← synthQEExprRel ctx ({ key, t := r, x1, x2 } :: vs) fs bodyInst
        mkLambdaFVars #[x1, x2] sub
    return mkAppN (mkConst ``QEExprRel.case)
      #[ctx.var1, ctx.var2, ctx.fn1, ctx.fn2, gv, gf, l, r, t,
        s1, s2, onL1, onL2, onR1, onR2, hs, hL, hR]
  | QEExpr.upd _ _ t p idx s v =>
    let hi ← synthQExprRel ctx vs fs idx
    let hs ← synthQExprRel ctx vs fs s
    let hv ← synthQExprRel ctx vs fs v
    let i1 := instSide ctx vs fs false idx
    let i2 := instSide ctx vs fs true idx
    let s1 := instSide ctx vs fs false s
    let s2 := instSide ctx vs fs true s
    let v1 := instSide ctx vs fs false v
    let v2 := instSide ctx vs fs true v
    return mkAppN (mkConst ``QEExprRel.upd)
      #[ctx.var1, ctx.var2, ctx.fn1, ctx.fn2, gv, gf, t, p, i1, i2, s1, s2, v1, v2, hi, hs, hv]
  | _ =>
    throwError "quartz_package!: Wf synthesis encountered non-constructor `QEExpr`:\n{e}"

private partial def synthQFnsRel (ctx : WfCtx) (fs : List WfEntryF) (e : Expr) : MetaM Expr := do
  let gf := fnCtxExpr ctx fs
  match_expr e with
  | QFns.letFn _ _ a b fa fb fnH argH body cont =>
    let body1 := instSide ctx [] fs false body
    let body2 := instSide ctx [] fs true body
    let cont1 := instSide ctx [] fs false cont
    let cont2 := instSide ctx [] fs true cont
    let hbody ← withLocalDeclD `x1 (mkApp ctx.var1 fa) fun x1 =>
      withLocalDeclD `x2 (mkApp ctx.var2 fa) fun x2 => do
        let keyFid ← mkFreshFVarId
        let key := Expr.fvar keyFid
        let bodyInst :=
          match body with
          | .lam _ _ bd _ => bd.instantiate1 key
          | _ => mkApp body key
        let sub ← synthQEExprRel ctx [{ key, t := fa, x1, x2 }] fs bodyInst
        mkLambdaFVars #[x1, x2] sub
    let hcont ← withLocalDeclD `f1 (mkApp2 ctx.fn1 fa fb) fun f1 =>
      withLocalDeclD `f2 (mkApp2 ctx.fn2 fa fb) fun f2 => do
        let keyFid ← mkFreshFVarId
        let key := Expr.fvar keyFid
        let contInst :=
          match cont with
          | .lam _ _ bd _ => bd.instantiate1 key
          | _ => mkApp cont key
        let sub ← synthQFnsRel ctx ({ key, fa, fb, f1, f2 } :: fs) contInst
        mkLambdaFVars #[f1, f2] sub
    return mkAppN (mkConst ``QFnsRel.letFn)
      #[ctx.var1, ctx.var2, ctx.fn1, ctx.fn2, gf, fa, fb, a, b,
        fnH, argH, body1, body2, cont1, cont2, hbody, hcont]
  | QFns.retFn _ _ a b fnH argH body =>
    let body1 := instSide ctx [] fs false body
    let body2 := instSide ctx [] fs true body
    let hbody ← withLocalDeclD `x1 (mkApp ctx.var1 a) fun x1 =>
      withLocalDeclD `x2 (mkApp ctx.var2 a) fun x2 => do
        let keyFid ← mkFreshFVarId
        let key := Expr.fvar keyFid
        let bodyInst :=
          match body with
          | .lam _ _ bd _ => bd.instantiate1 key
          | _ => mkApp body key
        let sub ← synthQEExprRel ctx [{ key, t := a, x1, x2 }] fs bodyInst
        mkLambdaFVars #[x1, x2] sub
    return mkAppN (mkConst ``QFnsRel.retFn)
      #[ctx.var1, ctx.var2, ctx.fn1, ctx.fn2, gf, a, b, fnH, argH, body1, body2, hbody]
  | _ =>
    throwError "quartz_package!: Wf synthesis encountered non-constructor `QFns`:\n{e}"

/-! ### 4. Core Package Emission Helper -/

private def varSortExpr : Expr :=
  Expr.forallE `t (mkConst ``QType) (.sort 1) .default

private def fnSortExpr : Expr :=
  Expr.forallE `a (mkConst ``QType)
    (Expr.forallE `b (mkConst ``QType) (.sort 1) .default) .default

private def snapshotLcnfState : CoreM (
    Lean.Compiler.LCNF.DeclExtState .pure ×
    Lean.Compiler.LCNF.DeclExtState .pure ×
    (List Lean.Compiler.LCNF.AuxDeclCacheKey ×
      PersistentHashMap Lean.Compiler.LCNF.AuxDeclCacheKey Name)) := do
  let env ← getEnv
  return (Lean.Compiler.LCNF.baseExt.getState env,
    Lean.Compiler.LCNF.monoExt.getState env,
    Lean.Compiler.LCNF.auxDeclCacheExt.toEnvExtension.getState env)

private def addPkgDef (name : Name) (type value : Expr) (forceExpose : Bool) : CoreM Unit := do
  let decl := .defnDecl {
    name, levelParams := [], type, value, hints := .regular 0, safety := .safe
  }
  addDecl decl (forceExpose := forceExpose)
  withOptions (Elab.async.set · false) do
    let (baseBefore, monoBefore, auxBefore) ← snapshotLcnfState
    compileDecl decl
    modifyEnv fun env =>
      let env := Lean.Compiler.LCNF.baseExt.setState env baseBefore
      let env := Lean.Compiler.LCNF.monoExt.setState env monoBefore
      Lean.Compiler.LCNF.auxDeclCacheExt.toEnvExtension.setState env auxBefore
  enableRealizationsForConst name

private def addPkgThm (name : Name) (type value : Expr) : CoreM Unit := do
  let decl := .thmDecl {
    name, levelParams := [], type, value
  }
  addDecl decl

private def detectPublicScope : CommandElabM Bool := do
  return (← getScope).isPublic

private structure EmittedPkg where
  defName : Name
  interpThmName : Name
  wfThmName : Name
  argTy : Expr
  retTy : Expr

/-- Elaborate a `QFn` syntax term with `var := varFVar`, monomorphize into `QFns`, and emit
`<pkgName>`, `<pkgName>_interp`, and `<pkgName>_wf`. -/
private def emitMonomorphizedPkg (pkgShortName : Name) (isPub : Bool)
    (paramVars : Array Expr) (origStx : Term) : TermElabM EmittedPkg := withoutExporting do
  let ns ← getCurrNamespace
  let env ← getEnv
  let mkNm (s : Name) : Name :=
    let pub := ns ++ s
    if isPub then pub else mkPrivateName env pub
  let pkgName := mkNm pkgShortName
  let interpName := mkNm (Name.mkSimple s!"{pkgShortName}_interp")
  let wfName := mkNm (Name.mkSimple s!"{pkgShortName}_wf")
  let topNameStr := pkgShortName.toString
  withLocalDeclD `var varSortExpr fun varFVar =>
  withLocalDeclD `fn fnSortExpr fun fnFVar => do
    let aMVar ← mkFreshExprMVar (some (mkConst ``QType))
    let bMVar ← mkFreshExprMVar (some (mkConst ``QType))
    let qfnExpTy := mkApp3 (mkConst ``QFn) varFVar aMVar bMVar
    let origExpr ←
      try
        let e ← Term.elabTerm origStx (some qfnExpTy)
        Term.synthesizeSyntheticMVarsNoPostponing
        pure e
      catch _ =>
        -- Fallback when `origStx` takes explicit `(var : QType → Type)`
        let fnTy := Expr.forallE `var varSortExpr
          (mkApp3 (mkConst ``QFn) (.bvar 0) aMVar bMVar) .default
        let f ← Term.elabTerm origStx (some fnTy)
        Term.synthesizeSyntheticMVarsNoPostponing
        pure (mkApp f varFVar)
    let origExpr ← instantiateMVars origExpr
    let argTy ← instantiateMVars aMVar
    let retTy ← instantiateMVars bMVar
    let origW ← whnfQ origExpr
    let (topArgTy, topRetTy, topBodyLam) ←
      match_expr origW with
      | QFn.mk _ ta tb lam => pure (ta, tb, lam)
      | _ => throwError "quartz_package!: root term must reduce to `QFn.mk`, got:\n{origW}"
    let topArgHint := binderNameHint topBodyLam "x"
    let initSt : MonoState := {
      varFVar
      fnFVar
      usedNames := ({} : Std.HashSet String).insert topNameStr
    }
    let (monoTopBody, finalSt) ← (trBinder topArgTy topBodyLam).run initSt
    let qfnsTemplate := buildQFnsTelescope varFVar fnFVar topNameStr topArgHint
      topArgTy topRetTy monoTopBody finalSt.entries
    -- 1. Emit `@[expose] def <pkgName>`
    let defVal ← mkLambdaFVars (paramVars ++ #[varFVar, fnFVar]) qfnsTemplate
    let defTy ← mkForallFVars (paramVars ++ #[varFVar, fnFVar])
      (mkApp4 (mkConst ``QFns) varFVar fnFVar argTy retTy)
    addPkgDef pkgName defTy defVal isPub
    -- 2. Emit `theorem <pkgName>_interp` (never `@[expose]`)
    let interpVar := mkConst ``QType.interp
    let interpFn := mkConst ``QType.interpFn
    let origAtInterp := (origExpr.abstract #[varFVar]).instantiate1 interpVar
    let pkgAtInterp := mkApp2 (mkAppN (mkConst pkgName) paramVars) interpVar interpFn
    let aInterpTy := mkApp (mkConst ``QType.interp) argTy
    let (interpThmTy, interpThmVal) ← withLocalDeclD `x aInterpTy fun xVar => do
      let lhs := mkApp4 (mkConst ``QFns.interp) argTy retTy pkgAtInterp xVar
      let rhs := mkApp4 (mkConst ``QFn.interp) argTy retTy origAtInterp xVar
      let eqTy ← mkEq lhs rhs
      unless ← isDefEq lhs rhs do
        throwError
          "quartz_package!: `rfl` failed for `{pkgShortName}_interp`:\nLHS: {lhs}\nRHS: {rhs}"
      let pf ← mkEqRefl rhs
      return (← mkForallFVars (paramVars.push xVar) eqTy,
              ← mkLambdaFVars (paramVars.push xVar) pf)
    addPkgThm interpName interpThmTy interpThmVal
    -- 3. Emit `theorem <pkgName>_wf` (never `@[expose]`, zero axioms!)
    let (wfThmTy, wfThmVal) ←
      withLocalDeclD `var1 varSortExpr fun var1 =>
      withLocalDeclD `var2 varSortExpr fun var2 =>
      withLocalDeclD `fn1 fnSortExpr fun fn1 =>
      withLocalDeclD `fn2 fnSortExpr fun fn2 => do
        let wfCtx : WfCtx := {
          varTemplate := varFVar
          fnTemplate := fnFVar
          var1, var2, fn1, fn2
        }
        let relPf ← synthQFnsRel wfCtx [] qfnsTemplate
        let lamPf ← mkLambdaFVars #[var1, var2, fn1, fn2] relPf
        let wfProp := mkApp3 (mkConst ``QFns.Wf) argTy retTy (mkAppN (mkConst pkgName) paramVars)
        return (← mkForallFVars paramVars wfProp, ← mkLambdaFVars paramVars lamPf)
    addPkgThm wfName wfThmTy wfThmVal
    return {
      defName := pkgName
      interpThmName := interpName
      wfThmName := wfName
      argTy := argTy
      retTy := retTy
    }

/-! ### 5. Command Elaborators (`quartz_package!` and `quartz_package! module`) -/

@[command_elab quartzPackageFnCmd]
def elabQuartzPackageFn : CommandElab := fun stx => do
  match stx with
  | `(quartz_package! $pkgId:ident $[$binders:bracketedBinder]* from $origStx:term) =>
    let isPub ← detectPublicScope
    liftTermElabM do
      Term.elabBinders binders fun paramVars => do
        let _ ← emitMonomorphizedPkg pkgId.getId isPub paramVars origStx
        pure ()
  | _ => throwUnsupportedSyntax

@[command_elab quartzPackageModCmd]
def elabQuartzPackageMod : CommandElab := fun stx => do
  match stx with
  | `(quartz_package! module $modId:ident $[$binders:bracketedBinder]* where
        | init := $initStx:term
        | step := $stepStx:term
        $[$badsOpt?:qpkgBadsClause]?) =>
    let isPub ← detectPublicScope
    let badTerms : Array Term ← match badsOpt? with
      | none => pure #[]
      | some clause =>
        match clause with
        | `(qpkgBadsClause| | bads := [$[$bs:term],*]) => pure bs
        | _ => throwErrorAt clause "quartz_package! module: invalid `bads` clause"
    let modShort := modId.getId
    let modStr := modShort.toString
    liftTermElabM <| withoutExporting do
      Term.elabBinders binders fun paramVars => do
        let stepPkg ← emitMonomorphizedPkg (Name.mkSimple s!"{modStr}_step")
          isPub paramVars stepStx
        -- Decompose `stepPkg.argTy = .pair State In` and `stepPkg.retTy = .pair State Out`
        let argW ← whnfQ stepPkg.argTy
        let retW ← whnfQ stepPkg.retTy
        let (stateTy, inTy) ←
          match_expr argW with
          | QType.pair stT inT => pure (stT, inT)
          | _ =>
            throwError
              "quartz_package! module: `step` input must be `QType.pair State In`, got {argW}"
        let (stateTyOut, outTy) ←
          match_expr retW with
          | QType.pair stT outT => pure (stT, outT)
          | _ =>
            throwError
              "quartz_package! module: `step` output must be `QType.pair State Out`, got {retW}"
        unless ← isDefEq stateTy stateTyOut do
          throwError
            "quartz_package! module: `step` state input ({stateTy}) != output ({stateTyOut})"
        -- Elaborate `init : QResetTree stateTy`
        let initExpTy := mkApp (mkConst ``QResetTree) stateTy
        let initExpr ← Term.elabTerm initStx (some initExpTy)
        Term.synthesizeSyntheticMVarsNoPostponing
        let initExpr ← instantiateMVars initExpr
        -- Monomorphize each bad predicate
        let mut badPkgs : Array EmittedPkg := #[]
        for i in [:badTerms.size] do
          let bp ← emitMonomorphizedPkg (Name.mkSimple s!"{modStr}_bad_{i}")
            isPub paramVars badTerms[i]!
          badPkgs := badPkgs.push bp
        -- Construct `bads : List (∀ var fn, QFns var fn (.pair stateTy inTy) .bool)`
        let badElemTy :=
          Expr.forallE `var varSortExpr
            (Expr.forallE `fn fnSortExpr
              (mkApp4 (mkConst ``QFns) (.bvar 1) (.bvar 0)
                (mkApp2 (mkConst ``QType.pair) stateTy inTy)
                (mkConst ``QType.bool)) .default) .default
        let badsListExpr := badPkgs.toList.foldr
          (fun bp acc =>
            mkApp3 (mkConst ``List.cons [Level.one]) badElemTy
              (mkAppN (mkConst bp.defName) paramVars) acc)
          (mkApp (mkConst ``List.nil [Level.one]) badElemTy)
        -- Emit `def <ModName> : QSeqModule inTy stateTy outTy`
        let ns ← getCurrNamespace
        let env ← getEnv
        let mkNm (s : Name) : Name :=
          let pub := ns ++ s
          if isPub then pub else mkPrivateName env pub
        let modDefName := mkNm modShort
        let modWfName := mkNm (Name.mkSimple s!"{modStr}_wf")
        let modValBody := mkApp7 (mkConst ``QSeqModule.mk)
          inTy stateTy outTy (mkStrLit modStr) initExpr
          (mkAppN (mkConst stepPkg.defName) paramVars) badsListExpr
        let modTy := mkApp3 (mkConst ``QSeqModule) inTy stateTy outTy
        addPkgDef modDefName
          (← mkForallFVars paramVars modTy)
          (← mkLambdaFVars paramVars modValBody)
          isPub
        -- Emit `theorem <ModName>_wf : <ModName>.Wf` (never `@[expose]`, zero axioms!)
        let stepWfApp := mkAppN (mkConst stepPkg.wfThmName) paramVars
        let badsWfProof := badPkgs.toList.foldr
          (fun bp (accList, accPf) =>
            let bApp := mkAppN (mkConst bp.defName) paramVars
            let bWf := mkAppN (mkConst bp.wfThmName) paramVars
            let pf := mkApp6 (mkConst ``QSeqModule.wf_bads_cons)
              inTy stateTy bApp accList bWf accPf
            (mkApp3 (mkConst ``List.cons [Level.one]) badElemTy bApp accList, pf))
          (mkApp (mkConst ``List.nil [Level.one]) badElemTy,
           mkApp2 (mkConst ``QSeqModule.wf_bads_nil) inTy stateTy)
          |>.2
        let modWfProp := mkApp4 (mkConst ``QSeqModule.Wf)
          inTy stateTy outTy (mkAppN (mkConst modDefName) paramVars)
        let stepWfProp := mkApp3 (mkConst ``QFns.Wf)
          (mkApp2 (mkConst ``QType.pair) stateTy inTy)
          (mkApp2 (mkConst ``QType.pair) stateTy outTy)
          (mkAppN (mkConst stepPkg.defName) paramVars)
        let badsWfProp ← inferType badsWfProof
        let modWfValBody := mkApp4 (mkConst ``And.intro)
          stepWfProp badsWfProp stepWfApp badsWfProof
        addPkgThm modWfName
          (← mkForallFVars paramVars modWfProp)
          (← mkLambdaFVars paramVars modWfValBody)
  | _ => throwUnsupportedSyntax

end LeanQbe.T.Examples.Quartz.Elab

end
