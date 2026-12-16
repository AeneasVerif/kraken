module

public import LeanQbe.T.NotationSugar
public meta import LeanQbe.T.NotationSugar

/-!
# QBE-style typed notation (`tqbe` / `tqbe_def`) for `LeanQbe.T`

Statement, control-flow sugar (`loop`, `break`, `continue`, `check`, `switch`), top-level `tqbe`
term elaborators, and `tqbe_def` command elaborator, building on `LeanQbe.T.NotationSugar`.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

namespace LeanQbe.T.Notation

public section

/-- Indirect-call statement syntax (`call_table ⟨tbl⟩[%idx](args)`). -/
syntax (name := tqbeStmtCallTableTy) (priority := high)
    tqbe_opt_param,+ " =" noWs tqbe_ty &"call_table" ppSpace "⟨" term "⟩"
    "[" tqbe_arg "]" "(" tqbe_arg,* ")" : tqbe_stmt
syntax (name := tqbeStmtCallTable) (priority := high)
    tqbe_opt_param,+ " = " &"call_table" ppSpace "⟨" term "⟩"
    "[" tqbe_arg "]" "(" tqbe_arg,* ")" : tqbe_stmt
syntax (name := tqbeStmtVoidCallTable) (priority := high)
    &"call_table" ppSpace "⟨" term "⟩" "[" tqbe_arg "]" "(" tqbe_arg,* ")" : tqbe_stmt

/-- Read-only data symbol address syntax (`%p =l roaddr $sym` or `%p =l roaddr ⟨symExpr⟩`). -/
syntax (name := tqbeStmtRoaddrSymTy) (priority := high)
    tqbe_opt_param " =" noWs tqbe_ty &"roaddr" ppSpace tqbe_sym : tqbe_stmt
syntax (name := tqbeStmtRoaddrSym) (priority := high)
    tqbe_opt_param " = " &"roaddr" ppSpace tqbe_sym : tqbe_stmt
syntax (name := tqbeStmtRoaddrSpliceTy) (priority := high)
    tqbe_opt_param " =" noWs tqbe_ty &"roaddr" ppSpace "⟨" term "⟩" : tqbe_stmt
syntax (name := tqbeStmtRoaddrSplice) (priority := high)
    tqbe_opt_param " = " &"roaddr" ppSpace "⟨" term "⟩" : tqbe_stmt

/-- A code fragment (`Expr V L rs`, or `Func [] rs` if expected type is `Func`). -/
syntax (name := tqbeTermBlock) "tqbe " "{" tqbe_stmt* "}" : term
/-- A nullary function (`Func [] rs`) or fragment with explicit return types. -/
syntax (name := tqbeTermRets) "tqbe " "-> " tqbe_rets " {" tqbe_stmt* "}" : term
/-- A typed function (`Func as rs` or `Tup V as → Expr V L rs`). -/
syntax (name := tqbeTermFunc)
    "tqbe" "(" tqbe_opt_param,* ")" (" -> " tqbe_rets)? " {" tqbe_stmt* "}" : term
/-- A named typed function (`Fn`). -/
syntax (name := tqbeTermFn)
    "tqbe " tqbe_sym "(" tqbe_opt_param,* ")" (" -> " tqbe_rets)? " {" tqbe_stmt* "}" : term

/-- Define a typed IR function directly in the kernel, bypassing `addPreDefinitions` and code
generation (recommended for large proof-only programs when codegen is not needed). -/
syntax (name := tqbeDefCmd) (docComment)? "tqbe_def " ident (" : " term)? " := " term : command

end

meta section

open Lean Elab Command Term Meta

@[noinline] private def failAt {α : Type} (stx : Syntax) (msg : String) : TermElabM α :=
  throw (.error stx (MessageData.ofFormat msg))

@[noinline] private def failAtExpr {α : Type} (stx : Syntax) (pre : String) (e : Lean.Expr)
    (post : String := "") : TermElabM α :=
  let md := MessageData.ofFormat pre ++ indentExpr e ++
    (if post.isEmpty then .nil else MessageData.ofFormat post)
  throw (.error stx md)

@[noinline] private def instExpr (e : Lean.Expr) : TermElabM Lean.Expr := do
  if !e.hasMVar then return e
  let mctx ← getMCtx
  let (e', mctx') := Lean.instantiateMVarsCore mctx e
  setMCtx mctx'
  return e'

@[noinline] private def mkExprC (s : String) : Lean.Expr :=
  Lean.mkConst (.str (.str (.str (.str .anonymous "LeanQbe") "T") "Expr") s)

@[noinline] private def mkBlocksC (s : String) : Lean.Expr :=
  Lean.mkConst (.str (.str (.str (.str .anonymous "LeanQbe") "T") "Blocks") s)

@[noinline] private def mkQbeTC (s : String) : Lean.Expr :=
  Lean.mkConst (.str (.str (.str .anonymous "LeanQbe") "T") s)

@[noinline] private def mkExprJump (ctx : Ctx) (sigExpr target argsTup : Lean.Expr) : Lean.Expr :=
  mkApp6 (mkExprC "jump") ctx.V ctx.L ctx.rsExpr sigExpr target argsTup

@[noinline] private def mkExprJnz (ctx : Ctx) (cArg tExpr eExpr : Lean.Expr) : Lean.Expr :=
  mkApp6 (mkExprC "jnz") ctx.V ctx.L ctx.rsExpr cArg tExpr eExpr

@[noinline] private def mkExprGroup (ctx : Ctx) (sigExpr bodiesLam entryLam : Lean.Expr) :
    Lean.Expr :=
  mkApp6 (mkExprC "group") ctx.V ctx.L ctx.rsExpr sigExpr bodiesLam entryLam

@[noinline] private def mkSingleBlockGroup (ctxGrp : Ctx) (sigExpr bLam : Lean.Expr) :
    Lean.Expr :=
  let nilSig := listLit listTyConst []
  let nilBs := mkApp3 (mkBlocksC "nil") ctxGrp.V ctxGrp.L ctxGrp.rsExpr
  mkAppN (mkBlocksC "cons") #[ctxGrp.V, ctxGrp.L, ctxGrp.rsExpr, sigExpr, nilSig, bLam, nilBs]

private def optIdentArg (opt : Syntax) : Option Ident :=
  if opt.getNumArgs == 2 then some ⟨opt.getArg 1⟩ else none

private def optParenSepArgs (opt : Syntax) : Array Syntax :=
  if opt.getNumArgs == 3 then (opt.getArg 1).getSepArgs else #[]

private def toArgArr (xs : Array Syntax) : Array (TSyntax `tqbe_arg) :=
  xs.map fun s =>
    if s.isOfKind nullKind && s.getNumArgs == 1 then ⟨s.getArg 0⟩ else ⟨s⟩

private def toOptParamArr (xs : Array Syntax) : Array (TSyntax `tqbe_opt_param) :=
  xs.map (⟨·⟩)

private def toLoopParamArr (xs : Array Syntax) : Array (TSyntax `tqbe_loop_param) :=
  xs.map (⟨·⟩)

private def toMargArr (xs : Array Syntax) : Array (TSyntax `tqbe_marg) :=
  xs.map (⟨·⟩)

/-! ## Statement, group, and control-flow sugar elaboration -/

private def contTy (ctx : Ctx) : List Lean.Expr → Lean.Expr
  | [] => ctx.exprTy
  | t :: ts => .forallE `x (mkApp ctx.V t) (contTy ctx ts) .default

private def checkUniqueBinders (stx : Syntax) (names : List Name) : TermElabM Unit :=
  let rec go (seen : NameSet) : List Name → TermElabM Unit
    | [] => pure ()
    | nm :: rest => do
      if nm != `_ && nm != Name.anonymous then
        if seen.contains nm then
          failAt stx s!"tqbe: duplicate binder name `%{nm}`"
        go (seen.insert nm) rest
      else
        go seen rest
  go {} names

private def parseLhsBinders (ps : Array (TSyntax `tqbe_opt_param)) :
    TermElabM (List (Name × Option Lean.Expr)) := do
  let rec go : List (TSyntax `tqbe_opt_param) → List (Name × Option Lean.Expr) →
      TermElabM (List (Name × Option Lean.Expr))
    | [], accRev => pure accRev.reverse
    | p :: rest, accRev => do
      let (nm, tyStx?) ← parseOptParam p
      let ty? ← match tyStx? with
        | some ts => some <$> elabTy ts
        | none => pure none
      go rest ((nm, ty?) :: accRev)
  let res ← go ps.toList []
  if h : 0 < ps.size then
    checkUniqueBinders ps[0].raw (res.map (·.1))
  pure res

private def requireBinderTys (stx : Syntax) (msgPrefix : String) :
    List (Name × Option Lean.Expr) → List (Name × Lean.Expr) →
    TermElabM (List (Name × Lean.Expr))
  | [], accRev => pure accRev.reverse
  | (nm, ty?) :: rest, accRev => do
    let some ty := ty? | failAt stx s!"{msgPrefix}`%{nm}` requires a type annotation `:ty`"
    requireBinderTys stx msgPrefix rest ((nm, ty) :: accRev)

private def unpackPairTys (stx : Syntax) : Nat → Lean.Expr → TermElabM (List Lean.Expr)
  | 0, _ => pure []
  | 1, t => pure [t]
  | n + 1, t => do
    match ← toTyShape t with
    | .pair _ _ a b => return a :: (← unpackPairTys stx n b)
    | _ => failAt stx "tqbe: `=` result annotation count does not match LHS binders"

private def checkZippedBinders (stx : Syntax) :
    List (Name × Option Lean.Expr) → List Lean.Expr → List (Name × Lean.Expr) →
    TermElabM (List (Name × Lean.Expr))
  | [], _, accRev => pure accRev.reverse
  | _, [], accRev => pure accRev.reverse
  | (x, t?) :: xs, rt :: rts, accRev => do
    if let some t := t? then checkTyEq stx rt t
    checkZippedBinders stx xs rts ((x, rt) :: accRev)

/-- Resolve `=ty` vs LHS binder types for `call` results. -/
private def resolveCallResultTys (stx : Syntax) (lhs : List (Name × Option Lean.Expr))
    (opResTy? : Option Lean.Expr) : TermElabM (List (Name × Lean.Expr)) := do
  match opResTy?, lhs with
  | some rt, [(x, some t)] => checkTyEq stx rt t; return [(x, rt)]
  | some rt, [(x, none)] => return [(x, rt)]
  | some rt, _ =>
    let rts ← unpackPairTys stx lhs.length rt
    checkZippedBinders stx lhs rts []
  | none, _ =>
    let rec go : List (Name × Option Lean.Expr) → List (Name × Lean.Expr) →
        TermElabM (List (Name × Lean.Expr))
      | [], accRev => pure accRev.reverse
      | (x, t?) :: rest, accRev => do
        let some t := t? | failAt stx s!"tqbe: call result `%{x}` requires a type annotation"
        go rest ((x, t) :: accRev)
    go lhs []

private def parseGroupParams (ps : Array (TSyntax `tqbe_opt_param)) :
    TermElabM (List (Name × Lean.Expr)) := do
  let rec go : List (TSyntax `tqbe_opt_param) → List (Name × Lean.Expr) →
      TermElabM (List (Name × Lean.Expr))
    | [], accRev => pure accRev.reverse
    | p :: rest, accRev => do
      let (nm, ty?) ← parseOptParam p
      let some tyStx := ty?
        | failAt p.raw s!"tqbe: block parameter `%{nm}` requires a type annotation `:ty`"
      let ty ← elabTy tyStx
      go rest ((nm, ty) :: accRev)
  let res ← go ps.toList []
  if h : 0 < ps.size then
    checkUniqueBinders ps[0].raw (res.map (·.1))
  pure res

private def elabLoopInit (ctx : Ctx) (lp : TSyntax `tqbe_loop_param) :
    TermElabM (Name × Lean.Expr × TSyntax `tqbe_arg) := do
  let raw := lp.raw
  match tqbeKind raw with
  | "tqbeLoopParamIdent" =>
    let x := raw.getArg 1
    let opt := raw.getArg 2
    let init : TSyntax `tqbe_arg := ⟨raw.getArg 4⟩
    if opt.getNumArgs == 2 then
      return (x.getId, ← elabTy ⟨opt.getArg 1⟩, init)
    else
      let some ty ← peekArgTy? ctx init
        | failAt raw s!"tqbe: loop parameter `%{x.getId}` requires a type annotation `:ty`"
      return (x.getId, ty, init)
  | "tqbeLoopParamWild" =>
    let opt := raw.getArg 2
    let init : TSyntax `tqbe_arg := ⟨raw.getArg 4⟩
    if opt.getNumArgs == 2 then
      return (`_, ← elabTy ⟨opt.getArg 1⟩, init)
    else
      let some ty ← peekArgTy? ctx init
        | failAt raw "tqbe: loop parameter `%_` requires a type annotation `:ty`"
      return (`_, ty, init)
  | _ => failAt raw "tqbe: expected `%x:ty = init` in loop header"

private inductive SwitchArmKey
  | bool (b : Bool)
  | bits (val : Int)

private def switchArmKeyEq : SwitchArmKey → SwitchArmKey → Bool
  | .bool a, .bool b => a == b
  | .bits a, .bits b => a == b
  | _, _ => false

private def hasSwitchKey (key : SwitchArmKey) : List SwitchArmKey → Bool
  | [] => false
  | k :: rest => if switchArmKeyEq k key then true else hasSwitchKey key rest

private def parseSwitchLitGo (scrutShape : TyShape) (scrutTy : Lean.Expr) :
    Nat → Syntax → TermElabM SwitchArmKey
  | 0, pat => failAt pat "tqbe: switch pattern nesting depth exceeded"
  | fuel + 1, pat => do
    match tqbeKind pat with
    | "tqbeArgNum" =>
      let k := (pat.getArg 0).toNat
      match scrutShape with
      | .bool =>
        if k == 0 then return .bool false
        else if k == 1 then return .bool true
        else failAt pat s!"tqbe: invalid bool literal {k} (expected true, false, 0, or 1)"
      | .bits n? _ =>
        if let some w := n? then
          checkBitsNatRange pat scrutTy w k
        return .bits (k : Int)
      | _ => failAtExpr pat "tqbe: `switch` literal not valid for type" scrutTy
    | "tqbeArgNeg" =>
      let k := (pat.getArg 1).toNat
      match scrutShape with
      | .bits n? _ =>
        if k == 0 then
          failAtExpr pat "tqbe: negative literal -0 not valid for type" scrutTy
        if let some w := n? then
          checkBitsNegRange pat scrutTy w k
          if w ≤ 4096 then
            return .bits ((2 ^ w - k : Nat) : Int)
        return .bits (-(k : Int))
      | _ => failAtExpr pat s!"tqbe: negative literal -{k} not valid for type" scrutTy
    | "tqbeArgTrue" =>
      match scrutShape with
      | .bool => return .bool true
      | _ => failAtExpr pat "tqbe: boolean literal `true` not valid for type" scrutTy
    | "tqbeArgFalse" =>
      match scrutShape with
      | .bool => return .bool false
      | _ => failAtExpr pat "tqbe: boolean literal `false` not valid for type" scrutTy
    | "tqbeArgParenAnn" =>
      let ty' ← elabTy ⟨pat.getArg 3⟩
      checkTyEq pat scrutTy ty'
      parseSwitchLitGo scrutShape scrutTy fuel (pat.getArg 1)
    | "tqbeArgAnn" =>
      let ty' ← elabTy ⟨pat.getArg 2⟩
      checkTyEq pat scrutTy ty'
      parseSwitchLitGo scrutShape scrutTy fuel (pat.getArg 0)
    | _ =>
      failAt pat
        "tqbe: `switch` arm pattern must be a literal (`n`, `-n`, `true`, `false`, or `_`)"

private def elabBreakTarget (ctx : Ctx) (stx : Syntax) (l : Option Ident)
    (args : Array (TSyntax `tqbe_arg)) : TermElabM Lean.Expr := do
  if let some lbl := l then
    match ctx.labels.find? lbl.getId with
    | some lb =>
      match lb.role with
      | .loopBreak =>
        let argsTup ← elabArgListWithSig ctx lbl lb.sig args
        return mkExprJump ctx lb.sigExpr (ctx.ref lb.lvl lb.proj?) argsTup
      | .loopHeader =>
        failAt lbl (s!"tqbe: `break @{lbl.getId}` targets loop header @{lbl.getId}, " ++
          s!"not a loop break label (use `continue @{lbl.getId}`)")
      | .normal =>
        failAt lbl (s!"tqbe: `break @{lbl.getId}` targets non-loop label @{lbl.getId} " ++
          s!"(use `jmp @{lbl.getId}`)")
    | none =>
      failAt lbl s!"tqbe: unknown loop break label @{lbl.getId}"
  else
    let some (lvl, proj?, sig, sigExpr) := ctx.breakTarget
      | failAt stx ("tqbe: `break` has no enclosing loop continuation " ++
          "(use `@label` or follow loop with statements)")
    let argsTup ← elabArgListWithSig ctx stx sig args
    return mkExprJump ctx sigExpr (ctx.ref lvl proj?) argsTup

private def elabContTarget (ctx : Ctx) (stx : Syntax) (l : Option Ident)
    (args : Array (TSyntax `tqbe_arg)) : TermElabM Lean.Expr := do
  if let some lbl := l then
    match ctx.labels.find? lbl.getId with
    | some lb =>
      match lb.role with
      | .loopHeader =>
        let argsTup ← elabArgListWithSig ctx lbl lb.sig args
        return mkExprJump ctx lb.sigExpr (ctx.ref lb.lvl lb.proj?) argsTup
      | .loopBreak =>
        failAt lbl (s!"tqbe: `continue @{lbl.getId}` targets loop break label @{lbl.getId}, " ++
          s!"not a loop header (use `break @{lbl.getId}`)")
      | .normal =>
        failAt lbl (s!"tqbe: `continue @{lbl.getId}` targets non-loop label @{lbl.getId} " ++
          s!"(use `jmp @{lbl.getId}`)")
    | none =>
      failAt lbl s!"tqbe: unknown loop header label @{lbl.getId}"
  else
    let some (lvl, proj?, sig, sigExpr) := ctx.contTarget
      | failAt stx "tqbe: `continue` outside of a `loop`"
    let argsTup ← elabArgListWithSig ctx stx sig args
    return mkExprJump ctx sigExpr (ctx.ref lvl proj?) argsTup

@[noinline] private def elabJumpTarget (ctx : Ctx) (l : Ident)
    (args : Array (TSyntax `tqbe_arg)) : TermElabM Lean.Expr := do
  match ctx.labels.find? l.getId with
  | some lb =>
    let argsTup ← elabArgListWithSig ctx l lb.sig args
    return mkExprJump ctx lb.sigExpr (ctx.ref lb.lvl lb.proj?) argsTup
  | none =>
    let le ← elabTerm l none
    synthesizeSyntheticMVarsNoPostponing
    let le ← instExpr le
    let some tsExpr ← isLApp? ctx.L (← inferType le)
      | failAt l s!"tqbe: unknown label @{l.getId}"
    let tsExpr ← instExpr tsExpr
    match ← extractTyList? tsExpr with
    | some tsList =>
      let argsTup ← elabArgListWithSig ctx l tsList args
      return mkExprJump ctx tsExpr (ctx.abstract le) argsTup
    | none =>
      unless args.isEmpty do
        failAt l
          s!"tqbe: symbolic label @{l.getId} with non-empty arguments; add explicit jump"
      unless ← isDefEq tsExpr (listLit tyConst []) do
        failAtExpr l
          s!"tqbe: cannot jump without arguments to symbolic label @{l.getId} of type" tsExpr
      return mkExprJump ctx tsExpr (ctx.abstract le) punitVal

private def elabContCurried (elabBody : Ctx → List Syntax → TermElabM Lean.Expr) (ctx : Ctx)
    (ps : List (Name × Lean.Expr)) (rest : List Syntax) : TermElabM Lean.Expr :=
  match ps with
  | [] => elabBody ctx rest
  | (x, ty) :: restPs =>
    withLoadBinder ctx x ty fun ctx' => elabContCurried elabBody ctx' restPs rest

@[noinline] private def elabTarget (elabBody : Ctx → List Syntax → TermElabM Lean.Expr)
    (ctx : Ctx) (tgt : Syntax) : TermElabM Lean.Expr := do
  match tqbeKind tgt with
  | "tqbeTgtJump" =>
    elabJumpTarget ctx ⟨tgt.getArg 1⟩ (toArgArr (optParenSepArgs (tgt.getArg 2)))
  | "tqbeTgtBlock" => elabBody ctx (tgt.getArg 1).getArgs.toList
  | "tqbeTgtBreak" =>
    elabBreakTarget ctx tgt (optIdentArg (tgt.getArg 1))
      (toArgArr (optParenSepArgs (tgt.getArg 2)))
  | "tqbeTgtCont" =>
    elabContTarget ctx tgt (optIdentArg (tgt.getArg 1))
      (toArgArr (optParenSepArgs (tgt.getArg 2)))
  | _ => failAt tgt "tqbe: unsupported target"

private def buildGroupBlocks (elabBody : Ctx → List Syntax → TermElabM Lean.Expr) (ctx' : Ctx) :
    List (Name × List (Name × Lean.Expr) × List Syntax) → TermElabM (Lean.Expr × Lean.Expr)
  | [] =>
    return (listLit listTyConst [], mkApp3 (mkBlocksC "nil") ctx'.V ctx'.L ctx'.rsExpr)
  | (_, ps, body) :: more => do
    let ts := ps.map (·.2)
    let tsExpr := listLit tyConst ts
    let bLam ← withTupleVars ctx' ps fun ctxBody => elabBody ctxBody body
    let (moreSigExpr, bsTail) ← buildGroupBlocks elabBody ctx' more
    let bs := mkAppN (mkBlocksC "cons")
      #[ctx'.V, ctx'.L, ctx'.rsExpr, tsExpr, moreSigExpr, bLam, bsTail]
    return (mkApp3 (Lean.mkConst ``List.cons [.zero]) listTyConst tsExpr moreSigExpr, bs)

@[noinline] private def elabGroup (elabBody : Ctx → List Syntax → TermElabM Lean.Expr)
    (ctx : Ctx) (stx : Syntax) (grp : List (Name × List (Name × Lean.Expr) × List Syntax))
    (rest : List Syntax) : TermElabM Lean.Expr := do
  if rest.isEmpty then
    failAt stx "tqbe: label group must be followed by entry statements"
  let labelSpecs := grp.map fun (lName, ps, _) =>
    let ts := ps.map (·.2)
    (some lName, ts, listLit tyConst ts, LabelRole.normal)
  let sigExpr := listLit listTyConst (labelSpecs.map (·.2.2.1))
  let bodiesLam ← withGroupLabels ctx labelSpecs fun ctx' => do
    let (_, bsExpr) ← buildGroupBlocks elabBody ctx' grp
    return bsExpr
  let entryLam ← withGroupLabels ctx labelSpecs fun ctx' => elabBody ctx' rest
  return mkExprGroup ctx sigExpr bodiesLam entryLam

private def parseLoopInits (ctx : Ctx) :
    List (TSyntax `tqbe_loop_param) → List (Name × Lean.Expr × TSyntax `tqbe_arg) →
    TermElabM (List (Name × Lean.Expr × TSyntax `tqbe_arg))
  | [], accRev => pure accRev.reverse
  | lp :: rest, accRev => do
    let r ← elabLoopInit ctx lp
    parseLoopInits ctx rest (r :: accRev)

@[noinline] private def elabLoop (elabBody : Ctx → List Syntax → TermElabM Lean.Expr)
    (ctx : Ctx) (stx : Syntax) (lpName? : Option Name)
    (lParams : Array (TSyntax `tqbe_loop_param))
    (brkSpec? : Option (Option Name × List (Name × Lean.Expr)))
    (body : List Syntax) (rest : List Syntax) : TermElabM Lean.Expr := do
  if let (some lpName, some (some bName, _)) := (lpName?, brkSpec?) then
    if bName == lpName then
      failAt stx
        s!"tqbe: loop label @{lpName} and break label @{bName} cannot have the same name"
  if brkSpec?.isSome && rest.isEmpty then
    failAt stx "tqbe: loop with break binder/target requires statements after the loop"
  let lpParsed ← parseLoopInits ctx lParams.toList []
  let lpBinders := lpParsed.map fun (x, t, _) => (x, t)
  checkUniqueBinders stx (lpBinders.map (·.1))
  let lpSig := lpParsed.map (·.2.1)
  let lpSigExpr := listLit tyConst lpSig
  let lpInits := lpParsed.map (·.2.2)
  let hasOuter := !(brkSpec?.isNone && rest.isEmpty)
  let initDepth := ctx.depth + (if hasOuter then 2 else 1)
  let initTup ← elabArgListWithSig { ctx with depth := initDepth } stx lpSig lpInits.toArray
  let mkInnerLoop (ctxIn : Ctx) : TermElabM Lean.Expr := do
    let groupSigExpr := listLit listTyConst [lpSigExpr]
    let lpLvl := ctxIn.depth
    let lpProj := some (0, listTyConst, ctxIn.L, [lpSigExpr])
    let bodiesLam ← withGroupLabels ctxIn [(lpName?, lpSig, lpSigExpr, .loopHeader)] fun cG => do
      let bLam ← withTupleVars cG lpBinders fun ctxBody =>
        let ctxBody' := { ctxBody with contTarget := some (lpLvl, lpProj, lpSig, lpSigExpr) }
        elabBody ctxBody' body
      return mkSingleBlockGroup cG lpSigExpr bLam
    let entryLam ← withGroupLabels ctxIn [(none, lpSig, lpSigExpr, .loopHeader)] fun cE => do
      return mkExprJump cE lpSigExpr (cE.ref lpLvl lpProj) initTup
    return mkExprGroup ctxIn groupSigExpr bodiesLam entryLam
  if !hasOuter then
    mkInnerLoop { ctx with breakTarget := none }
  else
    let (brkName?, brkBinders) := brkSpec?.getD (none, [])
    let brkSig := brkBinders.map (·.2)
    let brkSigExpr := listLit tyConst brkSig
    let outerSigExpr := listLit listTyConst [brkSigExpr]
    let brkLvl := ctx.depth
    let brkProj := some (0, listTyConst, ctx.L, [brkSigExpr])
    let outerBodies ← withGroupLabels ctx [(none, brkSig, brkSigExpr, .normal)] fun cG => do
      let bLam ← withTupleVars cG brkBinders fun ctxRest => elabBody ctxRest rest
      return mkSingleBlockGroup cG brkSigExpr bLam
    let outerEntry ← withGroupLabels ctx [(brkName?, brkSig, brkSigExpr, .loopBreak)] fun cE => do
      let ctxLoop := { cE with breakTarget := some (brkLvl, brkProj, brkSig, brkSigExpr) }
      mkInnerLoop ctxLoop
    return mkExprGroup ctx outerSigExpr outerBodies outerEntry

private def elabSwitchArms (elabBody : Ctx → List Syntax → TermElabM Lean.Expr)
    (scrutStx : TSyntax `tqbe_arg) (scrutShape : TyShape) (scrutTy cmpCode : Lean.Expr)
    (c : Ctx) (seen : List SwitchArmKey) : List Syntax → TermElabM Lean.Expr
  | [] => return mkApp3 (mkExprC "hlt") c.V c.L c.rsExpr
  | arm :: more => do
    match tqbeKind arm with
    | "tqbeSwArmDef" =>
      unless more.isEmpty do
        failAt arm "tqbe: default `_` arm must be last in `switch`"
      elabTarget elabBody c (arm.getArg 2)
    | "tqbeSwArmPat" =>
      let pat := arm.getArg 0
      let tgt := arm.getArg 2
      let key ← parseSwitchLitGo scrutShape scrutTy 256 pat
      if hasSwitchKey key seen then
        failAt pat "tqbe: duplicate `switch` arm literal"
      let (scrutArgC, _) ← elabArg c (some scrutTy) scrutStx
      let (patArgC, _) ← elabArg c (some scrutTy) ⟨pat⟩
      let sig := [scrutTy, scrutTy]
      let rs := [boolTyExpr]
      let sigExpr := listLit tyConst sig
      let rsExpr := listLit tyConst rs
      let opArgs := mkTupElems tyConst (mkArgApp c.V) sig [scrutArgC, patArgC]
      let op := mkApp5 (Lean.mkConst ``LeanQbe.T.Op.mk) c.V rsExpr sigExpr cmpCode opArgs
      let lam ← withTupleVars c [(`_, boolTyExpr)] fun cCond => do
        let condVar := cCond.ref c.depth (some (0, tyConst, cCond.V, [boolTyExpr]))
        let condArg := mkApp3 (Lean.mkConst ``LeanQbe.T.Arg.var) cCond.V boolTyExpr condVar
        let thenE ← elabTarget elabBody cCond tgt
        let elseE ← elabSwitchArms elabBody scrutStx scrutShape scrutTy cmpCode
          cCond (key :: seen) more
        return mkExprJnz cCond condArg thenE elseE
      return mkApp6 (mkExprC "let_") c.V c.L c.rsExpr rsExpr op lam
    | _ => failAt arm "tqbe: invalid switch arm"

@[noinline] private def elabSwitch (elabBody : Ctx → List Syntax → TermElabM Lean.Expr)
    (ctx : Ctx) (scrutStx : TSyntax `tqbe_arg) (arms : List Syntax) : TermElabM Lean.Expr := do
  let (_, scrutTy) ← elabArg ctx none scrutStx
  let mMask := mkApp (Lean.mkConst ``LeanQbe.T.Ty.mask) scrutTy
  unless ← isDefEq mMask boolTyExpr do
    failAtExpr scrutStx.raw "tqbe: `switch` scrutinee must be scalar (got type" scrutTy ")"
  let scrutShape ← toTyShape scrutTy
  match scrutShape with
  | .float _ =>
    failAtExpr scrutStx.raw "tqbe: `switch` does not support floating-point scrutinee" scrutTy
  | .other e =>
    if e.isAppOfArity ``LeanQbe.T.Ty.float 1 then
      failAtExpr scrutStx.raw "tqbe: `switch` does not support floating-point scrutinee" scrutTy
  | _ => pure ()
  let cmpCode := mkApp4 (Lean.mkConst ``LeanQbe.T.OpCode.cmp)
    (Lean.mkConst ``LeanQbe.T.CmpOp.eq) scrutTy boolTyExpr (mkMaskEqRefl boolTyExpr)
  elabSwitchArms elabBody scrutStx scrutShape scrutTy cmpCode ctx [] arms

@[noinline] private def elabCallStmt (elabBody : Ctx → List Syntax → TermElabM Lean.Expr)
    (ctx : Ctx) (s : Syntax) (xs : Array Syntax) (k? : Option Syntax) (f : Syntax)
    (as : Array Syntax) (rest : List Syntax) : TermElabM Lean.Expr := do
  let lhs ← parseLhsBinders (toOptParamArr xs)
  let kt? ← match k? with | some k => some <$> elabTy ⟨k⟩ | none => pure none
  let resBinders ← resolveCallResultTys s lhs kt?
  let (argTys, argsTup) ← elabArgListOpen ctx (toArgArr as)
  let bs := resBinders.map (·.2)
  let asExpr := listLit tyConst argTys
  let bsExpr := listLit tyConst bs
  let hintExpr := Lean.mkConst ``LeanQbe.T.InlineHint.auto
  let lam ← withTupleVars ctx resBinders fun ctx' => elabBody ctx' rest
  return mkAppN (mkExprC "call")
    #[ctx.V, ctx.L, ctx.rsExpr, ← symLit ⟨f⟩, asExpr, bsExpr, argsTup, lam, hintExpr]

@[noinline] private def elabCallTableStmt (elabBody : Ctx → List Syntax → TermElabM Lean.Expr)
    (ctx : Ctx) (s : Syntax) (xs? : Option (Array Syntax)) (k? : Option Syntax)
    (tbl idx : Syntax) (as : Array Syntax) (rest : List Syntax) : TermElabM Lean.Expr := do
  let resBinders ← match xs? with
    | some xs =>
      let lhs ← parseLhsBinders (toOptParamArr xs)
      let kt? ← match k? with | some k => some <$> elabTy ⟨k⟩ | none => pure none
      resolveCallResultTys s lhs kt?
    | none => pure []
  let tblExpr ← elabTermEnsuringType tbl (some (mkQbeTC "CallTable"))
  let (idxArg, _) ← elabArg ctx (some i32TyExpr) ⟨idx⟩
  let (argTys, argsTup) ← elabArgListOpen ctx (toArgArr as)
  let asExpr := listLit tyConst argTys
  let bsExpr := listLit tyConst (resBinders.map (·.2))
  let lam ← withTupleVars ctx resBinders fun ctx' => elabBody ctx' rest
  return mkAppN (mkExprC "callTable")
    #[ctx.V, ctx.L, ctx.rsExpr, tblExpr, asExpr, bsExpr, idxArg, argsTup, lam]

@[noinline] private def elabRoaddrStmt (elabBody : Ctx → List Syntax → TermElabM Lean.Expr)
    (ctx : Ctx) (s x : Syntax) (k? : Option Syntax) (sym : Syntax) (isSplice : Bool)
    (rest : List Syntax) : TermElabM Lean.Expr := do
  let (nm, bt?) ← parseOptParam ⟨x⟩
  if let some k := k? then checkTyEq s (← elabTy ⟨k⟩) i64TyExpr
  if let some bt := bt? then checkTyEq s (← elabTy bt) i64TyExpr
  let symExpr ← if isSplice then
      elabTermEnsuringType sym (some (mkQbeTC "Sym"))
    else
      symLit ⟨sym⟩
  let lam ← withLoadBinder ctx nm i64TyExpr fun ctx' => elabBody ctx' rest
  return mkApp5 (mkExprC "roAddr") ctx.V ctx.L ctx.rsExpr symExpr lam

@[noinline] private def elabLoadStmt (elabBody : Ctx → List Syntax → TermElabM Lean.Expr)
    (ctx : Ctx) (s : Syntax) (xs : Array Syntax) (k? : Option Syntax) (a : Syntax)
    (rest : List Syntax) : TermElabM Lean.Expr := do
  let lhs ← parseLhsBinders (toOptParamArr xs)
  unless lhs.length == 1 do
    failAt s "tqbe: `load` produces exactly 1 result"
  let kt ← match k? with
    | some k =>
      let kt ← elabTy ⟨k⟩
      if let some bt := lhs[0]!.2 then checkTyEq s kt bt
      pure kt
    | none =>
      let some bt := lhs[0]!.2
        | failAt s
            "tqbe: `load` requires a type annotation (e.g. `=l load %p` or `%x:l = load %p`)"
      pure bt
  let (addrArg, _) ← elabArg ctx (some i64TyExpr) ⟨a⟩
  let lam ← withLoadBinder ctx lhs[0]!.1 kt fun ctx' => elabBody ctx' rest
  return mkApp6 (mkExprC "load") ctx.V ctx.L ctx.rsExpr kt addrArg lam

@[noinline] private def elabStoreStmt (elabBody : Ctx → List Syntax → TermElabM Lean.Expr)
    (ctx : Ctx) (t? : Option Syntax) (v a : Syntax) (rest : List Syntax) :
    TermElabM Lean.Expr := do
  let (vArg, vt) ← match t? with
    | some t =>
      let vt ← elabTy ⟨t⟩
      let (va, _) ← elabArg ctx (some vt) ⟨v⟩
      pure (va, vt)
    | none => elabArg ctx none ⟨v⟩
  let (aArg, _) ← elabArg ctx (some i64TyExpr) ⟨a⟩
  let cont ← elabBody ctx rest
  return mkAppN (mkExprC "store") #[ctx.V, ctx.L, ctx.rsExpr, vt, vArg, aArg, cont]

private def mkFreshTyMVars :
    List (Name × Option Lean.Expr) → List Lean.Expr → TermElabM (List Lean.Expr)
  | [], accRev => pure accRev.reverse
  | (_, some t) :: rest, accRev => mkFreshTyMVars rest (t :: accRev)
  | (_, none) :: rest, accRev => do
    let mv ← mkFreshExprMVar (some tyConst)
    mkFreshTyMVars rest (mv :: accRev)

private def resolveMacroBinders (s : Syntax) :
    List (Name × Option Lean.Expr) → List Lean.Expr → List (Name × Lean.Expr) →
    TermElabM (List (Name × Lean.Expr))
  | [], _, accRev => pure accRev.reverse
  | _, [], accRev => pure accRev.reverse
  | (nm, _) :: ps, te :: tes, accRev => do
    let te' ← instExpr te
    if te'.hasExprMVar then
      failAt s s!"tqbe: could not infer type for macro binder `%{nm}` (add `:ty`)"
    resolveMacroBinders s ps tes ((nm, te') :: accRev)

@[noinline] private def elabBindMacroStmt (elabBody : Ctx → List Syntax → TermElabM Lean.Expr)
    (ctx : Ctx) (s : Syntax) (xs : Array Syntax) (f : Ident) (ys : Array Syntax)
    (rest : List Syntax) : TermElabM Lean.Expr := do
  let parsed ← parseLhsBinders (toOptParamArr xs)
  let tyExprs ← mkFreshTyMVars parsed []
  let kTy := contTy ctx tyExprs
  let fnExpr ← withResolvedMacroArgs ctx (toMargArr ys) fun c' ysTerms => do
    let appStx := if ysTerms.isEmpty then (f : Term) else Syntax.mkApp f ysTerms
    let e ← elabTermEnsuringType appStx (Lean.Expr.forallE `k kTy ctx.exprTy .default)
    synthesizeSyntheticMVarsNoPostponing
    let e ← instExpr e
    if e.hasExprMVar then
      failAtExpr s "tqbe: could not elaborate macro call" e
    pure (c'.abstract e)
  let resolvedTys ← resolveMacroBinders s parsed tyExprs []
  let cont ← elabContCurried elabBody ctx resolvedTys rest
  return .app fnExpr cont

private def collectGroupBlocks :
    List Syntax → NameSet → Array (Name × List (Name × Lean.Expr) × List Syntax) →
    TermElabM (Array (Name × List (Name × Lean.Expr) × List Syntax) × List Syntax)
  | [], _, acc => return (acc, [])
  | st :: more, seen, acc => do
    if tqbeKind st == "tqbeStmtBlock" then
      let l := st.getArg 1
      if seen.contains l.getId then
        failAt l s!"tqbe: duplicate label @{l.getId} in group"
      let parsedPs ← parseGroupParams (toOptParamArr (optParenSepArgs (st.getArg 2)))
      let b := (st.getArg 4).getArgs.toList
      collectGroupBlocks more (seen.insert l.getId) (acc.push (l.getId, parsedPs, b))
    else
      return (acc, st :: more)

@[noinline] private def elabTerminatorStmt (elabBody : Ctx → List Syntax → TermElabM Lean.Expr)
    (ctx : Ctx) (s : Syntax) (rest : List Syntax) : TermElabM Lean.Expr := do
  if let r0 :: _ := rest then
    failAt r0 "tqbe: statement after a terminator"
  match tqbeKind s with
  | "tqbeStmtJmp" =>
    elabJumpTarget ctx ⟨s.getArg 2⟩ (toArgArr (optParenSepArgs (s.getArg 3)))
  | "tqbeStmtJnz" =>
    let (cArg, _) ← elabArg ctx (some boolTyExpr) ⟨s.getArg 1⟩
    let tExpr ← elabTarget elabBody ctx (s.getArg 3)
    let eExpr ← elabTarget elabBody ctx (s.getArg 5)
    return mkExprJnz ctx cArg tExpr eExpr
  | "tqbeStmtSwitch" =>
    elabSwitch elabBody ctx ⟨s.getArg 1⟩ (s.getArg 3).getArgs.toList
  | "tqbeStmtBreak" =>
    elabBreakTarget ctx s (optIdentArg (s.getArg 1)) (toArgArr (optParenSepArgs (s.getArg 2)))
  | "tqbeStmtCont" =>
    elabContTarget ctx s (optIdentArg (s.getArg 1)) (toArgArr (optParenSepArgs (s.getArg 2)))
  | "tqbeStmtRet" =>
    let some rsList := ctx.rs?
      | failAt s "tqbe: `ret` requires a concrete return type list `rs`"
    let vsTup ← elabArgListWithSig ctx s rsList (toArgArr (s.getArg 1).getSepArgs)
    return mkApp4 (mkExprC "ret") ctx.V ctx.L ctx.rsExpr vsTup
  | "tqbeStmtExit" =>
    let (argTys, argsTup) ← elabArgListOpen ctx (toArgArr (s.getArg 3).getSepArgs)
    let asExpr := listLit tyConst argTys
    return mkApp6 (mkExprC "exit") ctx.V ctx.L ctx.rsExpr (← symLit ⟨s.getArg 1⟩) asExpr argsTup
  | "tqbeStmtHlt" =>
    return mkApp3 (mkExprC "hlt") ctx.V ctx.L ctx.rsExpr
  | "tqbeStmtSplice" =>
    elabLean ctx (s.getArg 1) ctx.exprTy
  | "tqbeStmtSeq" =>
    elabBody ctx (s.getArg 1).getArgs.toList
  | _ => failAt s "tqbe: unsupported statement"

private def elabStmtsGo : Nat → Ctx → List Syntax → TermElabM Lean.Expr
  | 0, _, _ => throw (.error (Syntax.missing)
      (MessageData.ofFormat "tqbe: statement elaboration depth exceeded"))
  | _ + 1, _, [] =>
    throw (.error Syntax.missing (MessageData.ofFormat
      ("tqbe: block does not end in a terminator " ++
       "(ret, jmp, jnz, switch, exit, hlt, loop, break, continue)")))
  | fuel + 1, ctx, s :: rest => do
    let elabBody := elabStmtsGo fuel
    match tqbeKind s with
    | "tqbeStmtCallTy" =>
      elabCallStmt elabBody ctx s (s.getArg 0).getSepArgs (some (s.getArg 2))
        (s.getArg 4) (s.getArg 6).getSepArgs rest
    | "tqbeStmtCall" =>
      elabCallStmt elabBody ctx s (s.getArg 0).getSepArgs none
        (s.getArg 3) (s.getArg 5).getSepArgs rest
    | "tqbeStmtCallTableTy" =>
      elabCallTableStmt elabBody ctx s (some (s.getArg 0).getSepArgs) (some (s.getArg 2))
        (s.getArg 5) (s.getArg 8) (s.getArg 11).getSepArgs rest
    | "tqbeStmtCallTable" =>
      elabCallTableStmt elabBody ctx s (some (s.getArg 0).getSepArgs) none
        (s.getArg 4) (s.getArg 7) (s.getArg 10).getSepArgs rest
    | "tqbeStmtRoaddrSymTy" =>
      elabRoaddrStmt elabBody ctx s (s.getArg 0) (some (s.getArg 2)) (s.getArg 4) false rest
    | "tqbeStmtRoaddrSym" =>
      elabRoaddrStmt elabBody ctx s (s.getArg 0) none (s.getArg 3) false rest
    | "tqbeStmtRoaddrSpliceTy" =>
      elabRoaddrStmt elabBody ctx s (s.getArg 0) (some (s.getArg 2)) (s.getArg 5) true rest
    | "tqbeStmtRoaddrSplice" =>
      elabRoaddrStmt elabBody ctx s (s.getArg 0) none (s.getArg 4) true rest
    | "tqbeStmtLoadTy" =>
      elabLoadStmt elabBody ctx s (s.getArg 0).getSepArgs (some (s.getArg 2)) (s.getArg 4) rest
    | "tqbeStmtLoadComma" =>
      elabLoadStmt elabBody ctx s (s.getArg 0).getSepArgs (some (s.getArg 3)) (s.getArg 5) rest
    | "tqbeStmtLoad" =>
      elabLoadStmt elabBody ctx s (s.getArg 0).getSepArgs none (s.getArg 3) rest
    | "tqbeStmtOpTy" =>
      let lhs ← parseLhsBinders (toOptParamArr (s.getArg 0).getSepArgs)
      let kt ← elabTy ⟨s.getArg 2⟩
      elabAssignOp ctx lhs (some kt) ⟨s.getArg 3⟩ (toArgArr (s.getArg 4).getSepArgs)
        fun ctx' => elabBody ctx' rest
    | "tqbeStmtOp" =>
      let lhs ← parseLhsBinders (toOptParamArr (s.getArg 0).getSepArgs)
      elabAssignOp ctx lhs none ⟨s.getArg 2⟩ (toArgArr (s.getArg 3).getSepArgs)
        fun ctx' => elabBody ctx' rest
    | "tqbeStmtStoreTy" =>
      elabStoreStmt elabBody ctx (some (s.getArg 1)) (s.getArg 2) (s.getArg 4) rest
    | "tqbeStmtStore" =>
      elabStoreStmt elabBody ctx none (s.getArg 1) (s.getArg 3) rest
    | "tqbeStmtVoidCall" =>
      let (argTys, argsTup) ← elabArgListOpen ctx (toArgArr (s.getArg 3).getSepArgs)
      let asExpr := listLit tyConst argTys
      let bsExpr := listLit tyConst []
      let hintExpr := Lean.mkConst ``LeanQbe.T.InlineHint.auto
      let lam ← withTupleVars ctx [] fun ctx' => elabBody ctx' rest
      return mkAppN (mkExprC "call")
        #[ctx.V, ctx.L, ctx.rsExpr, ← symLit ⟨s.getArg 1⟩, asExpr, bsExpr, argsTup, lam, hintExpr]
    | "tqbeStmtVoidCallTable" =>
      elabCallTableStmt elabBody ctx s none none
        (s.getArg 2) (s.getArg 5) (s.getArg 8).getSepArgs rest
    | "tqbeStmtCheck" =>
      let (cArg, _) ← elabArg ctx (some boolTyExpr) ⟨s.getArg 1⟩
      let tExpr ← elabBody ctx rest
      let eExpr ← elabTarget elabBody ctx (s.getArg 3)
      return mkExprJnz ctx cArg tExpr eExpr
    | "tqbeStmtBindLoop" =>
      let brkParsed ← parseLhsBinders (toOptParamArr (s.getArg 0).getSepArgs)
      let brkBinders ← requireBinderTys s "tqbe: loop break binder " brkParsed []
      let lpName? := (optIdentArg (s.getArg 3)).map (·.getId)
      elabLoop elabBody ctx s lpName? (toLoopParamArr (s.getArg 5).getSepArgs)
        (some (none, brkBinders)) (s.getArg 8).getArgs.toList rest
    | "tqbeStmtLoop" =>
      let lpName? := (optIdentArg (s.getArg 1)).map (·.getId)
      let brkOpt := s.getArg 5
      let brkSpec? ← if brkOpt.getNumArgs == 4 then
          let bId := brkOpt.getArg 2
          let bpElems := optParenSepArgs (brkOpt.getArg 3)
          let bpParsed ← parseLhsBinders (toOptParamArr bpElems)
          let rec reqBp : List (Name × Option Lean.Expr) → List (Name × Lean.Expr) →
              TermElabM (List (Name × Lean.Expr))
            | [], accRev => pure accRev.reverse
            | (nm, ty?) :: more, accRev => do
              let some ty := ty?
                | failAt s s!"tqbe: break target parameter `%{nm}` requires `:ty`"
              reqBp more ((nm, ty) :: accRev)
          let brkBinders ← reqBp bpParsed []
          pure (some (some bId.getId, brkBinders))
        else pure none
      elabLoop elabBody ctx s lpName? (toLoopParamArr (s.getArg 3).getSepArgs)
        brkSpec? (s.getArg 7).getArgs.toList rest
    | "tqbeStmtBindMacro" =>
      elabBindMacroStmt elabBody ctx s (s.getArg 0).getSepArgs ⟨s.getArg 2⟩
        (s.getArg 4).getSepArgs rest
    | "tqbeStmtUseMacro" =>
      let f : Ident := ⟨s.getArg 1⟩
      let fnExpr ← withResolvedMacroArgs ctx (toMargArr (s.getArg 3).getSepArgs) fun c' ysT => do
        let appStx := if ysT.isEmpty then (f : Term) else Syntax.mkApp f ysT
        elabLean c' appStx (Lean.Expr.forallE `k ctx.exprTy ctx.exprTy .default)
      return .app fnExpr (← elabBody ctx rest)
    | "tqbeStmtBlock" =>
      let (grp, tail) ← collectGroupBlocks (s :: rest) {} #[]
      elabGroup elabBody ctx s grp.toList tail
    | _ => elabTerminatorStmt elabBody ctx s rest

private def elabStmts (ctx : Ctx) (stmts : List Syntax) : TermElabM Lean.Expr :=
  elabStmtsGo 65536 ctx stmts

/-! ## Top-level `tqbe` term elaborators and `tqbe_def` command -/

private def extractFuncShape? (expectedType : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr)) := do
  if expectedType.isAppOfArity ``LeanQbe.T.Func 2 then
    return some (expectedType.appFn!.appArg!, expectedType.appArg!)
  let ty ← whnfR expectedType
  if ty.isAppOfArity ``LeanQbe.T.Func 2 then
    return some (ty.appFn!.appArg!, ty.appArg!)
  if ty.isForall then
    let b1 := ty.bindingBody!
    if b1.isForall then
      let b2 := b1.bindingBody!
      if b2.isArrow then
        let dom := b2.bindingDomain!
        let cod := b2.bindingBody!
        if dom.isAppOfArity ``LeanQbe.T.Tup 3 && cod.isAppOfArity ``LeanQbe.T.Expr 3 then
          return some (dom.appArg!, cod.appArg!)
  return none

private def extractExprShape? (expectedType : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  if expectedType.isAppOfArity ``LeanQbe.T.Expr 3 then
    return some
      (expectedType.appFn!.appFn!.appArg!, expectedType.appFn!.appArg!, expectedType.appArg!)
  let ty ← whnfR expectedType
  if ty.isAppOfArity ``LeanQbe.T.Expr 3 then
    return some (ty.appFn!.appFn!.appArg!, ty.appFn!.appArg!, ty.appArg!)
  return none

private def resolveParamsAgainst (stx : Syntax) (ps : Array (TSyntax `tqbe_opt_param))
    (asOpt : Option (List Lean.Expr)) : TermElabM (List (Name × Lean.Expr)) := do
  let parsed ← parseLhsBinders ps
  match asOpt with
  | none => requireBinderTys stx "tqbe: parameter " parsed []
  | some asList =>
    unless parsed.length == asList.length do
      failAt stx s!"tqbe: expected {asList.length} parameter(s), got {parsed.length}"
    checkZippedBinders stx parsed asList []

private def mkInitCtx (V L : Lean.Expr) (rs? : Option (List Lean.Expr)) (rsExpr : Lean.Expr) :
    Ctx :=
  { V, L, rs?, rsExpr, depth := 0, vars := {}, labels := {},
    varFVars := {}, contTarget := none, breakTarget := none }

@[noinline] private def elabFuncTerm (stx : Syntax) (expectedType : Lean.Expr)
    (ps : Array (TSyntax `tqbe_opt_param)) (rets? : Option (TSyntax `tqbe_rets))
    (stmts : Array Syntax) : TermElabM Lean.Expr := do
  let expected ← instExpr expectedType
  let vSort := Lean.Expr.forallE `t tyConst (.sort 1) .default
  let lSort := Lean.Expr.forallE `ts listTyConst (.sort 1) .default
  let expectedWhnf ← whnf expected
  if expectedWhnf.isArrow then
    let dom := expectedWhnf.bindingDomain!
    let cod := expectedWhnf.bindingBody!
    if let some (V, L, rsExpr) ← extractExprShape? cod then
      let rsList? ← extractTyList? rsExpr
      let asOpt ←
        if dom.isAppOfArity ``LeanQbe.T.Tup 3 then
          extractTyList? dom.appArg!
        else
          let domWhnf ← whnfR dom
          if domWhnf.isAppOfArity ``LeanQbe.T.Tup 3 then
            extractTyList? domWhnf.appArg!
          else pure none
      let binders ← resolveParamsAgainst stx ps asOpt
      if let some rStx := rets? then
        let rsFromStx ← elabRets rStx
        checkTyEq stx rsExpr (listLit tyConst rsFromStx)
      let ctx := mkInitCtx V L rsList? rsExpr
      return ← withTupleVars ctx binders fun ctx' => elabStmts ctx' stmts.toList
  let (asOpt, rsOpt) ← match ← extractFuncShape? expected with
    | some (asE, rsE) =>
      let asL ← extractTyList? asE
      let rsL ← extractTyList? rsE
      pure (asL, some (rsL, rsE))
    | none => pure (none, none)
  let binders ← resolveParamsAgainst stx ps asOpt
  let (rsList?, rsExpr) ← match rets?, rsOpt with
    | some rStx, some (rsL?, rsE) =>
      let rGiven ← elabRets rStx
      let rGivenE := listLit tyConst rGiven
      checkTyEq stx rsE rGivenE
      pure (rsL? <|> some rGiven, rsE)
    | some rStx, none =>
      let rGiven ← elabRets rStx
      pure (some rGiven, listLit tyConst rGiven)
    | none, some (rsL?, rsE) => pure (rsL?, rsE)
    | none, none =>
      failAt stx "tqbe: could not infer return type list (add `-> ret_ty` or `: Func as rs`)"
  withLocalDeclD `V vSort fun V =>
  withLocalDeclD `L lSort fun L => do
    let ctx := mkInitCtx V L rsList? rsExpr
    let body ← withTupleVars ctx binders fun ctx' => elabStmts ctx' stmts.toList
    mkLambdaFVars #[V, L] body

@[noinline] private def expectExpectedType (expectedType? : Option Lean.Expr) :
    TermElabM Lean.Expr := do
  Lean.Elab.Term.tryPostponeIfNoneOrMVar expectedType?
  match expectedType? with
  | some ty => pure ty
  | none => mkFreshTypeMVar

@[noinline] private def elabTqbeBlockCore (stx : Syntax) (expectedType? : Option Lean.Expr) :
    TermElabM Lean.Expr := do
  let expected ← instExpr (← expectExpectedType expectedType?)
  let ss := (stx.getArg 2).getArgs
  if let some (V, L, rsExpr) ← extractExprShape? expected then
    let rsList? ← extractTyList? rsExpr
    elabStmts (mkInitCtx V L rsList? rsExpr) ss.toList
  else if let some _ ← extractFuncShape? expected then
    elabFuncTerm stx expected #[] none ss
  else
    failAtExpr stx "tqbe: expected type" expected
      "\nis not `LeanQbe.T.Expr V L rs` or `LeanQbe.T.Func [] rs`"

@[noinline] private def elabTqbeRetsCore (stx : Syntax) (expectedType? : Option Lean.Expr) :
    TermElabM Lean.Expr := do
  let expected ← instExpr (← expectExpectedType expectedType?)
  let rets : TSyntax `tqbe_rets := ⟨stx.getArg 2⟩
  let ss := (stx.getArg 4).getArgs
  if let some (V, L, rsExpr) ← extractExprShape? expected then
    let rsFromStx ← elabRets rets
    checkTyEq stx rsExpr (listLit tyConst rsFromStx)
    elabStmts (mkInitCtx V L (some rsFromStx) rsExpr) ss.toList
  else
    elabFuncTerm stx expected #[] (some rets) ss

@[noinline] private def elabTqbeFuncCore (stx : Syntax) (expectedType? : Option Lean.Expr) :
    TermElabM Lean.Expr := do
  let expected ← expectExpectedType expectedType?
  let ps := toOptParamArr (stx.getArg 2).getSepArgs
  let retsOpt := stx.getArg 4
  let rets? : Option (TSyntax `tqbe_rets) :=
    if retsOpt.getNumArgs == 2 then some ⟨retsOpt.getArg 1⟩ else none
  let ss := (stx.getArg 6).getArgs
  elabFuncTerm stx expected ps rets? ss

@[noinline] private def elabTqbeFnCore (stx : Syntax) : TermElabM Lean.Expr := do
  let sym : TSyntax `tqbe_sym := ⟨stx.getArg 1⟩
  let ps := toOptParamArr (stx.getArg 3).getSepArgs
  let retsOpt := stx.getArg 5
  let rets? : Option (TSyntax `tqbe_rets) :=
    if retsOpt.getNumArgs == 2 then some ⟨retsOpt.getArg 1⟩ else none
  let ss := (stx.getArg 7).getArgs
  let binders ← resolveParamsAgainst stx ps none
  let asExpr := listLit tyConst (binders.map (·.2))
  let rsList ← match rets? with
    | some rStx => elabRets rStx
    | none => pure []
  let rsExpr := listLit tyConst rsList
  let funcExpected := mkApp2 (mkQbeTC "Func") asExpr rsExpr
  let bodyFn ← elabFuncTerm stx funcExpected ps rets? ss
  return mkApp4 (Lean.mkConst ``LeanQbe.T.Fn.mk) (← symLit sym) asExpr rsExpr bodyFn

@[noinline] private def elabTqbeDefCore (stx : Syntax) : CommandElabM Unit := do
  let docOpt := stx.getArg 0
  let doc? : Option (TSyntax `Lean.Parser.Command.docComment) :=
    if docOpt.getNumArgs == 1 then some ⟨docOpt.getArg 0⟩ else none
  let id := stx.getArg 2
  let tyOpt := stx.getArg 3
  let ty? : Option Syntax := if tyOpt.getNumArgs == 2 then some (tyOpt.getArg 1) else none
  let val := stx.getArg 5
  let name := (← getCurrNamespace) ++ id.getId
  liftTermElabM do
    let t ← match ty? with
      | some ty => elabType ty
      | none => mkFreshExprMVar (some (.sort 2))
    let e ← elabTermEnsuringType val t
    synthesizeSyntheticMVarsNoPostponing
    let t ← instExpr (← if ty?.isSome then pure t else inferType e)
    let e ← instExpr e
    if t.hasExprMVar || e.hasExprMVar then
      failAt stx "tqbe_def: could not elaborate completely (add explicit `: Func as rs`)"
    addDecl (.defnDecl {
      name, levelParams := [], type := t, value := e,
      hints := .regular 0, safety := .safe, all := [name]
    })
    enableRealizationsForConst name
    if let some doc := doc? then
      addDocStringCore name (← getDocStringText doc)

@[term_elab tqbeTermBlock] public def elabTqbeBlock : TermElab := fun stx exp? => do
  unless stx.isOfKind ``tqbeTermBlock do throw (.internal unsupportedSyntaxExceptionId)
  elabTqbeBlockCore stx exp?

@[term_elab tqbeTermRets] public def elabTqbeRets : TermElab := fun stx exp? => do
  unless stx.isOfKind ``tqbeTermRets do throw (.internal unsupportedSyntaxExceptionId)
  elabTqbeRetsCore stx exp?

@[term_elab tqbeTermFunc] public def elabTqbeFunc : TermElab := fun stx exp? => do
  unless stx.isOfKind ``tqbeTermFunc do throw (.internal unsupportedSyntaxExceptionId)
  elabTqbeFuncCore stx exp?

@[term_elab tqbeTermFn] public def elabTqbeFn : TermElab := fun stx _ => do
  unless stx.isOfKind ``tqbeTermFn do throw (.internal unsupportedSyntaxExceptionId)
  elabTqbeFnCore stx

@[command_elab tqbeDefCmd] public def elabTqbeDef : CommandElab := fun stx => do
  unless stx.isOfKind ``tqbeDefCmd do throw (.internal unsupportedSyntaxExceptionId)
  elabTqbeDefCore stx

end

end LeanQbe.T.Notation
