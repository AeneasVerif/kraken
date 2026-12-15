/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public meta import Lean
public meta import LeanQbe.T.Examples.Quartz.Syntax

/-!
# Quartz Surface DSL Notation (`Quartz.Elab.Notation`)

Provides ergonomic `quartz_expr:(...)` and `quartz_eexpr:(...)` syntax categories
that elaborate uniformly and zero-overhead into BOTH:
- first-order PHOAS `(QExpr var fn, QEExpr var fn)` (used inside `QFns`), and
- higher-order modular `(QFnExpr var, QFnEExpr var)` (used inside `QFn`),

together with type-directed struct field projection (`r..f`, `r..f1..f2`) and
struct field update (`s..f := v`, `s..f1..f2 := v`) that construct exact
zero-cast `QPath.struct` terms without `NoDup_pf` or runtime field lookups.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option genInjectivity false
set_option genSizeOf false

public section

namespace LeanQbe.T.Examples.Quartz.Elab

/-- Surface syntax category for combinational Quartz expressions (`QExpr` / `QFnExpr`). -/
declare_syntax_cat qexpr (behavior := both)

/-- Surface syntax category for extended Quartz function bodies (`QEExpr` / `QFnEExpr`). -/
declare_syntax_cat qeexpr (behavior := both)

/-- Field-name chain `f1..f2..f3` for struct field updates. -/
declare_syntax_cat qfchain

syntax ident : qfchain
syntax qfchain ".." ident : qfchain

/-- Type-directed struct field projection helper (`r..f`). -/
syntax (name := qfieldGetTerm) "qfield_get% " term:arg " @ " ident : term

/-- Type-directed struct field update helper (`s..f1..f2 := v`). -/
syntax (name := qfieldUpdTerm) "qfield_upd% " term:arg " @ " qfchain " := " term:arg : term

/-- Field assignment `f1.f2 := val` inside `qupd(v with ...)`. -/
declare_syntax_cat qvalUpdAssign
syntax ident " := " term : qvalUpdAssign

/-- Named struct field projection on a denotational Quartz value `v : T.interp`
(e.g. `qget(out.mboxRam0)`, `qget(inp.mboxSram.bbOutQa0)`). Reduces definitionally by `rfl`. -/
syntax:max (name := qvalGetIdentTerm) (priority := high) "qget(" ident ")" : term

/-- Named struct field projection on a compound denotational Quartz value `(e : T.interp)`
(e.g. `qget((stepFn st inp).2.mboxRam0)`). Reduces definitionally by `rfl`. -/
syntax:max (name := qvalGetTerm) "qget(" term:max "." noWs ident ")" : term

/-- Named struct field update on a denotational Quartz value `v : T.interp`
(e.g. `qupd(inp with mboxSram.bbOutQa0 := qa0, mboxSram.bbOutQa1 := qa1)`).
Reduces definitionally by `rfl`. -/
syntax:max (name := qvalUpdTerm)
  "qupd(" term " with " sepBy1(qvalUpdAssign, ", ") ")" : term

/-- Entry point for combinational Quartz expressions (`QExpr` or `QFnExpr`). -/
syntax "quartz_expr:(" qexpr ")" : term

/-- Entry point for extended Quartz function bodies (`QEExpr` or `QFnEExpr`). -/
syntax "quartz_eexpr:(" qeexpr ")" : term

/-! ### `qexpr` Grammar -/

syntax:max "(" qexpr ")" : qexpr
syntax:max "(" qexpr "," qexpr,+ ")" : qexpr
syntax:max "#" ident : qexpr
syntax:max "⟨" term "⟩" : qexpr
syntax:max (priority := high) &"const" noWs "(" term ")" : qexpr
syntax:max (priority := high) &"bits" noWs "(" term "," term ")" : qexpr
syntax:max (priority := high) &"zero" noWs "(" term ")" : qexpr
syntax:max num "#" num : qexpr
syntax:max (priority := high) &"tt" : qexpr
syntax:max (priority := high) &"true" : qexpr
syntax:max (priority := high) &"false" : qexpr
syntax:max (priority := high) &"zext" noWs "(" term "," qexpr ")" : qexpr
syntax:max (priority := high) &"sext" noWs "(" term "," qexpr ")" : qexpr
syntax:max (priority := high) &"slice" noWs "(" qexpr "," term "," term ")" : qexpr
syntax:max (priority := high) &"mul" noWs "(" term "," qexpr "," qexpr ")" : qexpr
syntax:max (priority := high) &"call" ppSpace term:arg "(" qexpr ")" : qexpr
syntax:max (priority := low) ident noWs "(" qexpr ")" : qexpr

syntax:90 qexpr:90 "." noWs num : qexpr
syntax:90 qexpr:90 "." noWs scientific : qexpr
syntax:90 qexpr:90 ".." ident : qexpr
syntax:90 qexpr:90 "[" qexpr "]" : qexpr
syntax:90 qexpr:90 ".[" term "," qexpr "]" : qexpr

syntax:75 "-" qexpr:75 : qexpr
syntax:75 "!" qexpr:75 : qexpr
syntax:75 "~" qexpr:75 : qexpr
syntax:75 &"left" qexpr:75 : qexpr
syntax:75 &"inl" qexpr:75 : qexpr
syntax:75 &"right" qexpr:75 : qexpr
syntax:75 &"inr" qexpr:75 : qexpr

syntax:70 qexpr:70 " * " qexpr:71 : qexpr
syntax:65 qexpr:65 " + " qexpr:66 : qexpr
syntax:65 qexpr:65 " - " qexpr:66 : qexpr
syntax:62 qexpr:62 " ++ " qexpr:63 : qexpr
syntax:60 qexpr:60 " & " qexpr:61 : qexpr
syntax:58 qexpr:58 " ^ " qexpr:59 : qexpr
syntax:56 qexpr:56 " | " qexpr:57 : qexpr
syntax:55 qexpr:55 " << " qexpr:56 : qexpr
syntax:55 qexpr:55 " >> " qexpr:56 : qexpr
syntax:55 qexpr:55 " .>> " qexpr:56 : qexpr

syntax:50 qexpr:50 " == " qexpr:51 : qexpr
syntax:50 qexpr:50 " < " qexpr:51 : qexpr
syntax:50 qexpr:50 " <= " qexpr:51 : qexpr
syntax:50 qexpr:50 " > " qexpr:51 : qexpr
syntax:50 qexpr:50 " >= " qexpr:51 : qexpr
syntax:50 qexpr:50 " .< " qexpr:51 : qexpr
syntax:50 qexpr:50 " .<= " qexpr:51 : qexpr
syntax:50 qexpr:50 " .> " qexpr:51 : qexpr
syntax:50 qexpr:50 " .>= " qexpr:51 : qexpr

syntax:10 "if " qexpr " then " qexpr " else " qexpr : qexpr

/-! ### `qeexpr` Grammar -/

syntax:max "(" qeexpr ")" : qeexpr
syntax:max "⟨" term "⟩" : qeexpr
syntax:50 "return " qexpr : qeexpr
syntax:50 qexpr:max ".." qfchain " := " qexpr : qeexpr
syntax:50 qexpr:max "[" qexpr "]" " := " qexpr : qeexpr
syntax:50 qexpr:max ".[" term "," qexpr "]" " := " qexpr : qeexpr

syntax:10 "let " ident (" : " term)? " := " qexpr "; " qeexpr:10 : qeexpr
syntax:10 "let " ident (" : " term)? " := " qexpr " in " qeexpr:10 : qeexpr
syntax:10 "let " ident (" : " term)? " <- " qeexpr:50 "; " qeexpr:10 : qeexpr
syntax:10 "let " ident (" : " term)? " <- " qeexpr:50 " in " qeexpr:10 : qeexpr
syntax:10 "if " qexpr " then " qeexpr:10 " else " qeexpr:10 : qeexpr
syntax:10 "match " qexpr " with "
  "| " &"left" ident " => " qeexpr:10
  "| " &"right" ident " => " qeexpr:10 : qeexpr
syntax:10 "match " qexpr " with "
  "| " &"inl" ident " => " qeexpr:10
  "| " &"inr" ident " => " qeexpr:10 : qeexpr

end LeanQbe.T.Examples.Quartz.Elab

end

meta section

namespace LeanQbe.T.Examples.Quartz.Elab

open Lean Meta Elab Term

/-! ### Compact Hygiene-Preserving Macro Expanders -/

@[noinline] private def qNs : Name := `LeanQbe.T.Examples.Quartz
@[noinline] private def notationElabNs : Name := Name.str qNs "Elab"
@[noinline] private def qName (a b : String) : Name := Name.str (Name.str qNs a) b
@[noinline] private def qConst (a b : String) : Expr := mkConst (qName a b)
@[noinline] private def isQApp (e : Expr) (a b : String) (n : Nat) : Bool :=
  e.isAppOfArity (qName a b) n

@[noinline] private def kindTag (k : SyntaxNodeKind) : String :=
  match k with | .str p s => if p == notationElabNs then s else "" | _ => ""

@[noinline] private def wrapQExpr (e : Syntax) : Term :=
  ⟨Syntax.node .none (Name.str notationElabNs "termQuartz_expr:(_)")
    #[mkAtom "quartz_expr:(", e, mkAtom ")"]⟩
@[noinline] private def wrapQEExpr (e : Syntax) : Term :=
  ⟨Syntax.node .none (Name.str notationElabNs "termQuartz_eexpr:(_)")
    #[mkAtom "quartz_eexpr:(", e, mkAtom ")"]⟩
@[noinline] private def mkDot (s : String) : Term :=
  ⟨Syntax.node .none ``Lean.Parser.Term.dotIdent #[mkAtom ".", mkIdent (Name.mkSimple s)]⟩
@[noinline] private def mkAppT (fn : Term) (args : Array Term) : Term :=
  ⟨Syntax.node .none ``Lean.Parser.Term.app #[fn.raw, mkNullNode (args.map (·.raw))]⟩
@[noinline] private def mkDot1 (s : String) (a : Term) : Term := mkAppT (mkDot s) #[a]
@[noinline] private def mkDot2 (s : String) (a b : Term) : Term := mkAppT (mkDot s) #[a, b]
@[noinline] private def mkDot3 (s : String) (a b c : Term) : Term := mkAppT (mkDot s) #[a, b, c]
@[noinline] private def mkDot4 (s : String) (a b c d : Term) : Term :=
  mkAppT (mkDot s) #[a, b, c, d]
@[noinline] private def mkNamedArgT (nm : String) (v : Term) : Term :=
  ⟨Syntax.node .none ``Lean.Parser.Term.namedArgument
    #[mkAtom "(", mkIdent (Name.mkSimple nm), mkAtom ":=", v.raw, mkAtom ")"]⟩
@[noinline] private def mkHoleT : Term :=
  ⟨Syntax.node .none ``Lean.Parser.Term.hole #[mkAtom "_"]⟩
@[noinline] private def mkFunT (x : Syntax) (body : Term) : Term :=
  ⟨Syntax.node .none ``Lean.Parser.Term.fun #[mkAtom "fun",
    Syntax.node .none ``Lean.Parser.Term.basicFun
      #[mkNullNode #[x], mkNullNode, mkAtom "=>", body.raw]]⟩
@[noinline] private def mkQId (a b : String) : Term := mkCIdent (qName a b)
@[noinline] private def mkBvConstT (w v : Term) : Term :=
  mkDot2 "const" (mkNamedArgT "t" (mkAppT (mkQId "QType" "bits") #[w]))
    (mkAppT (mkCIdent ``BitVec.ofNat) #[w, v])
@[noinline] private def mkArrPathT : Term :=
  mkAppT (mkQId "QPath" "array") #[mkHoleT, mkQId "QPath" "hole", mkHoleT]
@[noinline] private def mkIdxPairT (i : Syntax) : Term :=
  mkDot3 "binop" (mkQId "QBinop" "mkPair") (wrapQExpr i) (mkDot "tt")

@[noinline] private def mkPairProjT (idx : Nat) (e : Term) (ref : Syntax) : MacroM Term :=
  if idx == 1 then
    let p := mkAppT (mkQId "QPath" "pairL") #[mkQId "QPath" "hole", mkHoleT]
    pure (mkDot3 "get" p e (mkDot "tt"))
  else if idx == 2 then
    let p := mkAppT (mkQId "QPath" "pairR") #[mkHoleT, mkQId "QPath" "hole"]
    pure (mkDot3 "get" p e (mkDot "tt"))
  else Macro.throwErrorAt ref "quartz_expr: pair projection must be `.1` or `.2`"

private def lookupStr (t : String) : List (String × String) → Option String
  | [] => none
  | (k, v) :: rest => if k == t then some v else lookupStr t rest
private def expandQTuple (e1 : Syntax) : List Syntax → MacroM Term
  | [e2] => pure (mkDot3 "binop" (mkQId "QBinop" "mkPair") (wrapQExpr e1) (wrapQExpr e2))
  | e2 :: rest => do
    pure (mkDot3 "binop" (mkQId "QBinop" "mkPair") (wrapQExpr e1) (← expandQTuple e2 rest))
  | [] => Macro.throwUnsupported
@[noinline] private def expandQuartzExpr (e : Syntax) : MacroM Term := do
  let t := kindTag e.getKind
  let a0 := e.getArg 0; let a1 := e.getArg 1; let a2 := e.getArg 2
  if let some op := lookupStr t [("qexpr-_", "opp"), ("qexpr!_", "isZero"), ("qexpr~_", "not"),
      ("qexprLeft_", "left"), ("qexprInl_", "left"),
      ("qexprRight_", "right"), ("qexprInr_", "right")] then
    return mkDot2 "unop" (mkQId "QUnop" op) (wrapQExpr a1)
  if let some op := lookupStr t [("qexpr_*_", "mul"), ("qexpr_+_", "add"), ("qexpr_-_", "sub"),
      ("qexpr_++_", "app"), ("qexpr_&_", "and"), ("qexpr_^_", "xor"), ("qexpr_|_", "or"),
      ("qexpr_<<_", "slu"), ("qexpr_>>_", "sru"), ("qexpr_.>>_", "srs"),
      ("qexpr_==_", "eqBits")] then
    return mkDot3 "binop" (mkQId "QBinop" op) (wrapQExpr a0) (wrapQExpr a2)
  let cmp? : Option (Bool × String) :=
    match lookupStr t [("qexpr_<_", "lt"), ("qexpr_<=_", "le"),
        ("qexpr_>_", "gt"), ("qexpr_>=_", "ge")] with
    | some c => some (false, c)
    | none => (lookupStr t [("qexpr_.<_", "lt"), ("qexpr_.<=_", "le"),
        ("qexpr_.>_", "gt"), ("qexpr_.>=_", "ge")]).map (true, ·)
  if let some (signed, cmp) := cmp? then
    let sId := mkCIdent (if signed then ``Bool.true else ``Bool.false)
    let opT := mkAppT (mkQId "QBinop" "compare") #[sId, mkQId "QCompare" cmp]
    return mkDot3 "binop" opT (wrapQExpr a0) (wrapQExpr a2)
  if t == "qexpr(_)" then pure (wrapQExpr a1)
  else if t == "qexpr(_,_)" then expandQTuple a1 (e.getArg 3).getSepArgs.toList
  else if t == "qexpr#_" then pure (mkDot1 "var" ⟨a1⟩)
  else if t == "qexpr⟨_⟩" then pure ⟨a1⟩
  else if t == "qexprConst_(_)" then pure (mkDot1 "const" ⟨a2⟩)
  else if t == "qexprBits_(_,_)" then pure (mkBvConstT ⟨a2⟩ ⟨e.getArg 4⟩)
  else if t == "qexprZero_(_)" then pure (mkBvConstT ⟨a2⟩ (Syntax.mkNumLit "0"))
  else if t == "qexpr_#_" then pure (mkBvConstT ⟨a2⟩ ⟨a0⟩)
  else if t == "qexprTt" then pure (mkDot "tt")
  else if t == "qexprTrue" then pure (mkDot "btrue")
  else if t == "qexprFalse" then pure (mkDot "bfalse")
  else if t == "qexprZext_(_,_)" || t == "qexprSext_(_,_)" then
    let sId := mkCIdent (if t == "qexprSext_(_,_)" then ``Bool.true else ``Bool.false)
    let opT := mkAppT (mkQId "QUnop" "resize") #[sId, mkNamedArgT "m" ⟨a2⟩]
    pure (mkDot2 "unop" opT (wrapQExpr (e.getArg 4)))
  else if t == "qexprSlice_(_,_,_)" then
    let opT := mkAppT (mkQId "QUnop" "slice") #[⟨e.getArg 4⟩, ⟨e.getArg 6⟩]
    pure (mkDot2 "unop" opT (wrapQExpr a2))
  else if t == "qexprMul_(_,_,_)" then
    let opT := mkAppT (mkQId "QBinop" "mul") #[mkNamedArgT "z" ⟨a2⟩]
    pure (mkDot3 "binop" opT (wrapQExpr (e.getArg 4)) (wrapQExpr (e.getArg 6)))
  else if t == "qexprCall__(_)" then pure (mkDot2 "call" ⟨a1⟩ (wrapQExpr (e.getArg 3)))
  else if t == "qexpr__(_)" then pure (mkDot2 "call" ⟨a0⟩ (wrapQExpr a2))
  else if t == "qexpr_.__" then
    let some n := a2.isNatLit? | Macro.throwUnsupported
    mkPairProjT n (wrapQExpr a0) a2
  else if t == "qexpr_.___1" then
    let some (m, true, 1) := a2.isScientificLit?
      | Macro.throwErrorAt a2 "quartz_expr: invalid chained pair projection"
    mkPairProjT (m % 10) (← mkPairProjT (m / 10) (wrapQExpr a0) a2) a2
  else if t == "qexpr_.._" then
    pure ⟨Syntax.node .none (Name.str notationElabNs "qfieldGetTerm")
      #[mkAtom "qfield_get%", (wrapQExpr a0).raw, mkAtom "@", a2]⟩
  else if t == "qexpr_[_]" then pure (mkDot3 "get" mkArrPathT (wrapQExpr a0) (mkIdxPairT a2))
  else if t == "qexpr_.[_,_]" then pure (mkDot3 "get" ⟨a2⟩ (wrapQExpr a0) (wrapQExpr (e.getArg 4)))
  else if t == "qexprIf_Then_Else_" then
    pure (mkDot3 "ite" (wrapQExpr a1) (wrapQExpr (e.getArg 3)) (wrapQExpr (e.getArg 5)))
  else Macro.throwUnsupported

@[noinline] private def mkQLetT (isBind : Bool) (xStx tyOpt a b : Syntax) : Term :=
  let hint : Term := Syntax.mkStrLit xStx.getId.toString
  let aT := if isBind then wrapQEExpr a else wrapQExpr a
  let fnT := mkFunT xStx (wrapQEExpr b)
  let ctor := if isBind then "bind" else "letE"
  if tyOpt.isNone then mkDot3 ctor hint aT fnT
  else mkDot4 ctor hint (mkNamedArgT "tx" ⟨tyOpt.getArg 1⟩) aT fnT

@[noinline] private def expandQuartzEExpr (e : Syntax) : MacroM Term := do
  let t := kindTag e.getKind
  let a0 := e.getArg 0; let a1 := e.getArg 1; let a2 := e.getArg 2
  if t == "qeexpr(_)" then pure (wrapQEExpr a1)
  else if t == "qeexpr⟨_⟩" then pure ⟨a1⟩
  else if t == "qeexprReturn_" then pure (mkDot1 "ret" (wrapQExpr a1))
  else if t == "qeexpr_.._:=_" then
    pure ⟨Syntax.node .none (Name.str notationElabNs "qfieldUpdTerm")
      #[mkAtom "qfield_upd%", (wrapQExpr a0).raw, mkAtom "@", a2,
        mkAtom ":=", (wrapQExpr (e.getArg 4)).raw]⟩
  else if t == "qeexpr_[_]:=_" then
    pure (mkDot4 "upd" mkArrPathT (mkIdxPairT a2) (wrapQExpr a0) (wrapQExpr (e.getArg 5)))
  else if t == "qeexpr_.[_,_]:=_" then
    pure (mkDot4 "upd" ⟨a2⟩ (wrapQExpr (e.getArg 4)) (wrapQExpr a0) (wrapQExpr (e.getArg 7)))
  else if t == "qeexprLet_:_:=_;_" || t == "qeexprLet_:_:=_In_" then
    pure (mkQLetT false a1 a2 (e.getArg 4) (e.getArg 6))
  else if t == "qeexprLet_:_<-_;_" || t == "qeexprLet_:_<-_In_" then
    pure (mkQLetT true a1 a2 (e.getArg 4) (e.getArg 6))
  else if t == "qeexprIf_Then_Else_" then
    pure (mkDot3 "ite" (wrapQExpr a1) (wrapQEExpr (e.getArg 3)) (wrapQEExpr (e.getArg 5)))
  else if t == "qeexprMatch_With|Left_=>_|Right_=>_" ||
          t == "qeexprMatch_With|Inl_=>_|Inr_=>_" then
    pure (mkDot3 "case" (wrapQExpr a1) (mkFunT (e.getArg 5) (wrapQEExpr (e.getArg 7)))
      (mkFunT (e.getArg 10) (wrapQEExpr (e.getArg 12))))
  else Macro.throwUnsupported

/-! ### Type-Directed Struct Field Projection & Update Elaborators -/

@[noinline] private def qTypeE : Expr := mkConst (Name.str qNs "QType")
@[noinline] private def qFieldElemTy : Expr :=
  mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``String) qTypeE

private def mkQStructListExpr : List (Expr × Expr) → Expr
  | [] => mkApp (mkConst ``List.nil [Level.zero]) qFieldElemTy
  | (nmE, tyE) :: rest =>
    let pairE := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero])
      (mkConst ``String) qTypeE nmE tyE
    mkApp3 (mkConst ``List.cons [Level.zero]) qFieldElemTy pairE (mkQStructListExpr rest)

@[noinline, nospecialize] private def throwMetaMsg {α : Type} (msg : MessageData) : MetaM α :=
  throwError msg

private partial def unpackQStructList (e : Expr) : MetaM (List (String × Expr × Expr)) := do
  let e ← whnf e
  if e.isAppOfArity ``List.nil 1 then return []
  if e.isAppOfArity ``List.cons 3 then
    let hd ← whnf (e.getArg! 1)
    if hd.isAppOfArity ``Prod.mk 4 then
      let nmE ← whnf (hd.getArg! 2)
      let .lit (.strVal nm) := nmE
        | throwMetaMsg m!"quartz field path: expected string literal field name, got {nmE}"
      return (nm, nmE, hd.getArg! 3) :: (← unpackQStructList (e.getArg! 2))
    throwMetaMsg m!"quartz field path: expected `(String × QType)` field entry, got {hd}"
  throwMetaMsg m!"quartz field path: expected concrete `QStruct` list, got {e}"

private def splitStructFields (snExpr : Expr) (fname : String) (pfx : List (Expr × Expr)) :
    List (String × Expr × Expr) →
    MetaM (List (Expr × Expr) × Expr × Expr × List (Expr × Expr))
  | [] => throwMetaMsg m!"quartz field path: struct {snExpr} has no field `{fname}`"
  | (nm, nmE, fTy) :: tail =>
    if nm == fname then return (pfx.reverse, nmE, fTy, tail.map fun (_, n, t) => (n, t))
    else splitStructFields snExpr fname ((nmE, fTy) :: pfx) tail

private partial def buildStructFieldPathCore (structTy : Expr) (fieldNames : List String) :
    MetaM (Expr × Expr) := do
  match fieldNames with
  | [] => return (qConst "QPath" "hole", structTy)
  | fname :: rest =>
    let tyW ← whnf structTy
    if isQApp tyW "QType" "struct" 2 then
      let snExpr := tyW.getArg! 0
      let fields ← unpackQStructList (tyW.getArg! 1)
      let (pfxList, nmE, fieldTy, sfxList) ← splitStructFields snExpr fname [] fields
      let (innerPath, leafTy) ← buildStructFieldPathCore fieldTy rest
      let pathExpr := mkApp5 (qConst "QPath" "struct")
        snExpr (mkQStructListExpr pfxList) nmE innerPath (mkQStructListExpr sfxList)
      return (pathExpr, leafTy)
    throwMetaMsg m!"quartz field path: expected `QType.struct` for field `{fname}`, got {tyW}"

/-- Build a concrete `QPath.struct` expression and leaf `QType` for a chain of field names
starting from `structTy : QType`. -/
public def buildStructFieldPath (structTy : Expr) (fieldNames : List String) :
    MetaM (Expr × Expr) := do
  let oldExp := (← getEnv).isExporting
  if oldExp then modifyEnv (·.setExporting false)
  try buildStructFieldPathCore structTy fieldNames
  finally if oldExp then modifyEnv (·.setExporting true)

private abbrev QExprFlavor := Expr × Option Expr

@[noinline] private def QExprFlavor.exprTy (fl : QExprFlavor) (t : Expr) : Expr :=
  match fl with
  | (var, some fn) => mkApp3 (mkConst (Name.str qNs "QExpr")) var fn t
  | (var, none) => mkApp2 (mkConst (Name.str qNs "QFnExpr")) var t
@[noinline] private def QExprFlavor.mkTt (fl : QExprFlavor) : Expr :=
  match fl with
  | (var, some fn) => mkApp2 (qConst "QExpr" "tt") var fn
  | (var, none) => mkApp (qConst "QFnExpr" "tt") var
@[noinline] private def detectFlavor (isExt : Bool) (expectedType? : Option Expr) :
    TermElabM QExprFlavor := do
  if let some exp := expectedType? then
    let exp ← whnf (← instantiateMVars exp)
    let foNm := Name.str qNs (if isExt then "QEExpr" else "QExpr")
    let hoNm := Name.str qNs (if isExt then "QFnEExpr" else "QFnExpr")
    if exp.isAppOfArity foNm 3 then return (exp.getArg! 0, some (exp.getArg! 1))
    if exp.isAppOfArity hoNm 2 then return (exp.getArg! 0, none)
  return (← mkFreshExprMVar (some (.forallE `t qTypeE (.sort 1) .default)), none)
@[noinline] private def elabFlavorSubject (fl : QExprFlavor) (stx : Syntax) :
    TermElabM (Expr × Expr) := do
  let tyMVar ← mkFreshExprMVar (some qTypeE)
  let expTy := fl.exprTy tyMVar
  let expr ← elabTerm stx (some expTy)
  synthesizeSyntheticMVarsNoPostponing
  let _ ← isDefEq expTy (← whnf (← inferType expr))
  return (expr, ← instantiateMVars tyMVar)
@[noinline] private def checkExpectedRes (res : Expr) (expectedType? : Option Expr) :
    TermElabM Expr := do
  if let some exp := expectedType? then let _ ← isDefEq (← inferType res) exp
  return res

private partial def parseQFChain (stx : Syntax) : MetaM (List String) := do
  let t := kindTag stx.getKind
  if t == "qfchain_" && stx.getNumArgs == 1 && (stx.getArg 0).isIdent then
    return [(stx.getArg 0).getId.toString]
  if t == "qfchain_.._" && stx.getNumArgs == 3 && (stx.getArg 2).isIdent then
    return (← parseQFChain (stx.getArg 0)) ++ [(stx.getArg 2).getId.toString]
  withRef stx (throwMetaMsg m!"quartz field path: expected field name chain")

@[term_elab qfieldGetTerm]
public def elabQFieldGet : TermElab := fun stx expectedType? => do
  let fStx := stx.getArg 3
  if kindTag stx.getKind != "qfieldGetTerm" || stx.getNumArgs != 4 || !fStx.isIdent then
    throwUnsupportedSyntax
  let fl ← detectFlavor false expectedType?
  let (rExpr, rTy) ← elabFlavorSubject fl (stx.getArg 1)
  let (pathExpr, leafTy) ← buildStructFieldPath rTy [fStx.getId.toString]
  let ttExpr := fl.mkTt
  let res := match fl with
    | (var, some fn) => mkApp6 (qConst "QExpr" "get") var fn leafTy pathExpr rExpr ttExpr
    | (var, none) => mkApp5 (qConst "QFnExpr" "get") var leafTy pathExpr rExpr ttExpr
  checkExpectedRes res expectedType?

@[term_elab qfieldUpdTerm]
public def elabQFieldUpd : TermElab := fun stx expectedType? => do
  if kindTag stx.getKind != "qfieldUpdTerm" || stx.getNumArgs != 6 then throwUnsupportedSyntax
  let fl ← detectFlavor true expectedType?
  let (sExpr, sTy) ← elabFlavorSubject fl (stx.getArg 1)
  let fieldNames ← parseQFChain (stx.getArg 3)
  let (pathExpr, leafTy) ← buildStructFieldPath sTy fieldNames
  let vExpr ← elabTerm (stx.getArg 5) (some (fl.exprTy leafTy))
  synthesizeSyntheticMVarsNoPostponing
  let ttExpr := fl.mkTt
  let res := match fl with
    | (var, some fn) =>
      mkApp7 (qConst "QEExpr" "upd") var fn leafTy pathExpr ttExpr sExpr vExpr
    | (var, none) =>
      mkApp6 (qConst "QFnEExpr" "upd") var leafTy pathExpr ttExpr sExpr vExpr
  checkExpectedRes res expectedType?

private partial def extractQInterpType (ref : Syntax) (ty : Expr) : MetaM Expr := do
  let ty ← instantiateMVars ty
  if isQApp ty "QType" "interp" 1 then return ty.getArg! 0
  if let some ty' ← unfoldDefinition? ty then extractQInterpType ref ty'
  else withRef ref (throwMetaMsg m!"qget/qupd: expected value of type `QType.interp _`, got `{ty}`")

@[noinline] private def mkQZeroUnitVal : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 0) (mkNatLit 0)
@[noinline] private def elabQInterpVal (stx : Syntax) : TermElabM (Expr × Expr) := do
  let vExpr ← elabTerm stx none
  synthesizeSyntheticMVarsNoPostponing
  return (vExpr, ← extractQInterpType stx (← inferType vExpr))
@[noinline] private def throwTermStr (ref : Syntax) (msg : String) : TermElabM Expr := do
  let r := Elab.getBetterRef ref (← read).macroStack
  throw (Exception.error r (MessageData.ofFormat (format msg)))
private def buildPrefixName (acc : Name) : List Name → Nat → Name
  | _, 0 => acc
  | [], _ => acc
  | n :: rest, k + 1 => buildPrefixName (Name.str acc n.toString) rest k
private partial def findQInterpPrefix (id : Ident) (comps : List Name) (splitIdx : Nat) :
    TermElabM (Option (Expr × Expr × List String)) := do
  if splitIdx ≥ comps.length then return none
  let baseId := mkIdentFrom id (buildPrefixName .anonymous comps splitIdx)
  let saved ← saveState
  try
    let (vExpr, structQTy) ← elabQInterpVal baseId
    return some (vExpr, structQTy, (comps.drop splitIdx).map Name.toString)
  catch _ => restoreState saved; findQInterpPrefix id comps (splitIdx + 1)
@[noinline] private def finishQValGet (structQTy vExpr : Expr) (fields : List String)
    (expectedType? : Option Expr) : TermElabM Expr := do
  let (pathExpr, leafTy) ← buildStructFieldPath structQTy fields
  let res := mkApp4 (qConst "QPath" "get") pathExpr leafTy vExpr mkQZeroUnitVal
  checkExpectedRes res expectedType?

@[term_elab qvalGetIdentTerm]
public def elabQValGetIdent : TermElab := fun stx expectedType? => do
  let idStx := stx.getArg 1
  if kindTag stx.getKind != "qvalGetIdentTerm" || stx.getNumArgs != 3 || !idStx.isIdent then
    throwUnsupportedSyntax
  let id : Ident := ⟨idStx⟩
  let comps := id.getId.eraseMacroScopes.components
  if comps.length < 2 then
    return ← throwTermStr id s!"qget: expected `var.field` or `var.f1.f2`, got `{id.getId}`"
  let some (vExpr, structQTy, fields) ← findQInterpPrefix id comps 1
    | return ← throwTermStr id s!"qget: could not find a `QType.interp _` prefix in `{id.getId}`"
  finishQValGet structQTy vExpr fields expectedType?

@[term_elab qvalGetTerm]
public def elabQValGet : TermElab := fun stx expectedType? => do
  let fStx := stx.getArg 3
  if kindTag stx.getKind != "qvalGetTerm" || stx.getNumArgs != 5 || !fStx.isIdent then
    throwUnsupportedSyntax
  let fields := fStx.getId.eraseMacroScopes.components.map Name.toString
  let (vExpr, structQTy) ← elabQInterpVal (stx.getArg 1)
  finishQValGet structQTy vExpr fields expectedType?

private def applyQValUpds (structQTy : Expr) (curExpr : Expr) : List Syntax → TermElabM Expr
  | [] => return curExpr
  | a :: rest => do
    let fStx := a.getArg 0
    if kindTag a.getKind != "qvalUpdAssign_:=_" || a.getNumArgs != 3 || !fStx.isIdent then
      return ← throwTermStr a "qupd: expected `field := value`"
    let fields := fStx.getId.eraseMacroScopes.components.map Name.toString
    let (pathExpr, leafTy) ← buildStructFieldPath structQTy fields
    let leafLeanTy := mkApp (qConst "QType" "interp") leafTy
    let rhsExpr ← elabTermEnsuringType (a.getArg 2) leafLeanTy
    synthesizeSyntheticMVarsNoPostponing
    let lam ← withLocalDeclD `_ leafLeanTy fun uVar => mkLambdaFVars #[uVar] rhsExpr
    let next := mkApp5 (qConst "QPath" "upd") pathExpr leafTy curExpr mkQZeroUnitVal lam
    applyQValUpds structQTy next rest

@[term_elab qvalUpdTerm]
public def elabQValUpd : TermElab := fun stx expectedType? => do
  if kindTag stx.getKind != "qvalUpdTerm" || stx.getNumArgs != 5 then throwUnsupportedSyntax
  let (curExpr, structQTy) ← elabQInterpVal (stx.getArg 1)
  let res ← applyQValUpds structQTy curExpr (stx.getArg 3).getSepArgs.toList
  checkExpectedRes res expectedType?

end LeanQbe.T.Examples.Quartz.Elab

end

public section

namespace LeanQbe.T.Examples.Quartz.Elab

macro_rules | `(quartz_expr:( $e:qexpr )) => expandQuartzExpr e.raw
macro_rules | `(quartz_eexpr:( $e:qeexpr )) => expandQuartzEExpr e.raw

end LeanQbe.T.Examples.Quartz.Elab

end
