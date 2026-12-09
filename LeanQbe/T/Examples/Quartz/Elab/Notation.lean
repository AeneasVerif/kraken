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

/-! ### Hygiene-Preserving Macro Expansions -/

macro_rules
  | `(quartz_expr:( ( $e:qexpr ) )) => `(quartz_expr:( $e ))
  | `(quartz_expr:( ( $e1:qexpr , $e2:qexpr ) )) =>
      `(.binop QBinop.mkPair quartz_expr:($e1) quartz_expr:($e2))
  | `(quartz_expr:( ( $e1:qexpr , $e2:qexpr , $es:qexpr,* ) )) =>
      `(.binop QBinop.mkPair quartz_expr:($e1) quartz_expr:(($e2, $es,*)))
  | `(quartz_expr:( #$x:ident )) => `(.var $x)
  | `(quartz_expr:( ⟨$t:term⟩ )) => `($t)
  | `(quartz_expr:( const($c:term) )) => `(.const $c)
  | `(quartz_expr:( bits($w:term, $v:term) )) =>
      `(.const (t := QType.bits $w) (BitVec.ofNat $w $v))
  | `(quartz_expr:( zero($w:term) )) => `(.const (t := QType.bits $w) (0#$w))
  | `(quartz_expr:( $v:num#$w:num )) =>
      `(.const (t := QType.bits $w) (BitVec.ofNat $w $v))
  | `(quartz_expr:( tt )) => `(.tt)
  | `(quartz_expr:( true )) => `(.btrue)
  | `(quartz_expr:( false )) => `(.bfalse)
  | `(quartz_expr:( zext($m:term, $e:qexpr) )) =>
      `(.unop (QUnop.resize false (m := $m)) quartz_expr:($e))
  | `(quartz_expr:( sext($m:term, $e:qexpr) )) =>
      `(.unop (QUnop.resize true (m := $m)) quartz_expr:($e))
  | `(quartz_expr:( slice($e:qexpr, $s:term, $l:term) )) =>
      `(.unop (QUnop.slice $s $l) quartz_expr:($e))
  | `(quartz_expr:( mul($z:term, $e1:qexpr, $e2:qexpr) )) =>
      `(.binop (QBinop.mul (z := $z)) quartz_expr:($e1) quartz_expr:($e2))
  | `(quartz_expr:( call $f:term ($e:qexpr) )) =>
      `(.call $f quartz_expr:($e))
  | `(quartz_expr:( $f:ident($e:qexpr) )) =>
      `(.call $f quartz_expr:($e))
  | `(quartz_expr:( $e:qexpr .$n:num )) =>
      if n.getNat == 1 then
        `(.get (QPath.pairL QPath.hole _) quartz_expr:($e) .tt)
      else if n.getNat == 2 then
        `(.get (QPath.pairR _ QPath.hole) quartz_expr:($e) .tt)
      else
        Lean.Macro.throwErrorAt n "quartz_expr: pair projection must be `.1` or `.2`"
  | `(quartz_expr:( $e:qexpr .$s:scientific )) => do
      let some (m, true, 1) := s.raw.isScientificLit?
        | Lean.Macro.throwErrorAt s "quartz_expr: invalid chained pair projection"
      let a := m / 10
      let b := m % 10
      let step1 ←
        if a == 1 then `(.get (QPath.pairL QPath.hole _) quartz_expr:($e) .tt)
        else if a == 2 then `(.get (QPath.pairR _ QPath.hole) quartz_expr:($e) .tt)
        else Lean.Macro.throwErrorAt s "quartz_expr: pair projection must be `.1` or `.2`"
      if b == 1 then `(.get (QPath.pairL QPath.hole _) $step1 .tt)
      else if b == 2 then `(.get (QPath.pairR _ QPath.hole) $step1 .tt)
      else Lean.Macro.throwErrorAt s "quartz_expr: pair projection must be `.1` or `.2`"
  | `(quartz_expr:( $e:qexpr .. $f:ident )) =>
      `(qfield_get% quartz_expr:($e) @ $f)
  | `(quartz_expr:( $e:qexpr [ $i:qexpr ] )) =>
      `(.get (QPath.array _ QPath.hole _) quartz_expr:($e)
        (.binop QBinop.mkPair quartz_expr:($i) .tt))
  | `(quartz_expr:( $e:qexpr .[ $p:term , $i:qexpr ] )) =>
      `(.get $p quartz_expr:($e) quartz_expr:($i))
  | `(quartz_expr:( - $e:qexpr )) => `(.unop QUnop.opp quartz_expr:($e))
  | `(quartz_expr:( ! $e:qexpr )) => `(.unop QUnop.isZero quartz_expr:($e))
  | `(quartz_expr:( ~ $e:qexpr )) => `(.unop QUnop.not quartz_expr:($e))
  | `(quartz_expr:( left $e:qexpr )) => `(.unop QUnop.left quartz_expr:($e))
  | `(quartz_expr:( inl $e:qexpr )) => `(.unop QUnop.left quartz_expr:($e))
  | `(quartz_expr:( right $e:qexpr )) => `(.unop QUnop.right quartz_expr:($e))
  | `(quartz_expr:( inr $e:qexpr )) => `(.unop QUnop.right quartz_expr:($e))
  | `(quartz_expr:( $a:qexpr * $b:qexpr )) =>
      `(.binop QBinop.mul quartz_expr:($a) quartz_expr:($b))
  | `(quartz_expr:( $a:qexpr + $b:qexpr )) =>
      `(.binop QBinop.add quartz_expr:($a) quartz_expr:($b))
  | `(quartz_expr:( $a:qexpr - $b:qexpr )) =>
      `(.binop QBinop.sub quartz_expr:($a) quartz_expr:($b))
  | `(quartz_expr:( $a:qexpr ++ $b:qexpr )) =>
      `(.binop QBinop.app quartz_expr:($a) quartz_expr:($b))
  | `(quartz_expr:( $a:qexpr & $b:qexpr )) =>
      `(.binop QBinop.and quartz_expr:($a) quartz_expr:($b))
  | `(quartz_expr:( $a:qexpr ^ $b:qexpr )) =>
      `(.binop QBinop.xor quartz_expr:($a) quartz_expr:($b))
  | `(quartz_expr:( $a:qexpr | $b:qexpr )) =>
      `(.binop QBinop.or quartz_expr:($a) quartz_expr:($b))
  | `(quartz_expr:( $a:qexpr << $b:qexpr )) =>
      `(.binop QBinop.slu quartz_expr:($a) quartz_expr:($b))
  | `(quartz_expr:( $a:qexpr >> $b:qexpr )) =>
      `(.binop QBinop.sru quartz_expr:($a) quartz_expr:($b))
  | `(quartz_expr:( $a:qexpr .>> $b:qexpr )) =>
      `(.binop QBinop.srs quartz_expr:($a) quartz_expr:($b))
  | `(quartz_expr:( $a:qexpr == $b:qexpr )) =>
      `(.binop QBinop.eqBits quartz_expr:($a) quartz_expr:($b))
  | `(quartz_expr:( $a:qexpr < $b:qexpr )) =>
      `(.binop (QBinop.compare false QCompare.lt) quartz_expr:($a) quartz_expr:($b))
  | `(quartz_expr:( $a:qexpr <= $b:qexpr )) =>
      `(.binop (QBinop.compare false QCompare.le) quartz_expr:($a) quartz_expr:($b))
  | `(quartz_expr:( $a:qexpr > $b:qexpr )) =>
      `(.binop (QBinop.compare false QCompare.gt) quartz_expr:($a) quartz_expr:($b))
  | `(quartz_expr:( $a:qexpr >= $b:qexpr )) =>
      `(.binop (QBinop.compare false QCompare.ge) quartz_expr:($a) quartz_expr:($b))
  | `(quartz_expr:( $a:qexpr .< $b:qexpr )) =>
      `(.binop (QBinop.compare true QCompare.lt) quartz_expr:($a) quartz_expr:($b))
  | `(quartz_expr:( $a:qexpr .<= $b:qexpr )) =>
      `(.binop (QBinop.compare true QCompare.le) quartz_expr:($a) quartz_expr:($b))
  | `(quartz_expr:( $a:qexpr .> $b:qexpr )) =>
      `(.binop (QBinop.compare true QCompare.gt) quartz_expr:($a) quartz_expr:($b))
  | `(quartz_expr:( $a:qexpr .>= $b:qexpr )) =>
      `(.binop (QBinop.compare true QCompare.ge) quartz_expr:($a) quartz_expr:($b))
  | `(quartz_expr:( if $c:qexpr then $a:qexpr else $b:qexpr )) =>
      `(.ite quartz_expr:($c) quartz_expr:($a) quartz_expr:($b))

macro_rules
  | `(quartz_eexpr:( ( $e:qeexpr ) )) => `(quartz_eexpr:( $e ))
  | `(quartz_eexpr:( ⟨$t:term⟩ )) => `($t)
  | `(quartz_eexpr:( return $e:qexpr )) => `(.ret quartz_expr:($e))
  | `(quartz_eexpr:( $s:qexpr .. $fc:qfchain := $v:qexpr )) =>
      `(qfield_upd% quartz_expr:($s) @ $fc := quartz_expr:($v))
  | `(quartz_eexpr:( $s:qexpr [ $i:qexpr ] := $v:qexpr )) =>
      `(.upd (QPath.array _ QPath.hole _)
        (.binop QBinop.mkPair quartz_expr:($i) .tt)
        quartz_expr:($s) quartz_expr:($v))
  | `(quartz_eexpr:( $s:qexpr .[ $p:term , $i:qexpr ] := $v:qexpr )) =>
      `(.upd $p quartz_expr:($i) quartz_expr:($s) quartz_expr:($v))
  | `(quartz_eexpr:( let $x:ident := $a:qexpr ; $b:qeexpr )) =>
      let hint := Lean.Syntax.mkStrLit x.getId.toString
      `(.letE $hint quartz_expr:($a) fun $x => quartz_eexpr:($b))
  | `(quartz_eexpr:( let $x:ident : $t:term := $a:qexpr ; $b:qeexpr )) =>
      let hint := Lean.Syntax.mkStrLit x.getId.toString
      `(.letE $hint (tx := $t) quartz_expr:($a) fun $x => quartz_eexpr:($b))
  | `(quartz_eexpr:( let $x:ident := $a:qexpr in $b:qeexpr )) =>
      let hint := Lean.Syntax.mkStrLit x.getId.toString
      `(.letE $hint quartz_expr:($a) fun $x => quartz_eexpr:($b))
  | `(quartz_eexpr:( let $x:ident : $t:term := $a:qexpr in $b:qeexpr )) =>
      let hint := Lean.Syntax.mkStrLit x.getId.toString
      `(.letE $hint (tx := $t) quartz_expr:($a) fun $x => quartz_eexpr:($b))
  | `(quartz_eexpr:( let $x:ident <- $a:qeexpr ; $b:qeexpr )) =>
      let hint := Lean.Syntax.mkStrLit x.getId.toString
      `(.bind $hint quartz_eexpr:($a) fun $x => quartz_eexpr:($b))
  | `(quartz_eexpr:( let $x:ident : $t:term <- $a:qeexpr ; $b:qeexpr )) =>
      let hint := Lean.Syntax.mkStrLit x.getId.toString
      `(.bind $hint (tx := $t) quartz_eexpr:($a) fun $x => quartz_eexpr:($b))
  | `(quartz_eexpr:( let $x:ident <- $a:qeexpr in $b:qeexpr )) =>
      let hint := Lean.Syntax.mkStrLit x.getId.toString
      `(.bind $hint quartz_eexpr:($a) fun $x => quartz_eexpr:($b))
  | `(quartz_eexpr:( let $x:ident : $t:term <- $a:qeexpr in $b:qeexpr )) =>
      let hint := Lean.Syntax.mkStrLit x.getId.toString
      `(.bind $hint (tx := $t) quartz_eexpr:($a) fun $x => quartz_eexpr:($b))
  | `(quartz_eexpr:( if $c:qexpr then $a:qeexpr else $b:qeexpr )) =>
      `(.ite quartz_expr:($c) quartz_eexpr:($a) quartz_eexpr:($b))
  | `(quartz_eexpr:(
        match $s:qexpr with | left $l:ident => $a:qeexpr | right $r:ident => $b:qeexpr )) =>
      `(.case quartz_expr:($s) (fun $l => quartz_eexpr:($a)) (fun $r => quartz_eexpr:($b)))
  | `(quartz_eexpr:(
        match $s:qexpr with | inl $l:ident => $a:qeexpr | inr $r:ident => $b:qeexpr )) =>
      `(.case quartz_expr:($s) (fun $l => quartz_eexpr:($a)) (fun $r => quartz_eexpr:($b)))

end LeanQbe.T.Examples.Quartz.Elab

end

public meta section

namespace LeanQbe.T.Examples.Quartz.Elab

open Lean Meta Elab Term

private def qFieldElemTy : Expr :=
  mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``String) (mkConst ``QType)

private def mkQStructListExpr (elems : List (Expr × Expr)) : Expr :=
  elems.foldr
    (fun (nmE, tyE) acc =>
      let pairE := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero])
        (mkConst ``String) (mkConst ``QType) nmE tyE
      mkApp3 (mkConst ``List.cons [Level.zero]) qFieldElemTy pairE acc)
    (mkApp (mkConst ``List.nil [Level.zero]) qFieldElemTy)

private partial def unpackQStructList (e : Expr) : MetaM (List (String × Expr × Expr)) := do
  let e ← whnf e
  match_expr e with
  | List.nil _ => return []
  | List.cons _ hd tl =>
    let hd ← whnf hd
    match_expr hd with
    | Prod.mk _ _ nmE tyE =>
      let nmE ← whnf nmE
      let .lit (.strVal nm) := nmE
        | throwError "quartz field path: expected string literal field name, got {nmE}"
      let rest ← unpackQStructList tl
      return (nm, nmE, tyE) :: rest
    | _ => throwError "quartz field path: expected `(String × QType)` field entry, got {hd}"
  | _ => throwError "quartz field path: expected concrete `QStruct` list, got {e}"

/-- Build a concrete `QPath.struct` expression and leaf `QType` for a chain of field names
starting from `structTy : QType`. -/
def buildStructFieldPath (structTy : Expr) (fieldNames : List String) :
    MetaM (Expr × Expr) := withoutExporting do
  match fieldNames with
  | [] => return (mkConst ``QPath.hole, structTy)
  | fname :: rest =>
    let tyW ← whnf structTy
    match_expr tyW with
    | QType.struct snExpr fieldsExpr =>
      let fields ← unpackQStructList fieldsExpr
      let rec splitFields (pfx : List (Expr × Expr)) :
          List (String × Expr × Expr) →
          MetaM (List (Expr × Expr) × Expr × Expr × List (Expr × Expr))
        | [] =>
          throwError "quartz field path: struct {snExpr} has no field `{fname}`"
        | (nm, nmE, fTy) :: tail =>
          if nm == fname then
            return (pfx.reverse, nmE, fTy, tail.map fun (_, n, t) => (n, t))
          else
            splitFields ((nmE, fTy) :: pfx) tail
      let (pfxList, nmE, fieldTy, sfxList) ← splitFields [] fields
      let (innerPath, leafTy) ← buildStructFieldPath fieldTy rest
      let pathExpr := mkApp5 (mkConst ``QPath.struct)
        snExpr (mkQStructListExpr pfxList) nmE innerPath (mkQStructListExpr sfxList)
      return (pathExpr, leafTy)
    | _ =>
      throwError "quartz field path: expected `QType.struct` for field `{fname}`, got {tyW}"

private inductive QExprFlavor where
  | firstOrder (var fn : Expr)
  | higherOrder (var : Expr)

private def detectExprFlavor (expectedType? : Option Expr) : TermElabM QExprFlavor := do
  if let some exp := expectedType? then
    let exp ← instantiateMVars exp
    let exp ← whnf exp
    match_expr exp with
    | QExpr var fn _ => return .firstOrder var fn
    | QFnExpr var _ => return .higherOrder var
    | _ => pure ()
  let var ← mkFreshExprMVar (some (.forallE `t (mkConst ``QType) (.sort 1) .default))
  return .higherOrder var

private def detectEExprFlavor (expectedType? : Option Expr) : TermElabM QExprFlavor := do
  if let some exp := expectedType? then
    let exp ← instantiateMVars exp
    let exp ← whnf exp
    match_expr exp with
    | QEExpr var fn _ => return .firstOrder var fn
    | QFnEExpr var _ => return .higherOrder var
    | _ => pure ()
  let var ← mkFreshExprMVar (some (.forallE `t (mkConst ``QType) (.sort 1) .default))
  return .higherOrder var

private partial def parseQFChain (stx : TSyntax `qfchain) : MetaM (List String) := do
  match stx with
  | `(qfchain| $id:ident) => return [id.getId.toString]
  | `(qfchain| $rest:qfchain .. $id:ident) =>
    let pfx ← parseQFChain rest
    return pfx ++ [id.getId.toString]
  | _ => throwErrorAt stx "quartz field path: expected field name chain"

@[term_elab qfieldGetTerm]
def elabQFieldGet : TermElab := fun stx expectedType? => do
  match stx with
  | `(qfield_get% $rStx @ $f:ident) =>
    let flavor ← detectExprFlavor expectedType?
    let rTyMVar ← mkFreshExprMVar (some (mkConst ``QType))
    let rExpTy := match flavor with
      | .firstOrder var fn => mkApp3 (mkConst ``QExpr) var fn rTyMVar
      | .higherOrder var => mkApp2 (mkConst ``QFnExpr) var rTyMVar
    let rExpr ← elabTerm rStx (some rExpTy)
    synthesizeSyntheticMVarsNoPostponing
    let rInferredTy ← whnf (← inferType rExpr)
    let _ ← isDefEq rExpTy rInferredTy
    let rTy ← instantiateMVars rTyMVar
    let (pathExpr, leafTy) ← buildStructFieldPath rTy [f.getId.toString]
    let res := match flavor with
      | .firstOrder var fn =>
        let ttExpr := mkApp2 (mkConst ``QExpr.tt) var fn
        mkApp6 (mkConst ``QExpr.get) var fn leafTy pathExpr rExpr ttExpr
      | .higherOrder var =>
        let ttExpr := mkApp (mkConst ``QFnExpr.tt) var
        mkApp5 (mkConst ``QFnExpr.get) var leafTy pathExpr rExpr ttExpr
    if let some exp := expectedType? then
      let _ ← isDefEq (← inferType res) exp
    return res
  | _ => throwUnsupportedSyntax

@[term_elab qfieldUpdTerm]
def elabQFieldUpd : TermElab := fun stx expectedType? => do
  match stx with
  | `(qfield_upd% $sStx @ $fc:qfchain := $vStx) =>
    let flavor ← detectEExprFlavor expectedType?
    let sTyMVar ← mkFreshExprMVar (some (mkConst ``QType))
    let sExpTy := match flavor with
      | .firstOrder var fn => mkApp3 (mkConst ``QExpr) var fn sTyMVar
      | .higherOrder var => mkApp2 (mkConst ``QFnExpr) var sTyMVar
    let sExpr ← elabTerm sStx (some sExpTy)
    synthesizeSyntheticMVarsNoPostponing
    let sInferredTy ← whnf (← inferType sExpr)
    let _ ← isDefEq sExpTy sInferredTy
    let sTy ← instantiateMVars sTyMVar
    let fieldNames ← parseQFChain fc
    let (pathExpr, leafTy) ← buildStructFieldPath sTy fieldNames
    let vExpTy := match flavor with
      | .firstOrder var fn => mkApp3 (mkConst ``QExpr) var fn leafTy
      | .higherOrder var => mkApp2 (mkConst ``QFnExpr) var leafTy
    let vExpr ← elabTerm vStx (some vExpTy)
    synthesizeSyntheticMVarsNoPostponing
    let res := match flavor with
      | .firstOrder var fn =>
        let ttExpr := mkApp2 (mkConst ``QExpr.tt) var fn
        mkApp7 (mkConst ``QEExpr.upd) var fn leafTy pathExpr ttExpr sExpr vExpr
      | .higherOrder var =>
        let ttExpr := mkApp (mkConst ``QFnExpr.tt) var
        mkApp6 (mkConst ``QFnEExpr.upd) var leafTy pathExpr ttExpr sExpr vExpr
    if let some exp := expectedType? then
      let _ ← isDefEq (← inferType res) exp
    return res
  | _ => throwUnsupportedSyntax

/-- Extract the underlying `QType` `t` from a Lean value type `ty` of the form `QType.interp t`
(unfolding abbreviations above `QType.interp` without reducing `QType.interp` itself). -/
private partial def extractQInterpType (ref : Syntax) (ty : Expr) : MetaM Expr := do
  let ty ← instantiateMVars ty
  match_expr ty with
  | QType.interp t => return t
  | _ =>
    if let some ty' ← unfoldDefinition? ty then
      extractQInterpType ref ty'
    else
      throwErrorAt ref "qget/qupd: expected value of type `QType.interp _`, got `{ty}`"

private def mkQZeroUnitVal : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 0) (mkNatLit 0)

@[term_elab qvalGetIdentTerm]
def elabQValGetIdent : TermElab := fun stx expectedType? => do
  match stx with
  | `(qvalGetIdentTerm| qget($id:ident)) =>
    let comps := id.getId.eraseMacroScopes.components
    if comps.length < 2 then
      throwErrorAt id "qget: expected `var.field` or `var.f1.f2`, got `{id.getId}`"
    -- Find shortest prefix that elaborates to a `QType.interp _` value (supports both
    -- `qget(out.mboxRam0)` and `qget(s.soc.crossbar)` where `s` is a Lean structure).
    let mut found? : Option (Expr × Expr × List String) := none
    for splitIdx in [1:comps.length] do
      if found?.isNone then
        let pfxName := (comps.take splitIdx).foldl (fun acc n => Name.str acc n.toString) .anonymous
        let baseId := mkIdentFrom id pfxName
        let saved ← saveState
        try
          let vExpr ← elabTerm baseId none
          synthesizeSyntheticMVarsNoPostponing
          let vTy ← inferType vExpr
          let structQTy ← extractQInterpType baseId vTy
          found? := some (vExpr, structQTy, (comps.drop splitIdx).map Name.toString)
        catch _ =>
          restoreState saved
    let some (vExpr, structQTy, fields) := found?
      | throwErrorAt id "qget: could not find a `QType.interp _` prefix in `{id.getId}`"
    let (pathExpr, leafTy) ← buildStructFieldPath structQTy fields
    let res := mkApp4 (mkConst ``QPath.get) pathExpr leafTy vExpr mkQZeroUnitVal
    if let some exp := expectedType? then
      let _ ← isDefEq (← inferType res) exp
    return res
  | _ => throwUnsupportedSyntax

@[term_elab qvalGetTerm]
def elabQValGet : TermElab := fun stx expectedType? => do
  match stx with
  | `(qvalGetTerm| qget($vStx:term .$fId:ident)) =>
    let fields := fId.getId.eraseMacroScopes.components.map Name.toString
    let vExpr ← elabTerm vStx none
    synthesizeSyntheticMVarsNoPostponing
    let vTy ← inferType vExpr
    let structQTy ← extractQInterpType vStx vTy
    let (pathExpr, leafTy) ← buildStructFieldPath structQTy fields
    let res := mkApp4 (mkConst ``QPath.get) pathExpr leafTy vExpr mkQZeroUnitVal
    if let some exp := expectedType? then
      let _ ← isDefEq (← inferType res) exp
    return res
  | _ => throwUnsupportedSyntax

@[term_elab qvalUpdTerm]
def elabQValUpd : TermElab := fun stx expectedType? => do
  match stx with
  | `(qvalUpdTerm| qupd($vStx:term with $[$assigns:qvalUpdAssign],*)) =>
    let mut curExpr ← elabTerm vStx none
    synthesizeSyntheticMVarsNoPostponing
    let vTy ← inferType curExpr
    let structQTy ← extractQInterpType vStx vTy
    for a in assigns do
      match a with
      | `(qvalUpdAssign| $fId:ident := $rhsStx:term) =>
        let fields := fId.getId.eraseMacroScopes.components.map Name.toString
        let (pathExpr, leafTy) ← buildStructFieldPath structQTy fields
        let leafLeanTy := mkApp (mkConst ``QType.interp) leafTy
        let rhsExpr ← elabTermEnsuringType rhsStx leafLeanTy
        synthesizeSyntheticMVarsNoPostponing
        let lam ← withLocalDeclD `_ leafLeanTy fun uVar => mkLambdaFVars #[uVar] rhsExpr
        curExpr := mkApp5 (mkConst ``QPath.upd) pathExpr leafTy curExpr mkQZeroUnitVal lam
      | _ => throwErrorAt a "qupd: expected `field := value`"
    if let some exp := expectedType? then
      let _ ← isDefEq (← inferType curExpr) exp
    return curExpr
  | _ => throwUnsupportedSyntax

end LeanQbe.T.Examples.Quartz.Elab

end
