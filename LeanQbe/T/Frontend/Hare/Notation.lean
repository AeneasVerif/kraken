/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Syntax

/-!
# Smart Constructors and Scoped Notation for Hare Core PHOAS (`Hare.Notation`)

Zero-metaprogramming smart constructors and readable `scoped` syntax sugar (`open scoped
LeanQbe.T.Frontend.Hare.Notation`) for authoring Hare Core PHOAS expressions and modules
concisely in Lean 4 without any `meta import` overhead.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.Hare

@[expose] public section

namespace Builders

section
variable {V : HareTy → Type} {L : HareTy → Type} {F : List HareTy → HareTy → Type}
  {retTy : HareTy}

/-! ## Typed Literals -/

abbrev u8 (v : BitVec 8) : Expr V L F retTy .u8 := .const v
abbrev u16 (v : BitVec 16) : Expr V L F retTy .u16 := .const v
abbrev u32 (v : BitVec 32) : Expr V L F retTy .u32 := .const v
abbrev u64 (v : BitVec 64) : Expr V L F retTy .u64 := .const v
abbrev uint (v : BitVec 32) : Expr V L F retTy .uint := .const v
abbrev size (v : BitVec 64) : Expr V L F retTy .size := .const v
abbrev uintptr (v : BitVec 64) : Expr V L F retTy .uintptr := .const v
abbrev i8 (v : BitVec 8) : Expr V L F retTy .i8 := .const v
abbrev i16 (v : BitVec 16) : Expr V L F retTy .i16 := .const v
abbrev i32 (v : BitVec 32) : Expr V L F retTy .i32 := .const v
abbrev i64 (v : BitVec 64) : Expr V L F retTy .i64 := .const v
abbrev int_ (v : BitVec 32) : Expr V L F retTy .int_ := .const v
abbrev bool_ (b : Bool) : Expr V L F retTy .bool := .const b
abbrev rune_ (r : BitVec 32) : Expr V L F retTy .rune := .const r

/-! ## Arithmetic, Bitwise, Shift, & Comparison Builders -/

abbrev add {it : IntTy} (a b : Expr V L F retTy (.int it)) : Expr V L F retTy (.int it) :=
  .binop (.add it) a b

abbrev sub {it : IntTy} (a b : Expr V L F retTy (.int it)) : Expr V L F retTy (.int it) :=
  .binop (.sub it) a b

abbrev mul {it : IntTy} (a b : Expr V L F retTy (.int it)) : Expr V L F retTy (.int it) :=
  .binop (.mul it) a b

abbrev div {it : IntTy} (a b : Expr V L F retTy (.int it)) : Expr V L F retTy (.int it) :=
  .binop (.div it) a b

abbrev rem {it : IntTy} (a b : Expr V L F retTy (.int it)) : Expr V L F retTy (.int it) :=
  .binop (.rem it) a b

abbrev neg {it : IntTy} (a : Expr V L F retTy (.int it)) : Expr V L F retTy (.int it) :=
  .unop (.intNeg it) a

abbrev bitAnd {it : IntTy} (a b : Expr V L F retTy (.int it)) : Expr V L F retTy (.int it) :=
  .binop (.bitAnd it) a b

abbrev bitOr {it : IntTy} (a b : Expr V L F retTy (.int it)) : Expr V L F retTy (.int it) :=
  .binop (.bitOr it) a b

abbrev bitXor {it : IntTy} (a b : Expr V L F retTy (.int it)) : Expr V L F retTy (.int it) :=
  .binop (.bitXor it) a b

abbrev bitNot {it : IntTy} (a : Expr V L F retTy (.int it)) : Expr V L F retTy (.int it) :=
  .unop (.bitNot it) a

abbrev shl {lt rt : IntTy} (a : Expr V L F retTy (.int lt)) (b : Expr V L F retTy (.int rt)) :
    Expr V L F retTy (.int lt) :=
  .binop (.shl lt rt) a b

abbrev shr {lt rt : IntTy} (a : Expr V L F retTy (.int lt)) (b : Expr V L F retTy (.int rt)) :
    Expr V L F retTy (.int lt) :=
  .binop (.shr lt rt) a b

abbrev cmp {it : IntTy} (o : HareCmp) (a b : Expr V L F retTy (.int it)) :
    Expr V L F retTy .bool :=
  .binop (.intCmp o it) a b

abbrev lnot (a : Expr V L F retTy .bool) : Expr V L F retTy .bool :=
  .unop .boolNot a

abbrev lxor (a b : Expr V L F retTy .bool) : Expr V L F retTy .bool :=
  .binop .boolXor a b

/-! ## Call Argument Tuple Helpers -/

abbrev call0 {r : HareTy} (f : F [] r) : Expr V L F retTy r :=
  .call f .nil

abbrev call1 {a r : HareTy} (f : F [a] r) (x : Expr V L F retTy a) : Expr V L F retTy r :=
  .call f (.cons x .nil)

abbrev call2 {a b r : HareTy} (f : F [a, b] r) (x : Expr V L F retTy a)
    (y : Expr V L F retTy b) : Expr V L F retTy r :=
  .call f (.cons x (.cons y .nil))

abbrev call3 {a b c r : HareTy} (f : F [a, b, c] r) (x : Expr V L F retTy a)
    (y : Expr V L F retTy b) (z : Expr V L F retTy c) : Expr V L F retTy r :=
  .call f (.cons x (.cons y (.cons z .nil)))

/-! ## Recursive Module Helpers -/

abbrev letRec {exports : List FnSig} {as : List HareTy} {r : HareTy} (name : String)
    (body : F as r → Tup V as → Expr V L F r r)
    (rest : F as r → Module V L F exports) : Module V L F exports :=
  Module.letRec name body rest

abbrev letRec2 {exports : List FnSig} {as₁ as₂ : List HareTy} {r₁ r₂ : HareTy}
    (name₁ name₂ : String)
    (body₁ : F as₁ r₁ → F as₂ r₂ → Tup V as₁ → Expr V L F r₁ r₁)
    (body₂ : F as₁ r₁ → F as₂ r₂ → Tup V as₂ → Expr V L F r₂ r₂)
    (rest : F as₁ r₁ → F as₂ r₂ → Module V L F exports) : Module V L F exports :=
  Module.letRec2 name₁ name₂ body₁ body₂ rest

end

end Builders

/-! ## Scoped Expression Sugar (`open scoped LeanQbe.T.Frontend.Hare.Notation`) -/

namespace Notation

scoped infixl:65 " +ₕ " => Builders.add
scoped infixl:65 " -ₕ " => Builders.sub
scoped infixl:70 " *ₕ " => Builders.mul
scoped infixl:70 " /ₕ " => Builders.div
scoped infixl:70 " %ₕ " => Builders.rem
scoped infixl:60 " <<ₕ " => Builders.shl
scoped infixl:60 " >>ₕ " => Builders.shr
scoped infixl:50 " ==ₕ " => Builders.cmp HareCmp.eq
scoped infixl:50 " !=ₕ " => Builders.cmp HareCmp.ne
scoped infixl:50 " <ₕ " => Builders.cmp HareCmp.lt
scoped infixl:50 " <=ₕ " => Builders.cmp HareCmp.le
scoped infixl:50 " >ₕ " => Builders.cmp HareCmp.gt
scoped infixl:50 " >=ₕ " => Builders.cmp HareCmp.ge
scoped infixr:35 " &&ₕ " => Expr.and_
scoped infixr:30 " ||ₕ " => Expr.or_
scoped infixl:32 " ^^ₕ " => Builders.lxor
scoped prefix:75 "!ₕ " => Builders.lnot
scoped infixr:20 " ;ₕ " => Expr.seq

scoped macro "letₕ " x:ident " := " e:term "; " body:term : term =>
  `(Expr.let_ $e (fun $x => $body))

scoped macro "deferₕ " cleanup:term "; " body:term : term =>
  `(Expr.defer_ $cleanup $body)

scoped macro "blockₕ " lbl:ident " => " body:term : term =>
  `(Expr.block (fun $lbl => $body))

scoped macro "ifₕ " c:term " thenₕ " t:term " elseₕ " e:term : term =>
  `(Expr.if_ $c $t $e)

scoped macro "letrecₕ " f:ident " (" nm:term ") " xs:term " => " body:term "; " rest:term : term =>
  `(Module.letRec $nm (fun $f $xs => $body) (fun $f => $rest))

end Notation

end

end LeanQbe.T.Frontend.Hare
