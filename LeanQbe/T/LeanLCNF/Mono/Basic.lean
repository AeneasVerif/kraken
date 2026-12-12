module

public import LeanQbe.T.LeanLCNF.Basic

/-!
# Pure Base & Monomorphic `LCNF` AST (`LeanQbe.T.LeanLCNF.Mono.Basic`)

`Type 0` mirror of Lean 4's pure LCNF phases (`Phase.base` and `Phase.mono`, i.e., `Code .pure`,
`LetValue .pure`, `Alt .pure`, `FunDecl .pure`), designed for verified `<= std3` pure/mono passes
(`ToMono`, `PullFunDecls`, `Inline`, `Specialize`, `LambdaLifting`, `ExplicitBoxing`, `ToImpure`)
and elaboration-time extraction (`ExtractElab`) from Lean 4's `baseExt` and `monoExt`.

Key differences from impure `LcCode` (`LeanLCNF/Basic.lean`):
* `LcMonoCode.fun_` models local closure declarations (`Code.fun`) prior to `LambdaLifting`.
* `LcMonoAlt.alt` carries constructor field layouts and direct field parameter binders (`Alt.alt`),
  rather than lowered `oproj`/`uproj`/`sproj` instructions.
* `LcMonoVal.const` covers exact calls, partial applications, over-applications, and primitives;
  `LcMonoVal.ctor` and `LcMonoVal.proj` carry pre-resolved `LcCtorLayout`/`LcFieldInfo` metadata so
  kernel semantics and `ToImpure` require no `Lean.Environment` access.
* `LcBaseCode` extends mono LCNF with `.type` arguments, `isIrrelevant` (`Type`/`Prop`) parameters,
  polymorphic constructor type arguments, `Decidable` constructors/cases, `Nat.zero`/`Nat.succ` and
  structural `Nat` cases, and `Quot.mk`.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false

public section

namespace LeanQbe.T.LeanLCNF.Mono

open LeanQbe.T.LeanLCNF

/-! ## 1. Constructor Field Layout Metadata -/

/-- Mirror of `Lean.Compiler.LCNF.CtorFieldInfo` (non-spilled constructor field layout). -/
inductive LcFieldInfo where
  | erased
  | void
  | object (idx : Nat) (ty : LcTy)
  | usize  (idx : Nat)
  | scalar (sz : Nat) (off : Nat) (ty : LcTy)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Mirror of `Lean.Compiler.LCNF.CtorLayout` pairing `LcCtor` with per-field layout info. -/
structure LcCtorLayout where
  ctor   : LcCtor
  fields : List LcFieldInfo
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Build an all-object constructor layout from field types. -/
@[expose] def LcCtorLayout.allObjects (name : String) (cidx : Nat) (tys : List LcTy) :
    LcCtorLayout :=
  let rec mkFields (i : Nat) : List LcTy → List LcFieldInfo
    | [] => []
    | t :: ts => .object i t :: mkFields (i + 1) ts
  { ctor := { name := name, cidx := cidx, size := tys.length, usize := 0, ssize := 0 }
    fields := mkFields 0 tys }

/-- Canonical `Bool.false` layout (`cidx = 0`, scalar tag). -/
@[expose] def boolFalseLayout : LcCtorLayout :=
  { ctor := { name := "Bool.false", cidx := 0, size := 0, usize := 0, ssize := 0 }, fields := [] }

/-- Canonical `Bool.true` layout (`cidx = 1`, scalar tag). -/
@[expose] def boolTrueLayout : LcCtorLayout :=
  { ctor := { name := "Bool.true", cidx := 1, size := 0, usize := 0, ssize := 0 }, fields := [] }

/-! ## 2. Monomorphic LCNF AST (`Phase.mono`) -/

/-- Mirror of `LetValue .pure` at `Phase.mono` (plus `.box`/`.unbox` for `ExplicitBoxing`). -/
inductive LcMonoVal where
  | lit (l : LcLit)
  | erased
  | copy (x : Nat)
  | ctor (layout : LcCtorLayout) (args : List LcArg)
  | proj (ctor : LcCtor) (field : LcFieldInfo) (x : Nat)
  | const (f : String) (args : List LcArg)
  | fvar (f : Nat) (args : List LcArg)
  | box (ty : LcTy) (x : Nat)
  | unbox (x : Nat)
  deriving Repr, BEq, Inhabited

private inductive LcMonoValField where
  | lit (l : LcLit)
  | nat (x : Nat)
  | layout (l : LcCtorLayout)
  | args (as : List LcArg)
  | ctor (c : LcCtor)
  | field (f : LcFieldInfo)
  | str (s : String)
  | ty (t : LcTy)
  deriving DecidableEq

private def LcMonoVal.encode : LcMonoVal → Nat × List LcMonoValField
  | .lit l => (0, [.lit l])
  | .erased => (1, [])
  | .copy x => (2, [.nat x])
  | .ctor l as => (3, [.layout l, .args as])
  | .proj c f x => (4, [.ctor c, .field f, .nat x])
  | .const f as => (5, [.str f, .args as])
  | .fvar f as => (6, [.nat f, .args as])
  | .box t x => (7, [.ty t, .nat x])
  | .unbox x => (8, [.nat x])

private noncomputable def LcMonoVal.decode : Nat × List LcMonoValField → Option LcMonoVal
  | (0, [.lit l]) => some (.lit l)
  | (1, []) => some .erased
  | (2, [.nat x]) => some (.copy x)
  | (3, [.layout l, .args as]) => some (.ctor l as)
  | (4, [.ctor c, .field f, .nat x]) => some (.proj c f x)
  | (5, [.str f, .args as]) => some (.const f as)
  | (6, [.nat f, .args as]) => some (.fvar f as)
  | (7, [.ty t, .nat x]) => some (.box t x)
  | (8, [.nat x]) => some (.unbox x)
  | _ => none

private theorem LcMonoVal.decode_encode (v : LcMonoVal) :
    LcMonoVal.decode (LcMonoVal.encode v) = some v := by
  cases v <;> rfl

def LcMonoVal.decEq : DecidableEq LcMonoVal := fun a b =>
  if h : LcMonoVal.encode a = LcMonoVal.encode b then
    isTrue (by
      have h' := congrArg LcMonoVal.decode h
      rw [LcMonoVal.decode_encode, LcMonoVal.decode_encode] at h'
      exact Option.some.inj h')
  else
    isFalse (fun hab => h (congrArg LcMonoVal.encode hab))

instance : DecidableEq LcMonoVal := LcMonoVal.decEq

mutual
/-- Mirror of `Alt .pure` at `Phase.mono`, binding constructor fields directly on `.alt`. -/
inductive LcMonoAlt where
  | alt (layout : LcCtorLayout) (params : List LcParam) (body : LcMonoCode)
  | dflt (body : LcMonoCode)
  deriving Repr

/-- Mirror of `Code .pure` at `Phase.mono` (including local `.fun_` and `.jp`). -/
inductive LcMonoCode where
  | let_ (x : Nat) (ty : LcTy) (v : LcMonoVal) (k : LcMonoCode)
  | fun_ (f : Nat) (ps : List LcParam) (retTy : LcTy) (body : LcMonoCode) (k : LcMonoCode)
  | jp (j : Nat) (ps : List LcParam) (retTy : LcTy) (body : LcMonoCode) (k : LcMonoCode)
  | jmp (j : Nat) (args : List LcArg)
  | cases (x : Nat) (retTy : LcTy) (alts : List LcMonoAlt)
  | ret (a : LcArg)
  | unreach (ty : LcTy)
  deriving Repr
end

instance : Inhabited LcMonoCode := ⟨.unreach .erased⟩
instance : Inhabited LcMonoAlt := ⟨.dflt (.unreach .erased)⟩

mutual
/-- Structural boolean equality on `LcMonoCode`. -/
def LcMonoCode.beq : LcMonoCode → LcMonoCode → Bool
  | .let_ x1 t1 v1 k1, .let_ x2 t2 v2 k2 =>
    x1 == x2 && t1 == t2 && v1 == v2 && LcMonoCode.beq k1 k2
  | .fun_ f1 p1 r1 b1 k1, .fun_ f2 p2 r2 b2 k2 =>
    f1 == f2 && p1 == p2 && r1 == r2 && LcMonoCode.beq b1 b2 && LcMonoCode.beq k1 k2
  | .jp j1 p1 r1 b1 k1, .jp j2 p2 r2 b2 k2 =>
    j1 == j2 && p1 == p2 && r1 == r2 && LcMonoCode.beq b1 b2 && LcMonoCode.beq k1 k2
  | .jmp j1 a1, .jmp j2 a2 => j1 == j2 && a1 == a2
  | .cases x1 r1 alts1, .cases x2 r2 alts2 =>
    x1 == x2 && r1 == r2 && LcMonoAlt.beqList alts1 alts2
  | .ret a1, .ret a2 => a1 == a2
  | .unreach t1, .unreach t2 => t1 == t2
  | _, _ => false
termination_by structural x _ => x

/-- Structural boolean equality on `LcMonoAlt`. -/
def LcMonoAlt.beq : LcMonoAlt → LcMonoAlt → Bool
  | .alt l1 p1 b1, .alt l2 p2 b2 => l1 == l2 && p1 == p2 && LcMonoCode.beq b1 b2
  | .dflt b1, .dflt b2 => LcMonoCode.beq b1 b2
  | _, _ => false
termination_by structural x _ => x

/-- Structural boolean equality on `List LcMonoAlt`. -/
def LcMonoAlt.beqList : List LcMonoAlt → List LcMonoAlt → Bool
  | [], [] => true
  | a1 :: as1, a2 :: as2 => LcMonoAlt.beq a1 a2 && LcMonoAlt.beqList as1 as2
  | _, _ => false
termination_by structural x _ => x
end

instance : BEq LcMonoCode := ⟨LcMonoCode.beq⟩
instance : BEq LcMonoAlt := ⟨LcMonoAlt.beq⟩

/-- A monomorphic LCNF top-level declaration. -/
structure LcMonoDecl where
  name   : String
  params : List LcParam
  retTy  : LcTy
  body   : LcMonoCode
  inline : Bool := false
  deriving Repr, BEq, Inhabited

/-- Pretty-printed snapshot of an extracted `.mono` declaration. -/
structure LcMonoSnap where
  name : String
  pp   : String
  deriving Repr, BEq, Inhabited

/-- A transitively closed monomorphic LCNF module. -/
structure LcMonoModule where
  name    : String
  roots   : List String
  decls   : List LcMonoDecl
  externs : List LcExtern
  snaps   : List LcMonoSnap := []
  deriving Repr, BEq, Inhabited

@[expose] section

/-- Look up the parameter arity of `f` in `m.decls` or `m.externs`. -/
def LcMonoModule.arityOf (m : LcMonoModule) (f : String) : Option Nat :=
  match m.decls.find? (·.name == f) with
  | some d => some d.params.length
  | none => (m.externs.find? (·.name == f)).map (·.params.length)

/-! ## 3. Free Variables, Join-Point Sets, Fresh-ID Bounds, & Traversals -/

/-- Deduplicate `Nat` list preserving first occurrence. -/
def dedupNats (xs : List Nat) : List Nat :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- Remove all elements in `rem` from `xs`. -/
def eraseNats (xs rem : List Nat) : List Nat :=
  xs.filter fun x => !rem.contains x

/-- Parameter IDs of a parameter list. -/
def paramIds (ps : List LcParam) : List Nat :=
  ps.map (·.id)

/-- Free variable of a single `LcArg`. -/
def argFreeVars : LcArg → List Nat
  | .erased => []
  | .var x => [x]

/-- Free variables of a list of `LcArg`s. -/
def argsFreeVars : List LcArg → List Nat
  | [] => []
  | a :: as => argFreeVars a ++ argsFreeVars as

/-- Free variables referenced by an `LcMonoVal`. -/
def LcMonoVal.freeVars : LcMonoVal → List Nat
  | .lit _ | .erased => []
  | .copy x | .proj _ _ x | .box _ x | .unbox x => [x]
  | .ctor _ as | .const _ as => argsFreeVars as
  | .fvar f as => f :: argsFreeVars as

mutual
/-- Free term and local-function variables of `LcMonoCode` (excluding lexically bound IDs). -/
def LcMonoCode.freeVars : LcMonoCode → List Nat
  | .let_ x _ v k => v.freeVars ++ eraseNats k.freeVars [x]
  | .fun_ f ps _ body k =>
    eraseNats body.freeVars (paramIds ps) ++ eraseNats k.freeVars [f]
  | .jp _ ps _ body k =>
    eraseNats body.freeVars (paramIds ps) ++ k.freeVars
  | .jmp _ as => argsFreeVars as
  | .cases x _ alts => x :: LcMonoAlt.freeVarsList alts
  | .ret a => argFreeVars a
  | .unreach _ => []

/-- Free variables of a `cases` alternative. -/
def LcMonoAlt.freeVars : LcMonoAlt → List Nat
  | .alt _ ps body => eraseNats body.freeVars (paramIds ps)
  | .dflt body => body.freeVars

/-- Free variables across a list of `cases` alternatives. -/
def LcMonoAlt.freeVarsList : List LcMonoAlt → List Nat
  | [] => []
  | a :: as => a.freeVars ++ LcMonoAlt.freeVarsList as
end

mutual
/-- Free join-point IDs jumped to in `LcMonoCode` (local `.fun_` bodies have isolated `PJEnv`). -/
def LcMonoCode.freeJps : LcMonoCode → List Nat
  | .let_ _ _ _ k => k.freeJps
  | .fun_ _ _ _ _ k => k.freeJps
  | .jp j _ _ body k => eraseNats body.freeJps [j] ++ eraseNats k.freeJps [j]
  | .jmp j _ => [j]
  | .cases _ _ alts => LcMonoAlt.freeJpsList alts
  | .ret _ | .unreach _ => []

/-- Free join-point IDs of a `cases` alternative. -/
def LcMonoAlt.freeJps : LcMonoAlt → List Nat
  | .alt _ _ body => body.freeJps
  | .dflt body => body.freeJps

/-- Free join-point IDs across a list of `cases` alternatives. -/
def LcMonoAlt.freeJpsList : List LcMonoAlt → List Nat
  | [] => []
  | a :: as => a.freeJps ++ LcMonoAlt.freeJpsList as
end

/-- Max variable ID in a list of `Nat`s. -/
def maxNatList : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.max x (maxNatList xs)

/-- Max parameter ID in `ps`. -/
def maxParamId (ps : List LcParam) : Nat :=
  maxNatList (paramIds ps)

/-- Max variable ID referenced in `LcArg`. -/
def argMaxId : LcArg → Nat
  | .erased => 0
  | .var x => x

/-- Max variable ID referenced in `List LcArg`. -/
def argsMaxId : List LcArg → Nat
  | [] => 0
  | a :: as => Nat.max (argMaxId a) (argsMaxId as)

/-- Max variable ID referenced in `LcMonoVal`. -/
def LcMonoVal.maxId : LcMonoVal → Nat
  | .lit _ | .erased => 0
  | .copy x | .proj _ _ x | .box _ x | .unbox x => x
  | .ctor _ as | .const _ as => argsMaxId as
  | .fvar f as => Nat.max f (argsMaxId as)

mutual
/-- Maximum variable / local-fun / join-point ID appearing anywhere (free or bound) in `c`. -/
def LcMonoCode.maxId : LcMonoCode → Nat
  | .let_ x _ v k => Nat.max x (Nat.max v.maxId k.maxId)
  | .fun_ f ps _ body k => Nat.max f (Nat.max (maxParamId ps) (Nat.max body.maxId k.maxId))
  | .jp j ps _ body k => Nat.max j (Nat.max (maxParamId ps) (Nat.max body.maxId k.maxId))
  | .jmp j as => Nat.max j (argsMaxId as)
  | .cases x _ alts => Nat.max x (LcMonoAlt.maxIdList alts)
  | .ret a => argMaxId a
  | .unreach _ => 0

/-- Maximum ID appearing in an `LcMonoAlt`. -/
def LcMonoAlt.maxId : LcMonoAlt → Nat
  | .alt _ ps body => Nat.max (maxParamId ps) body.maxId
  | .dflt body => body.maxId

/-- Maximum ID appearing in a list of `LcMonoAlt`s. -/
def LcMonoAlt.maxIdList : List LcMonoAlt → Nat
  | [] => 0
  | a :: as => Nat.max a.maxId (LcMonoAlt.maxIdList as)
end

/-- Maximum ID appearing in an `LcMonoDecl`. -/
def LcMonoDecl.maxId (d : LcMonoDecl) : Nat :=
  Nat.max (maxParamId d.params) d.body.maxId

/-- Maximum ID appearing across an `LcMonoModule`. -/
def LcMonoModule.maxId (m : LcMonoModule) : Nat :=
  m.decls.foldl (fun acc d => Nat.max acc d.maxId) 0

mutual
/-- True iff `c` contains zero local `.fun_` declarations (post-`LambdaLifting` invariant). -/
def LcMonoCode.hasNoLocalFuns : LcMonoCode → Bool
  | .let_ _ _ _ k => k.hasNoLocalFuns
  | .fun_ _ _ _ _ _ => false
  | .jp _ _ _ body k => body.hasNoLocalFuns && k.hasNoLocalFuns
  | .jmp _ _ | .ret _ | .unreach _ => true
  | .cases _ _ alts => LcMonoAlt.hasNoLocalFunsList alts

/-- True iff an `LcMonoAlt` contains zero local `.fun_` declarations. -/
def LcMonoAlt.hasNoLocalFuns : LcMonoAlt → Bool
  | .alt _ _ body => body.hasNoLocalFuns
  | .dflt body => body.hasNoLocalFuns

/-- True iff all alternatives contain zero local `.fun_` declarations. -/
def LcMonoAlt.hasNoLocalFunsList : List LcMonoAlt → Bool
  | [] => true
  | a :: as => a.hasNoLocalFuns && LcMonoAlt.hasNoLocalFunsList as
end

/-- True iff every declaration in `m` has zero local `.fun_` declarations. -/
def LcMonoModule.hasNoLocalFuns (m : LcMonoModule) : Bool :=
  m.decls.all fun d => d.body.hasNoLocalFuns

end

/-! ## 4. Polymorphic Base LCNF AST (`Phase.base`, input to `ToMono`) -/

/-- Mirror of `Arg .pure` at `Phase.base`, retaining `.type` arguments before `ToMono` erasure. -/
inductive LcBaseArg where
  | erased
  | type
  | var (id : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Function / join-point / pattern parameter at `Phase.base`.
`isIrrelevant` marks `Type u` / `Prop` / type-former parameters erased by `ToMono`. -/
structure LcBaseParam where
  id           : Nat
  ty           : LcTy
  isIrrelevant : Bool := false
  borrow       : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Convert an `LcBaseParam` to its monomorphic `LcParam` (`ty := .erased` if irrelevant). -/
@[expose] def LcBaseParam.toMonoParam (p : LcBaseParam) : LcParam :=
  { id := p.id, ty := if p.isIrrelevant then .erased else p.ty, borrow := p.borrow }

/-- Mirror of `LetValue .pure` at `Phase.base`, explicitly exposing pre-monomorphization forms
(`Nat.zero`, `Nat.succ`, `Decidable` constructors, `Quot.mk`, polymorphic constructor type args,
and `erasedMask` on `.const` calls). -/
inductive LcBaseVal where
  | lit (l : LcLit)
  | erased
  | copy (x : Nat)
  | natZero
  | natSucc (a : LcBaseArg)
  | decidableCtor (val : Bool) (propArg proofArg : LcBaseArg)
  | quotMk (tyArg relArg valArg : LcBaseArg)
  | ctor (layout : LcCtorLayout) (numTypeParams : Nat) (args : List LcBaseArg)
  | proj (ctor : LcCtor) (field : LcFieldInfo) (x : Nat)
  | const (f : String) (erasedMask : List Bool) (args : List LcBaseArg)
  | fvar (f : Nat) (args : List LcBaseArg)
  deriving Repr, BEq, Inhabited

private inductive LcBaseValField where
  | lit (l : LcLit)
  | nat (x : Nat)
  | arg (a : LcBaseArg)
  | bool (b : Bool)
  | layout (l : LcCtorLayout)
  | args (as : List LcBaseArg)
  | ctor (c : LcCtor)
  | field (f : LcFieldInfo)
  | str (s : String)
  | mask (bs : List Bool)
  deriving DecidableEq

private def LcBaseVal.encode : LcBaseVal → Nat × List LcBaseValField
  | .lit l => (0, [.lit l])
  | .erased => (1, [])
  | .copy x => (2, [.nat x])
  | .natZero => (3, [])
  | .natSucc a => (4, [.arg a])
  | .decidableCtor v p q => (5, [.bool v, .arg p, .arg q])
  | .quotMk t r v => (6, [.arg t, .arg r, .arg v])
  | .ctor l n as => (7, [.layout l, .nat n, .args as])
  | .proj c f x => (8, [.ctor c, .field f, .nat x])
  | .const f m as => (9, [.str f, .mask m, .args as])
  | .fvar f as => (10, [.nat f, .args as])

private noncomputable def LcBaseVal.decode : Nat × List LcBaseValField → Option LcBaseVal
  | (0, [.lit l]) => some (.lit l)
  | (1, []) => some .erased
  | (2, [.nat x]) => some (.copy x)
  | (3, []) => some .natZero
  | (4, [.arg a]) => some (.natSucc a)
  | (5, [.bool v, .arg p, .arg q]) => some (.decidableCtor v p q)
  | (6, [.arg t, .arg r, .arg v]) => some (.quotMk t r v)
  | (7, [.layout l, .nat n, .args as]) => some (.ctor l n as)
  | (8, [.ctor c, .field f, .nat x]) => some (.proj c f x)
  | (9, [.str f, .mask m, .args as]) => some (.const f m as)
  | (10, [.nat f, .args as]) => some (.fvar f as)
  | _ => none

private theorem LcBaseVal.decode_encode (v : LcBaseVal) :
    LcBaseVal.decode (LcBaseVal.encode v) = some v := by
  cases v <;> rfl

def LcBaseVal.decEq : DecidableEq LcBaseVal := fun a b =>
  if h : LcBaseVal.encode a = LcBaseVal.encode b then
    isTrue (by
      have h' := congrArg LcBaseVal.decode h
      rw [LcBaseVal.decode_encode, LcBaseVal.decode_encode] at h'
      exact Option.some.inj h')
  else
    isFalse (fun hab => h (congrArg LcBaseVal.encode hab))

instance : DecidableEq LcBaseVal := LcBaseVal.decEq

mutual
/-- `cases` alternative at `Phase.base`. -/
inductive LcBaseAlt where
  | alt (layout : LcCtorLayout) (params : List LcBaseParam) (body : LcBaseCode)
  | dflt (body : LcBaseCode)
  deriving Repr

/-- `cases` dispatch at `Phase.base`: algebraic data, structural `Nat`, or `Decidable`
elimination. -/
inductive LcBaseCases where
  | data (x : Nat) (retTy : LcTy) (alts : List LcBaseAlt)
  | natCases (x : Nat) (retTy : LcTy) (zeroBody : LcBaseCode)
      (succParam : LcBaseParam) (succBody : LcBaseCode)
  | decidableCases (x : Nat) (retTy : LcTy)
      (falseParam : LcBaseParam) (falseBody : LcBaseCode)
      (trueParam : LcBaseParam) (trueBody : LcBaseCode)
  deriving Repr

/-- Mirror of `Code .pure` at `Phase.base`. -/
inductive LcBaseCode where
  | let_ (x : Nat) (ty : LcTy) (isIrrelevant : Bool) (v : LcBaseVal) (k : LcBaseCode)
  | fun_ (f : Nat) (ps : List LcBaseParam) (retTy : LcTy) (body : LcBaseCode) (k : LcBaseCode)
  | jp (j : Nat) (ps : List LcBaseParam) (retTy : LcTy) (body : LcBaseCode) (k : LcBaseCode)
  | jmp (j : Nat) (args : List LcBaseArg)
  | cases (cs : LcBaseCases)
  | ret (a : LcBaseArg)
  | unreach (ty : LcTy)
  deriving Repr
end

instance : Inhabited LcBaseCode := ⟨.unreach .erased⟩
instance : Inhabited LcBaseCases := ⟨.data 0 .erased []⟩
instance : Inhabited LcBaseAlt := ⟨.dflt (.unreach .erased)⟩

mutual
/-- Structural boolean equality on `LcBaseCode`. -/
def LcBaseCode.beq : LcBaseCode → LcBaseCode → Bool
  | .let_ x1 t1 ir1 v1 k1, .let_ x2 t2 ir2 v2 k2 =>
    x1 == x2 && t1 == t2 && ir1 == ir2 && v1 == v2 && LcBaseCode.beq k1 k2
  | .fun_ f1 p1 r1 b1 k1, .fun_ f2 p2 r2 b2 k2 =>
    f1 == f2 && p1 == p2 && r1 == r2 && LcBaseCode.beq b1 b2 && LcBaseCode.beq k1 k2
  | .jp j1 p1 r1 b1 k1, .jp j2 p2 r2 b2 k2 =>
    j1 == j2 && p1 == p2 && r1 == r2 && LcBaseCode.beq b1 b2 && LcBaseCode.beq k1 k2
  | .jmp j1 a1, .jmp j2 a2 => j1 == j2 && a1 == a2
  | .cases c1, .cases c2 => LcBaseCases.beq c1 c2
  | .ret a1, .ret a2 => a1 == a2
  | .unreach t1, .unreach t2 => t1 == t2
  | _, _ => false
termination_by structural x _ => x

/-- Structural boolean equality on `LcBaseCases`. -/
def LcBaseCases.beq : LcBaseCases → LcBaseCases → Bool
  | .data x1 r1 as1, .data x2 r2 as2 => x1 == x2 && r1 == r2 && LcBaseAlt.beqList as1 as2
  | .natCases x1 r1 zb1 sp1 sb1, .natCases x2 r2 zb2 sp2 sb2 =>
    x1 == x2 && r1 == r2 && sp1 == sp2 && LcBaseCode.beq zb1 zb2 && LcBaseCode.beq sb1 sb2
  | .decidableCases x1 r1 fp1 fb1 tp1 tb1, .decidableCases x2 r2 fp2 fb2 tp2 tb2 =>
    x1 == x2 && r1 == r2 && fp1 == fp2 && tp1 == tp2 &&
      LcBaseCode.beq fb1 fb2 && LcBaseCode.beq tb1 tb2
  | _, _ => false
termination_by structural x _ => x

/-- Structural boolean equality on `LcBaseAlt`. -/
def LcBaseAlt.beq : LcBaseAlt → LcBaseAlt → Bool
  | .alt l1 p1 b1, .alt l2 p2 b2 => l1 == l2 && p1 == p2 && LcBaseCode.beq b1 b2
  | .dflt b1, .dflt b2 => LcBaseCode.beq b1 b2
  | _, _ => false
termination_by structural x _ => x

/-- Structural boolean equality on `List LcBaseAlt`. -/
def LcBaseAlt.beqList : List LcBaseAlt → List LcBaseAlt → Bool
  | [], [] => true
  | a1 :: as1, a2 :: as2 => LcBaseAlt.beq a1 a2 && LcBaseAlt.beqList as1 as2
  | _, _ => false
termination_by structural x _ => x
end

instance : BEq LcBaseCode := ⟨LcBaseCode.beq⟩
instance : BEq LcBaseCases := ⟨LcBaseCases.beq⟩
instance : BEq LcBaseAlt := ⟨LcBaseAlt.beq⟩

/-- A `Phase.base` LCNF top-level declaration. -/
structure LcBaseDecl where
  name   : String
  params : List LcBaseParam
  retTy  : LcTy
  body   : LcBaseCode
  inline : Bool := false
  deriving Repr, BEq, Inhabited

/-- A transitively closed `Phase.base` LCNF module. -/
structure LcBaseModule where
  name    : String
  roots   : List String
  decls   : List LcBaseDecl
  externs : List LcExtern
  snaps   : List LcMonoSnap := []
  deriving Repr, BEq, Inhabited

@[expose] section

/-- Look up the parameter arity of `f` in `m.decls` or `m.externs`. -/
def LcBaseModule.arityOf (m : LcBaseModule) (f : String) : Option Nat :=
  match m.decls.find? (·.name == f) with
  | some d => some d.params.length
  | none => (m.externs.find? (·.name == f)).map (·.params.length)

/-- Max variable ID in an `LcBaseArg`. -/
def LcBaseArg.maxId : LcBaseArg → Nat
  | .erased | .type => 0
  | .var x => x

/-- Max variable ID in `List LcBaseArg`. -/
def LcBaseArg.maxIdList : List LcBaseArg → Nat
  | [] => 0
  | a :: as => Nat.max a.maxId (LcBaseArg.maxIdList as)

/-- Max parameter ID in `List LcBaseParam`. -/
def maxBaseParamId (ps : List LcBaseParam) : Nat :=
  maxNatList (ps.map (·.id))

/-- Max variable ID in an `LcBaseVal`. -/
def LcBaseVal.maxId : LcBaseVal → Nat
  | .lit _ | .erased | .natZero => 0
  | .copy x | .proj _ _ x => x
  | .natSucc a => a.maxId
  | .decidableCtor _ a1 a2 => Nat.max a1.maxId a2.maxId
  | .quotMk a1 a2 a3 => Nat.max a1.maxId (Nat.max a2.maxId a3.maxId)
  | .ctor _ _ as | .const _ _ as => LcBaseArg.maxIdList as
  | .fvar f as => Nat.max f (LcBaseArg.maxIdList as)

mutual
/-- Maximum ID appearing anywhere in `LcBaseCode`. -/
def LcBaseCode.maxId : LcBaseCode → Nat
  | .let_ x _ _ v k => Nat.max x (Nat.max v.maxId k.maxId)
  | .fun_ f ps _ body k => Nat.max f (Nat.max (maxBaseParamId ps) (Nat.max body.maxId k.maxId))
  | .jp j ps _ body k => Nat.max j (Nat.max (maxBaseParamId ps) (Nat.max body.maxId k.maxId))
  | .jmp j as => Nat.max j (LcBaseArg.maxIdList as)
  | .cases cs => LcBaseCases.maxId cs
  | .ret a => a.maxId
  | .unreach _ => 0

/-- Maximum ID appearing in `LcBaseCases`. -/
def LcBaseCases.maxId : LcBaseCases → Nat
  | .data x _ alts => Nat.max x (LcBaseAlt.maxIdList alts)
  | .natCases x _ zb sp sb => Nat.max x (Nat.max sp.id (Nat.max zb.maxId sb.maxId))
  | .decidableCases x _ fp fb tp tb =>
    Nat.max x (Nat.max fp.id (Nat.max tp.id (Nat.max fb.maxId tb.maxId)))

/-- Maximum ID appearing in `LcBaseAlt`. -/
def LcBaseAlt.maxId : LcBaseAlt → Nat
  | .alt _ ps body => Nat.max (maxBaseParamId ps) body.maxId
  | .dflt body => body.maxId

/-- Maximum ID appearing in `List LcBaseAlt`. -/
def LcBaseAlt.maxIdList : List LcBaseAlt → Nat
  | [] => 0
  | a :: as => Nat.max a.maxId (LcBaseAlt.maxIdList as)
end

/-- Maximum ID appearing in an `LcBaseDecl`. -/
def LcBaseDecl.maxId (d : LcBaseDecl) : Nat :=
  Nat.max (maxBaseParamId d.params) d.body.maxId

end

end LeanQbe.T.LeanLCNF.Mono
