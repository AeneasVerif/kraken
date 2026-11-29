module

public import LeanQbe.T.IL

/-!
# Impure `LCNF` mirror and real `Lean.Compiler.LCNF.Decl .impure` extraction

`LcModule` is a `Type 0` mirror of Lean 4's final, impure LCNF (`Code .impure`,
`LetValue .impure`, `ImpureType`), read **directly** from the compiler's `impureExt`
(`getLocalImpureDecl?`), not from the legacy `Lean.IR.Decl`.

* `LcTy` mirrors `ImpureType` (`object`/`tobject`/`tagged`/`erased`/`void`/`uintN`/`usize`).
* `LcVal` mirrors `LetValue .impure` (`lit`, `erased`, `fvar` (= `ap`), `ctor`, `oproj`, `uproj`,
  `sproj`, `fap`, `pap`, `reset`, `reuse`, `box`, `unbox`, `isShared`).
* `LcCode` mirrors `Code .impure` (`let`, `jp`, `jmp`, `cases`, `return`, `unreach`, `oset`,
  `uset`, `sset`, `setTag`, `inc`, `dec`, `del`); `inc`/`dec[persistent]` are dropped exactly as
  `EmitC` drops them.
* `lcnf_of_lean! m [roots]` discovers the transitive `fap`/`pap` callees of `roots`, synthesizes
  `_boxed` wrappers of imported decls from their persisted impure signatures, records the imported
  callees as `LcExtern`s, and captures pretty-printed `.mono` and `.impure` snapshots (`LcSnap`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.LeanLCNF

/-! ## Core AST -/

/-- Mirror of `Lean.Compiler.LCNF.ImpureType`. -/
inductive LcTy where
  | object | tobject | tagged | erased | void
  | uint8 | uint16 | uint32 | uint64 | usize | float
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Unboxed scalar types. -/
def LcTy.isScalar : LcTy → Bool
  | .uint8 | .uint16 | .uint32 | .uint64 | .usize | .float => true
  | _ => false

/-- Bit width of the machine representation (`64` for every object word). -/
def LcTy.width : LcTy → Nat
  | .uint8 => 8
  | .uint16 => 16
  | .uint32 => 32
  | _ => 64

/-- The `LeanQbe.T` type carrying a value of this impure type. -/
def LcTy.toTTy (t : LcTy) : Ty := .bits t.width

/-- Mirror of `Lean.Compiler.LCNF.Arg .impure`. -/
inductive LcArg where
  | erased
  | var (id : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Mirror of `LitValue` (`scalar` covers `uint8`..`usize`; the width is the binder's type). -/
inductive LcLit where
  | nat (n : Nat)
  | str (s : String)
  | scalar (n : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Mirror of `CtorInfo`. -/
structure LcCtor where
  name : String
  cidx : Nat
  size : Nat
  usize : Nat
  ssize : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A constructor without any field is a tagged scalar. -/
def LcCtor.isScalar (c : LcCtor) : Bool := c.size == 0 && c.usize == 0 && c.ssize == 0

/-- Mirror of `LetValue .impure`. -/
inductive LcVal where
  | lit (l : LcLit)
  | erased
  | ap (f : Nat) (args : List LcArg)
  | ctor (c : LcCtor) (args : List LcArg)
  | oproj (i x : Nat)
  | uproj (i x : Nat)
  | sproj (n off x : Nat)
  | fap (f : String) (args : List LcArg)
  | pap (f : String) (args : List LcArg)
  | reset (n x : Nat)
  | reuse (x : Nat) (c : LcCtor) (upd : Bool) (args : List LcArg)
  | box (ty : LcTy) (x : Nat)
  | unbox (x : Nat)
  | isShared (x : Nat)
  deriving Repr, BEq, Inhabited

/-- Function / join-point parameter. -/
structure LcParam where
  id : Nat
  ty : LcTy
  borrow : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A `cases` alternative pattern (`ctorAlt info` or `default`). -/
inductive LcPat where
  | ctor (cidx : Nat) (name : String)
  | dflt
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Mirror of `Code .impure`. -/
inductive LcCode where
  | let_ (x : Nat) (ty : LcTy) (v : LcVal) (k : LcCode)
  | jp (j : Nat) (ps : List LcParam) (body : LcCode) (k : LcCode)
  | jmp (j : Nat) (args : List LcArg)
  | cases (x : Nat) (alts : List (LcPat × LcCode))
  | ret (x : LcArg)
  | unreach
  | oset (x i : Nat) (y : LcArg) (k : LcCode)
  | uset (x i y : Nat) (k : LcCode)
  | sset (x n off y : Nat) (ty : LcTy) (k : LcCode)
  | setTag (x cidx : Nat) (k : LcCode)
  | inc (x n : Nat) (check : Bool) (k : LcCode)
  | dec (x n : Nat) (check : Bool) (k : LcCode)
  | del (x : Nat) (k : LcCode)
  deriving Repr, BEq, Inhabited

/-- An impure LCNF declaration with code. -/
structure LcDecl where
  name : String
  params : List LcParam
  retTy : LcTy
  body : LcCode
  deriving Repr, BEq, Inhabited

/-- An imported callee (only its persisted impure signature is available). -/
structure LcExtern where
  name : String
  params : List LcTy
  retTy : LcTy
  deriving Repr, BEq, Inhabited

/-- Stage-by-stage pretty-printed snapshots of one extracted declaration. -/
structure LcSnap where
  name : String
  mono : String
  impure : String
  deriving Repr, BEq, Inhabited

/-- A transitively closed impure LCNF program. -/
structure LcModule where
  name : String
  roots : List String
  decls : List LcDecl
  externs : List LcExtern
  snaps : List LcSnap
  deriving Repr, BEq, Inhabited

/-! ## Traversals -/

mutual
/-- `(fap targets, pap targets, max ap arity)` of a code tree. -/
def LcCode.refs : LcCode → List String × List String × Nat
  | .let_ _ _ v k =>
    let (f, p, a) := k.refs
    match v with
    | .fap g _ => (g :: f, p, a)
    | .pap g _ => (f, g :: p, a)
    | .ap _ as => (f, p, Nat.max a as.length)
    | _ => (f, p, a)
  | .jp _ _ b k =>
    let (f1, p1, a1) := b.refs
    let (f2, p2, a2) := k.refs
    (f1 ++ f2, p1 ++ p2, Nat.max a1 a2)
  | .cases _ alts => LcCode.altsRefs alts
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => k.refs
  | .jmp _ _ | .ret _ | .unreach => ([], [], 0)

/-- `LcCode.refs` over `cases` alternatives. -/
def LcCode.altsRefs : List (LcPat × LcCode) → List String × List String × Nat
  | [] => ([], [], 0)
  | (_, b) :: rest =>
    let (f1, p1, a1) := b.refs
    let (f2, p2, a2) := LcCode.altsRefs rest
    (f1 ++ f2, p1 ++ p2, Nat.max a1 a2)
end

/-- Deduplicate preserving first occurrences. -/
def dedupStr (xs : List String) : List String :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- All `pap` targets of a module (closure-table order). -/
def LcModule.papTargets (m : LcModule) : List String :=
  dedupStr (m.decls.flatMap fun d => d.body.refs.2.1)

/-- Maximum `ap` arity of a module. -/
def LcModule.maxAp (m : LcModule) : Nat :=
  m.decls.foldl (fun a d => Nat.max a d.body.refs.2.2) 0

/-- Hex/decimal digit character (`0`–`15`, kernel-reducible). -/
def digitChar (d : Nat) : Char :=
  match d with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | 9 => '9'
  | 10 => 'a' | 11 => 'b' | 12 => 'c' | 13 => 'd' | 14 => 'e' | 15 => 'f'
  | _ => '0'

/-- Kernel-reducible base-`b` digit list (`Nat.toDigits` is not `@[expose]`d in `module` mode). -/
def natDigits (base : Nat) (n : Nat) : List Char :=
  let rec go (fuel n : Nat) (acc : List Char) : List Char :=
    match fuel with
    | 0 => acc
    | f + 1 =>
      let acc' := digitChar (n % base) :: acc
      if n < base then acc' else go f (n / base) acc'
  go 64 n []

/-- Mangle one character: ASCII alphanumerics and `_` are kept, other ASCII characters become `_`,
and a non-ASCII character `c` becomes `u<hex c>_` (so `σ₀`/`σ₁`/`Σ₀`/`Σ₁` stay distinct). -/
def mangleChar (c : Char) : String :=
  if c.isAlphanum || c == '_' then c.toString
  else if c.toNat < 128 then "_"
  else "u" ++ String.ofList (natDigits 16 c.toNat) ++ "_"

/-- Mangle a Lean name into a C/assembly symbol (`l_` prefix, no `.L` substrings). -/
def mangleLc (s : String) : String :=
  s.toList.foldl (fun acc c => acc ++ mangleChar c) "l_"

end LeanQbe.T.LeanLCNF
