/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Quartz Core Hardware Description Language Syntax & Semantics (`Quartz.Syntax`)

Lean 4 core AST and denotational semantics for Quartz (ported and extended from
`mit-plv/quartz` `lang/{domain,Syntax}.v`).

Key invariants:
- `QType.size (.array t n) := t.size * n` so `QType.packArray tl ++ t.pack hd`
  has type `BitVec (t.size * (n + 1))` by `rfl` with zero `BitVec.cast`.
- `QPath.struct` recurses structurally on the prefix field list (no `NoDup_pf`,
  no `String.eqb`, no `Eq.rec`).
- `QBinop.app {n m}` places `e2` in the HIGH `m` bits and `e1` in the LOW `n`
  bits (`(e2 ++ e1).cast (Nat.add_comm m n)`), matching `transform.v` & `sv.v`.
- Both first-order PHOAS `(QExpr, QEExpr, QFns)` and the 3-way mutual inductive
  `(QFn, QFnExpr, QFnEExpr)` share identical `.interp` reduction bodies so
  monomorphized `QFns.interp pkg x = QFn.interp orig x` closes by `rfl`.
- `QResetTree` & `QSeqModule` support mixed deterministic/unconstrained per-field
  reset and safety properties (`bads`), with zero `Cec`/`C0`/`Arch` dependencies.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

namespace LeanQbe.T.Examples.Quartz

/-! ## 1. Fixed-Length Hardware Vectors (`QVec`) -/

@[expose] public section
/-- Right-nested cons-inductive length-indexed vector for `QType.array` values. -/
inductive QVec (α : Type) : Nat → Type where
  | nil : QVec α 0
  | cons {n : Nat} (hd : α) (tl : QVec α n) : QVec α (n + 1)

namespace QVec
/-- Element-wise map over length-indexed `QVec` for `quartz_struct!`. -/
def qvecMap {α β : Type} (f : α → β) : {n : Nat} → QVec α n → QVec β n
  | _, .nil => .nil
  | _, .cons hd tl => .cons (f hd) (qvecMap f tl)
/-- Index lookup with default value on out-of-bounds access. -/
def getD {α : Type} (d : α) : {n : Nat} → QVec α n → Nat → α
  | _, .nil, _ => d
  | _, .cons hd _, 0 => hd
  | _, .cons _ tl, i + 1 => tl.getD d i
/-- Pointwise update at index `i` (no-op if `i ≥ n`). -/
def modify {α : Type} : {n : Nat} → QVec α n → Nat → (α → α) → QVec α n
  | _, .nil, _, _ => .nil
  | _, .cons hd tl, 0, f => .cons (f hd) tl
  | _, .cons hd tl, i + 1, f => .cons hd (tl.modify i f)
/-- Replace element at index `i` (no-op if `i ≥ n`). -/
def set {α : Type} {n : Nat} (v : QVec α n) (i : Nat) (x : α) : QVec α n :=
  v.modify i (fun _ => x)
/-- Vector of `n` copies of `x`. -/
def replicate {α : Type} : (n : Nat) → α → QVec α n
  | 0, _ => .nil
  | n + 1, x => .cons x (replicate n x)
/-- Build a vector of length `n` from a function on `Fin n`. -/
def ofFn {α : Type} : {n : Nat} → (Fin n → α) → QVec α n
  | 0, _ => .nil
  | n + 1, f => .cons (f ⟨0, Nat.zero_lt_succ n⟩) (ofFn (fun i => f i.succ))
/-- Map a function over every element of a vector. -/
def map {α β : Type} (f : α → β) : {n : Nat} → QVec α n → QVec β n
  | _, .nil => .nil
  | _, .cons hd tl => .cons (f hd) (tl.map f)
end QVec

/-! ## 2. Quartz Hardware Types (`QType`) -/

set_option genCtorIdx true in
/-- Quartz hardware type universe. -/
inductive QType where
  | bits (sz : Nat)
  | pair (a b : QType)
  | either (a b : QType)
  | struct (name : String) (fields : List (String × QType))
  | array (elem : QType) (len : Nat)

/-- Struct field descriptor list. -/
abbrev QStruct := List (String × QType)
/-- Zero-bit unit type. -/
abbrev QType.unit : QType := .bits 0
/-- One-bit boolean type. -/
abbrev QType.bool : QType := .bits 1

mutual
  /-- Structural boolean equality on `QType`. -/
  def QType.beq : QType → QType → Bool
    | .bits n1, .bits n2 => n1 == n2
    | .pair a1 b1, .pair a2 b2 => QType.beq a1 a2 && QType.beq b1 b2
    | .either a1 b1, .either a2 b2 => QType.beq a1 a2 && QType.beq b1 b2
    | .struct n1 fs1, .struct n2 fs2 => (n1 == n2) && QType.beqStruct fs1 fs2
    | .array e1 n1, .array e2 n2 => (n1 == n2) && QType.beq e1 e2
    | _, _ => false
  termination_by structural t1 => t1

  /-- Structural boolean equality on `QStruct`. -/
  def QType.beqStruct : QStruct → QStruct → Bool
    | [], [] => true
    | (n1, t1) :: r1, (n2, t2) :: r2 => (n1 == n2) && QType.beq t1 t2 && QType.beqStruct r1 r2
    | _, _ => false
  termination_by structural fs1 => fs1
end

instance : BEq QType := ⟨QType.beq⟩
end

public section
private theorem bAnd2 {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true :=
  (Bool.and_eq_true a b).mp h

private theorem qtype_beq_refl (t : QType) : QType.beq t t = true :=
  @QType.rec (fun a => QType.beq a a = true) (fun fs => QType.beqStruct fs fs = true)
    (fun p => QType.beq p.2 p.2 = true) (fun _ => beq_self_eq_true _)
    (fun _ _ ha hb => by change (QType.beq _ _ && QType.beq _ _) = true; rw [ha, hb]; rfl)
    (fun _ _ ha hb => by change (QType.beq _ _ && QType.beq _ _) = true; rw [ha, hb]; rfl)
    (fun _ _ hfs => by
      change ((_ == _) && QType.beqStruct _ _) = true; rw [beq_self_eq_true, hfs]; rfl)
    (fun _ _ he => by
      change ((_ == _) && QType.beq _ _) = true; rw [beq_self_eq_true, he]; rfl)
    rfl (fun _ _ hh ht => by
      change ((_ == _) && QType.beq _ _ && QType.beqStruct _ _) = true
      rw [beq_self_eq_true, hh, ht]; rfl) (fun _ _ ht => ht) t

private theorem qtype_beq_eq (t1 t2 : QType) (h : QType.beq t1 t2 = true) : t1 = t2 :=
  @QType.rec (fun a => ∀ b, QType.beq a b = true → a = b)
    (fun fs1 => ∀ fs2, QType.beqStruct fs1 fs2 = true → fs1 = fs2)
    (fun p => ∀ b, QType.beq p.2 b = true → p.2 = b)
    (fun _ b h => by
      cases b with | bits _ => exact congrArg _ (beq_iff_eq.mp h) | _ => exact Bool.noConfusion h)
    (fun _ _ ha hb t h => by
      cases t with
      | pair _ _ => have ⟨h1, h2⟩ := bAnd2 h; rw [ha _ h1, hb _ h2]
      | _ => exact Bool.noConfusion h)
    (fun _ _ ha hb t h => by
      cases t with
      | either _ _ => have ⟨h1, h2⟩ := bAnd2 h; rw [ha _ h1, hb _ h2]
      | _ => exact Bool.noConfusion h)
    (fun _ _ hfs t h => by
      cases t with
      | struct _ _ => have ⟨h1, h2⟩ := bAnd2 h; rw [beq_iff_eq.mp h1, hfs _ h2]
      | _ => exact Bool.noConfusion h)
    (fun _ _ he t h => by
      cases t with
      | array _ _ => have ⟨h1, h2⟩ := bAnd2 h; rw [beq_iff_eq.mp h1, he _ h2]
      | _ => exact Bool.noConfusion h)
    (fun fs2 h => by cases fs2 with | nil => rfl | cons _ _ => exact Bool.noConfusion h)
    (fun hd _ hh ht fs2 h => by
      cases hd; cases fs2 with | nil => exact Bool.noConfusion h | cons hd2 _ =>
        cases hd2; have ⟨h12, h3⟩ := bAnd2 h; have ⟨h1, h2⟩ := bAnd2 h12
        dsimp only at hh h1 h2; rw [beq_iff_eq.mp h1, hh _ h2, ht _ h3])
    (fun _ _ ht => ht) t1 t2 h
theorem QType.qtypeBeq_iff (t1 t2 : QType) : QType.beq t1 t2 = true ↔ t1 = t2 :=
  ⟨qtype_beq_eq t1 t2, fun h => h ▸ qtype_beq_refl t1⟩
theorem QType.qstructBeq_iff (fs1 fs2 : QStruct) : QType.beqStruct fs1 fs2 = true ↔ fs1 = fs2 := by
  refine ⟨?_, fun h => ?_⟩
  · induction fs1 generalizing fs2 with
    | nil => cases fs2 with | nil => intro _; rfl | cons _ _ => intro h; exact Bool.noConfusion h
    | cons p1 _ ih =>
        cases p1; cases fs2 with | nil => intro h; exact Bool.noConfusion h | cons p2 _ =>
          cases p2; intro h; have ⟨h12, h3⟩ := bAnd2 h; have ⟨h1, h2⟩ := bAnd2 h12
          rw [beq_iff_eq.mp h1, qtype_beq_eq _ _ h2, ih _ h3]
  · subst h; induction fs1 with | nil => rfl | cons p _ ih =>
      change ((p.1 == p.1) && QType.beq p.2 p.2 && QType.beqStruct _ _) = true
      rw [beq_self_eq_true, qtype_beq_refl, ih]; rfl
end

@[expose] public section
/-- Decidable equality on `QType`. -/
def QType.decEq (t1 t2 : QType) : Decidable (t1 = t2) :=
  decidable_of_iff (QType.beq t1 t2 = true) (QType.qtypeBeq_iff t1 t2)
/-- Decidable equality on `QStruct`. -/
def QType.decEqStruct (fs1 fs2 : QStruct) : Decidable (fs1 = fs2) :=
  decidable_of_iff (QType.beqStruct fs1 fs2 = true) (QType.qstructBeq_iff fs1 fs2)
instance : DecidableEq QType := QType.decEq

mutual
  /-- Packed bitwidth of a `QType`.
  Uses `t.size * n` for arrays so `t.size * (n + 1) = t.size * n + t.size` by `rfl`. -/
  def QType.size : QType → Nat
    | .bits sz => sz
    | .pair a b => a.size + b.size
    | .either a b => 1 + max a.size b.size
    | .struct _ fs => QType.sizeStruct fs
    | .array t n => t.size * n
  termination_by structural t => t
  /-- Packed bitwidth of a struct field list. -/
  def QType.sizeStruct : QStruct → Nat
    | [] => 0
    | (_, t) :: rest => t.size + QType.sizeStruct rest
  termination_by structural fs => fs
end

mutual
  /-- Denotational Lean type of a Quartz type. -/
  @[reducible] def QType.interp : QType → Type
    | .bits sz => BitVec sz
    | .pair a b => a.interp × b.interp
    | .either a b => a.interp ⊕ b.interp
    | .struct _ fs => QType.interpStruct fs
    | .array t n => QVec t.interp n
  termination_by structural t => t
  /-- Denotational Lean type of a struct field list (right-nested products ending in `Unit`). -/
  @[reducible] def QType.interpStruct : QStruct → Type
    | [] => Unit
    | (_, t) :: rest => t.interp × QType.interpStruct rest
  termination_by structural fs => fs
end

/-- Denotational function type between Quartz types. -/
abbrev QType.interpFn (a b : QType) : Type := a.interp → b.interp

mutual
  /-- Default (all-zero / left-branch) value of a Quartz type, used for out-of-bounds
  array accesses and default deterministic resets. -/
  def QType.default : (t : QType) → t.interp
    | .bits sz => 0#sz
    | .pair a b => (a.default, b.default)
    | .either a _ => Sum.inl a.default
    | .struct _ fs => QType.defaultStruct fs
    | .array t n => QVec.replicate n t.default
  termination_by structural t => t
  /-- Default value of a struct field list. -/
  def QType.defaultStruct : (fs : QStruct) → QType.interpStruct fs
    | [] => ()
    | (_, t) :: rest => (t.default, QType.defaultStruct rest)
  termination_by structural fs => fs
end

/-- Canonical unit value `0#0`. -/
def QType.unitVal : QType.unit.interp := 0#0
/-- Embed `Bool` into Quartz `QType.bool` (`BitVec 1`). -/
def QType.boolOfBool (b : Bool) : QType.bool.interp := BitVec.ofBool b
/-- Test whether a `BitVec 1` is non-zero (`1#1`). -/
def QType.boolToBool (v : QType.bool.interp) : Bool := v != 0#1

/-! ## 3. Paths / Type-With-Hole (`QPath`, Erased `NoDup_pf`) -/

/-- Structural path into a Quartz type (corresponding to upstream `typeWithHole`,
with `NoDup_pf` erased so field lookup recurses structurally on `prefixFields`). -/
inductive QPath where
  | hole
  | pairL (lhs : QPath) (rhs : QType)
  | pairR (lhs : QType) (rhs : QPath)
  | struct (sn : String) (prefixFields : QStruct) (fieldName : String)
      (inner : QPath) (suffixFields : QStruct)
  | array (len : Nat) (inner : QPath) (idxWidth : Nat)

/-- Plug a leaf type `t` into the hole of path `p`. -/
def QPath.plug : QPath → QType → QType
  | .hole, t => t
  | .pairL p b, t => .pair (p.plug t) b
  | .pairR a p, t => .pair a (p.plug t)
  | .struct sn l n p r, t => .struct sn (l ++ (n, p.plug t) :: r)
  | .array len p _, t => .array (p.plug t) len
/-- Index tuple type needed to traverse path `p`. -/
def QPath.indices : QPath → QType
  | .hole => .unit
  | .pairL p _ => p.indices
  | .pairR _ p => p.indices
  | .struct _ _ _ p _ => p.indices
  | .array _ p w => .pair (.bits w) p.indices
/-- Extract the field at position `l.length` from a struct value by structural recursion on `l`. -/
def QType.structGetAt :
    (l : QStruct) → {n : String} → {t : QType} → {r : QStruct} →
    QType.interpStruct (l ++ (n, t) :: r) → t.interp
  | [], _, _, _, (v, _) => v
  | (_, _) :: l', _, _, _, (_, rest) => QType.structGetAt l' rest
/-- Update the field at position `l.length` in a struct value by structural recursion on `l`. -/
def QType.structUpdAt :
    (l : QStruct) → {n : String} → {t : QType} → {r : QStruct} →
    QType.interpStruct (l ++ (n, t) :: r) → (t.interp → t.interp) →
    QType.interpStruct (l ++ (n, t) :: r)
  | [], _, _, _, (v, rest), f => (f v, rest)
  | (_, _) :: l', _, _, _, (v0, rest), f => (v0, QType.structUpdAt l' rest f)
/-- Project along path `p` with index tuple `idx`. Out-of-bounds array accesses yield `default`. -/
def QPath.get : (p : QPath) → {t : QType} → (p.plug t).interp → p.indices.interp → t.interp
  | .hole, _, v, _ => v
  | .pairL p _, _, (a, _), idx => p.get a idx
  | .pairR _ p, _, (_, b), idx => p.get b idx
  | .struct _ l _ p _, _, v, idx => p.get (QType.structGetAt l v) idx
  | .array _ p _, t, arr, (i, idx) => p.get (arr.getD (p.plug t).default i.toNat) idx
/-- Functionally update along path `p` with index tuple `idx`.
Out-of-bounds array updates are no-ops. -/
def QPath.upd : (p : QPath) → {t : QType} →
    (p.plug t).interp → p.indices.interp → (t.interp → t.interp) → (p.plug t).interp
  | .hole, _, v, _, f => f v
  | .pairL p _, _, (a, b), idx, f => (p.upd a idx f, b)
  | .pairR _ p, _, (a, b), idx, f => (a, p.upd b idx f)
  | .struct _ l _ p _, _, v, idx, f => QType.structUpdAt l v (fun u => p.upd u idx f)
  | .array _ p _, _, arr, (i, idx), f => arr.modify i.toNat (fun u => p.upd u idx f)

/-! ## 4. Unary and Binary Hardware Operators (`QUnop`, `QCompare`, `QBinop`) -/

/-- Unary hardware operators. -/
inductive QUnop : QType → QType → Type where
  | isZero {n : Nat} : QUnop (.bits n) .bool
  | not    {n : Nat} : QUnop (.bits n) (.bits n)
  | opp    {n : Nat} : QUnop (.bits n) (.bits n)
  | resize (signed : Bool) {n m : Nat} : QUnop (.bits n) (.bits m)
  | left   {l r : QType} : QUnop l (.either l r)
  | right  {l r : QType} : QUnop r (.either l r)
  | slice  {n : Nat} (start len : Nat) : QUnop (.bits n) (.bits len)

/-- Unsigned zero-extend or truncate. -/
abbrev QUnop.unsignedResize {n m : Nat} : QUnop (.bits n) (.bits m) := .resize false
/-- Signed sign-extend or truncate. -/
abbrev QUnop.signedResize {n m : Nat} : QUnop (.bits n) (.bits m) := .resize true

/-- Denotational semantics of `QUnop`.
`slice start len` uses `BitVec.extractLsb'`, zero-padding indices `start + j ≥ n`. -/
def QUnop.interp {a b : QType} (op : QUnop a b) : a.interp → b.interp :=
  QUnop.casesOn (motive := fun a b _ => a.interp → b.interp) op
    (fun {n} v => BitVec.ofBool (v == 0#n)) (fun v => ~~~v) (fun v => -v)
    (fun signed {_ m} v => Bool.casesOn signed (v.setWidth m) (v.signExtend m))
    Sum.inl Sum.inr (fun start len v => v.extractLsb' start len)

/-- Ordering predicate selector for `QBinop.compare`. -/
inductive QCompare where
  | lt | gt | le | ge

/-- Compact ordinal for `QCompare`. -/
def QCompare.tagIdx (c : QCompare) : Nat := QCompare.casesOn c 0 1 2 3
/-- Boolean equality on `QCompare`. -/
def QCompare.beq (a b : QCompare) : Bool := a.tagIdx == b.tagIdx
instance instBEqQCompare : BEq QCompare := ⟨QCompare.beq⟩

/-- Binary hardware operators. -/
inductive QBinop : QType → QType → QType → Type where
  | add     {n : Nat} : QBinop (.bits n) (.bits n) (.bits n)
  | sub     {n : Nat} : QBinop (.bits n) (.bits n) (.bits n)
  | and     {n : Nat} : QBinop (.bits n) (.bits n) (.bits n)
  | or      {n : Nat} : QBinop (.bits n) (.bits n) (.bits n)
  | xor     {n : Nat} : QBinop (.bits n) (.bits n) (.bits n)
  | slu     {n : Nat} : QBinop (.bits n) (.bits n) (.bits n)
  | sru     {n : Nat} : QBinop (.bits n) (.bits n) (.bits n)
  | srs     {n : Nat} : QBinop (.bits n) (.bits n) (.bits n)
  | mul     {n m z : Nat} : QBinop (.bits n) (.bits m) (.bits z)
  | eqBits  {n : Nat} : QBinop (.bits n) (.bits n) .bool
  | compare (signed : Bool) (cmp : QCompare) {n : Nat} : QBinop (.bits n) (.bits n) .bool
  | mkPair  {a b : QType} : QBinop a b (.pair a b)
  | app     {n m : Nat} : QBinop (.bits n) (.bits m) (.bits (n + m))

/-- Denotational semantics of `QBinop`.
- `app a b` places `b` in the HIGH `m` bits and `a` in the LOW `n` bits
  (matching `Zmod.app`, SV `{e2, e1}`, and C++ `(e2 << n) | e1`).
- `mul {n m z} a b` computes `BitVec.ofNat z (a.toNat * b.toNat)`. -/
def QBinop.interp {a b c : QType} (op : QBinop a b c) : a.interp → b.interp → c.interp :=
  QBinop.casesOn (motive := fun a b c _ => a.interp → b.interp → c.interp) op
    (fun x y => x + y) (fun x y => x - y) (fun x y => x &&& y) (fun x y => x ||| y)
    (fun x y => x ^^^ y) (fun x y => x <<< y.toNat) (fun x y => x >>> y.toNat)
    (fun x y => x.sshiftRight y.toNat)
    (fun {_ _ z} x y => BitVec.ofNat z (x.toNat * y.toNat))
    (fun x y => BitVec.ofBool (x == y))
    (fun signed cmp {_} x y =>
      BitVec.ofBool (Bool.casesOn signed
        (QCompare.casesOn cmp (x.ult y) (y.ult x) (x.ule y) (y.ule x))
        (QCompare.casesOn cmp (x.slt y) (y.slt x) (x.sle y) (y.sle x))))
    (fun x y => (x, y)) (fun {n m} x y => (y ++ x).cast (Nat.add_comm m n))

/-! ## 5. First-Order PHOAS Core (`QExpr`, `QEExpr`, `QFns`) -/

/-- Purely combinational Quartz expression parameterized by PHOAS `var` and `fn`. -/
inductive QExpr (var : QType → Type) (fn : QType → QType → Type) : QType → Type where
  | const {t : QType} (c : t.interp) : QExpr var fn t
  | var   {t : QType} (x : var t) : QExpr var fn t
  | get   {t : QType} (p : QPath) (r : QExpr var fn (p.plug t))
      (idx : QExpr var fn p.indices) : QExpr var fn t
  | unop  {t1 t : QType} (op : QUnop t1 t) (e1 : QExpr var fn t1) : QExpr var fn t
  | binop {t1 t2 t : QType} (op : QBinop t1 t2 t)
      (e1 : QExpr var fn t1) (e2 : QExpr var fn t2) : QExpr var fn t
  | ite   {t : QType} (cond : QExpr var fn .bool) (a b : QExpr var fn t) : QExpr var fn t
  | call  {a t : QType} (f : fn a t) (arg : QExpr var fn a) : QExpr var fn t

namespace QExpr
def tt {var : QType → Type} {fn : QType → QType → Type} : QExpr var fn .unit := .const 0#0
def btrue {var : QType → Type} {fn : QType → QType → Type} : QExpr var fn .bool := .const 1#1
def bfalse {var : QType → Type} {fn : QType → QType → Type} : QExpr var fn .bool := .const 0#1
def zero {var : QType → Type} {fn : QType → QType → Type} {n : Nat} : QExpr var fn (.bits n) :=
  .const 0#n

/-- Denotational interpreter for `QExpr`. -/
def interp : {t : QType} → QExpr QType.interp QType.interpFn t → t.interp
  | _, .const c => c
  | _, .var x => x
  | _, .get p r idx => p.get r.interp idx.interp
  | _, .unop op e1 => op.interp e1.interp
  | _, .binop op e1 e2 => op.interp e1.interp e2.interp
  | _, .ite c a b => if c.interp != 0#1 then a.interp else b.interp
  | _, .call f arg => f arg.interp
end QExpr

/-- Extended Quartz expression (function body with `let`/`bind`/`if`/`case`/`upd`). -/
inductive QEExpr (var : QType → Type) (fn : QType → QType → Type) : QType → Type where
  | ret  {t : QType} (e : QExpr var fn t) : QEExpr var fn t
  | letE (nameHint : String) {tx t : QType}
      (a : QExpr var fn tx) (body : var tx → QEExpr var fn t) : QEExpr var fn t
  | bind (nameHint : String) {tx t : QType}
      (a : QEExpr var fn tx) (body : var tx → QEExpr var fn t) : QEExpr var fn t
  | ite  {t : QType} (cond : QExpr var fn .bool) (a b : QEExpr var fn t) : QEExpr var fn t
  | case {l r t : QType} (scrut : QExpr var fn (.either l r))
      (onLeft : var l → QEExpr var fn t) (onRight : var r → QEExpr var fn t) : QEExpr var fn t
  | upd  {t : QType} (p : QPath) (idx : QExpr var fn p.indices)
      (s : QExpr var fn (p.plug t)) (v : QExpr var fn t) : QEExpr var fn (p.plug t)

/-- Denotational interpreter for `QEExpr`. -/
def QEExpr.interp : {t : QType} → QEExpr QType.interp QType.interpFn t → t.interp
  | _, .ret e => e.interp
  | _, .letE _ a body => (body a.interp).interp
  | _, .bind _ a body => (body a.interp).interp
  | _, .ite c a b => if c.interp != 0#1 then a.interp else b.interp
  | _, .case scrut onL onR =>
      match scrut.interp with
      | Sum.inl v => (onL v).interp
      | Sum.inr v => (onR v).interp
  | _, .upd p idx s v => p.upd s.interp idx.interp (fun _ => v.interp)

/-- Deeply embedded non-recursive telescope of Quartz functions (`fns`). -/
inductive QFns (var : QType → Type) (fn : QType → QType → Type) (a b : QType) : Type where
  | letFn {fa fb : QType} (fnNameHint argNameHint : String)
      (body : var fa → QEExpr var fn fb) (cont : fn fa fb → QFns var fn a b) : QFns var fn a b
  | retFn (fnNameHint argNameHint : String) (body : var a → QEExpr var fn b) : QFns var fn a b

/-- Denotational interpreter for `QFns`. -/
def QFns.interp {a b : QType} : QFns QType.interp QType.interpFn a b → a.interp → b.interp
  | .letFn _ _ body cont =>
      let f : QType.interpFn _ _ := fun x => (body x).interp
      (cont f).interp
  | .retFn _ _ body => fun x => (body x).interp

/-! ## 6. 3-Way Mutual Higher-Order Functions (`QFn`, `QFnExpr`, `QFnEExpr`) -/

mutual
  /-- User-authored modular Quartz function that may call other `QFn`s directly. -/
  inductive QFn (var : QType → Type) : QType → QType → Type where
    | mk {a b : QType} (body : var a → QFnEExpr var b) : QFn var a b
  /-- Expression inside a `QFn` body (structurally identical to `QExpr`, calling `QFn`). -/
  inductive QFnExpr (var : QType → Type) : QType → Type where
    | const {t : QType} (c : t.interp) : QFnExpr var t
    | var   {t : QType} (x : var t) : QFnExpr var t
    | get   {t : QType} (p : QPath) (r : QFnExpr var (p.plug t))
        (idx : QFnExpr var p.indices) : QFnExpr var t
    | unop  {t1 t : QType} (op : QUnop t1 t) (e1 : QFnExpr var t1) : QFnExpr var t
    | binop {t1 t2 t : QType} (op : QBinop t1 t2 t)
        (e1 : QFnExpr var t1) (e2 : QFnExpr var t2) : QFnExpr var t
    | ite   {t : QType} (cond : QFnExpr var .bool) (a b : QFnExpr var t) : QFnExpr var t
    | call  {a t : QType} (f : QFn var a t) (arg : QFnExpr var a) : QFnExpr var t
  /-- Extended expression inside a `QFn` body (structurally identical to `QEExpr`). -/
  inductive QFnEExpr (var : QType → Type) : QType → Type where
    | ret  {t : QType} (e : QFnExpr var t) : QFnEExpr var t
    | letE (nameHint : String) {tx t : QType}
        (a : QFnExpr var tx) (body : var tx → QFnEExpr var t) : QFnEExpr var t
    | bind (nameHint : String) {tx t : QType}
        (a : QFnEExpr var tx) (body : var tx → QFnEExpr var t) : QFnEExpr var t
    | ite  {t : QType} (cond : QFnExpr var .bool) (a b : QFnEExpr var t) : QFnEExpr var t
    | case {l r t : QType} (scrut : QFnExpr var (.either l r))
        (onLeft : var l → QFnEExpr var t) (onRight : var r → QFnEExpr var t) : QFnEExpr var t
    | upd  {t : QType} (p : QPath) (idx : QFnExpr var p.indices)
        (s : QFnExpr var (p.plug t)) (v : QFnExpr var t) : QFnEExpr var (p.plug t)
end

namespace QFnExpr
def tt {var : QType → Type} : QFnExpr var .unit := .const 0#0
def btrue {var : QType → Type} : QFnExpr var .bool := .const 1#1
def bfalse {var : QType → Type} : QFnExpr var .bool := .const 0#1
def zero {var : QType → Type} {n : Nat} : QFnExpr var (.bits n) := .const 0#n
end QFnExpr

/-- Direct `O(1)`-per-node structural interpreter for `QFn` (matching `QFns.interp` by `rfl`). -/
noncomputable def QFn.interp {a b : QType} (f : QFn QType.interp a b) : a.interp → b.interp :=
  @QFn.rec QType.interp (fun a b _ => a.interp → b.interp) (fun t _ => t.interp)
    (fun t _ => t.interp) (fun _ ih => ih) (fun c => c) (fun x => x)
    (fun p _ _ ir ii => p.get ir ii) (fun op _ ie => op.interp ie)
    (fun op _ _ ie1 ie2 => op.interp ie1 ie2) (fun _ _ _ ic ia ib => if ic != 0#1 then ia else ib)
    (fun _ _ ifn ia => ifn ia) (fun _ ie => ie) (fun _ {_ _} _ _ ia ib => ib ia)
    (fun _ {_ _} _ _ ia ib => ib ia) (fun _ _ _ ic ia ib => if ic != 0#1 then ia else ib)
    (fun _ _ _ is il ir => match is with | Sum.inl v => il v | Sum.inr v => ir v)
    (fun p _ _ _ ii is iv => p.upd is ii (fun _ => iv)) a b f

/-- Direct structural interpreter for `QFnEExpr` (matches `QEExpr.interp` by `rfl`). -/
noncomputable def QFnEExpr.interp {t : QType} (e : QFnEExpr QType.interp t) : t.interp :=
  QFn.interp (.mk fun (_ : QType.unit.interp) => e) 0#0

/-- Direct structural interpreter for `QFnExpr` (identical reduction bodies to `QExpr.interp`). -/
noncomputable def QFnExpr.interp {t : QType} (e : QFnExpr QType.interp t) : t.interp :=
  QFnEExpr.interp (.ret e)

/-! ## 7. Per-Field Reset Trees & Sequential Hardware Modules (`QResetTree`, `QSeqModule`) -/

/-- Standalone single-bit latch reset polarity (mapped to `Cec.Seq.LatchReset` in Backend). -/
inductive QResetBit where
  | zero | one | undef

/-- Compact ordinal for `QResetBit`. -/
def QResetBit.tagIdx (b : QResetBit) : Nat := QResetBit.casesOn b 0 1 2
/-- Boolean equality on `QResetBit`. -/
def QResetBit.beq (a b : QResetBit) : Bool := a.tagIdx == b.tagIdx
instance instBEqQResetBit : BEq QResetBit := ⟨QResetBit.beq⟩

mutual
  /-- Per-field / per-element reset specification supporting mixed deterministic control
  and unconstrained datapath storage. -/
  inductive QResetTree : QType → Type where
    | det    {t : QType} (val : t.interp) : QResetTree t
    | undef  (t : QType) : QResetTree t
    | pair   {a b : QType} (ra : QResetTree a) (rb : QResetTree b) : QResetTree (.pair a b)
    | struct (name : String) {fs : QStruct} (rfs : QResetFields fs) : QResetTree (.struct name fs)
    | array  {t : QType} {n : Nat} (elems : QResetArray t n) : QResetTree (.array t n)
  /-- Fieldwise reset specification matching a `QStruct`. -/
  inductive QResetFields : QStruct → Type where
    | nil : QResetFields []
    | cons {name : String} {t : QType} {rest : QStruct}
        (hd : QResetTree t) (tl : QResetFields rest) : QResetFields ((name, t) :: rest)
  /-- Elementwise reset specification matching a `QType.array`. -/
  inductive QResetArray : QType → Nat → Type where
    | nil  {t : QType} : QResetArray t 0
    | cons {t : QType} {n : Nat} (hd : QResetTree t) (tl : QResetArray t n) :
        QResetArray t (n + 1)
end

namespace QResetTree
def allZero (t : QType) : QResetTree t := .det t.default
def allDet {t : QType} (v : t.interp) : QResetTree t := .det v
def allUndef (t : QType) : QResetTree t := .undef t
end QResetTree

/-- Predicate asserting that concrete state `s` satisfies reset tree `r`. -/
def QResetTree.matchesState {t : QType} (r : QResetTree t) : t.interp → Prop :=
  @QResetTree.rec (fun t _ => t.interp → Prop) (fun fs _ => QType.interpStruct fs → Prop)
    (fun t n _ => QVec t.interp n → Prop) (fun val s => s = val) (fun _ _ => True)
    (fun _ _ iha ihb s => iha s.1 ∧ ihb s.2) (fun _ {_} _ ih s => ih s)
    (fun _ ih arr => ih arr) (fun _ => True) (fun _ _ ihh iht s => ihh s.1 ∧ iht s.2)
    (fun _ => True) (fun {t _} _ _ ihh iht arr =>
      @QVec.casesOn t.interp
        (fun k _ => Nat.casesOn k PUnit (fun m => (QVec t.interp m → Prop) → Prop))
        _ arr PUnit.unit (fun {_} sh st k => ihh sh ∧ k st) iht) t r

/-- Fieldwise reset satisfaction predicate. -/
def QResetFields.matchesState {fs : QStruct} (rfs : QResetFields fs) :
    QType.interpStruct fs → Prop :=
  QResetTree.matchesState (.struct "" rfs)

/-- Elementwise reset satisfaction predicate for arrays. -/
def QResetArray.matchesState {t : QType} {n : Nat} (elems : QResetArray t n) :
    QVec t.interp n → Prop :=
  QResetTree.matchesState (.array elems)

mutual
  /-- Canonical concrete initial state satisfying `r` (fills `undef` with `QType.default`). -/
  def QResetTree.defaultState : {t : QType} → QResetTree t → t.interp
    | _, .det val => val
    | _, .undef t => t.default
    | _, .pair ra rb => (ra.defaultState, rb.defaultState)
    | _, .struct _ rfs => QResetFields.defaultState rfs
    | _, .array elems => QResetArray.defaultState elems
  termination_by structural _ r => r

  /-- Canonical concrete initial state for struct fields. -/
  def QResetFields.defaultState : {fs : QStruct} → QResetFields fs → QType.interpStruct fs
    | [], .nil => ()
    | (_, _) :: _, .cons hd tl => (hd.defaultState, QResetFields.defaultState tl)
  termination_by structural _ rfs => rfs

  /-- Canonical concrete initial state for arrays. -/
  def QResetArray.defaultState {t : QType} : {n : Nat} → QResetArray t n → QVec t.interp n
    | 0, .nil => .nil
    | _ + 1, .cons rh rt => .cons rh.defaultState (QResetArray.defaultState rt)
  termination_by structural _ elems => elems
end

/-- Splice a child `QFns` telescope as a local `letFn` into a parent `QFns` telescope
without duplicating or unfolding the child body. -/
def bindQFns {var : QType → Type} {fn : QType → QType → Type} {fa fb a b : QType}
    (sub : QFns var fn fa fb) (cont : fn fa fb → QFns var fn a b) : QFns var fn a b :=
  match sub with
  | .letFn fnH argH body rest => .letFn fnH argH body (fun f => bindQFns (rest f) cont)
  | .retFn fnH argH body      => .letFn fnH argH body cont

/-- Sequential Quartz hardware module with reset specification, combinational transition
function `(State, In) → (State, Out)`, and optional safety failure predicates (`bads`). -/
structure QSeqModule (In State Out : QType) where
  name : String
  initState : QResetTree State := .det State.default
  step : ∀ (var : QType → Type) (fn : QType → QType → Type),
           QFns var fn (.pair State In) (.pair State Out)
  bads : List (∀ (var : QType → Type) (fn : QType → QType → Type),
           QFns var fn (.pair State In) .bool) := []

namespace QSeqModule
/-- Single-cycle combinational step function `(st, inp) ↦ (st', out)`. -/
def stepFn {In State Out : QType} (m : QSeqModule In State Out)
    (st : State.interp) (inp : In.interp) : State.interp × Out.interp :=
  (m.step QType.interp QType.interpFn).interp (st, inp)
/-- Architectural state at cycle `k` starting from `s0` under input stream `inputs`. -/
def stateAt {In State Out : QType} (m : QSeqModule In State Out)
    (s0 : State.interp) (inputs : Nat → In.interp) : Nat → State.interp
  | 0 => s0
  | k + 1 => (m.stepFn (m.stateAt s0 inputs k) (inputs k)).1
/-- Output observed at cycle `k` starting from `s0` under input stream `inputs`. -/
def outAt {In State Out : QType} (m : QSeqModule In State Out)
    (s0 : State.interp) (inputs : Nat → In.interp) (k : Nat) : Out.interp :=
  (m.stepFn (m.stateAt s0 inputs k) (inputs k)).2
/-- Run a finite list of input cycles from `s0`, returning `(finalState, outputs)`. -/
def runTrace {In State Out : QType} (m : QSeqModule In State Out)
    (s0 : State.interp) : List In.interp → State.interp × List Out.interp
  | [] => (s0, [])
  | inp :: rest =>
      let p1 := m.stepFn s0 inp
      let pf := m.runTrace p1.1 rest
      (pf.1, p1.2 :: pf.2)
/-- Whether any safety predicate in `m.bads` triggers at cycle `k`. -/
def badAt {In State Out : QType} (m : QSeqModule In State Out)
    (s0 : State.interp) (inputs : Nat → In.interp) (k : Nat) : Bool :=
  m.bads.any (fun b =>
    (b QType.interp QType.interpFn).interp (m.stateAt s0 inputs k, inputs k) != 0#1)
end QSeqModule
end

/-! ## 8. Non-Exposed Utility Instances, Helpers & Core Lemmas -/

public section
namespace QVec
private def eqbAux {α : Type} (eq : α → α → Bool) {n : Nat} (v1 : QVec α n) : QVec α n → Bool :=
  QVec.casesOn (motive := fun k _ => QVec α k → Bool) v1 (fun _ => true)
    (fun h1 t1 v2 =>
      @QVec.casesOn α (fun k _ => Nat.casesOn k PUnit (fun m => (QVec α m → Bool) → Bool)) _ v2
        PUnit.unit (fun h2 t2 recT => eq h1 h2 && recT t2) (eqbAux eq t1))

private theorem eqbAux_refl {α : Type} [DecidableEq α] {n : Nat} (v : QVec α n) :
    eqbAux (fun a b => decide (a = b)) v v = true := by
  induction v with
  | nil => rfl
  | cons _ _ ih => change (decide (_ = _) && _) = true; rw [decide_eq_true rfl, ih]; rfl
private theorem eqbAux_eq {α : Type} [DecidableEq α] {n : Nat} (v1 v2 : QVec α n)
    (h : eqbAux (fun a b => decide (a = b)) v1 v2 = true) : v1 = v2 := by
  induction v1 with
  | nil => cases v2; rfl
  | cons _ _ ih =>
      cases v2 with | cons _ _ => have ⟨h1, h2⟩ := bAnd2 h; rw [of_decide_eq_true h1, ih _ h2]
def beq {α : Type} [BEq α] {n : Nat} (v1 v2 : QVec α n) : Bool := eqbAux (· == ·) v1 v2
instance {α : Type} [BEq α] {n : Nat} : BEq (QVec α n) := ⟨beq⟩
def decEq {α : Type} [DecidableEq α] {n : Nat} (v1 v2 : QVec α n) : Decidable (v1 = v2) :=
  decidable_of_iff (eqbAux (fun a b => decide (a = b)) v1 v2 = true)
    ⟨eqbAux_eq v1 v2, fun h => h ▸ eqbAux_refl v1⟩
instance {α : Type} [DecidableEq α] {n : Nat} : DecidableEq (QVec α n) := decEq
private def toListAux {α : Type} {n : Nat} (v : QVec α n) : List α :=
  QVec.casesOn (motive := fun _ _ => List α) v [] (fun hd tl => hd :: toListAux tl)
/-- Convert `QVec` to `List` preserving element order (index `0` first). -/
def toList {α : Type} {n : Nat} (v : QVec α n) : List α := toListAux v
def reprPrec {α : Type} [Repr α] {n : Nat} (v : QVec α n) (p : Nat) : Std.Format :=
  Repr.addAppParen ("QVec " ++ reprArg v.toList) p
instance {α : Type} [Repr α] {n : Nat} : Repr (QVec α n) := ⟨reprPrec⟩
/-- Inverse round-trip lemma for `qvecMap` (`ofQ_toQ` / `toQ_ofQ`). -/
theorem qvecMap_inv {α β : Type} (f : α → β) (g : β → α) (h : ∀ x, g (f x) = x)
    {n : Nat} (v : QVec α n) : qvecMap g (qvecMap f v) = v := by
  induction v with
  | nil => rfl
  | cons hd tl ih =>
      change QVec.cons (g (f hd)) (qvecMap g (qvecMap f tl)) = QVec.cons hd tl; rw [h hd, ih]
@[simp] theorem getD_cons_zero {α : Type} (d : α) {n : Nat} (hd : α) (tl : QVec α n) :
    (QVec.cons hd tl).getD d 0 = hd := rfl
@[simp] theorem getD_cons_succ {α : Type} (d : α) {n : Nat} (hd : α) (tl : QVec α n) (i : Nat) :
    (QVec.cons hd tl).getD d (i + 1) = tl.getD d i := rfl
@[simp] theorem toList_length {α : Type} {n : Nat} (v : QVec α n) : v.toList.length = n := by
  induction v with | nil => rfl | cons _ _ ih => exact congrArg Nat.succ ih
theorem getD_replicate {α : Type} (d x : α) {n i : Nat} (h : i < n) :
    (QVec.replicate n x).getD d i = x := by
  induction n generalizing i with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ _ ih => cases i with | zero => rfl | succ _ => exact ih (Nat.lt_of_succ_lt_succ h)
theorem getD_ofFn {α : Type} (d : α) {n : Nat} (f : Fin n → α) {i : Nat} (h : i < n) :
    (QVec.ofFn f).getD d i = f ⟨i, h⟩ := by
  induction n generalizing i with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ _ ih =>
      cases i with | zero => rfl | succ _ => exact ih (fun j => f j.succ) (Nat.lt_of_succ_lt_succ h)
theorem getD_modify_eq {α : Type} (d : α) {n : Nat} (v : QVec α n) (f : α → α) {i : Nat}
    (h : i < n) : (v.modify i f).getD d i = f (v.getD d i) := by
  induction v generalizing i with
  | nil => exact absurd h (Nat.not_lt_zero _)
  | cons _ _ ih => cases i with | zero => rfl | succ _ => exact ih (Nat.lt_of_succ_lt_succ h)
theorem getD_modify_ne {α : Type} (d : α) {n : Nat} (v : QVec α n) (f : α → α) {i j : Nat}
    (h : i ≠ j) : (v.modify i f).getD d j = v.getD d j := by
  induction v generalizing i j with
  | nil => rfl
  | cons _ _ ih =>
      cases i with
      | zero => cases j with | zero => exact absurd rfl h | succ _ => rfl
      | succ _ => cases j with | zero => rfl | succ _ => exact ih (fun e => h (congrArg Nat.succ e))
theorem getD_set_eq {α : Type} (d : α) {n : Nat} (v : QVec α n) (x : α) {i : Nat}
    (h : i < n) : (v.set i x).getD d i = x := getD_modify_eq d v (fun _ => x) h
theorem getD_set_ne {α : Type} (d : α) {n : Nat} (v : QVec α n) (x : α) {i j : Nat}
    (h : i ≠ j) : (v.set i x).getD d j = v.getD d j := getD_modify_ne d v (fun _ => x) h
theorem ext_getD {α : Type} (d : α) {n : Nat} {v1 v2 : QVec α n}
    (h : ∀ i, i < n → v1.getD d i = v2.getD d i) : v1 = v2 := by
  induction v1 with
  | nil => cases v2; rfl
  | cons h1 _ ih =>
      cases v2 with | cons h2 _ =>
        have hh : h1 = h2 := h 0 (Nat.zero_lt_succ _)
        rw [hh, ih (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))]
end QVec

private def joinComma : List String → String
  | [] => ""
  | [s] => s
  | s :: r => s ++ ", " ++ joinComma r

private def qtypeReprStrAux (t : QType) : String :=
  QType.casesOn t (fun sz => s!"QType.bits {sz}")
    (fun a b => s!"QType.pair ({qtypeReprStrAux a}) ({qtypeReprStrAux b})")
    (fun a b => s!"QType.either ({qtypeReprStrAux a}) ({qtypeReprStrAux b})")
    (fun name fs =>
      let rec go : QStruct → List String
        | [] => []
        | (n, ft) :: r => s!"({_root_.reprStr n}, {qtypeReprStrAux ft})" :: go r
      s!"QType.struct {_root_.reprStr name} [{joinComma (go fs)}]")
    (fun elem n => s!"QType.array ({qtypeReprStrAux elem}) {n}")

/-- Pretty representation helper for `QType`. -/
def QType.reprStr (t : QType) : String := qtypeReprStrAux t
/-- Pretty representation helper for `QStruct`. -/
def QType.reprStruct (fs : QStruct) : String :=
  joinComma (fs.map fun p => s!"({_root_.reprStr p.1}, {qtypeReprStrAux p.2})")
def QType.reprPrec (t : QType) (p : Nat) : Std.Format := Repr.addAppParen t.reprStr p
instance : Repr QType := ⟨QType.reprPrec⟩

private def qpathBeq (p1 p2 : QPath) : Bool :=
  QPath.casesOn p1
    (QPath.casesOn p2 true (fun _ _ => false) (fun _ _ => false)
      (fun _ _ _ _ _ => false) (fun _ _ _ => false))
    (fun l1 r1 => QPath.casesOn p2 false (fun l2 r2 => qpathBeq l1 l2 && QType.beq r1 r2)
      (fun _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ => false))
    (fun l1 r1 => QPath.casesOn p2 false (fun _ _ => false)
      (fun l2 r2 => QType.beq l1 l2 && qpathBeq r1 r2)
      (fun _ _ _ _ _ => false) (fun _ _ _ => false))
    (fun s1 pre1 f1 i1 suf1 => QPath.casesOn p2 false (fun _ _ => false) (fun _ _ => false)
      (fun s2 pre2 f2 i2 suf2 =>
        (s1 == s2) && QType.beqStruct pre1 pre2 && (f1 == f2) &&
        qpathBeq i1 i2 && QType.beqStruct suf1 suf2)
      (fun _ _ _ => false))
    (fun n1 i1 w1 => QPath.casesOn p2 false (fun _ _ => false) (fun _ _ => false)
      (fun _ _ _ _ _ => false) (fun n2 i2 w2 => (n1 == n2) && qpathBeq i1 i2 && (w1 == w2)))

private theorem qpathBeq_refl (p : QPath) : qpathBeq p p = true := by
  induction p with
  | hole => rfl
  | pairL _ _ ih => change (qpathBeq _ _ && QType.beq _ _) = true; rw [ih, qtype_beq_refl]; rfl
  | pairR _ _ ih => change (QType.beq _ _ && qpathBeq _ _) = true; rw [qtype_beq_refl, ih]; rfl
  | struct s pre f _ suf ih =>
      change ((s == s) && QType.beqStruct pre pre && (f == f) &&
        qpathBeq _ _ && QType.beqStruct suf suf) = true
      rw [beq_self_eq_true, (QType.qstructBeq_iff pre pre).mpr rfl, beq_self_eq_true, ih,
        (QType.qstructBeq_iff suf suf).mpr rfl]; rfl
  | array n _ w ih =>
      change ((n == n) && qpathBeq _ _ && (w == w)) = true
      rw [beq_self_eq_true, ih, beq_self_eq_true]; rfl

private theorem qpathBeq_eq (p1 p2 : QPath) (h : qpathBeq p1 p2 = true) : p1 = p2 := by
  induction p1 generalizing p2 with
  | hole => cases p2 with | hole => rfl | _ => exact Bool.noConfusion h
  | pairL _ _ ih =>
      cases p2 with
      | pairL _ _ => have ⟨h1, h2⟩ := bAnd2 h; rw [ih _ h1, qtype_beq_eq _ _ h2]
      | _ => exact Bool.noConfusion h
  | pairR _ _ ih =>
      cases p2 with
      | pairR _ _ => have ⟨h1, h2⟩ := bAnd2 h; rw [qtype_beq_eq _ _ h1, ih _ h2]
      | _ => exact Bool.noConfusion h
  | struct _ _ _ _ _ ih =>
      cases p2 with
      | struct _ _ _ _ _ =>
          have ⟨h14, h5⟩ := bAnd2 h; have ⟨h13, h4⟩ := bAnd2 h14
          have ⟨h12, h3⟩ := bAnd2 h13; have ⟨h1, h2⟩ := bAnd2 h12
          rw [beq_iff_eq.mp h1, (QType.qstructBeq_iff _ _).mp h2,
            beq_iff_eq.mp h3, ih _ h4, (QType.qstructBeq_iff _ _).mp h5]
      | _ => exact Bool.noConfusion h
  | array _ _ _ ih =>
      cases p2 with
      | array _ _ _ =>
          have ⟨h12, h3⟩ := bAnd2 h; have ⟨h1, h2⟩ := bAnd2 h12
          rw [beq_iff_eq.mp h1, ih _ h2, beq_iff_eq.mp h3]
      | _ => exact Bool.noConfusion h

private def qpathReprStr (p : QPath) : String :=
  QPath.casesOn p "QPath.hole"
    (fun l r => s!"QPath.pairL ({qpathReprStr l}) ({r.reprStr})")
    (fun l r => s!"QPath.pairR ({l.reprStr}) ({qpathReprStr r})")
    (fun s pre f i suf =>
      s!"QPath.struct {_root_.reprStr s} [{QType.reprStruct pre}] {_root_.reprStr f} " ++
      s!"({qpathReprStr i}) [{QType.reprStruct suf}]")
    (fun n i w => s!"QPath.array {n} ({qpathReprStr i}) {w}")

def QPath.beq (p1 p2 : QPath) : Bool := qpathBeq p1 p2
def QPath.decEq (p1 p2 : QPath) : Decidable (p1 = p2) :=
  decidable_of_iff (qpathBeq p1 p2 = true) ⟨qpathBeq_eq p1 p2, fun h => h ▸ qpathBeq_refl p1⟩
def QPath.reprPrec (p : QPath) (prec : Nat) : Std.Format :=
  Repr.addAppParen (qpathReprStr p) prec
instance instBEqQPath : BEq QPath := ⟨QPath.beq⟩
instance instDecidableEqQPath : DecidableEq QPath := QPath.decEq
instance instReprQPath : Repr QPath := ⟨QPath.reprPrec⟩

theorem QCompare.eq_of_tagIdx {a b : QCompare} (h : a.tagIdx = b.tagIdx) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

instance instDecidableEqQCompare : DecidableEq QCompare := fun a b =>
  if h : a.tagIdx = b.tagIdx then isTrue (QCompare.eq_of_tagIdx h)
  else isFalse fun he => h (congrArg QCompare.tagIdx he)

def QCompare.reprPrec (c : QCompare) (_ : Nat) : Std.Format :=
  QCompare.casesOn c "QCompare.lt" "QCompare.gt" "QCompare.le" "QCompare.ge"
instance instReprQCompare : Repr QCompare := ⟨QCompare.reprPrec⟩

theorem QResetBit.eq_of_tagIdx {a b : QResetBit} (h : a.tagIdx = b.tagIdx) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

instance instDecidableEqQResetBit : DecidableEq QResetBit := fun a b =>
  if h : a.tagIdx = b.tagIdx then isTrue (QResetBit.eq_of_tagIdx h)
  else isFalse fun he => h (congrArg QResetBit.tagIdx he)

def QResetBit.reprPrec (b : QResetBit) (_ : Nat) : Std.Format :=
  QResetBit.casesOn b "QResetBit.zero" "QResetBit.one" "QResetBit.undef"
instance instReprQResetBit : Repr QResetBit := ⟨QResetBit.reprPrec⟩

private def qresetArrayOfQVecAux {t : QType} {n : Nat} (v : QVec (QResetTree t) n) :
    QResetArray t n :=
  QVec.casesOn (motive := fun k _ => QResetArray t k) v .nil
    (fun hd tl => .cons hd (qresetArrayOfQVecAux tl))

/-- Convert a `QVec` of element reset trees into a `QResetArray`. -/
def QResetArray.ofQVec {t : QType} {n : Nat} (v : QVec (QResetTree t) n) : QResetArray t n :=
  qresetArrayOfQVecAux v

theorem QResetTree.defaultState_matches {t : QType} (r : QResetTree t) :
    r.matchesState r.defaultState :=
  @QResetTree.rec (fun _ r => r.matchesState r.defaultState)
    (fun _ rfs => QResetFields.matchesState rfs (QResetFields.defaultState rfs))
    (fun _ _ elems => QResetArray.matchesState elems (QResetArray.defaultState elems))
    (fun _ => rfl) (fun _ => trivial) (fun _ _ iha ihb => ⟨iha, ihb⟩)
    (fun _ {_} _ ih => ih) (fun _ ih => ih) trivial (fun _ _ ihh iht => ⟨ihh, iht⟩)
    trivial (fun _ _ ihh iht => ⟨ihh, iht⟩) t r

theorem QResetFields.defaultState_matches {fs : QStruct} (rfs : QResetFields fs) :
    QResetFields.matchesState rfs (QResetFields.defaultState rfs) :=
  QResetTree.defaultState_matches (.struct "" rfs)
theorem QResetArray.defaultState_matches {t : QType} {n : Nat} (elems : QResetArray t n) :
    QResetArray.matchesState elems (QResetArray.defaultState elems) :=
  QResetTree.defaultState_matches (.array elems)
theorem QType.bool_cases (v : QType.bool.interp) : v = 0#1 ∨ v = 1#1 := by
  cases v with | ofFin f => rcases f with ⟨n, hn⟩; cases n with
    | zero => left; rfl
    | succ m => cases m with | zero => right; rfl | succ k =>
      exact absurd hn (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))))
theorem QSeqModule.runTrace_length {In State Out : QType} (m : QSeqModule In State Out)
    (s0 : State.interp) (inps : List In.interp) : (m.runTrace s0 inps).2.length = inps.length := by
  induction inps generalizing s0 with
  | nil => rfl | cons inp _ ih => exact congrArg Nat.succ (ih (m.stepFn s0 inp).1)
/-- Denotational transparency of `bindQFns` under `QFns.interp`. -/
theorem bindQFns_interp {fa fb a b : QType}
    (sub : QFns QType.interp QType.interpFn fa fb)
    (cont : QType.interpFn fa fb → QFns QType.interp QType.interpFn a b) (x : a.interp) :
    (bindQFns sub cont).interp x = (cont sub.interp).interp x := by
  induction sub with | letFn _ _ _ _ ih => exact ih _ | retFn _ _ _ => rfl
end
end LeanQbe.T.Examples.Quartz
