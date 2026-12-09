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

namespace LeanQbe.T.Examples.Quartz

@[expose] public section

/-! ## 1. Fixed-Length Hardware Vectors (`QVec`) -/

/-- Right-nested cons-inductive length-indexed vector for `QType.array` values. -/
inductive QVec (α : Type) : Nat → Type where
  | nil : QVec α 0
  | cons {n : Nat} (hd : α) (tl : QVec α n) : QVec α (n + 1)

namespace QVec

def beq {α : Type} [BEq α] : {n : Nat} → QVec α n → QVec α n → Bool
  | 0, .nil, .nil => true
  | _ + 1, .cons h1 t1, .cons h2 t2 => (h1 == h2) && beq t1 t2

instance {α : Type} [BEq α] {n : Nat} : BEq (QVec α n) := ⟨beq⟩

def decEq {α : Type} [DecidableEq α] : {n : Nat} → (v1 v2 : QVec α n) → Decidable (v1 = v2)
  | 0, .nil, .nil => isTrue rfl
  | _ + 1, .cons h1 t1, .cons h2 t2 =>
      match decEq t1 t2, _root_.decEq h1 h2 with
      | isTrue ht, isTrue hh => isTrue (by subst hh; subst ht; rfl)
      | isFalse ht, _ => isFalse (fun h => by cases h; exact ht rfl)
      | _, isFalse hh => isFalse (fun h => by cases h; exact hh rfl)

instance {α : Type} [DecidableEq α] {n : Nat} : DecidableEq (QVec α n) := decEq

/-- Convert `QVec` to `List` preserving element order (index `0` first). -/
def toList {α : Type} : {n : Nat} → QVec α n → List α
  | _, .nil => []
  | _, .cons hd tl => hd :: tl.toList

/-- Element-wise map over length-indexed `QVec` for `quartz_struct!`. -/
def qvecMap {α β : Type} (f : α → β) : {n : Nat} → QVec α n → QVec β n
  | 0, .nil => .nil
  | _ + 1, .cons hd tl => .cons (f hd) (qvecMap f tl)

/-- Inverse round-trip lemma for `qvecMap` (`ofQ_toQ` / `toQ_ofQ`). -/
theorem qvecMap_inv {α β : Type} (f : α → β) (g : β → α) (h : ∀ x, g (f x) = x) :
    {n : Nat} → (v : QVec α n) → qvecMap g (qvecMap f v) = v
  | 0, .nil => rfl
  | _ + 1, .cons hd tl => by simp only [qvecMap, h hd, qvecMap_inv f g h tl]

instance {α : Type} [Repr α] {n : Nat} : Repr (QVec α n) where
  reprPrec v p := Repr.addAppParen ("QVec " ++ reprArg v.toList) p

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
    | .array t1 n1, .array t2 n2 => (n1 == n2) && QType.beq t1 t2
    | _, _ => false

  /-- Structural boolean equality on `QStruct`. -/
  def QType.beqStruct : QStruct → QStruct → Bool
    | [], [] => true
    | (n1, t1) :: r1, (n2, t2) :: r2 =>
        (n1 == n2) && QType.beq t1 t2 && QType.beqStruct r1 r2
    | _, _ => false
end

instance : BEq QType := ⟨QType.beq⟩

mutual
  /-- Decidable equality on `QType`. -/
  def QType.decEq : (t1 t2 : QType) → Decidable (t1 = t2)
    | .bits n1, .bits n2 =>
        if h : n1 = n2 then isTrue (h ▸ rfl)
        else isFalse (fun heq => by cases heq; exact h rfl)
    | .pair a1 b1, .pair a2 b2 =>
        match QType.decEq a1 a2, QType.decEq b1 b2 with
        | isTrue ha, isTrue hb => isTrue (by subst ha; subst hb; rfl)
        | isFalse ha, _ => isFalse (fun h => by cases h; exact ha rfl)
        | _, isFalse hb => isFalse (fun h => by cases h; exact hb rfl)
    | .either a1 b1, .either a2 b2 =>
        match QType.decEq a1 a2, QType.decEq b1 b2 with
        | isTrue ha, isTrue hb => isTrue (by subst ha; subst hb; rfl)
        | isFalse ha, _ => isFalse (fun h => by cases h; exact ha rfl)
        | _, isFalse hb => isFalse (fun h => by cases h; exact hb rfl)
    | .struct n1 fs1, .struct n2 fs2 =>
        match _root_.decEq n1 n2, QType.decEqStruct fs1 fs2 with
        | isTrue hn, isTrue hfs => isTrue (by subst hn; subst hfs; rfl)
        | isFalse hn, _ => isFalse (fun h => by cases h; exact hn rfl)
        | _, isFalse hfs => isFalse (fun h => by cases h; exact hfs rfl)
    | .array t1 n1, .array t2 n2 =>
        match QType.decEq t1 t2, _root_.decEq n1 n2 with
        | isTrue ht, isTrue hn => isTrue (by subst ht; subst hn; rfl)
        | isFalse ht, _ => isFalse (fun h => by cases h; exact ht rfl)
        | _, isFalse hn => isFalse (fun h => by cases h; exact hn rfl)
    | .bits _, .pair _ _ | .bits _, .either _ _ | .bits _, .struct _ _ | .bits _, .array _ _
    | .pair _ _, .bits _ | .pair _ _, .either _ _ | .pair _ _, .struct _ _ | .pair _ _, .array _ _
    | .either _ _, .bits _ | .either _ _, .pair _ _ | .either _ _, .struct _ _
    | .either _ _, .array _ _
    | .struct _ _, .bits _ | .struct _ _, .pair _ _ | .struct _ _, .either _ _
    | .struct _ _, .array _ _
    | .array _ _, .bits _ | .array _ _, .pair _ _ | .array _ _, .either _ _
    | .array _ _, .struct _ _ => isFalse (fun h => by cases h)

  /-- Decidable equality on `QStruct`. -/
  def QType.decEqStruct : (fs1 fs2 : QStruct) → Decidable (fs1 = fs2)
    | [], [] => isTrue rfl
    | (n1, t1) :: r1, (n2, t2) :: r2 =>
        match _root_.decEq n1 n2, QType.decEq t1 t2, QType.decEqStruct r1 r2 with
        | isTrue hn, isTrue ht, isTrue hr => isTrue (by subst hn; subst ht; subst hr; rfl)
        | isFalse hn, _, _ => isFalse (fun h => by cases h; exact hn rfl)
        | _, isFalse ht, _ => isFalse (fun h => by cases h; exact ht rfl)
        | _, _, isFalse hr => isFalse (fun h => by cases h; exact hr rfl)
    | [], _ :: _ | _ :: _, [] => isFalse (fun h => by cases h)
end

instance : DecidableEq QType := QType.decEq

mutual
  /-- Pretty representation helper for `QType`. -/
  def QType.reprStr : QType → String
    | .bits sz => s!"QType.bits {sz}"
    | .pair a b => s!"QType.pair ({QType.reprStr a}) ({QType.reprStr b})"
    | .either a b => s!"QType.either ({QType.reprStr a}) ({QType.reprStr b})"
    | .struct name fs => s!"QType.struct {_root_.reprStr name} [{QType.reprStruct fs}]"
    | .array t n => s!"QType.array ({QType.reprStr t}) {n}"

  /-- Pretty representation helper for `QStruct`. -/
  def QType.reprStruct : QStruct → String
    | [] => ""
    | [(n, t)] => s!"({_root_.reprStr n}, {QType.reprStr t})"
    | (n, t) :: rest => s!"({_root_.reprStr n}, {QType.reprStr t}), {QType.reprStruct rest}"
end

instance : Repr QType where
  reprPrec t p := Repr.addAppParen t.reprStr p

mutual
  /-- Packed bitwidth of a `QType`.
  Uses `t.size * n` for arrays so `t.size * (n + 1) = t.size * n + t.size` by `rfl`. -/
  def QType.size : QType → Nat
    | .bits sz => sz
    | .pair a b => a.size + b.size
    | .either a b => 1 + max a.size b.size
    | .struct _ fs => QType.sizeStruct fs
    | .array t n => t.size * n

  /-- Packed bitwidth of a struct field list. -/
  def QType.sizeStruct : QStruct → Nat
    | [] => 0
    | (_, t) :: rest => t.size + QType.sizeStruct rest
end

mutual
  /-- Denotational Lean type of a Quartz type. -/
  @[reducible] def QType.interp : QType → Type
    | .bits sz => BitVec sz
    | .pair a b => a.interp × b.interp
    | .either a b => a.interp ⊕ b.interp
    | .struct _ fs => QType.interpStruct fs
    | .array t n => QVec t.interp n

  /-- Denotational Lean type of a struct field list (right-nested products ending in `Unit`). -/
  @[reducible] def QType.interpStruct : QStruct → Type
    | [] => Unit
    | (_, t) :: rest => t.interp × QType.interpStruct rest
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

  /-- Default value of a struct field list. -/
  def QType.defaultStruct : (fs : QStruct) → QType.interpStruct fs
    | [] => ()
    | (_, t) :: rest => (t.default, QType.defaultStruct rest)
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
  deriving DecidableEq, Repr, BEq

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
  | .array _ p _, t, arr, (i, idx) =>
      p.get (arr.getD (p.plug t).default i.toNat) idx

/-- Functionally update along path `p` with index tuple `idx`.
Out-of-bounds array updates are no-ops. -/
def QPath.upd : (p : QPath) → {t : QType} →
    (p.plug t).interp → p.indices.interp → (t.interp → t.interp) → (p.plug t).interp
  | .hole, _, v, _, f => f v
  | .pairL p _, _, (a, b), idx, f => (p.upd a idx f, b)
  | .pairR _ p, _, (a, b), idx, f => (a, p.upd b idx f)
  | .struct _ l _ p _, _, v, idx, f =>
      QType.structUpdAt l v (fun u => p.upd u idx f)
  | .array _ p _, _, arr, (i, idx), f =>
      arr.modify i.toNat (fun u => p.upd u idx f)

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
def QUnop.interp {a b : QType} : QUnop a b → a.interp → b.interp
  | .isZero (n := n) => fun v => BitVec.ofBool (v == 0#n)
  | .not => fun v => ~~~v
  | .opp => fun v => -v
  | .resize false (m := m) => fun v => v.setWidth m
  | .resize true (m := m) => fun v => v.signExtend m
  | .left => Sum.inl
  | .right => Sum.inr
  | .slice start len => fun v => v.extractLsb' start len

/-- Ordering predicate selector for `QBinop.compare`. -/
inductive QCompare where
  | lt | gt | le | ge
  deriving DecidableEq, Repr, BEq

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
  | compare (signed : Bool) (cmp : QCompare) {n : Nat} :
      QBinop (.bits n) (.bits n) .bool
  | mkPair  {a b : QType} : QBinop a b (.pair a b)
  | app     {n m : Nat} : QBinop (.bits n) (.bits m) (.bits (n + m))

/-- Denotational semantics of `QBinop`.
- `app a b` places `b` in the HIGH `m` bits and `a` in the LOW `n` bits
  (matching `Zmod.app`, SV `{e2, e1}`, and C++ `(e2 << n) | e1`).
- `mul {n m z} a b` computes `BitVec.ofNat z (a.toNat * b.toNat)`. -/
def QBinop.interp {a b c : QType} : QBinop a b c → a.interp → b.interp → c.interp
  | .add => fun x y => x + y
  | .sub => fun x y => x - y
  | .and => fun x y => x &&& y
  | .or => fun x y => x ||| y
  | .xor => fun x y => x ^^^ y
  | .slu => fun x y => x <<< y.toNat
  | .sru => fun x y => x >>> y.toNat
  | .srs => fun x y => x.sshiftRight y.toNat
  | .mul (z := z) => fun x y => BitVec.ofNat z (x.toNat * y.toNat)
  | .eqBits => fun x y => BitVec.ofBool (x == y)
  | .compare false .lt => fun x y => BitVec.ofBool (x.ult y)
  | .compare false .gt => fun x y => BitVec.ofBool (y.ult x)
  | .compare false .le => fun x y => BitVec.ofBool (x.ule y)
  | .compare false .ge => fun x y => BitVec.ofBool (y.ule x)
  | .compare true .lt => fun x y => BitVec.ofBool (x.slt y)
  | .compare true .gt => fun x y => BitVec.ofBool (y.slt x)
  | .compare true .le => fun x y => BitVec.ofBool (x.sle y)
  | .compare true .ge => fun x y => BitVec.ofBool (y.sle x)
  | .mkPair => fun x y => (x, y)
  | .app (n := n) (m := m) => fun x y => (y ++ x).cast (Nat.add_comm m n)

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
  | ite   {t : QType} (cond : QExpr var fn .bool)
      (a b : QExpr var fn t) : QExpr var fn t
  | call  {a t : QType} (f : fn a t) (arg : QExpr var fn a) : QExpr var fn t

namespace QExpr

def tt {var : QType → Type} {fn : QType → QType → Type} : QExpr var fn .unit :=
  .const 0#0

def btrue {var : QType → Type} {fn : QType → QType → Type} : QExpr var fn .bool :=
  .const 1#1

def bfalse {var : QType → Type} {fn : QType → QType → Type} : QExpr var fn .bool :=
  .const 0#1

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
  | ite  {t : QType} (cond : QExpr var fn .bool)
      (a b : QEExpr var fn t) : QEExpr var fn t
  | case {l r t : QType} (scrut : QExpr var fn (.either l r))
      (onLeft : var l → QEExpr var fn t)
      (onRight : var r → QEExpr var fn t) : QEExpr var fn t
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
      (body : var fa → QEExpr var fn fb)
      (cont : fn fa fb → QFns var fn a b) : QFns var fn a b
  | retFn (fnNameHint argNameHint : String)
      (body : var a → QEExpr var fn b) : QFns var fn a b

/-- Denotational interpreter for `QFns`. -/
def QFns.interp {a b : QType} :
    QFns QType.interp QType.interpFn a b → a.interp → b.interp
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
    | ite   {t : QType} (cond : QFnExpr var .bool)
        (a b : QFnExpr var t) : QFnExpr var t
    | call  {a t : QType} (f : QFn var a t) (arg : QFnExpr var a) : QFnExpr var t

  /-- Extended expression inside a `QFn` body (structurally identical to `QEExpr`). -/
  inductive QFnEExpr (var : QType → Type) : QType → Type where
    | ret  {t : QType} (e : QFnExpr var t) : QFnEExpr var t
    | letE (nameHint : String) {tx t : QType}
        (a : QFnExpr var tx) (body : var tx → QFnEExpr var t) : QFnEExpr var t
    | bind (nameHint : String) {tx t : QType}
        (a : QFnEExpr var tx) (body : var tx → QFnEExpr var t) : QFnEExpr var t
    | ite  {t : QType} (cond : QFnExpr var .bool)
        (a b : QFnEExpr var t) : QFnEExpr var t
    | case {l r t : QType} (scrut : QFnExpr var (.either l r))
        (onLeft : var l → QFnEExpr var t)
        (onRight : var r → QFnEExpr var t) : QFnEExpr var t
    | upd  {t : QType} (p : QPath) (idx : QFnExpr var p.indices)
        (s : QFnExpr var (p.plug t)) (v : QFnExpr var t) : QFnEExpr var (p.plug t)
end

namespace QFnExpr

def tt {var : QType → Type} : QFnExpr var .unit := .const 0#0
def btrue {var : QType → Type} : QFnExpr var .bool := .const 1#1
def bfalse {var : QType → Type} : QFnExpr var .bool := .const 0#1
def zero {var : QType → Type} {n : Nat} : QFnExpr var (.bits n) := .const 0#n

end QFnExpr

mutual
  /-- Direct `O(1)`-per-node structural interpreter for `QFn` (matching `QFns.interp` by `rfl`). -/
  def QFn.interp : {a b : QType} → QFn QType.interp a b → a.interp → b.interp
    | _, _, .mk body => fun x => (body x).interp

  /-- Direct structural interpreter for `QFnExpr` (identical reduction bodies to `QExpr.interp`). -/
  def QFnExpr.interp : {t : QType} → QFnExpr QType.interp t → t.interp
    | _, .const c => c
    | _, .var x => x
    | _, .get p r idx => p.get r.interp idx.interp
    | _, .unop op e1 => op.interp e1.interp
    | _, .binop op e1 e2 => op.interp e1.interp e2.interp
    | _, .ite c a b => if c.interp != 0#1 then a.interp else b.interp
    | _, .call f arg => f.interp arg.interp

  /-- Direct structural interpreter for `QFnEExpr` (matches `QEExpr.interp` by `rfl`). -/
  def QFnEExpr.interp : {t : QType} → QFnEExpr QType.interp t → t.interp
    | _, .ret e => e.interp
    | _, .letE _ a body => (body a.interp).interp
    | _, .bind _ a body => (body a.interp).interp
    | _, .ite c a b => if c.interp != 0#1 then a.interp else b.interp
    | _, .case scrut onL onR =>
        match scrut.interp with
        | Sum.inl v => (onL v).interp
        | Sum.inr v => (onR v).interp
    | _, .upd p idx s v => p.upd s.interp idx.interp (fun _ => v.interp)
end

/-! ## 7. Per-Field Reset Trees & Sequential Hardware Modules (`QResetTree`, `QSeqModule`) -/

/-- Standalone single-bit latch reset polarity (mapped to `Cec.Seq.LatchReset` in Backend). -/
inductive QResetBit where
  | zero
  | one
  | undef
  deriving DecidableEq, Repr, BEq

mutual
  /-- Per-field / per-element reset specification supporting mixed deterministic control
  and unconstrained datapath storage. -/
  inductive QResetTree : QType → Type where
    | det    {t : QType} (val : t.interp) : QResetTree t
    | undef  (t : QType) : QResetTree t
    | pair   {a b : QType} (ra : QResetTree a) (rb : QResetTree b) :
        QResetTree (.pair a b)
    | struct (name : String) {fs : QStruct} (rfs : QResetFields fs) :
        QResetTree (.struct name fs)
    | array  {t : QType} {n : Nat} (elems : QResetArray t n) :
        QResetTree (.array t n)

  /-- Fieldwise reset specification matching a `QStruct`. -/
  inductive QResetFields : QStruct → Type where
    | nil : QResetFields []
    | cons {name : String} {t : QType} {rest : QStruct}
        (hd : QResetTree t) (tl : QResetFields rest) :
        QResetFields ((name, t) :: rest)

  /-- Elementwise reset specification matching a `QType.array`. -/
  inductive QResetArray : QType → Nat → Type where
    | nil  {t : QType} : QResetArray t 0
    | cons {t : QType} {n : Nat} (hd : QResetTree t) (tl : QResetArray t n) :
        QResetArray t (n + 1)
end

/-- Convert a `QVec` of element reset trees into a `QResetArray`. -/
def QResetArray.ofQVec {t : QType} : {n : Nat} → QVec (QResetTree t) n → QResetArray t n
  | 0, .nil => .nil
  | _ + 1, .cons hd tl => .cons hd (QResetArray.ofQVec tl)

namespace QResetTree

def allZero (t : QType) : QResetTree t := .det t.default
def allDet {t : QType} (v : t.interp) : QResetTree t := .det v
def allUndef (t : QType) : QResetTree t := .undef t

end QResetTree

mutual
  /-- Predicate asserting that concrete state `s` satisfies reset tree `r`. -/
  def QResetTree.matchesState : {t : QType} → QResetTree t → t.interp → Prop
    | _, .det val, s => s = val
    | _, .undef _, _ => True
    | _, .pair ra rb, (sa, sb) => ra.matchesState sa ∧ rb.matchesState sb
    | _, .struct _ rfs, s => QResetFields.matchesState rfs s
    | _, .array elems, arr => QResetArray.matchesState elems arr

  /-- Fieldwise reset satisfaction predicate. -/
  def QResetFields.matchesState : {fs : QStruct} → QResetFields fs → QType.interpStruct fs → Prop
    | [], .nil, _ => True
    | (_, _) :: _, .cons hd tl, (sv, srest) =>
        hd.matchesState sv ∧ QResetFields.matchesState tl srest

  /-- Elementwise reset satisfaction predicate for arrays. -/
  def QResetArray.matchesState {t : QType} :
      {n : Nat} → QResetArray t n → QVec t.interp n → Prop
    | 0, .nil, .nil => True
    | _ + 1, .cons rh rt, .cons sh st => rh.matchesState sh ∧ QResetArray.matchesState rt st
end

mutual
  /-- Canonical concrete initial state satisfying `r` (fills `undef` with `QType.default`). -/
  def QResetTree.defaultState : {t : QType} → QResetTree t → t.interp
    | _, .det val => val
    | _, .undef t => t.default
    | _, .pair ra rb => (ra.defaultState, rb.defaultState)
    | _, .struct _ rfs => QResetFields.defaultState rfs
    | _, .array elems => QResetArray.defaultState elems

  /-- Canonical concrete initial state for struct fields. -/
  def QResetFields.defaultState : {fs : QStruct} → QResetFields fs → QType.interpStruct fs
    | [], .nil => ()
    | (_, _) :: _, .cons hd tl => (hd.defaultState, QResetFields.defaultState tl)

  /-- Canonical concrete initial state for arrays. -/
  def QResetArray.defaultState {t : QType} : {n : Nat} → QResetArray t n → QVec t.interp n
    | 0, .nil => .nil
    | _ + 1, .cons rh rt => .cons rh.defaultState (QResetArray.defaultState rt)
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
      let (s1, out) := m.stepFn s0 inp
      let (sf, outs) := m.runTrace s1 rest
      (sf, out :: outs)

/-- Whether any safety predicate in `m.bads` triggers at cycle `k`. -/
def badAt {In State Out : QType} (m : QSeqModule In State Out)
    (s0 : State.interp) (inputs : Nat → In.interp) (k : Nat) : Bool :=
  m.bads.any (fun b =>
    (b QType.interp QType.interpFn).interp (m.stateAt s0 inputs k, inputs k) != 0#1)

end QSeqModule

end

/-! ## 8. Core Lemmas (`QVec`, `QResetTree`, `QSeqModule`) -/

public section

namespace QVec

@[simp]
theorem getD_cons_zero {α : Type} (d : α) {n : Nat} (hd : α) (tl : QVec α n) :
    (QVec.cons hd tl).getD d 0 = hd := rfl

@[simp]
theorem getD_cons_succ {α : Type} (d : α) {n : Nat} (hd : α) (tl : QVec α n) (i : Nat) :
    (QVec.cons hd tl).getD d (i + 1) = tl.getD d i := rfl

@[simp]
theorem toList_length {α : Type} : {n : Nat} → (v : QVec α n) → v.toList.length = n
  | 0, .nil => rfl
  | _ + 1, .cons _ tl => congrArg Nat.succ (toList_length tl)

theorem getD_replicate {α : Type} (d x : α) :
    ∀ {n i : Nat}, i < n → (QVec.replicate n x).getD d i = x
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | n + 1, i + 1, h => getD_replicate d x (n := n) (i := i) (Nat.lt_of_succ_lt_succ h)

theorem getD_ofFn {α : Type} (d : α) :
    ∀ {n : Nat} (f : Fin n → α) {i : Nat} (h : i < n),
      (QVec.ofFn f).getD d i = f ⟨i, h⟩
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => rfl
  | n + 1, f, i + 1, h =>
      getD_ofFn d (n := n) (fun j => f j.succ) (i := i) (Nat.lt_of_succ_lt_succ h)

theorem getD_modify_eq {α : Type} (d : α) :
    ∀ {n : Nat} (v : QVec α n) (f : α → α) {i : Nat},
      i < n → (v.modify i f).getD d i = f (v.getD d i)
  | 0, .nil, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, .cons _ _, _, 0, _ => rfl
  | _ + 1, .cons _ tl, f, i + 1, h =>
      getD_modify_eq d tl f (i := i) (Nat.lt_of_succ_lt_succ h)

theorem getD_modify_ne {α : Type} (d : α) :
    ∀ {n : Nat} (v : QVec α n) (f : α → α) {i j : Nat},
      i ≠ j → (v.modify i f).getD d j = v.getD d j
  | 0, .nil, _, _, _, _ => rfl
  | _ + 1, .cons _ _, _, 0, 0, h => absurd rfl h
  | _ + 1, .cons _ _, _, 0, _ + 1, _ => rfl
  | _ + 1, .cons _ _, _, _ + 1, 0, _ => rfl
  | _ + 1, .cons _ tl, f, i + 1, j + 1, h =>
      getD_modify_ne d tl f (i := i) (j := j) (fun heq => h (congrArg Nat.succ heq))

theorem getD_set_eq {α : Type} (d : α) {n : Nat} (v : QVec α n) (x : α) {i : Nat}
    (h : i < n) : (v.set i x).getD d i = x :=
  getD_modify_eq d v (fun _ => x) h

theorem getD_set_ne {α : Type} (d : α) {n : Nat} (v : QVec α n) (x : α) {i j : Nat}
    (h : i ≠ j) : (v.set i x).getD d j = v.getD d j :=
  getD_modify_ne d v (fun _ => x) h

theorem ext_getD {α : Type} (d : α) :
    ∀ {n : Nat} {v1 v2 : QVec α n},
      (∀ i, i < n → v1.getD d i = v2.getD d i) → v1 = v2
  | 0, .nil, .nil, _ => rfl
  | _ + 1, .cons h1 t1, .cons h2 t2, h => by
      have hh : h1 = h2 := h 0 (Nat.zero_lt_succ _)
      have ht : t1 = t2 := ext_getD d (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))
      subst hh; subst ht; rfl

end QVec

mutual
  theorem QResetTree.defaultState_matches :
      {t : QType} → (r : QResetTree t) → r.matchesState r.defaultState
    | _, .det _ => rfl
    | _, .undef _ => trivial
    | _, .pair ra rb => ⟨ra.defaultState_matches, rb.defaultState_matches⟩
    | _, .struct _ rfs => QResetFields.defaultState_matches rfs
    | _, .array elems => QResetArray.defaultState_matches elems

  theorem QResetFields.defaultState_matches :
      {fs : QStruct} → (rfs : QResetFields fs) →
        QResetFields.matchesState rfs (QResetFields.defaultState rfs)
    | [], .nil => trivial
    | (_, _) :: _, .cons hd tl => ⟨hd.defaultState_matches, QResetFields.defaultState_matches tl⟩

  theorem QResetArray.defaultState_matches {t : QType} :
      {n : Nat} → (elems : QResetArray t n) →
        QResetArray.matchesState elems (QResetArray.defaultState elems)
    | 0, .nil => trivial
    | _ + 1, .cons rh rt => ⟨rh.defaultState_matches, QResetArray.defaultState_matches rt⟩
end

theorem QType.bool_cases (v : QType.bool.interp) : v = 0#1 ∨ v = 1#1 := by
  cases v with
  | ofFin f =>
      rcases f with ⟨n, hn⟩
      cases n with
      | zero => left; rfl
      | succ m =>
          cases m with
          | zero => right; rfl
          | succ _ => omega

theorem QSeqModule.runTrace_length {In State Out : QType} (m : QSeqModule In State Out)
    (s0 : State.interp) : ∀ (inps : List In.interp),
      (m.runTrace s0 inps).2.length = inps.length
  | [] => rfl
  | inp :: rest => by
      simp only [QSeqModule.runTrace, List.length_cons]
      exact congrArg Nat.succ (m.runTrace_length (m.stepFn s0 inp).1 rest)

/-- Denotational transparency of `bindQFns` under `QFns.interp`. -/
theorem bindQFns_interp {fa fb a b : QType}
    (sub : QFns QType.interp QType.interpFn fa fb)
    (cont : QType.interpFn fa fb → QFns QType.interp QType.interpFn a b)
    (x : a.interp) :
    (bindQFns sub cont).interp x = (cont sub.interp).interp x := by
  induction sub with
  | letFn _ _ _ _ ih => exact ih _
  | retFn _ _ _ => rfl

end

end LeanQbe.T.Examples.Quartz
