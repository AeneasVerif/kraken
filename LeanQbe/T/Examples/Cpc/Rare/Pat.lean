/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# `Cpc.Rare.Pat`: Parametric RARE Pattern AST, Side Conditions, `patEval` & `RuleSound`

Standalone (`<= std3`, zero Phase-0 `Wire`/`SmtLib2`/`Stage1` dependencies) pattern-matching IR
for `cpc_rare_vm` (Ruling 4), parameterized over an abstract read-only `DagView` (`TermView`)
interface so it plugs directly into `Dag/*` (`PR 0.4`) with a thin adapter:

* `DagView` (`TermView`): `nodeOp`, `nodeArgs`, `nodeBitWidth`, `nodeConst` (+ optional
  `nodeSort` and `nodeIsNil` defaults).
* 8-op fail-closed `u64` RPN arithmetic (`ExprOp`, `evalExpr`) for computed indices & widths.
* Pattern AST (`Pat`): term variables (`var`), anonymous wildcards (`wild`), fixed-arity
  operator applications (`app`), variadic applications with optional Eunoia singleton
  elimination (`appv`) and list-slice variables (`list`), symbolic constants (`const`), numeral
  literals (`num`, `numx`), bit-vector literals (`bvlit`, `bvx`), and prefix guards (`withGuard`).
* Side-condition & extraction guards (`Guard`): `sort`, `numv`, `width`, `gnum`, `glit`.
* Structural DAG matching (`PatMatch`), algebraic/semantic `patEval`, hash-consed node-ID
  `patEvalNode`, and abstract `RuleSound` / `RewriteRuleSound` specifications.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Cpc.Rare

/-! ## 1. Abstract `DagView` (`TermView`) & Machine Constants -/

/-- Coarse sort tag used by `SORT` guards (`0x0C`). -/
inductive SortTag where
  | bool
  | int
  | real
  | bv
  | seq
  | other (id : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Abstract read-only term DAG view consumed by the RARE pattern matcher and VM. -/
structure DagView where
  /-- Operator tag of DAG node `id`. -/
  nodeOp : Nat → UInt16
  /-- Ordered child node IDs of DAG node `id`. -/
  nodeArgs : Nat → Array Nat
  /-- Bit-width of `BitVec w` DAG node `id` (`> 0` for BitVec, `0` for non-BitVec sorts). -/
  nodeBitWidth : Nat → Nat
  /-- Mathematical integer value of a literal node (`some z` on literals, `none` on apps/consts). -/
  nodeConst : Nat → Option Int
  /-- Optional sort tag of `id` (nodes with `nodeBitWidth id > 0` always resolve to `.bv`). -/
  nodeSort : Nat → SortTag := fun _ => .other 0
  /-- Raw wire `SortId` of `id` (prevents `SortTag.seq`/compound sort conflation, `S4-21`). -/
  nodeSortId : Nat → Nat := fun _ => 0
  /-- Optional variadic `nil(op, sort)` predicate for 0-child `APPV` matches. -/
  nodeIsNil : UInt16 → Nat → Bool := fun op id =>
    nodeOp id == op && (nodeArgs id).size == 0 && (nodeConst id).isNone

/-- Alias matching the `TermView` terminology. -/
abbrev TermView := DagView

/-- Effective sort tag of node `id` (treats any positive bit-width node as `.bv`). -/
def DagView.effectiveSort (dag : DagView) (id : Nat) : SortTag :=
  if dag.nodeBitWidth id > 0 then .bv else dag.nodeSort id

/-- Default equality operator code for standalone `lhs => rhs` `RewriteRule` compilation. -/
def defaultEqOp : UInt16 := 1

/-- Number of term registers (`VAR`, `NUM`, `BVLIT`). -/
def maxTermRegs : Nat := 32

/-- Number of wildcard slots (`Pat.wild`). -/
def maxWildSlots : Nat := 32

/-- Number of variadic list-slice registers (`LIST`). -/
def maxListRegs : Nat := 8

/-- Number of `u64` numeric registers (`NUMV`, `WIDTH`, `BVLIT`, `SORT BV`). -/
def maxNumRegs : Nat := 16

/-- Maximum cursor stack nesting depth in `cpc_rare_vm`. -/
def maxCursorDepth : Nat := 16

/-- Maximum evaluation stack depth for RPN numeric expressions. -/
def maxRpnDepth : Nat := 16

/-- Exclusive upper bound `2^64` for fail-closed `u64` numeric computations. -/
def u64Limit : Nat := 18446744073709551616

/-! ## 2. Fail-Closed `u64` RPN Numeric Expressions (`ExprOp`) -/

/-- RPN arithmetic operators over numeric registers (`u64` with fail-closed overflow). -/
inductive ExprOp where
  | pushr (rn : Nat)
  | pushi (imm : UInt64)
  | add
  | sub
  | mul
  | pow2
  | div
  | mod
  deriving DecidableEq, Repr, Inhabited

/-- Well-formedness of a single RPN token. -/
def ExprOp.wf : ExprOp → Bool
  | .pushr rn => rn < maxNumRegs
  | .pushi _ | .add | .sub | .mul | .pow2 | .div | .mod => true

/-- Well-formedness of an RPN expression (fits in a `u8` token count and valid register ids). -/
def exprWf (e : List ExprOp) : Bool :=
  e.length < 256 && e.all ExprOp.wf

/-- Execute one RPN token with fail-closed `u64` overflow, underflow, div-by-zero, & stack cap. -/
def evalExprStep (nums : Nat → Option Nat) (op : ExprOp) (stk : List Nat) : Option (List Nat) :=
  match op with
  | .pushr rn =>
    if rn < maxNumRegs && stk.length < maxRpnDepth then
      match nums rn with
      | some v => if v < u64Limit then some (v :: stk) else none
      | none => none
    else none
  | .pushi imm =>
    if stk.length < maxRpnDepth then some (imm.toNat :: stk) else none
  | .add =>
    match stk with
    | b :: a :: rest => if a + b < u64Limit then some ((a + b) :: rest) else none
    | _ => none
  | .sub =>
    match stk with
    | b :: a :: rest => if b ≤ a then some ((a - b) :: rest) else none
    | _ => none
  | .mul =>
    match stk with
    | b :: a :: rest => if a * b < u64Limit then some ((a * b) :: rest) else none
    | _ => none
  | .pow2 =>
    match stk with
    | a :: rest => if a < 64 then some ((2 ^ a) :: rest) else none
    | _ => none
  | .div =>
    match stk with
    | b :: a :: rest => if 0 < b then some ((a / b) :: rest) else none
    | _ => none
  | .mod =>
    match stk with
    | b :: a :: rest => if 0 < b then some ((a % b) :: rest) else none
    | _ => none

/-- Evaluate a sequence of RPN tokens starting from stack `stk`. -/
def evalExprGo (nums : Nat → Option Nat) : List ExprOp → List Nat → Option Nat
  | [], [v] => some v
  | [], _ => none
  | op :: ops, stk =>
    match evalExprStep nums op stk with
    | some stk' => evalExprGo nums ops stk'
    | none => none

/-- Evaluate an RPN numeric expression to a single `u64`-bounded `Nat`. -/
def evalExpr (nums : Nat → Option Nat) (e : List ExprOp) : Option Nat :=
  evalExprGo nums e []

/-! ## 3. Computed Literals & Side-Condition Guards (`Guard`) -/

/-- Kind of computed bit-vector literal (`0x0B BVX`). -/
inductive BvxKind where
  | val
  | zero
  | ones
  | pow2
  | negpow2
  deriving DecidableEq, Repr, Inhabited

/-- Kind of sort guard (`0x0C SORT`). -/
inductive SortGuard where
  | bool
  | int
  | real
  | bv (rw : Nat)
  | same (r2 : Nat)
  | seq
  deriving DecidableEq, Repr, Inhabited

/-- Numeric comparison relation (`0x0F GNUM`). -/
inductive NumRel where
  | eq
  | ne
  | lt
  | le
  deriving DecidableEq, Repr, Inhabited

/-- Wide-literal predicate (`0x10 GLIT`). -/
inductive LitPred where
  | zero
  | one
  | ones
  | pow2
  | pos
  | neg
  | odd
  | eqnum
  deriving DecidableEq, Repr, Inhabited

/-- Side-condition and register-extraction guards (`0x0C`..`0x10`). -/
inductive Guard where
  | sort (r : Nat) (kind : SortGuard)
  | numv (rn : Nat) (r : Nat)
  | width (rn : Nat) (r : Nat)
  | gnum (rel : NumRel) (e1 : List ExprOp) (e2 : List ExprOp)
  | glit (pred : LitPred) (r : Nat) (e : List ExprOp)
  deriving DecidableEq, Repr, Inhabited

/-- Well-formedness of a `SortGuard` operand. -/
def SortGuard.wf : SortGuard → Bool
  | .bool | .int | .real | .seq => true
  | .bv rw => rw < maxNumRegs
  | .same r2 => r2 < maxTermRegs

/-- Well-formedness of a `Guard`. -/
def Guard.wf : Guard → Bool
  | .sort r kind => r < maxTermRegs && kind.wf
  | .numv rn r => rn < maxNumRegs && r < maxTermRegs
  | .width rn r => rn < maxNumRegs && r < maxTermRegs
  | .gnum _ e1 e2 => exprWf e1 && exprWf e2
  | .glit _ r e => r < maxTermRegs && exprWf e

/-- Compute the expected `(width, unsignedIntValue)` of a `BVX k e1 e2` literal. -/
def evalBvx (nums : Nat → Option Nat) (k : BvxKind) (e1 e2 : List ExprOp) : Option (Nat × Int) :=
  match evalExpr nums e2 with
  | none => none
  | some w =>
    if 0 < w then
      match k with
      | .val =>
        match evalExpr nums e1 with
        | some v =>
          let z : Int := Int.ofNat v
          if z < (2 : Int) ^ w then some (w, z) else none
        | none => none
      | .zero => some (w, 0)
      | .ones => some (w, (2 : Int) ^ w - 1)
      | .pow2 =>
        match evalExpr nums e1 with
        | some p => if p < w then some (w, (2 : Int) ^ p) else none
        | none => none
      | .negpow2 =>
        match evalExpr nums e1 with
        | some p => if p < w then some (w, (2 : Int) ^ w - (2 : Int) ^ p) else none
        | none => none
    else none

/-- Evaluate a `NumRel` on two `Nat` values. -/
def evalNumRel : NumRel → Nat → Nat → Bool
  | .eq, a, b => a == b
  | .ne, a, b => a != b
  | .lt, a, b => a < b
  | .le, a, b => a ≤ b

/-- Evaluate a `LitPred` on a literal of bit-width `w` (`0` for `Int`) and value `z`. -/
def evalLitPred (nums : Nat → Option Nat) (pred : LitPred) (w : Nat) (z : Int)
    (e : List ExprOp) : Bool :=
  match pred with
  | .zero => z == 0
  | .one => z == 1 && (w == 0 || (1 : Int) < (2 : Int) ^ w)
  | .ones => decide (0 < w) && z == (2 : Int) ^ w - 1
  | .pow2 =>
    match evalExpr nums e with
    | some k => (w == 0 || k < w) && z == (2 : Int) ^ k
    | none => false
  | .pos => decide (0 < z)
  | .neg => w == 0 && decide (z < 0)
  | .odd => z % 2 == 1
  | .eqnum =>
    match evalExpr nums e with
    | some v =>
      let zv : Int := Int.ofNat v
      z == zv && (w == 0 || decide (zv < (2 : Int) ^ w))
    | none => false

/-! ## 4. RARE Pattern AST (`Pat`), `Rule`, and `RewriteRule` -/

/-- Parametric RARE pattern AST matching the 17-op `cpc_rare_vm` ISA. -/
inductive Pat where
  | var (r : Nat)
  | wild (w : Nat)
  | app (op : UInt16) (args : List Pat)
  | appv (op : UInt16) (se : Bool) (items : List Pat)
  | list (l : Nat)
  | const (c : UInt16)
  | num (r : Nat)
  | numx (e : List ExprOp)
  | bvlit (rv : Nat) (rw : Nat)
  | bvx (k : BvxKind) (e1 : List ExprOp) (e2 : List ExprOp)
  | withGuard (g : Guard) (body : Pat)
  deriving Repr

instance : Inhabited Pat := ⟨.var 0⟩

mutual
  /-- Kernel-reducible structural decidable equality on `Pat`. -/
  def Pat.decEq : (a b : Pat) → Decidable (a = b)
    | .var r1, .var r2 =>
      if h : r1 = r2 then .isTrue (by rw [h]) else .isFalse (by intro heq; cases heq; exact h rfl)
    | .wild w1, .wild w2 =>
      if h : w1 = w2 then .isTrue (by rw [h]) else .isFalse (by intro heq; cases heq; exact h rfl)
    | .app op1 as1, .app op2 as2 =>
      if hop : op1 = op2 then
        match Pat.listDecEq as1 as2 with
        | .isTrue has => .isTrue (by rw [hop, has])
        | .isFalse has => .isFalse (by intro heq; cases heq; exact has rfl)
      else .isFalse (by intro heq; cases heq; exact hop rfl)
    | .appv op1 se1 is1, .appv op2 se2 is2 =>
      if hop : op1 = op2 then
        if hse : se1 = se2 then
          match Pat.listDecEq is1 is2 with
          | .isTrue his => .isTrue (by rw [hop, hse, his])
          | .isFalse his => .isFalse (by intro heq; cases heq; exact his rfl)
        else .isFalse (by intro heq; cases heq; exact hse rfl)
      else .isFalse (by intro heq; cases heq; exact hop rfl)
    | .list l1, .list l2 =>
      if h : l1 = l2 then .isTrue (by rw [h]) else .isFalse (by intro heq; cases heq; exact h rfl)
    | .const c1, .const c2 =>
      if h : c1 = c2 then .isTrue (by rw [h]) else .isFalse (by intro heq; cases heq; exact h rfl)
    | .num r1, .num r2 =>
      if h : r1 = r2 then .isTrue (by rw [h]) else .isFalse (by intro heq; cases heq; exact h rfl)
    | .numx e1, .numx e2 =>
      if h : e1 = e2 then .isTrue (by rw [h]) else .isFalse (by intro heq; cases heq; exact h rfl)
    | .bvlit rv1 rw1, .bvlit rv2 rw2 =>
      if h : rv1 = rv2 ∧ rw1 = rw2 then .isTrue (by rw [h.1, h.2])
      else .isFalse (by intro heq; cases heq; exact h ⟨rfl, rfl⟩)
    | .bvx k1 a1 b1, .bvx k2 a2 b2 =>
      if h : k1 = k2 ∧ a1 = a2 ∧ b1 = b2 then .isTrue (by rw [h.1, h.2.1, h.2.2])
      else .isFalse (by intro heq; cases heq; exact h ⟨rfl, rfl, rfl⟩)
    | .withGuard g1 p1, .withGuard g2 p2 =>
      if hg : g1 = g2 then
        match Pat.decEq p1 p2 with
        | .isTrue hp => .isTrue (by rw [hg, hp])
        | .isFalse hp => .isFalse (by intro heq; cases heq; exact hp rfl)
      else .isFalse (by intro heq; cases heq; exact hg rfl)
    | .var _, .wild _ | .var _, .app _ _ | .var _, .appv _ _ _ | .var _, .list _
    | .var _, .const _ | .var _, .num _ | .var _, .numx _ | .var _, .bvlit _ _
    | .var _, .bvx _ _ _ | .var _, .withGuard _ _
    | .wild _, .var _ | .wild _, .app _ _ | .wild _, .appv _ _ _ | .wild _, .list _
    | .wild _, .const _ | .wild _, .num _ | .wild _, .numx _ | .wild _, .bvlit _ _
    | .wild _, .bvx _ _ _ | .wild _, .withGuard _ _
    | .app _ _, .var _ | .app _ _, .wild _ | .app _ _, .appv _ _ _ | .app _ _, .list _
    | .app _ _, .const _ | .app _ _, .num _ | .app _ _, .numx _ | .app _ _, .bvlit _ _
    | .app _ _, .bvx _ _ _ | .app _ _, .withGuard _ _
    | .appv _ _ _, .var _ | .appv _ _ _, .wild _ | .appv _ _ _, .app _ _ | .appv _ _ _, .list _
    | .appv _ _ _, .const _ | .appv _ _ _, .num _ | .appv _ _ _, .numx _ | .appv _ _ _, .bvlit _ _
    | .appv _ _ _, .bvx _ _ _ | .appv _ _ _, .withGuard _ _
    | .list _, .var _ | .list _, .wild _ | .list _, .app _ _ | .list _, .appv _ _ _
    | .list _, .const _ | .list _, .num _ | .list _, .numx _ | .list _, .bvlit _ _
    | .list _, .bvx _ _ _ | .list _, .withGuard _ _
    | .const _, .var _ | .const _, .wild _ | .const _, .app _ _ | .const _, .appv _ _ _
    | .const _, .list _ | .const _, .num _ | .const _, .numx _ | .const _, .bvlit _ _
    | .const _, .bvx _ _ _ | .const _, .withGuard _ _
    | .num _, .var _ | .num _, .wild _ | .num _, .app _ _ | .num _, .appv _ _ _
    | .num _, .list _ | .num _, .const _ | .num _, .numx _ | .num _, .bvlit _ _
    | .num _, .bvx _ _ _ | .num _, .withGuard _ _
    | .numx _, .var _ | .numx _, .wild _ | .numx _, .app _ _ | .numx _, .appv _ _ _
    | .numx _, .list _ | .numx _, .const _ | .numx _, .num _ | .numx _, .bvlit _ _
    | .numx _, .bvx _ _ _ | .numx _, .withGuard _ _
    | .bvlit _ _, .var _ | .bvlit _ _, .wild _ | .bvlit _ _, .app _ _ | .bvlit _ _, .appv _ _ _
    | .bvlit _ _, .list _ | .bvlit _ _, .const _ | .bvlit _ _, .num _ | .bvlit _ _, .numx _
    | .bvlit _ _, .bvx _ _ _ | .bvlit _ _, .withGuard _ _
    | .bvx _ _ _, .var _ | .bvx _ _ _, .wild _ | .bvx _ _ _, .app _ _ | .bvx _ _ _, .appv _ _ _
    | .bvx _ _ _, .list _ | .bvx _ _ _, .const _ | .bvx _ _ _, .num _ | .bvx _ _ _, .numx _
    | .bvx _ _ _, .bvlit _ _ | .bvx _ _ _, .withGuard _ _
    | .withGuard _ _, .var _ | .withGuard _ _, .wild _ | .withGuard _ _, .app _ _
    | .withGuard _ _, .appv _ _ _ | .withGuard _ _, .list _ | .withGuard _ _, .const _
    | .withGuard _ _, .num _ | .withGuard _ _, .numx _ | .withGuard _ _, .bvlit _ _
    | .withGuard _ _, .bvx _ _ _ =>
      .isFalse (by intro heq; cases heq)

  /-- Structural decidable equality on `List Pat`. -/
  def Pat.listDecEq : (xs ys : List Pat) → Decidable (xs = ys)
    | [], [] => .isTrue rfl
    | [], _ :: _ => .isFalse (by intro h; cases h)
    | _ :: _, [] => .isFalse (by intro h; cases h)
    | x :: xs, y :: ys =>
      match Pat.decEq x y, Pat.listDecEq xs ys with
      | .isTrue hx, .isTrue hxs => .isTrue (by rw [hx, hxs])
      | .isFalse hx, _ => .isFalse (by intro h; cases h; exact hx rfl)
      | _, .isFalse hxs => .isFalse (by intro h; cases h; exact hxs rfl)
end

instance : DecidableEq Pat := Pat.decEq

/-- Well-formedness of `Pat`, tracking whether `.list l` is directly inside `.appv`. -/
def Pat.wfIn (inAppv : Bool) : Pat → Bool
  | .var r => r < maxTermRegs
  | .wild w => w < maxWildSlots
  | .app _ args => args.length < 256 && argsInWf false args
  | .appv _ _ items => items.length < 128 && argsInWf true items
  | .list l => inAppv && l < maxListRegs
  | .const _ => true
  | .num r => r < maxTermRegs
  | .numx e => exprWf e
  | .bvlit rv rw => rv < maxTermRegs && rw < maxNumRegs
  | .bvx _ e1 e2 => exprWf e1 && exprWf e2
  | .withGuard g body => g.wf && body.wfIn false
where
  /-- Helper checking `Pat.wfIn` across a child pattern list. -/
  argsInWf (flag : Bool) : List Pat → Bool
    | [] => true
    | p :: ps => p.wfIn flag && argsInWf flag ps

/-- Top-level pattern well-formedness (outside `APPV`). -/
def Pat.wf (p : Pat) : Bool :=
  p.wfIn false

/-- Nesting depth of `app`/`appv` cursor frames required to match `p`. -/
def Pat.frameDepth : Pat → Nat
  | .app _ [] => 0
  | .app _ args => 1 + listFrameDepth args
  | .appv _ _ [] => 0
  | .appv _ _ items => 1 + listFrameDepth items
  | .withGuard _ body => body.frameDepth
  | .var _ | .wild _ | .list _ | .const _ | .num _ | .numx _ | .bvlit _ _ | .bvx _ _ _ => 0
where
  /-- Maximum `frameDepth` across a sibling pattern list. -/
  listFrameDepth : List Pat → Nat
    | [] => 0
    | p :: ps => Nat.max p.frameDepth (listFrameDepth ps)

/-- Collect all wildcard slot IDs occurring in `p` in pre-order. -/
def Pat.collectWilds : Pat → List Nat
  | .wild w => [w]
  | .app _ args => collectList args
  | .appv _ _ items => collectList items
  | .withGuard _ body => body.collectWilds
  | .var _ | .list _ | .const _ | .num _ | .numx _ | .bvlit _ _ | .bvx _ _ _ => []
where
  /-- Collect wildcard slot IDs across a list of patterns. -/
  collectList : List Pat → List Nat
    | [] => []
    | p :: ps => p.collectWilds ++ collectList ps

/-- Minimum number of list-length hints required by `p` (`0` if no `.list` occurs). -/
def Pat.maxListIdx : Pat → Nat
  | .list l => l + 1
  | .app _ args => maxInList args
  | .appv _ _ items => maxInList items
  | .withGuard _ body => body.maxListIdx
  | .var _ | .wild _ | .const _ | .num _ | .numx _ | .bvlit _ _ | .bvx _ _ _ => 0
where
  /-- Maximum `maxListIdx` across a list of patterns. -/
  maxInList : List Pat → Nat
    | [] => 0
    | p :: ps => Nat.max p.maxListIdx (maxInList ps)

/-- True iff a `List Nat` has pairwise distinct elements. -/
def noDupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && noDupNat xs

/-- General RARE rule schema: conclusion pattern, premise patterns, and trailing guards. -/
structure Rule where
  concl : Pat
  prems : List Pat := []
  guards : List Guard := []
  deriving DecidableEq, Repr, Inhabited

/-- Number of premises cited by `r`. -/
def Rule.nPrem (r : Rule) : Nat :=
  r.prems.length

/-- Number of variadic list-length hints required by `r`. -/
def Rule.nList (r : Rule) : Nat :=
  r.prems.foldl (fun acc p => Nat.max acc p.maxListIdx) r.concl.maxListIdx

/-- All wildcard slot IDs occurring in `r.concl` and `r.prems`. -/
def Rule.allWilds (r : Rule) : List Nat :=
  r.concl.collectWilds ++ (r.prems.map Pat.collectWilds).flatten

/-- Decidable well-formedness of a `Rule` (register bounds, `APPV` scoping, linear wildcards). -/
def Rule.wf (r : Rule) : Bool :=
  r.concl.wf &&
    r.prems.length < 256 &&
    r.prems.all Pat.wf &&
    r.guards.length < 256 &&
    r.guards.all Guard.wf &&
    r.nList ≤ maxListRegs &&
    noDupNat r.allWilds

/-- Equational RARE rewrite rule `lhs => rhs` with optional premises and side conditions. -/
structure RewriteRule where
  name : String := ""
  lhs : Pat
  rhs : Pat
  prems : List Pat := []
  guards : List Guard := []
  deriving DecidableEq, Repr, Inhabited

/-- Lower an equational `RewriteRule` (`lhs => rhs`) to a `Rule` concluding `(= lhs rhs)`. -/
def RewriteRule.toRule (rw : RewriteRule) (eqOp : UInt16 := defaultEqOp) : Rule :=
  { concl := .app eqOp [rw.lhs, rw.rhs], prems := rw.prems, guards := rw.guards }

/-- Well-formedness of a `RewriteRule`. -/
def RewriteRule.wf (rw : RewriteRule) (eqOp : UInt16 := defaultEqOp) : Bool :=
  (rw.toRule eqOp).wf

/-! ## 5. Substitutions, Guard Evaluation & Structural DAG Matching (`PatMatch`) -/

/-- Concrete substitution mapping term/wildcard registers to node IDs, list registers to
node-ID slices, and numeric registers to `u64`-bounded `Nat` values. -/
structure Subst where
  terms : Nat → Option Nat := fun _ => none
  wilds : Nat → Option Nat := fun _ => none
  lists : Nat → Option (List Nat) := fun _ => none
  nums : Nat → Option Nat := fun _ => none

/-- Monotonic write-once extension order on `Subst`. -/
def Subst.Sub (σ₁ σ₂ : Subst) : Prop :=
  (∀ r v, σ₁.terms r = some v → σ₂.terms r = some v) ∧
  (∀ w v, σ₁.wilds w = some v → σ₂.wilds w = some v) ∧
  (∀ l s, σ₁.lists l = some s → σ₂.lists l = some s) ∧
  (∀ rn n, σ₁.nums rn = some n → σ₂.nums rn = some n)

/-- Evaluate a `Guard` against `dag` and concrete substitution `σ`. -/
def guardEval (dag : DagView) (σ : Subst) (g : Guard) : Bool :=
  match g with
  | .sort r kind =>
    match σ.terms r with
    | none => false
    | some t =>
      match kind with
      | .bool => dag.effectiveSort t == .bool && dag.nodeBitWidth t == 0
      | .int => dag.effectiveSort t == .int && dag.nodeBitWidth t == 0
      | .real => dag.effectiveSort t == .real && dag.nodeBitWidth t == 0
      | .seq => dag.effectiveSort t == .seq && dag.nodeBitWidth t == 0
      | .bv rw =>
        match σ.nums rw with
        | some w =>
          dag.effectiveSort t == .bv &&
            0 < w && w < u64Limit && dag.nodeBitWidth t == w
        | none => false
      | .same r2 =>
        match σ.terms r2 with
        | some t2 =>
          dag.effectiveSort t == dag.effectiveSort t2 &&
            dag.nodeBitWidth t == dag.nodeBitWidth t2 &&
            dag.nodeSortId t == dag.nodeSortId t2
        | none => false
  | .numv rn r =>
    match σ.terms r, σ.nums rn with
    | some t, some v =>
      (dag.nodeArgs t).size == 0 &&
        v < u64Limit && dag.nodeConst t == some (Int.ofNat v)
    | _, _ => false
  | .width rn r =>
    match σ.terms r, σ.nums rn with
    | some t, some w =>
      0 < w && w < u64Limit && dag.nodeBitWidth t == w
    | _, _ => false
  | .gnum rel e1 e2 =>
    match evalExpr σ.nums e1, evalExpr σ.nums e2 with
    | some v1, some v2 => evalNumRel rel v1 v2
    | _, _ => false
  | .glit pred r e =>
    match σ.terms r with
    | none => false
    | some t =>
      (dag.nodeArgs t).size == 0 &&
        match dag.nodeConst t with
        | none => false
        | some z =>
          let w := dag.nodeBitWidth t
          (w == 0 || (decide (0 ≤ z) && decide (z < (2 : Int) ^ w))) &&
            evalLitPred σ.nums pred w z e

/-- True iff all inline `.withGuard` guards inside pattern `p` evaluate to `true` under `σ`. -/
def patGuardsEval (dag : DagView) (σ : Subst) : Pat → Bool
  | .withGuard g body => guardEval dag σ g && patGuardsEval dag σ body
  | .app _ args => listGuardsEval args
  | .appv _ _ items => listGuardsEval items
  | .var _ | .wild _ | .list _ | .const _ | .num _ | .numx _ | .bvlit _ _ | .bvx _ _ _ => true
where
  /-- Conjunction of `patGuardsEval` over a list of patterns. -/
  listGuardsEval : List Pat → Bool
    | [] => true
    | p :: ps => patGuardsEval dag σ p && listGuardsEval ps

/-- Valid decomposition of `cur` into `children` for `APPV op m se`. -/
def AppvDecomp (dag : DagView) (op : UInt16) (se : Bool) (cur : Nat)
    (children : List Nat) : Prop :=
  (children = [] ∧ dag.nodeIsNil op cur = true) ∨
  (children = [cur] ∧ se = true) ∨
  ((2 ≤ children.length ∨ (children.length = 1 ∧ se = false)) ∧
    (dag.nodeConst cur).isNone = true ∧
    dag.nodeOp cur = op ∧
    (dag.nodeArgs cur).toList = children)

mutual
  /-- Exact lockstep structural match of pattern `p` against DAG node `cur` under `σ`. -/
  def PatMatch (dag : DagView) (σ : Subst) : Pat → Nat → Prop
    | .var r, cur => σ.terms r = some cur
    | .wild w, cur => σ.wilds w = some cur
    | .const c, cur =>
      (dag.nodeConst cur).isNone = true ∧ dag.nodeOp cur = c ∧ (dag.nodeArgs cur).size = 0
    | .num r, cur =>
      dag.nodeBitWidth cur = 0 ∧ (dag.nodeArgs cur).size = 0 ∧
        (∃ z, dag.nodeConst cur = some z) ∧ σ.terms r = some cur
    | .numx e, cur =>
      ∃ v, evalExpr σ.nums e = some v ∧ dag.nodeBitWidth cur = 0 ∧
        (dag.nodeArgs cur).size = 0 ∧ dag.nodeConst cur = some (Int.ofNat v)
    | .bvlit rv rw, cur =>
      ∃ w z, 0 < w ∧ w < u64Limit ∧ 0 ≤ z ∧ z < (2 : Int) ^ w ∧
        dag.nodeBitWidth cur = w ∧ (dag.nodeArgs cur).size = 0 ∧
        dag.nodeConst cur = some z ∧ σ.terms rv = some cur ∧ σ.nums rw = some w
    | .bvx k e1 e2, cur =>
      ∃ w z, evalBvx σ.nums k e1 e2 = some (w, z) ∧ dag.nodeBitWidth cur = w ∧
        (dag.nodeArgs cur).size = 0 ∧ dag.nodeConst cur = some z
    | .withGuard g body, cur =>
      guardEval dag σ g = true ∧ PatMatch dag σ body cur
    | .list _, _ => False
    | .app op args, cur =>
      (dag.nodeConst cur).isNone = true ∧ dag.nodeOp cur = op ∧
        PatListMatch dag σ args (dag.nodeArgs cur).toList
    | .appv op se items, cur =>
      ∃ children, AppvDecomp dag op se cur children ∧ AppvItemsMatch dag σ items children

  /-- Pointwise `PatMatch` across fixed-arity `APP` children. -/
  def PatListMatch (dag : DagView) (σ : Subst) : List Pat → List Nat → Prop
    | [], [] => True
    | p :: ps, c :: cs => PatMatch dag σ p c ∧ PatListMatch dag σ ps cs
    | [], _ :: _ => False
    | _ :: _, [] => False

  /-- Variadic partition match of `APPV` items (`.list l` slices and single-term patterns). -/
  def AppvItemsMatch (dag : DagView) (σ : Subst) : List Pat → List Nat → Prop
    | [], cs => cs = []
    | .list l :: rest, cs =>
      ∃ slice tail, cs = slice ++ tail ∧ σ.lists l = some slice ∧ AppvItemsMatch dag σ rest tail
    | p :: rest, cs =>
      ∃ c tail, cs = c :: tail ∧ PatMatch dag σ p c ∧ AppvItemsMatch dag σ rest tail
end

/-! ## 6. Functional `patEval`, Free `RareTerm` Algebra, Node-ID `patEvalNode` & `RuleSound` -/

/-- Semantic or syntactic first-order term algebra for functional `patEval` and `RuleSound`. -/
structure Algebra (V : Type) where
  evalConst : UInt16 → V
  evalApp : UInt16 → List V → V
  evalNil : UInt16 → V := fun op => evalApp op []
  evalIntLit : Int → V
  evalBvLit : Nat → Int → V

/-- Homomorphism condition stating that `evalNode : Nat → V` evaluates `dag` according to `alg`. -/
structure Algebra.Compatible {V : Type} (alg : Algebra V) (dag : DagView)
    (evalNode : Nat → V) : Prop where
  const_eq : ∀ id c, (dag.nodeConst id).isNone = true →
    dag.nodeOp id = c → (dag.nodeArgs id).size = 0 → evalNode id = alg.evalConst c
  app_eq : ∀ id, (dag.nodeConst id).isNone = true →
    evalNode id = alg.evalApp (dag.nodeOp id) ((dag.nodeArgs id).toList.map evalNode)
  nil_eq : ∀ op id, dag.nodeIsNil op id = true → evalNode id = alg.evalNil op
  intLit_eq : ∀ id z, dag.nodeBitWidth id = 0 → (dag.nodeArgs id).size = 0 →
    dag.nodeConst id = some z → evalNode id = alg.evalIntLit z
  bvLit_eq : ∀ id w z, 0 < w → dag.nodeBitWidth id = w → (dag.nodeArgs id).size = 0 →
    dag.nodeConst id = some z → evalNode id = alg.evalBvLit w z

/-- Semantic substitution over carrier `V` for `patEval`. -/
structure SemSubst (V : Type) where
  terms : Nat → Option V := fun _ => none
  wilds : Nat → Option V := fun _ => none
  lists : Nat → Option (List V) := fun _ => none
  nums : Nat → Option Nat := fun _ => none

/-- Map a concrete DAG `Subst` into a `SemSubst V` via `evalNode : Nat → V`. -/
def Subst.toSem {V : Type} (σ : Subst) (evalNode : Nat → V) : SemSubst V where
  terms r := (σ.terms r).map evalNode
  wilds w := (σ.wilds w).map evalNode
  lists l := (σ.lists l).map (List.map evalNode)
  nums := σ.nums

mutual
  /-- Pure functional pattern evaluation into any `Algebra V`. -/
  def patEval {V : Type} (alg : Algebra V) (σ : SemSubst V) : Pat → Option V
    | .var r => σ.terms r
    | .wild w => σ.wilds w
    | .const c => some (alg.evalConst c)
    | .num r => σ.terms r
    | .numx e =>
      match evalExpr σ.nums e with
      | some v => some (alg.evalIntLit (Int.ofNat v))
      | none => none
    | .bvlit rv _ => σ.terms rv
    | .bvx k e1 e2 =>
      match evalBvx σ.nums k e1 e2 with
      | some (w, z) => some (alg.evalBvLit w z)
      | none => none
    | .withGuard _ body => patEval alg σ body
    | .list _ => none
    | .app op args =>
      match patEvalArgs alg σ args with
      | some vs => some (alg.evalApp op vs)
      | none => none
    | .appv op se items =>
      match patEvalItems alg σ items with
      | some [] => some (alg.evalNil op)
      | some [v] => some (if se then v else alg.evalApp op [v])
      | some vs => some (alg.evalApp op vs)
      | none => none

  /-- Evaluate fixed-arity child patterns into `Option (List V)`. -/
  def patEvalArgs {V : Type} (alg : Algebra V) (σ : SemSubst V) : List Pat → Option (List V)
    | [] => some []
    | p :: ps =>
      match patEval alg σ p, patEvalArgs alg σ ps with
      | some v, some vs => some (v :: vs)
      | _, _ => none

  /-- Evaluate variadic `APPV` items (splicing `.list l` slices) into `Option (List V)`. -/
  def patEvalItems {V : Type} (alg : Algebra V) (σ : SemSubst V) : List Pat → Option (List V)
    | [] => some []
    | .list l :: rest =>
      match σ.lists l, patEvalItems alg σ rest with
      | some slice, some tail => some (slice ++ tail)
      | _, _ => none
    | p :: rest =>
      match patEval alg σ p, patEvalItems alg σ rest with
      | some v, some tail => some (v :: tail)
      | _, _ => none
end

/-- Free first-order algebraic term tree for standalone syntactic unfolding of DAG nodes. -/
inductive RareTerm where
  | atom (id : Nat)
  | intLit (z : Int)
  | bvLit (w : Nat) (z : Int)
  | app (op : UInt16) (args : List RareTerm)
  deriving Repr

instance : Inhabited RareTerm := ⟨.atom 0⟩

mutual
  /-- Structural decidable equality on `RareTerm`. -/
  def RareTerm.decEq : (a b : RareTerm) → Decidable (a = b)
    | .atom i1, .atom i2 =>
      if h : i1 = i2 then .isTrue (by rw [h]) else .isFalse (by intro he; cases he; exact h rfl)
    | .intLit z1, .intLit z2 =>
      if h : z1 = z2 then .isTrue (by rw [h]) else .isFalse (by intro he; cases he; exact h rfl)
    | .bvLit w1 z1, .bvLit w2 z2 =>
      if h : w1 = w2 ∧ z1 = z2 then .isTrue (by rw [h.1, h.2])
      else .isFalse (by intro he; cases he; exact h ⟨rfl, rfl⟩)
    | .app op1 as1, .app op2 as2 =>
      if hop : op1 = op2 then
        match RareTerm.listDecEq as1 as2 with
        | .isTrue has => .isTrue (by rw [hop, has])
        | .isFalse has => .isFalse (by intro he; cases he; exact has rfl)
      else .isFalse (by intro he; cases he; exact hop rfl)
    | .atom _, .intLit _ | .atom _, .bvLit _ _ | .atom _, .app _ _
    | .intLit _, .atom _ | .intLit _, .bvLit _ _ | .intLit _, .app _ _
    | .bvLit _ _, .atom _ | .bvLit _ _, .intLit _ | .bvLit _ _, .app _ _
    | .app _ _, .atom _ | .app _ _, .intLit _ | .app _ _, .bvLit _ _ =>
      .isFalse (by intro he; cases he)

  /-- Structural decidable equality on `List RareTerm`. -/
  def RareTerm.listDecEq : (xs ys : List RareTerm) → Decidable (xs = ys)
    | [], [] => .isTrue rfl
    | [], _ :: _ => .isFalse (by intro h; cases h)
    | _ :: _, [] => .isFalse (by intro h; cases h)
    | x :: xs, y :: ys =>
      match RareTerm.decEq x y, RareTerm.listDecEq xs ys with
      | .isTrue hx, .isTrue hxs => .isTrue (by rw [hx, hxs])
      | .isFalse hx, _ => .isFalse (by intro h; cases h; exact hx rfl)
      | _, .isFalse hxs => .isFalse (by intro h; cases h; exact hxs rfl)
end

instance : DecidableEq RareTerm := RareTerm.decEq

/-- Free `Algebra RareTerm` instance (nullary constants and default nils are `app op []`). -/
def termAlgebra : Algebra RareTerm where
  evalConst c := .app c []
  evalApp := .app
  evalNil op := .app op []
  evalIntLit := .intLit
  evalBvLit := .bvLit

/-- Bounded scan `idx .. idx + rem - 1` returning the first node ID satisfying `pred`. -/
def findNodeGo (pred : Nat → Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | rem + 1, idx => if pred idx then some idx else findNodeGo pred rem (idx + 1)

/-- Find the unique node ID `< bound` in `dag` satisfying `pred`. -/
def findNodeId (bound : Nat) (pred : Nat → Bool) : Option Nat :=
  findNodeGo pred bound 0

/-- Hash-consed DAG node lookup predicate for an application `(op, args)`. -/
def isAppNode (dag : DagView) (op : UInt16) (args : List Nat) (id : Nat) : Bool :=
  (dag.nodeConst id).isNone && dag.nodeOp id == op && (dag.nodeArgs id).toList == args

/-- Hash-consed DAG node lookup predicate for an integer literal `z`. -/
def isIntLitNode (dag : DagView) (z : Int) (id : Nat) : Bool :=
  dag.nodeBitWidth id == 0 && (dag.nodeArgs id).size == 0 && dag.nodeConst id == some z

/-- Hash-consed DAG node lookup predicate for a bit-vector literal `(w, z)`. -/
def isBvLitNode (dag : DagView) (w : Nat) (z : Int) (id : Nat) : Bool :=
  0 < w && dag.nodeBitWidth id == w &&
    (dag.nodeArgs id).size == 0 && dag.nodeConst id == some z

mutual
  /-- Direct node-ID `patEvalNode` returning `Option Nat` on a hash-consed `DagView` `< bound`. -/
  def patEvalNode (dag : DagView) (bound : Nat) (σ : Subst) : Pat → Option Nat
    | .var r => σ.terms r
    | .wild w => σ.wilds w
    | .const c => findNodeId bound (isAppNode dag c [])
    | .num r => σ.terms r
    | .numx e =>
      match evalExpr σ.nums e with
      | some v => findNodeId bound (isIntLitNode dag (Int.ofNat v))
      | none => none
    | .bvlit rv _ => σ.terms rv
    | .bvx k e1 e2 =>
      match evalBvx σ.nums k e1 e2 with
      | some (w, z) => findNodeId bound (isBvLitNode dag w z)
      | none => none
    | .withGuard _ body => patEvalNode dag bound σ body
    | .list _ => none
    | .app op args =>
      match patEvalNodeArgs dag bound σ args with
      | some cs => findNodeId bound (isAppNode dag op cs)
      | none => none
    | .appv op se items =>
      match patEvalNodeItems dag bound σ items with
      | some [] => findNodeId bound (fun id => dag.nodeIsNil op id)
      | some [c] => if se then some c else findNodeId bound (isAppNode dag op [c])
      | some cs => findNodeId bound (isAppNode dag op cs)
      | none => none

  /-- Direct node-ID evaluation of fixed-arity child patterns. -/
  def patEvalNodeArgs (dag : DagView) (bound : Nat) (σ : Subst) : List Pat → Option (List Nat)
    | [] => some []
    | p :: ps =>
      match patEvalNode dag bound σ p, patEvalNodeArgs dag bound σ ps with
      | some c, some cs => some (c :: cs)
      | _, _ => none

  /-- Direct node-ID evaluation of variadic `APPV` items. -/
  def patEvalNodeItems (dag : DagView) (bound : Nat) (σ : Subst) : List Pat → Option (List Nat)
    | [] => some []
    | .list l :: rest =>
      match σ.lists l, patEvalNodeItems dag bound σ rest with
      | some slice, some tail => some (slice ++ tail)
      | _, _ => none
    | p :: rest =>
      match patEvalNode dag bound σ p, patEvalNodeItems dag bound σ rest with
      | some c, some tail => some (c :: tail)
      | _, _ => none
end

/-- Hash-consing uniqueness invariant on `[0, bound)` in `dag`. -/
structure DagView.HashConsedOn (dag : DagView) (bound : Nat) : Prop where
  closed : ∀ id, id < bound → ∀ c ∈ (dag.nodeArgs id).toList, c < bound
  app_unique : ∀ i j op cs, i < bound → j < bound →
    isAppNode dag op cs i = true → isAppNode dag op cs j = true → i = j
  nil_unique : ∀ i j op, i < bound → j < bound →
    dag.nodeIsNil op i = true → dag.nodeIsNil op j = true → i = j
  intLit_unique : ∀ i j z, i < bound → j < bound →
    isIntLitNode dag z i = true → isIntLitNode dag z j = true → i = j
  bvLit_unique : ∀ i j w z, i < bound → j < bound →
    isBvLitNode dag w z i = true → isBvLitNode dag w z j = true → i = j

/-- Abstract semantic soundness specification of a RARE `Rule` over `alg : Algebra V`. -/
def RuleSound {V : Type} (alg : Algebra V) (Holds : V → Prop) (r : Rule) : Prop :=
  ∀ (dag : DagView) (evalNode : Nat → V) (σ : Subst),
    alg.Compatible dag evalNode →
    (∀ g ∈ r.guards, guardEval dag σ g = true) →
    patGuardsEval dag σ r.concl = true →
    (∀ p ∈ r.prems, patGuardsEval dag σ p = true) →
    (∀ p ∈ r.prems, ∀ vp, patEval alg (σ.toSem evalNode) p = some vp → Holds vp) →
    ∀ vc, patEval alg (σ.toSem evalNode) r.concl = some vc → Holds vc

/-- Abstract semantic soundness specification of an equational `RewriteRule` (`lhs => rhs`). -/
def RewriteRuleSound {V : Type} (alg : Algebra V) (Holds : V → Prop) (rw : RewriteRule) : Prop :=
  ∀ (dag : DagView) (evalNode : Nat → V) (σ : Subst),
    alg.Compatible dag evalNode →
    (∀ g ∈ rw.guards, guardEval dag σ g = true) →
    patGuardsEval dag σ rw.lhs = true →
    patGuardsEval dag σ rw.rhs = true →
    (∀ p ∈ rw.prems, patGuardsEval dag σ p = true) →
    (∀ p ∈ rw.prems, ∀ vp, patEval alg (σ.toSem evalNode) p = some vp → Holds vp) →
    ∀ vL vR,
      patEval alg (σ.toSem evalNode) rw.lhs = some vL →
      patEval alg (σ.toSem evalNode) rw.rhs = some vR →
      vL = vR

end LeanQbe.T.Examples.Cpc.Rare

end

public section

namespace LeanQbe.T.Examples.Cpc.Rare

/-! ## 7. Monotonicity & Evaluation Agreement Theorems (`<= std3`) -/

theorem Subst.sub_refl (σ : Subst) : σ.Sub σ :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem Subst.sub_trans {σ₁ σ₂ σ₃ : Subst} (h₁₂ : σ₁.Sub σ₂) (h₂₃ : σ₂.Sub σ₃) :
    σ₁.Sub σ₃ :=
  ⟨fun r v h => h₂₃.1 r v (h₁₂.1 r v h),
   fun w v h => h₂₃.2.1 w v (h₁₂.2.1 w v h),
   fun l s h => h₂₃.2.2.1 l s (h₁₂.2.2.1 l s h),
   fun rn n h => h₂₃.2.2.2 rn n (h₁₂.2.2.2 rn n h)⟩

theorem evalExprStep_mono {nums₁ nums₂ : Nat → Option Nat}
    (hmono : ∀ r v, nums₁ r = some v → nums₂ r = some v)
    (op : ExprOp) (stk res : List Nat)
    (heval : evalExprStep nums₁ op stk = some res) :
    evalExprStep nums₂ op stk = some res := by
  cases op with
  | pushr rn =>
    unfold evalExprStep at heval ⊢
    by_cases hc : (rn < maxNumRegs && stk.length < maxRpnDepth) = true
    · simp only [hc, ↓reduceIte] at heval ⊢
      cases h1 : nums₁ rn with
      | none => simp [h1] at heval
      | some v =>
        rw [h1] at heval
        rw [hmono rn v h1]
        exact heval
    · simp [hc] at heval
  | pushi _ | add | sub | mul | pow2 | div | mod =>
    simpa [evalExprStep] using heval

theorem evalExprGo_mono {nums₁ nums₂ : Nat → Option Nat}
    (hmono : ∀ r v, nums₁ r = some v → nums₂ r = some v) :
    ∀ (ops : List ExprOp) (stk : List Nat) (v : Nat),
      evalExprGo nums₁ ops stk = some v → evalExprGo nums₂ ops stk = some v
  | [], [w], v, h => h
  | [], [], _, h => by simp [evalExprGo] at h
  | [], _ :: _ :: _, _, h => by simp [evalExprGo] at h
  | op :: ops, stk, v, h => by
    simp only [evalExprGo] at h ⊢
    cases hs : evalExprStep nums₁ op stk with
    | none => simp [hs] at h
    | some stk' =>
      rw [hs] at h
      rw [evalExprStep_mono hmono op stk stk' hs]
      exact evalExprGo_mono hmono ops stk' v h

theorem evalExpr_mono {nums₁ nums₂ : Nat → Option Nat}
    (hmono : ∀ r v, nums₁ r = some v → nums₂ r = some v)
    {e : List ExprOp} {v : Nat} (h : evalExpr nums₁ e = some v) :
    evalExpr nums₂ e = some v :=
  evalExprGo_mono hmono e [] v h

theorem evalBvx_mono {nums₁ nums₂ : Nat → Option Nat}
    (hmono : ∀ r v, nums₁ r = some v → nums₂ r = some v)
    {k : BvxKind} {e1 e2 : List ExprOp} {w : Nat} {z : Int}
    (h : evalBvx nums₁ k e1 e2 = some (w, z)) :
    evalBvx nums₂ k e1 e2 = some (w, z) := by
  unfold evalBvx at h ⊢
  cases he2 : evalExpr nums₁ e2 with
  | none => simp [he2] at h
  | some w0 =>
    rw [he2] at h
    rw [evalExpr_mono hmono he2]
    by_cases hw : 0 < w0
    · simp only [hw, ↓reduceIte] at h ⊢
      cases k with
      | zero | ones => exact h
      | val | pow2 | negpow2 =>
        cases he1 : evalExpr nums₁ e1 with
        | none => simp [he1] at h
        | some v1 =>
          rw [he1] at h
          rw [evalExpr_mono hmono he1]
          exact h
    · simp [hw] at h

theorem evalLitPred_mono {nums₁ nums₂ : Nat → Option Nat}
    (hmono : ∀ r v, nums₁ r = some v → nums₂ r = some v)
    {pred : LitPred} {w : Nat} {z : Int} {e : List ExprOp}
    (h : evalLitPred nums₁ pred w z e = true) :
    evalLitPred nums₂ pred w z e = true := by
  cases pred with
  | zero | one | ones | pos | neg | odd => exact h
  | pow2 | eqnum =>
    unfold evalLitPred at h ⊢
    cases he : evalExpr nums₁ e with
    | none => simp [he] at h
    | some k =>
      rw [he] at h
      rw [evalExpr_mono hmono he]
      exact h

theorem guardEval_mono {dag : DagView} {σ₁ σ₂ : Subst} (hsub : σ₁.Sub σ₂)
    {g : Guard} (hg : guardEval dag σ₁ g = true) :
    guardEval dag σ₂ g = true := by
  rcases hsub with ⟨ht, _, _, hn⟩
  cases g with
  | sort r kind =>
    cases hr : σ₁.terms r with
    | none => simp [guardEval, hr] at hg
    | some t =>
      have ht2 := ht r t hr
      cases kind with
      | bool | int | real | seq => simpa [guardEval, hr, ht2] using hg
      | bv rw =>
        cases hrw : σ₁.nums rw with
        | none => simp [guardEval, hr, hrw] at hg
        | some w => simpa [guardEval, hr, ht2, hrw, hn rw w hrw] using hg
      | same r2 =>
        cases hr2 : σ₁.terms r2 with
        | none => simp [guardEval, hr, hr2] at hg
        | some t2 => simpa [guardEval, hr, ht2, hr2, ht r2 t2 hr2] using hg
  | numv rn r =>
    cases hr : σ₁.terms r with
    | none => simp [guardEval, hr] at hg
    | some t =>
      cases hrn : σ₁.nums rn with
      | none => simp [guardEval, hr, hrn] at hg
      | some v => simpa [guardEval, hr, hrn, ht r t hr, hn rn v hrn] using hg
  | width rn r =>
    cases hr : σ₁.terms r with
    | none => simp [guardEval, hr] at hg
    | some t =>
      cases hrn : σ₁.nums rn with
      | none => simp [guardEval, hr, hrn] at hg
      | some w => simpa [guardEval, hr, hrn, ht r t hr, hn rn w hrn] using hg
  | gnum rel e1 e2 =>
    cases h1 : evalExpr σ₁.nums e1 with
    | none => simp [guardEval, h1] at hg
    | some v1 =>
      cases h2 : evalExpr σ₁.nums e2 with
      | none => simp [guardEval, h1, h2] at hg
      | some v2 =>
        simpa [guardEval, h1, h2, evalExpr_mono hn h1, evalExpr_mono hn h2] using hg
  | glit pred r e =>
    cases hr : σ₁.terms r with
    | none => simp [guardEval, hr] at hg
    | some t =>
      cases hc : dag.nodeConst t with
      | none => simp [guardEval, hr, hc] at hg
      | some z =>
        simp only [guardEval, hr, ht r t hr, hc, Bool.and_eq_true] at hg ⊢
        exact ⟨hg.1, hg.2.1, evalLitPred_mono hn hg.2.2⟩

mutual
  theorem PatMatch.mono {dag : DagView} {σ₁ σ₂ : Subst} (hsub : σ₁.Sub σ₂) :
      ∀ (p : Pat) (cur : Nat), PatMatch dag σ₁ p cur → PatMatch dag σ₂ p cur
    | .var r, cur, h => hsub.1 r cur h
    | .wild w, cur, h => hsub.2.1 w cur h
    | .const _, _, h => h
    | .num r, cur, ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, hsub.1 r cur h4⟩
    | .numx _, _, ⟨v, he, h1, h2, h3⟩ => ⟨v, evalExpr_mono hsub.2.2.2 he, h1, h2, h3⟩
    | .bvlit rv rw, cur, ⟨w, z, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
      ⟨w, z, h1, h2, h3, h4, h5, h6, h7, hsub.1 rv cur h8, hsub.2.2.2 rw w h9⟩
    | .bvx _ _ _, _, ⟨w, z, he, h1, h2, h3⟩ =>
      ⟨w, z, evalBvx_mono hsub.2.2.2 he, h1, h2, h3⟩
    | .withGuard _ body, cur, ⟨hg, hb⟩ =>
      ⟨guardEval_mono hsub hg, PatMatch.mono hsub body cur hb⟩
    | .list _, _, h => False.elim h
    | .app _ args, cur, ⟨h1, h2, h3⟩ =>
      ⟨h1, h2, PatListMatch.mono hsub args (dag.nodeArgs cur).toList h3⟩
    | .appv _ _ items, _, ⟨children, hd, hi⟩ =>
      ⟨children, hd, AppvItemsMatch.mono hsub items children hi⟩

  theorem PatListMatch.mono {dag : DagView} {σ₁ σ₂ : Subst} (hsub : σ₁.Sub σ₂) :
      ∀ (ps : List Pat) (cs : List Nat), PatListMatch dag σ₁ ps cs → PatListMatch dag σ₂ ps cs
    | [], [], _ => trivial
    | [], _ :: _, h => False.elim h
    | _ :: _, [], h => False.elim h
    | p :: ps, c :: cs, ⟨hp, hps⟩ =>
      ⟨PatMatch.mono hsub p c hp, PatListMatch.mono hsub ps cs hps⟩

  theorem AppvItemsMatch.mono {dag : DagView} {σ₁ σ₂ : Subst} (hsub : σ₁.Sub σ₂) :
      ∀ (items : List Pat) (cs : List Nat),
        AppvItemsMatch dag σ₁ items cs → AppvItemsMatch dag σ₂ items cs
    | [], _, h => h
    | .list l :: rest, _, ⟨slice, tail, hcs, hl, hrest⟩ =>
      ⟨slice, tail, hcs, hsub.2.2.1 l slice hl, AppvItemsMatch.mono hsub rest tail hrest⟩
    | .var r :: rest, _, ⟨c, tail, hcs, hp, hrest⟩ =>
      ⟨c, tail, hcs, PatMatch.mono hsub (.var r) c hp, AppvItemsMatch.mono hsub rest tail hrest⟩
    | .wild w :: rest, _, ⟨c, tail, hcs, hp, hrest⟩ =>
      ⟨c, tail, hcs, PatMatch.mono hsub (.wild w) c hp, AppvItemsMatch.mono hsub rest tail hrest⟩
    | .const k :: rest, _, ⟨c, tail, hcs, hp, hrest⟩ =>
      ⟨c, tail, hcs, PatMatch.mono hsub (.const k) c hp, AppvItemsMatch.mono hsub rest tail hrest⟩
    | .num r :: rest, _, ⟨c, tail, hcs, hp, hrest⟩ =>
      ⟨c, tail, hcs, PatMatch.mono hsub (.num r) c hp, AppvItemsMatch.mono hsub rest tail hrest⟩
    | .numx e :: rest, _, ⟨c, tail, hcs, hp, hrest⟩ =>
      ⟨c, tail, hcs, PatMatch.mono hsub (.numx e) c hp, AppvItemsMatch.mono hsub rest tail hrest⟩
    | .bvlit rv rw :: rest, _, ⟨c, tail, hcs, hp, hrest⟩ =>
      ⟨c, tail, hcs, PatMatch.mono hsub (.bvlit rv rw) c hp,
        AppvItemsMatch.mono hsub rest tail hrest⟩
    | .bvx k e1 e2 :: rest, _, ⟨c, tail, hcs, hp, hrest⟩ =>
      ⟨c, tail, hcs, PatMatch.mono hsub (.bvx k e1 e2) c hp,
        AppvItemsMatch.mono hsub rest tail hrest⟩
    | .withGuard g b :: rest, _, ⟨c, tail, hcs, hp, hrest⟩ =>
      ⟨c, tail, hcs, PatMatch.mono hsub (.withGuard g b) c hp,
        AppvItemsMatch.mono hsub rest tail hrest⟩
    | .app op as :: rest, _, ⟨c, tail, hcs, hp, hrest⟩ =>
      ⟨c, tail, hcs, PatMatch.mono hsub (.app op as) c hp,
        AppvItemsMatch.mono hsub rest tail hrest⟩
    | .appv op se is :: rest, _, ⟨c, tail, hcs, hp, hrest⟩ =>
      ⟨c, tail, hcs, PatMatch.mono hsub (.appv op se is) c hp,
        AppvItemsMatch.mono hsub rest tail hrest⟩
end

mutual
  theorem PatMatch.patGuardsEval_eq_true {dag : DagView} {σ : Subst} :
      ∀ (p : Pat) (cur : Nat), PatMatch dag σ p cur → patGuardsEval dag σ p = true
    | .var _, _, _ | .wild _, _, _ | .const _, _, _ | .num _, _, _ | .numx _, _, _
    | .bvlit _ _, _, _ | .bvx _ _ _, _, _ => rfl
    | .list _, _, h => False.elim h
    | .withGuard _ body, cur, ⟨hg, hb⟩ => by
      simp [patGuardsEval, hg, PatMatch.patGuardsEval_eq_true body cur hb]
    | .app _ args, cur, ⟨_, _, hl⟩ => by
      simpa [patGuardsEval] using
        PatListMatch.listGuardsEval_eq_true args (dag.nodeArgs cur).toList hl
    | .appv _ _ items, _, ⟨children, _, hi⟩ => by
      simpa [patGuardsEval] using AppvItemsMatch.listGuardsEval_eq_true items children hi

  theorem PatListMatch.listGuardsEval_eq_true {dag : DagView} {σ : Subst} :
      ∀ (ps : List Pat) (cs : List Nat),
        PatListMatch dag σ ps cs → patGuardsEval.listGuardsEval dag σ ps = true
    | [], [], _ => rfl
    | [], _ :: _, h => False.elim h
    | _ :: _, [], h => False.elim h
    | p :: ps, c :: cs, ⟨hp, hps⟩ => by
      simp [patGuardsEval.listGuardsEval, PatMatch.patGuardsEval_eq_true p c hp,
        PatListMatch.listGuardsEval_eq_true ps cs hps]

  theorem AppvItemsMatch.listGuardsEval_eq_true {dag : DagView} {σ : Subst} :
      ∀ (items : List Pat) (cs : List Nat),
        AppvItemsMatch dag σ items cs → patGuardsEval.listGuardsEval dag σ items = true
    | [], _, _ => rfl
    | .list _ :: rest, _, ⟨_, tail, _, _, hrest⟩ => by
      simp [patGuardsEval.listGuardsEval, patGuardsEval,
        AppvItemsMatch.listGuardsEval_eq_true rest tail hrest]
    | .var r :: rest, _, ⟨c, tail, _, hp, hrest⟩ => by
      simp [patGuardsEval.listGuardsEval, PatMatch.patGuardsEval_eq_true (.var r) c hp,
        AppvItemsMatch.listGuardsEval_eq_true rest tail hrest]
    | .wild w :: rest, _, ⟨c, tail, _, hp, hrest⟩ => by
      simp [patGuardsEval.listGuardsEval, PatMatch.patGuardsEval_eq_true (.wild w) c hp,
        AppvItemsMatch.listGuardsEval_eq_true rest tail hrest]
    | .const k :: rest, _, ⟨c, tail, _, hp, hrest⟩ => by
      simp [patGuardsEval.listGuardsEval, PatMatch.patGuardsEval_eq_true (.const k) c hp,
        AppvItemsMatch.listGuardsEval_eq_true rest tail hrest]
    | .num r :: rest, _, ⟨c, tail, _, hp, hrest⟩ => by
      simp [patGuardsEval.listGuardsEval, PatMatch.patGuardsEval_eq_true (.num r) c hp,
        AppvItemsMatch.listGuardsEval_eq_true rest tail hrest]
    | .numx e :: rest, _, ⟨c, tail, _, hp, hrest⟩ => by
      simp [patGuardsEval.listGuardsEval, PatMatch.patGuardsEval_eq_true (.numx e) c hp,
        AppvItemsMatch.listGuardsEval_eq_true rest tail hrest]
    | .bvlit rv rw :: rest, _, ⟨c, tail, _, hp, hrest⟩ => by
      simp [patGuardsEval.listGuardsEval, PatMatch.patGuardsEval_eq_true (.bvlit rv rw) c hp,
        AppvItemsMatch.listGuardsEval_eq_true rest tail hrest]
    | .bvx k e1 e2 :: rest, _, ⟨c, tail, _, hp, hrest⟩ => by
      simp [patGuardsEval.listGuardsEval, PatMatch.patGuardsEval_eq_true (.bvx k e1 e2) c hp,
        AppvItemsMatch.listGuardsEval_eq_true rest tail hrest]
    | .withGuard g b :: rest, _, ⟨c, tail, _, hp, hrest⟩ => by
      simp [patGuardsEval.listGuardsEval, PatMatch.patGuardsEval_eq_true (.withGuard g b) c hp,
        AppvItemsMatch.listGuardsEval_eq_true rest tail hrest]
    | .app op as :: rest, _, ⟨c, tail, _, hp, hrest⟩ => by
      simp [patGuardsEval.listGuardsEval, PatMatch.patGuardsEval_eq_true (.app op as) c hp,
        AppvItemsMatch.listGuardsEval_eq_true rest tail hrest]
    | .appv op se is :: rest, _, ⟨c, tail, _, hp, hrest⟩ => by
      simp [patGuardsEval.listGuardsEval, PatMatch.patGuardsEval_eq_true (.appv op se is) c hp,
        AppvItemsMatch.listGuardsEval_eq_true rest tail hrest]
end

private theorem evalBvx_width_pos {nums : Nat → Option Nat} {k : BvxKind}
    {e1 e2 : List ExprOp} {w : Nat} {z : Int}
    (h : evalBvx nums k e1 e2 = some (w, z)) : 0 < w := by
  unfold evalBvx at h
  cases he2 : evalExpr nums e2 with
  | none => simp [he2] at h
  | some w0 =>
    rw [he2] at h
    by_cases hw : 0 < w0
    · simp only [hw, ↓reduceIte] at h
      cases k with
      | zero | ones =>
        cases h
        exact hw
      | val | pow2 | negpow2 =>
        cases he1 : evalExpr nums e1 with
        | none => simp [he1] at h
        | some v1 =>
          rw [he1] at h
          dsimp at h
          split at h
          · cases h; exact hw
          · simp at h
    · simp [hw] at h

mutual
  /-- If `PatMatch dag σ p cur` holds, `patEval` under any `Compatible` algebra `alg` produces
  `some (evalNode cur)`. -/
  theorem PatMatch.patEval_eq {V : Type} {alg : Algebra V} {dag : DagView}
      {evalNode : Nat → V} (hcomp : alg.Compatible dag evalNode) {σ : Subst} :
      ∀ (p : Pat) (cur : Nat),
        PatMatch dag σ p cur → patEval alg (σ.toSem evalNode) p = some (evalNode cur)
    | .var r, cur, h => by
      dsimp [PatMatch] at h
      simp [patEval, Subst.toSem, h]
    | .wild w, cur, h => by
      dsimp [PatMatch] at h
      simp [patEval, Subst.toSem, h]
    | .const c, cur, ⟨hnc, hop, hsz⟩ => by
      simp [patEval, hcomp.const_eq cur c hnc hop hsz]
    | .num r, cur, ⟨_, _, _, h⟩ => by simp [patEval, Subst.toSem, h]
    | .numx e, cur, ⟨v, he, hbw, hsz, hc⟩ => by
      simp [patEval, Subst.toSem, he, hcomp.intLit_eq cur (Int.ofNat v) hbw hsz hc]
    | .bvlit rv _, cur, ⟨_, _, _, _, _, _, _, _, _, h, _⟩ => by
      simp [patEval, Subst.toSem, h]
    | .bvx k e1 e2, cur, ⟨w, z, he, hbw, hsz, hc⟩ => by
      have hwpos : 0 < w := evalBvx_width_pos he
      simp [patEval, Subst.toSem, he, hcomp.bvLit_eq cur w z hwpos hbw hsz hc]
    | .withGuard _ body, cur, ⟨_, hb⟩ => by
      simpa [patEval] using PatMatch.patEval_eq hcomp body cur hb
    | .list _, _, h => False.elim h
    | .app op args, cur, ⟨hnc, hop, hl⟩ => by
      have hargs := PatListMatch.patEvalArgs_eq hcomp args (dag.nodeArgs cur).toList hl
      simp [patEval, hargs, ← hop, hcomp.app_eq cur hnc]
    | .appv op se items, cur, ⟨children, hdecomp, hi⟩ => by
      have hitems := AppvItemsMatch.patEvalItems_eq hcomp items children hi
      simp only [patEval, hitems]
      rcases hdecomp with ⟨rfl, hnil⟩ | ⟨rfl, rfl⟩ | ⟨hlen, hnc, hop, hargs⟩
      · simp [hcomp.nil_eq op cur hnil]
      · simp
      · cases children with
        | nil => simp at hlen
        | cons c0 rest =>
          cases rest with
          | nil =>
            have hse : se = false := by
              rcases hlen with h2 | ⟨_, hs⟩
              · simp at h2
              · exact hs
            simp [hse, ← hop, hcomp.app_eq cur hnc, hargs]
          | cons c1 rest' =>
            simp [← hop, hcomp.app_eq cur hnc, hargs]

  theorem PatListMatch.patEvalArgs_eq {V : Type} {alg : Algebra V} {dag : DagView}
      {evalNode : Nat → V} (hcomp : alg.Compatible dag evalNode) {σ : Subst} :
      ∀ (ps : List Pat) (cs : List Nat),
        PatListMatch dag σ ps cs →
        patEvalArgs alg (σ.toSem evalNode) ps = some (cs.map evalNode)
    | [], [], _ => rfl
    | [], _ :: _, h => False.elim h
    | _ :: _, [], h => False.elim h
    | p :: ps, c :: cs, ⟨hp, hps⟩ => by
      simp [patEvalArgs, PatMatch.patEval_eq hcomp p c hp,
        PatListMatch.patEvalArgs_eq hcomp ps cs hps]

  theorem AppvItemsMatch.patEvalItems_eq {V : Type} {alg : Algebra V} {dag : DagView}
      {evalNode : Nat → V} (hcomp : alg.Compatible dag evalNode) {σ : Subst} :
      ∀ (items : List Pat) (cs : List Nat),
        AppvItemsMatch dag σ items cs →
        patEvalItems alg (σ.toSem evalNode) items = some (cs.map evalNode)
    | [], cs, h => by subst h; rfl
    | .list l :: rest, cs, ⟨slice, tail, hcs, hl, hrest⟩ => by
      subst hcs
      have ih := AppvItemsMatch.patEvalItems_eq hcomp rest tail hrest
      simp only [patEvalItems, ih]
      simp [Subst.toSem, hl, List.map_append]
    | .var r :: rest, cs, ⟨c, tail, hcs, hp, hrest⟩ => by
      subst hcs
      simp [patEvalItems, PatMatch.patEval_eq hcomp (.var r) c hp,
        AppvItemsMatch.patEvalItems_eq hcomp rest tail hrest]
    | .wild w :: rest, cs, ⟨c, tail, hcs, hp, hrest⟩ => by
      subst hcs
      simp [patEvalItems, PatMatch.patEval_eq hcomp (.wild w) c hp,
        AppvItemsMatch.patEvalItems_eq hcomp rest tail hrest]
    | .const k :: rest, cs, ⟨c, tail, hcs, hp, hrest⟩ => by
      subst hcs
      simp [patEvalItems, PatMatch.patEval_eq hcomp (.const k) c hp,
        AppvItemsMatch.patEvalItems_eq hcomp rest tail hrest]
    | .num r :: rest, cs, ⟨c, tail, hcs, hp, hrest⟩ => by
      subst hcs
      simp [patEvalItems, PatMatch.patEval_eq hcomp (.num r) c hp,
        AppvItemsMatch.patEvalItems_eq hcomp rest tail hrest]
    | .numx e :: rest, cs, ⟨c, tail, hcs, hp, hrest⟩ => by
      subst hcs
      simp [patEvalItems, PatMatch.patEval_eq hcomp (.numx e) c hp,
        AppvItemsMatch.patEvalItems_eq hcomp rest tail hrest]
    | .bvlit rv rw :: rest, cs, ⟨c, tail, hcs, hp, hrest⟩ => by
      subst hcs
      simp [patEvalItems, PatMatch.patEval_eq hcomp (.bvlit rv rw) c hp,
        AppvItemsMatch.patEvalItems_eq hcomp rest tail hrest]
    | .bvx k e1 e2 :: rest, cs, ⟨c, tail, hcs, hp, hrest⟩ => by
      subst hcs
      simp [patEvalItems, PatMatch.patEval_eq hcomp (.bvx k e1 e2) c hp,
        AppvItemsMatch.patEvalItems_eq hcomp rest tail hrest]
    | .withGuard g b :: rest, cs, ⟨c, tail, hcs, hp, hrest⟩ => by
      subst hcs
      simp [patEvalItems, PatMatch.patEval_eq hcomp (.withGuard g b) c hp,
        AppvItemsMatch.patEvalItems_eq hcomp rest tail hrest]
    | .app op as :: rest, cs, ⟨c, tail, hcs, hp, hrest⟩ => by
      subst hcs
      simp [patEvalItems, PatMatch.patEval_eq hcomp (.app op as) c hp,
        AppvItemsMatch.patEvalItems_eq hcomp rest tail hrest]
    | .appv op se is :: rest, cs, ⟨c, tail, hcs, hp, hrest⟩ => by
      subst hcs
      simp [patEvalItems, PatMatch.patEval_eq hcomp (.appv op se is) c hp,
        AppvItemsMatch.patEvalItems_eq hcomp rest tail hrest]
end

private theorem findNodeGo_eq_some {pred : Nat → Bool} {target : Nat}
    (ht : pred target = true) :
    ∀ (rem idx : Nat),
      idx ≤ target →
      target < idx + rem →
      (∀ j, idx ≤ j → j < idx + rem → pred j = true → j = target) →
      findNodeGo pred rem idx = some target
  | 0, _, _, _, _ => by omega
  | rem + 1, idx, _, _, huniq => by
    simp only [findNodeGo]
    by_cases hp : pred idx = true
    · have heq : idx = target := huniq idx (Nat.le_refl _) (by omega) hp
      subst heq
      simp [hp]
    · have hne : idx ≠ target := fun h => by rw [h] at hp; exact hp ht
      simp only [hp, Bool.false_eq_true, ↓reduceIte]
      refine findNodeGo_eq_some ht rem (idx + 1) (by omega) (by omega) ?_
      intro j hj1 hj2 hpj
      exact huniq j (by omega) (by omega) hpj

theorem findNodeId_eq_some {bound : Nat} {pred : Nat → Bool} {target : Nat}
    (hlt : target < bound) (ht : pred target = true)
    (huniq : ∀ j, j < bound → pred j = true → j = target) :
    findNodeId bound pred = some target := by
  refine findNodeGo_eq_some ht bound 0 (Nat.zero_le _) (by omega) ?_
  intro j _ hj hpj
  exact huniq j (by omega) hpj

mutual
  /-- On a hash-consed `DagView` (`dag.HashConsedOn bound`), `PatMatch dag σ p cur` with
  `cur < bound` implies `patEvalNode dag bound σ p = some cur`. -/
  theorem PatMatch.patEvalNode_eq {dag : DagView} {bound : Nat}
      (hhc : dag.HashConsedOn bound) {σ : Subst} :
      ∀ (p : Pat) (cur : Nat),
        PatMatch dag σ p cur → cur < bound → patEvalNode dag bound σ p = some cur
    | .var _, _, h, _ => by
      dsimp [PatMatch] at h
      simpa [patEvalNode] using h
    | .wild _, _, h, _ => by
      dsimp [PatMatch] at h
      simpa [patEvalNode] using h
    | .const c, cur, ⟨hnc, hop, hsz⟩, hlt => by
      have hnil : (dag.nodeArgs cur).toList = [] :=
        Array.toList_eq_nil_iff.mpr (Array.eq_empty_of_size_eq_zero hsz)
      have his : isAppNode dag c [] cur = true := by simp [isAppNode, hnc, hop, hnil]
      exact findNodeId_eq_some hlt his fun j hj hjp => hhc.app_unique j cur c [] hj hlt hjp his
    | .num _, _, ⟨_, _, _, h⟩, _ => by simpa [patEvalNode] using h
    | .numx e, cur, ⟨v, he, hbw, hsz, hc⟩, hlt => by
      simp only [patEvalNode, he]
      have his : isIntLitNode dag (Int.ofNat v) cur = true := by
        simp [isIntLitNode, hbw, hsz, hc]
      exact findNodeId_eq_some hlt his fun j hj hjp =>
        hhc.intLit_unique j cur (Int.ofNat v) hj hlt hjp his
    | .bvlit _ _, _, ⟨_, _, _, _, _, _, _, _, _, h, _⟩, _ => by
      simpa [patEvalNode] using h
    | .bvx k e1 e2, cur, ⟨w, z, he, hbw, hsz, hc⟩, hlt => by
      simp only [patEvalNode, he]
      have hwpos : 0 < w := evalBvx_width_pos he
      have his : isBvLitNode dag w z cur = true := by
        simp [isBvLitNode, hwpos, hbw, hsz, hc]
      exact findNodeId_eq_some hlt his fun j hj hjp =>
        hhc.bvLit_unique j cur w z hj hlt hjp his
    | .withGuard _ body, cur, ⟨_, hb⟩, hlt => by
      simpa [patEvalNode] using PatMatch.patEvalNode_eq hhc body cur hb hlt
    | .list _, _, h, _ => False.elim h
    | .app op args, cur, ⟨hnc, hop, hl⟩, hlt => by
      have hch : ∀ c ∈ (dag.nodeArgs cur).toList, c < bound := hhc.closed cur hlt
      have hargs :=
        PatListMatch.patEvalNodeArgs_eq hhc args (dag.nodeArgs cur).toList hl hch
      simp only [patEvalNode, hargs]
      have his : isAppNode dag op (dag.nodeArgs cur).toList cur = true := by
        simp [isAppNode, hnc, hop]
      exact findNodeId_eq_some hlt his fun j hj hjp =>
        hhc.app_unique j cur op _ hj hlt hjp his
    | .appv op se items, cur, ⟨children, hdecomp, hi⟩, hlt => by
      rcases hdecomp with ⟨rfl, hnil⟩ | ⟨rfl, rfl⟩ | ⟨hlen, hnc, hop, hargs⟩
      · have h0 : ∀ c ∈ ([] : List Nat), c < bound := by intro _ h; cases h
        have hitems := AppvItemsMatch.patEvalNodeItems_eq hhc items [] hi h0
        simp only [patEvalNode, hitems]
        exact findNodeId_eq_some hlt hnil fun j hj hjp => hhc.nil_unique j cur op hj hlt hjp hnil
      · have h1 : ∀ c ∈ [cur], c < bound := by
          intro c hc
          simp only [List.mem_singleton] at hc
          omega
        have hitems := AppvItemsMatch.patEvalNodeItems_eq hhc items [cur] hi h1
        simp [patEvalNode, hitems]
      · have hch : ∀ c ∈ children, c < bound := by
          rw [← hargs]
          exact hhc.closed cur hlt
        have hitems := AppvItemsMatch.patEvalNodeItems_eq hhc items children hi hch
        simp only [patEvalNode, hitems]
        have his : isAppNode dag op children cur = true := by
          simp [isAppNode, hnc, hop, hargs]
        cases children with
        | nil => simp at hlen
        | cons c0 rest =>
          cases rest with
          | nil =>
            have hse : se = false := by
              rcases hlen with h2 | ⟨_, hs⟩
              · simp at h2
              · exact hs
            simp only [hse, Bool.false_eq_true, ↓reduceIte]
            exact findNodeId_eq_some hlt his fun j hj hjp =>
              hhc.app_unique j cur op [c0] hj hlt hjp his
          | cons c1 rest' =>
            exact findNodeId_eq_some hlt his fun j hj hjp =>
              hhc.app_unique j cur op (c0 :: c1 :: rest') hj hlt hjp his

  theorem PatListMatch.patEvalNodeArgs_eq {dag : DagView} {bound : Nat}
      (hhc : dag.HashConsedOn bound) {σ : Subst} :
      ∀ (ps : List Pat) (cs : List Nat),
        PatListMatch dag σ ps cs →
        (∀ c ∈ cs, c < bound) →
        patEvalNodeArgs dag bound σ ps = some cs
    | [], [], _, _ => rfl
    | [], _ :: _, h, _ => False.elim h
    | _ :: _, [], h, _ => False.elim h
    | p :: ps, c :: cs, ⟨hp, hps⟩, hmem => by
      have hc : c < bound := hmem c (.head _)
      have hcs : ∀ x ∈ cs, x < bound := fun x hx => hmem x (.tail _ hx)
      simp [patEvalNodeArgs, PatMatch.patEvalNode_eq hhc p c hp hc,
        PatListMatch.patEvalNodeArgs_eq hhc ps cs hps hcs]

  theorem AppvItemsMatch.patEvalNodeItems_eq {dag : DagView} {bound : Nat}
      (hhc : dag.HashConsedOn bound) {σ : Subst} :
      ∀ (items : List Pat) (cs : List Nat),
        AppvItemsMatch dag σ items cs →
        (∀ c ∈ cs, c < bound) →
        patEvalNodeItems dag bound σ items = some cs
    | [], cs, h, _ => by subst h; rfl
    | .list _ :: rest, cs, ⟨slice, tail, hcs, hl, hrest⟩, hmem => by
      subst hcs
      have htail : ∀ x ∈ tail, x < bound := fun x hx => hmem x (List.mem_append_right _ hx)
      simp [patEvalNodeItems, hl, AppvItemsMatch.patEvalNodeItems_eq hhc rest tail hrest htail]
    | .var r :: rest, cs, ⟨c, tail, hcs, hp, hrest⟩, hmem => by
      subst hcs
      have hc : c < bound := hmem c (.head _)
      have htail : ∀ x ∈ tail, x < bound := fun x hx => hmem x (.tail _ hx)
      simp [patEvalNodeItems, PatMatch.patEvalNode_eq hhc (.var r) c hp hc,
        AppvItemsMatch.patEvalNodeItems_eq hhc rest tail hrest htail]
    | .wild w :: rest, cs, ⟨c, tail, hcs, hp, hrest⟩, hmem => by
      subst hcs
      have hc : c < bound := hmem c (.head _)
      have htail : ∀ x ∈ tail, x < bound := fun x hx => hmem x (.tail _ hx)
      simp [patEvalNodeItems, PatMatch.patEvalNode_eq hhc (.wild w) c hp hc,
        AppvItemsMatch.patEvalNodeItems_eq hhc rest tail hrest htail]
    | .const k :: rest, cs, ⟨c, tail, hcs, hp, hrest⟩, hmem => by
      subst hcs
      have hc : c < bound := hmem c (.head _)
      have htail : ∀ x ∈ tail, x < bound := fun x hx => hmem x (.tail _ hx)
      simp [patEvalNodeItems, PatMatch.patEvalNode_eq hhc (.const k) c hp hc,
        AppvItemsMatch.patEvalNodeItems_eq hhc rest tail hrest htail]
    | .num r :: rest, cs, ⟨c, tail, hcs, hp, hrest⟩, hmem => by
      subst hcs
      have hc : c < bound := hmem c (.head _)
      have htail : ∀ x ∈ tail, x < bound := fun x hx => hmem x (.tail _ hx)
      simp [patEvalNodeItems, PatMatch.patEvalNode_eq hhc (.num r) c hp hc,
        AppvItemsMatch.patEvalNodeItems_eq hhc rest tail hrest htail]
    | .numx e :: rest, cs, ⟨c, tail, hcs, hp, hrest⟩, hmem => by
      subst hcs
      have hc : c < bound := hmem c (.head _)
      have htail : ∀ x ∈ tail, x < bound := fun x hx => hmem x (.tail _ hx)
      simp [patEvalNodeItems, PatMatch.patEvalNode_eq hhc (.numx e) c hp hc,
        AppvItemsMatch.patEvalNodeItems_eq hhc rest tail hrest htail]
    | .bvlit rv rw :: rest, cs, ⟨c, tail, hcs, hp, hrest⟩, hmem => by
      subst hcs
      have hc : c < bound := hmem c (.head _)
      have htail : ∀ x ∈ tail, x < bound := fun x hx => hmem x (.tail _ hx)
      simp [patEvalNodeItems, PatMatch.patEvalNode_eq hhc (.bvlit rv rw) c hp hc,
        AppvItemsMatch.patEvalNodeItems_eq hhc rest tail hrest htail]
    | .bvx k e1 e2 :: rest, cs, ⟨c, tail, hcs, hp, hrest⟩, hmem => by
      subst hcs
      have hc : c < bound := hmem c (.head _)
      have htail : ∀ x ∈ tail, x < bound := fun x hx => hmem x (.tail _ hx)
      simp [patEvalNodeItems, PatMatch.patEvalNode_eq hhc (.bvx k e1 e2) c hp hc,
        AppvItemsMatch.patEvalNodeItems_eq hhc rest tail hrest htail]
    | .withGuard g b :: rest, cs, ⟨c, tail, hcs, hp, hrest⟩, hmem => by
      subst hcs
      have hc : c < bound := hmem c (.head _)
      have htail : ∀ x ∈ tail, x < bound := fun x hx => hmem x (.tail _ hx)
      simp [patEvalNodeItems, PatMatch.patEvalNode_eq hhc (.withGuard g b) c hp hc,
        AppvItemsMatch.patEvalNodeItems_eq hhc rest tail hrest htail]
    | .app op as :: rest, cs, ⟨c, tail, hcs, hp, hrest⟩, hmem => by
      subst hcs
      have hc : c < bound := hmem c (.head _)
      have htail : ∀ x ∈ tail, x < bound := fun x hx => hmem x (.tail _ hx)
      simp [patEvalNodeItems, PatMatch.patEvalNode_eq hhc (.app op as) c hp hc,
        AppvItemsMatch.patEvalNodeItems_eq hhc rest tail hrest htail]
    | .appv op se is :: rest, cs, ⟨c, tail, hcs, hp, hrest⟩, hmem => by
      subst hcs
      have hc : c < bound := hmem c (.head _)
      have htail : ∀ x ∈ tail, x < bound := fun x hx => hmem x (.tail _ hx)
      simp [patEvalNodeItems, PatMatch.patEvalNode_eq hhc (.appv op se is) c hp hc,
        AppvItemsMatch.patEvalNodeItems_eq hhc rest tail hrest htail]
end

end LeanQbe.T.Examples.Cpc.Rare

end
