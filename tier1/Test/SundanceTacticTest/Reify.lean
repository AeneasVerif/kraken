/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SundanceTactic.Reify
public meta import SundanceTactic.Reify
public meta import LeanQbe.T.Examples.Sundance.Tactic.Encode
public meta import Lean

/-!
# Tests for the `by sundance` reification front end (`SundanceTacticTest/Reify.lean`)

`sundance_reify` negates the goal, reifies the hypotheses, typechecks `r.pf : g.Holds c` and
`encode r.value` in `MetaM`, prints the nodes and roots, and wraps the remaining goal inside
`And.right (And.intro r.pf ?g')` (never beta-erased by `instantiateMVars`) so Lean's kernel
always typechecks `r.pf` when the example is added.
-/

set_option autoImplicit false

open Lean Elab Tactic LeanQbe.T.Examples.Sundance.Tactic SundanceTactic

elab "sundance_reify" : tactic => do
  let g ← negateGoal (← getMainGoal)
  g.withContext do
    let r ← reifyHyps g
    let holdsTy := mkApp2 (mkConst ``Goal.Holds) r.goal r.ctx
    Meta.check r.pf
    unless ← Meta.isDefEq (← Meta.inferType r.pf) holdsTy do
      throwError "sundance_reify: r.pf type mismatch:{indentExpr (← Meta.inferType r.pf)}"
    unless (encode r.value).isSome do
      throwError "sundance_reify: encode rejected reified goal"
    let nodes := r.nodes.toList.zipIdx.map fun (n, k) =>
      s!"{k}: " ++ (toString (repr n)).replace "LeanQbe.T.Examples.Sundance.Tactic." ""
    logInfo m!"sorts={r.numSorts} funs={r.numFuns} roots={r.roots}\n{"\n".intercalate nodes}"
    let target ← g.getType
    let g' ← Meta.mkFreshExprMVar (some target) .syntheticOpaque (← g.getTag)
    g.assign (mkApp3 (mkConst ``And.right) holdsTy target
      (mkApp4 (mkConst ``And.intro) holdsTy target r.pf g'))
    replaceMainGoal [g'.mvarId!]

/-! ## Prop -/

/--
info: sorts=0 funs=0 roots=[2, 3]
0: Node.tt
1: Node.ff
2: Node.atom (Srt.bool)
3: Node.not 2
-/
#guard_msgs in
example (p : Prop) (h : p) (h' : ¬p) : False := by
  sundance_reify; exact h' h

-- The goal is negated; `→`, `↔`, `∨`, `∧`, `True`, `False`.
/--
info: sorts=0 funs=0 roots=[5, 7, 8, 9]
0: Node.tt
1: Node.ff
2: Node.atom (Srt.bool)
3: Node.atom (Srt.bool)
4: Node.or 3 1
5: Node.imp 2 4
6: Node.atom (Srt.bool)
7: Node.iff 3 6
8: Node.and 2 0
9: Node.not 6
-/
#guard_msgs in
example (p q r : Prop) (h₁ : p → q ∨ False) (h₂ : q ↔ r) : p ∧ True → r := by
  sundance_reify; rename_i hpt hnr; exact hnr (h₂.1 ((h₁ hpt.1).resolve_right id))

-- `=` on `Prop` becomes `↔` (local proof `propext eq_iff_iff`); `≠` unfolds to `= → False`.
/--
info: sorts=0 funs=0 roots=[4, 6]
0: Node.tt
1: Node.ff
2: Node.atom (Srt.bool)
3: Node.atom (Srt.bool)
4: Node.iff 2 3
5: Node.iff 3 2
6: Node.not 5
-/
#guard_msgs in
example (p q : Prop) (h : p = q) (h' : q ≠ p) : False := by
  sundance_reify; exact h' h.symm

/-! ## Int -/

-- `≥`, `>` (unfolded by `shareCommon`), literals, `+ - neg`, `*` by a literal on either side
-- (`y * 3` gets the local proof `Int.mul_comm`).
/--
info: sorts=0 funs=0 roots=[4, 11, 14]
0: Node.tt
1: Node.ff
2: Node.atom (Srt.int)
3: Node.atom (Srt.int)
4: Node.le 2 3
5: Node.mulLit 2 3
6: Node.intLit 1
7: Node.add 5 6
8: Node.mulLit 3 2
9: Node.neg 3
10: Node.sub 8 9
11: Node.lt 7 10
12: Node.neg 6
13: Node.mulLit (-4) 3
14: Node.eq (Srt.int) 12 13
-/
#guard_msgs in
example (x y : Int) (_h₁ : x ≥ y) (_h₂ : y * 3 - -x > 2 * x + 1) : -1 ≠ -4 * x := by
  sundance_reify; omega

-- Non-linear and non-`Int` arithmetic becomes atoms/symbols; mixed `usort`s lower to `Int`.
/--
info: sorts=0 funs=2 roots=[6, 8]
0: Node.tt
1: Node.ff
2: Node.atom (Srt.int)
3: Node.app 0 [2, 2]
4: Node.atom (Srt.int)
5: Node.app 1 [4]
6: Node.le 3 5
7: Node.intLit 0
8: Node.lt 5 7
-/
#guard_msgs in
example (x : Int) (n : Nat) (_h : x * x ≤ (n : Int)) (h' : (n : Int) < 0) : False := by
  sundance_reify; omega

/-! ## Uninterpreted sorts and functions -/

-- Mixed `usort` + `Int` lowers uninterpreted sorts to `Srt.int` (`sorts=0`) and appends
-- `Int` trichotomy for the negated equality `f a = f b`.
/--
info: sorts=0 funs=1 roots=[4, 8, 12]
0: Node.tt
1: Node.ff
2: Node.atom (Srt.int)
3: Node.atom (Srt.int)
4: Node.eq (Srt.int) 2 3
5: Node.app 0 [2]
6: Node.app 0 [3]
7: Node.eq (Srt.int) 5 6
8: Node.not 7
9: Node.lt 5 6
10: Node.lt 6 5
11: Node.or 9 10
12: Node.or 7 11
-/
#guard_msgs in
example (α : Type) (a b : α) (f : α → Int) (h : a = b) : f a = f b := by
  sundance_reify; rename_i hn; exact hn (congrArg f h)

-- Mixed `usort` + `Prop`-valued UF predicate + `Int`: `propInd` lowers `P : α → Prop` to an
-- `Int`-valued UF compared against `1`, even when `P a` precedes the first `Int` hypothesis.
/--
info: sorts=0 funs=1 roots=[4, 7, 10, 13, 17, 22]
0: Node.tt
1: Node.ff
2: Node.atom (Srt.int)
3: Node.atom (Srt.int)
4: Node.eq (Srt.int) 2 3
5: Node.app 0 [2]
6: Node.intLit 1
7: Node.eq (Srt.int) 5 6
8: Node.atom (Srt.int)
9: Node.intLit 0
10: Node.le 8 9
11: Node.app 0 [3]
12: Node.eq (Srt.int) 11 6
13: Node.not 12
14: Node.lt 11 6
15: Node.lt 6 11
16: Node.or 14 15
17: Node.or 12 16
18: Node.eq (Srt.int) 5 11
19: Node.lt 5 11
20: Node.lt 11 5
21: Node.or 19 20
22: Node.or 18 21
-/
#guard_msgs in
example (α : Type) (a b : α) (x : Int) (P : α → Prop) (h₁ : a = b) (h₂ : P a) (_hx : x ≤ 0) :
    P b := by
  sundance_reify; rename_i hn; exact hn (h₁ ▸ h₂)

-- Curried functions, predicates, and a polymorphic constant at a fixed type.
/--
info: sorts=3 funs=2 roots=[4, 9]
0: Node.tt
1: Node.ff
2: Node.atom (Srt.usort 0)
3: Node.atom (Srt.usort 1)
4: Node.app 0 [2, 3]
5: Node.atom (Srt.usort 1)
6: Node.app 1 [5]
7: Node.atom (Srt.usort 2)
8: Node.eq (Srt.usort 2) 6 7
9: Node.not 8
-/
#guard_msgs in
example (α : Type) (a : α) (xs : List Int) (P : α → List Int → Prop) (_h : P a xs) :
    ([] : List Int).length = 0 := by
  sundance_reify; rename_i hn; exact hn rfl

-- Hypotheses whose terms have no fragment sort (here `Type 1`) become atoms; a first-order
-- `∀` becomes a quantifier node.
/--
info: sorts=0 funs=0 roots=[2, 3, 4]
0: Node.tt
1: Node.ff
2: Node.atom (Srt.bool)
3: Node.qall
  true
  false
  [Srt.int]
  (QTerm.le
     (QTerm.bvar 0)
     (QTerm.bvar 0))
4: Node.not 2
-/
#guard_msgs in
example (β : Type 1) (u v : β) (h : u = v) (_h' : ∀ x : Int, x ≤ x) : u = v := by
  sundance_reify; rename_i hn; exact hn h

-- Local rewrites under a function symbol and under `=` on `Prop`; shared subterms are one node.
/--
info: sorts=0 funs=1 roots=[8, 9, 6]
0: Node.tt
1: Node.ff
2: Node.atom (Srt.int)
3: Node.mulLit 2 2
4: Node.mulLit 3 2
5: Node.app 0 [4]
6: Node.le 3 5
7: Node.atom (Srt.bool)
8: Node.iff 6 7
9: Node.not 7
-/
#guard_msgs in
example (x : Int) (p : Prop) (f : Int → Int) (h : (x * 2 ≤ f (x * 3)) = p) (hp : ¬p)
    (h₂ : x * 2 ≤ f (x * 3)) : False := by
  sundance_reify; exact hp (h ▸ h₂)

-- Both `p = q` (`propext eq_iff_iff`) and `p ↔ q` (`rfl`), plus `a * 2` (`Int.mul_comm`) and
-- `2 * a` (`rfl`) in the same goal keep distinct `(Node × Expr)` entries so `r.pf` kernel-checks.
/--
info: sorts=0 funs=1 roots=[6, 13, 17, 22]
0: Node.tt
1: Node.ff
2: Node.atom (Srt.bool)
3: Node.atom (Srt.bool)
4: Node.iff 2 3
5: Node.iff 2 3
6: Node.and 4 5
7: Node.atom (Srt.int)
8: Node.mulLit 2 7
9: Node.app 0 [8]
10: Node.mulLit 2 7
11: Node.app 0 [10]
12: Node.eq (Srt.int) 9 11
13: Node.not 12
14: Node.lt 9 11
15: Node.lt 11 9
16: Node.or 14 15
17: Node.or 12 16
18: Node.eq (Srt.int) 8 10
19: Node.lt 8 10
20: Node.lt 10 8
21: Node.or 19 20
22: Node.or 18 21
-/
#guard_msgs in
example (p q : Prop) (a : Int) (f : Int → Int) (_h₁ : (p = q) ∧ (p ↔ q)) :
    f (a * 2) = f (2 * a) := by
  sundance_reify; rename_i hn; exact hn (congrArg f (Int.mul_comm a 2))

-- Unemitted `BitVec 8` domain probed during `reifyApp` fallback (`Q : BitVec 8 → Type → Prop`)
-- does not pollute `Goal.bvWidths`, so mixed `usort` + `Int` lowering (`sorts=0`) still fires.
/--
info: sorts=0 funs=1 roots=[2, 5, 9, 13]
0: Node.tt
1: Node.ff
2: Node.atom (Srt.bool)
3: Node.atom (Srt.int)
4: Node.atom (Srt.int)
5: Node.eq (Srt.int) 3 4
6: Node.app 0 [3]
7: Node.app 0 [4]
8: Node.eq (Srt.int) 6 7
9: Node.not 8
10: Node.lt 6 7
11: Node.lt 7 6
12: Node.or 10 11
13: Node.or 8 12
-/
#guard_msgs in
example (α : Type) (u v : α) (f : α → Int) (x : BitVec 8)
    (Q : BitVec 8 → Type → Prop) (_hq : Q x Int) (h : u = v) : f u = f v := by
  sundance_reify; rename_i hn; exact hn (congrArg f h)

/-! ## BitVec -/

-- `OfNat.ofNat`, `BitVec.ofNat`, `BitVec.zero`, `~~~ - &&& ||| ^^^`, `+ - * %`, `≤ >`, and
-- `BitVec.ult/ule/slt/sle … = true/false` (`x.ule y = true` and `x ≤ y` keep distinct context
-- values so `r.pf` kernel-checks).
/--
info: sorts=0 funs=0 roots=[7, 20, 28, 30]
0: Node.tt
1: Node.ff
2: Node.atom (Srt.bv 8)
3: Node.atom (Srt.bv 8)
4: Node.bvule 8 2 3
5: Node.bvLit 8 0
6: Node.bvult 8 5 2
7: Node.and 4 6
8: Node.bvnot 8 2
9: Node.bvneg 8 3
10: Node.bvand 8 8 9
11: Node.bvLit 8 0
12: Node.bvxor 8 3 11
13: Node.bvor 8 2 12
14: Node.bvLit 8 2
15: Node.bvmul 8 3 14
16: Node.bvsub 8 2 15
17: Node.bvLit 8 3
18: Node.bvurem 8 16 17
19: Node.bvadd 8 13 18
20: Node.eq (Srt.bv 8) 10 19
21: Node.bvult 8 2 3
22: Node.bvule 8 2 3
23: Node.bvslt 8 2 3
24: Node.not 23
25: Node.bvsle 8 2 3
26: Node.and 24 25
27: Node.and 22 26
28: Node.and 21 27
29: Node.eq (Srt.bv 8) 2 2
30: Node.not 29
-/
#guard_msgs in
example (x y : BitVec 8)
    (_h₁ : x ≤ y ∧ x > 0)
    (_h₂ : ~~~x &&& -y = (x ||| (y ^^^ BitVec.zero 8)) + (x - y * 2#8) % 3#8)
    (_h₃ : x.ult y = true ∧ x.ule y = true ∧ x.slt y = false ∧ x.sle y = true) :
    x = x := by
  sundance_reify; rename_i hn; exact hn rfl

-- Coexisting `x ≤ y`, `x.ule y = true`, `true = x.ule y`, `x.ule y = false`, `false = x.ule y`,
-- and `¬(x.ule y = true)` share the inner `(x.ule y = true)` node `5` while keeping distinct
-- outer propositions so the kernel checks every node proof.
/--
info: sorts=0 funs=0 roots=[4, 5, 6, 7, 8, 9, 11]
0: Node.tt
1: Node.ff
2: Node.atom (Srt.bv 8)
3: Node.atom (Srt.bv 8)
4: Node.bvule 8 2 3
5: Node.bvule 8 2 3
6: Node.bvule 8 2 3
7: Node.not 5
8: Node.not 5
9: Node.not 5
10: Node.eq (Srt.bv 8) 2 2
11: Node.not 10
-/
#guard_msgs in
example (x y : BitVec 8)
    (_h₁ : x ≤ y) (_h₂ : x.ule y = true) (_h₃ : true = x.ule y)
    (_h₄ : x.ule y = false) (_h₅ : false = x.ule y) (_h₆ : ¬(x.ule y = true)) :
    x = x := by
  sundance_reify; rename_i hn; exact hn rfl

-- Direct `BitVec.*` operators (`not/neg/and/or/xor/add/sub/mul/umod/shiftLeft/ushiftRight`).
/--
info: sorts=0 funs=0 roots=[17, 19]
0: Node.tt
1: Node.ff
2: Node.atom (Srt.bv 8)
3: Node.bvnot 8 2
4: Node.atom (Srt.bv 8)
5: Node.bvneg 8 4
6: Node.bvand 8 3 5
7: Node.bvxor 8 2 4
8: Node.bvor 8 6 7
9: Node.bvmul 8 2 4
10: Node.bvsub 8 4 9
11: Node.bvurem 8 10 4
12: Node.bvadd 8 2 11
13: Node.bvLit 8 1
14: Node.bvshl 8 12 13
15: Node.bvLit 8 2
16: Node.bvlshr 8 14 15
17: Node.eq (Srt.bv 8) 8 16
18: Node.eq (Srt.bv 8) 2 2
19: Node.not 18
-/
#guard_msgs in
example (x y : BitVec 8)
    (_h : BitVec.or (BitVec.and (BitVec.not x) (BitVec.neg y)) (BitVec.xor x y) =
      BitVec.ushiftRight (BitVec.shiftLeft
        (BitVec.add x (BitVec.umod (BitVec.sub y (BitVec.mul x y)) y)) 1) 2) :
    x = x := by
  sundance_reify; rename_i hn; exact hn rfl

-- `smtUDiv/smtSDiv/srem/smod`, `++` & `BitVec.append`, shifts (`<<<`, `>>>`, `sshiftRight'`,
-- constant `Nat`, `.toNat`), `HDiv.hDiv` UF fallback (`Node.app 0`, NOT `Node.bvudiv`), and
-- `BitVec 0` uninterpreted-sort fallback (`Srt.usort 0`, `sorts=1`).
/--
info: sorts=1 funs=1 roots=[10, 18, 24, 26]
0: Node.tt
1: Node.ff
2: Node.atom (Srt.bv 8)
3: Node.atom (Srt.bv 8)
4: Node.bvudiv 8 2 3
5: Node.bvsdiv 8 2 3
6: Node.bvconcat 8 8 4 5
7: Node.bvsrem 8 2 3
8: Node.bvsmod 8 2 3
9: Node.bvconcat 8 8 7 8
10: Node.eq (Srt.bv 16) 6 9
11: Node.bvshl 8 2 3
12: Node.bvLit 8 1
13: Node.bvlshr 8 11 12
14: Node.bvashr 8 2 3
15: Node.bvLit 8 2
16: Node.bvshl 8 14 15
17: Node.bvashr 8 16 3
18: Node.eq (Srt.bv 8) 13 17
19: Node.bvLit 8 0
20: Node.app 0 [2, 19]
21: Node.eq (Srt.bv 8) 20 2
22: Node.atom (Srt.usort 0)
23: Node.eq (Srt.usort 0) 22 22
24: Node.and 21 23
25: Node.eq (Srt.bv 8) 2 2
26: Node.not 25
-/
#guard_msgs in
example (x y : BitVec 8) (z : BitVec 0)
    (_h₁ : (x.smtUDiv y ++ x.smtSDiv y) = BitVec.append (x.srem y) (x.smod y))
    (_h₂ : (x <<< y) >>> (1 : Nat) = (x.sshiftRight' y <<< (2 : Nat)).sshiftRight y.toNat)
    (_h₃ : x / 0#8 = x ∧ z = z) :
    x = x := by
  sundance_reify; rename_i hn; exact hn rfl

/-! ## Sharing

`h_i : f^[i] x = f^[i+1] x` for `i < 200`: every `f^[i] x` is one node, so the DAG has
`2 + 1 + 200 + 200` nodes (`tt`, `ff`, `x`, the applications, the equations) although the
hypotheses written as trees have `Θ(200²)` subterms; the kernel checks the `Goal.Holds` proof. -/

open Meta in
/-- info: nodes=403 roots=200 funs=1 sorts=1 -/
#guard_msgs in
run_meta do
  withLocalDeclD `α (mkSort 1) fun α => withLocalDeclD `x α fun x =>
  withLocalDeclD `f (.forallE `a α α .default) fun f => do
    let ts := (List.range 200).foldl (fun ts _ => ts.push (mkApp f ts.back!)) #[x]
    let hyps ← (List.range 200).toArray.mapM fun i => mkEq ts[i]! ts[i + 1]!
    let decls := (List.range 200).toArray.map fun i => (.mkSimple s!"h{i}", hyps[i]!)
    withLocalDeclsDND decls fun hs => do
      let r ← reifyHyps (← mkFreshExprMVar (mkConst ``False)).mvarId!
      let xs := #[α, x, f] ++ hs
      addDecl (.thmDecl { name := `sharing_chain_holds, levelParams := []
                          type := ← mkForallFVars xs (mkApp2 (mkConst ``Goal.Holds) r.goal r.ctx)
                          value := ← mkLambdaFVars xs r.pf })
      logInfo m!"nodes={r.nodes.size} roots={r.roots.length} funs={r.numFuns} sorts={r.numSorts}"

/-! ## Quantifiers (each `Eq.refl` node proof is checked by the kernel) -/

-- Int arithmetic under a binder: `-`, unary `-`, `lit * t` with positive and negative literals, `+`, `<`.
/--
info: sorts=0 funs=1 roots=[2, 3]
0: Node.tt
1: Node.ff
2: Node.qall
  true
  true
  [Srt.int, Srt.int]
  (QTerm.lt
     (QTerm.app
        0
        (QArgs.cons
           (QTerm.sub
              (QTerm.bvar 0)
              (QTerm.neg (QTerm.bvar 1)))
           QArgs.nil))
     (QTerm.add
        (QTerm.mulLit 3 (QTerm.bvar 0))
        (QTerm.mulLit (-2) (QTerm.bvar 1))))
3: Node.not 2
-/
#guard_msgs in
example (f : Int → Int) (h : ∀ x y : Int, f (x - -y) < 3 * x + -2 * y)
    (hn : ¬ ∀ x y : Int, f (x - -y) < 3 * x + -2 * y) : False := by
  sundance_reify; exact hn h

-- `=` on `BitVec 8`, on a usort and on `Prop`, and `↔`, under binders.
/--
info: sorts=1 funs=3 roots=[4, 5]
0: Node.tt
1: Node.ff
2: Node.atom (Srt.bv 8)
3: Node.atom (Srt.usort 0)
4: Node.qall
  true
  true
  [Srt.bv 8, Srt.usort 0]
  (QTerm.and
     (QTerm.eq
        (Srt.bv 8)
        (QTerm.app
           0
           (QArgs.cons
              (QTerm.bvar 0)
              QArgs.nil))
        (QTerm.bvar 0))
     (QTerm.and
        (QTerm.eq
           (Srt.usort 0)
           (QTerm.app
              1
              (QArgs.cons
                 (QTerm.bvar 1)
                 QArgs.nil))
           (QTerm.bvar 1))
        (QTerm.and
           (QTerm.eq
              (Srt.bool)
              (QTerm.app
                 2
                 (QArgs.cons
                    (QTerm.bvar 1)
                    QArgs.nil))
              (QTerm.app
                 2
                 (QArgs.cons
                    (QTerm.app
                       1
                       (QArgs.cons
                          (QTerm.bvar 1)
                          QArgs.nil))
                    QArgs.nil)))
           (QTerm.iff
              (QTerm.app
                 2
                 (QArgs.cons
                    (QTerm.bvar 1)
                    QArgs.nil))
              (QTerm.app
                 2
                 (QArgs.cons
                    (QTerm.bvar 1)
                    QArgs.nil))))))
5: Node.not 4
-/
#guard_msgs in
example (α : Type) [Inhabited α] (g : α → α) (f : BitVec 8 → BitVec 8) (P : α → Prop)
    (h : ∀ (b : BitVec 8) (a : α), f b = b ∧ g a = a ∧ (P a = P (g a)) ∧ (P a ↔ P a))
    (hn : ¬ ∀ (b : BitVec 8) (a : α), f b = b ∧ g a = a ∧ (P a = P (g a)) ∧ (P a ↔ P a)) :
    False := by
  sundance_reify; exact hn h

-- `Bool`, `Nat` and `Nonempty`-only binders (uninterpreted sorts with a witness atom each).
/--
info: sorts=3 funs=1 roots=[2, 6, 7]
0: Node.tt
1: Node.ff
2: Node.atom (Srt.bool)
3: Node.atom (Srt.usort 0)
4: Node.atom (Srt.usort 1)
5: Node.atom (Srt.usort 2)
6: Node.qall
  true
  true
  [Srt.usort 0,
   Srt.usort 1,
   Srt.usort 2]
  (QTerm.app
     0
     (QArgs.cons
        (QTerm.bvar 0)
        (QArgs.cons
           (QTerm.bvar 1)
           (QArgs.cons
              (QTerm.bvar 2)
              QArgs.nil))))
7: Node.not 6
-/
#guard_msgs in
example (β : Type) [Nonempty β] (P : Bool → Nat → β → Prop) (h : ∀ b n x, P b n x)
    (hn : ¬ ∀ b n x, P b n x) : False := by
  sundance_reify; exact hn h

-- An eta-reduced `∃` and a nested `∀ ∃` with a closed `∀` inside (a ground node).
/--
info: sorts=0 funs=2 roots=[2, 4, 5]
0: Node.tt
1: Node.ff
2: Node.qex
  true
  false
  [Srt.int]
  (QTerm.app
     0
     (QArgs.cons
        (QTerm.bvar 0)
        QArgs.nil))
3: Node.qall
  true
  true
  [Srt.int]
  (QTerm.app
     0
     (QArgs.cons
        (QTerm.bvar 0)
        QArgs.nil))
4: Node.qall
  true
  true
  [Srt.int]
  (QTerm.qex
     [Srt.int]
     (QTerm.and
        (QTerm.app
           1
           (QArgs.cons
              (QTerm.bvar 0)
              (QArgs.cons
                 (QTerm.bvar 1)
                 QArgs.nil)))
        (QTerm.gnd 3)))
5: Node.not 4
-/
#guard_msgs in
example (Q : Int → Prop) (R : Int → Int → Prop) (h : Exists Q)
    (h2 : ∀ x, ∃ y, R x y ∧ ∀ z : Int, Q z) (hn : ¬ ∀ x, ∃ y, R x y ∧ ∀ z : Int, Q z) :
    False := by
  sundance_reify; exact hn h2

-- `t * lit` under a binder is outside the fragment: the quantifier is an atom.
/--
info: sorts=0 funs=1 roots=[2, 3]
0: Node.tt
1: Node.ff
2: Node.atom (Srt.bool)
3: Node.not 2
-/
#guard_msgs in
example (f : Int → Int) (h : ∀ x, f x = x * 2) (hn : ¬ ∀ x, f x = x * 2) : False := by
  sundance_reify; exact hn h
