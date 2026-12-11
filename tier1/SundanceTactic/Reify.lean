/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Tactic.Form
public import LeanQbe.T.Examples.Sundance.Tactic.EncodeSound
public import LeanQbe.T.Examples.Sundance.Tactic.Datatype
public import SundanceTactic.IteLemmas
public meta import Lean
public meta import LeanQbe.T.Examples.Sundance.Tactic.Form
public meta import LeanQbe.T.Examples.Sundance.Tactic.Encode
public meta import SundanceTactic.Derive

/-!
# Reification front end of `by sundance` (`SundanceTactic/Reify.lean`)

* `negateGoal`: introduces the goal's binders and turns the goal into `False` (`by_contra`).
* `reifyHyps`: reifies every propositional hypothesis into one DAG `Goal` `g`, together with a
  `Ctx` expression `c` whose node values are the original (shared) subterms, and a proof of
  `g.Holds c`: one local proof per node (`rfl`, `trivial` for atoms, `Int.mul_comm a k` for
  `a * k`, `propext eq_iff_iff` for `=` on `Prop`) and the hypotheses themselves for the roots.

Reification runs in `SymM`: every hypothesis type is maximally shared first (`Sym.shareCommon`,
which also unfolds reducible constants, so `≥ > ≠` arrive as `≤ <` and `= → False`), and
subterms, function heads and uninterpreted sorts are keyed by pointer, so each shared subterm is
reified once. A `(Node × Expr)` table additionally deduplicates synthetic nodes with identical
values while keeping distinct syntactic forms at their own context values.

The fragment: `True False ¬ ∧ ∨ ↔`, non-dependent `→` between propositions, `=` (on `Prop` as
`↔`, on `Int`, on `BitVec w` for `0 < w < maxBvWidth`, or on any `α : Type` as an uninterpreted
sort), on `Int`: literals, `+ - neg`, `*` with a literal on either side, `≤ <`, and on `BitVec w`
(`0 < w < maxBvWidth`; `BitVec 0` becomes an uninterpreted sort): literals, `~~~ - &&& ||| ^^^`,
`+ - * %`, `BitVec.smtUDiv/smtSDiv/srem/smod` (`/` falls back to a function symbol because
`x / 0#w = 0#w` differs from `BitVec.smtUDiv`), `++`, shifts (`<<<`, `>>>`, `BitVec.sshiftRight'`,
and constant-`Nat` shifts `< 2^w`), `≤ <`, and `BitVec.ult/ule/slt/sle … = true/false` (on either
side of `=`). A maximal
application of a constant or local function to explicit, non-dependent arguments of fragment sorts
becomes a function symbol; any other subterm of a fragment sort becomes an atom. Every
uninterpreted sort is inhabited by the first term of that sort met during reification.

`if c then a else b`, non-dependent `dite`, `cond`/`bif` (condition `p` for `bif decide p`), and
`max`/`min` on `Int` and `BitVec w` (`IteView`) are reified at every fragment sort. At `.dt`
sorts they are treated as at uninterpreted sorts. At `Prop` and `BitVec` sorts, which the solver
handles natively, they become `Node.ite`. At `Int` and uninterpreted sorts, where the solver
gives up on `ite`, the term becomes an atom `v` with two extra roots `c → v = a` and
`¬c → v = b` (at `Int` stated as `v ≤ a ∧ a ≤ v`: `Int` equalities make `Goal.lowerUflia` add a
trichotomy clause each). All proofs use `ite_eq_left`/`ite_eq_right` (or the `IteLemmas`), so any
`Decidable` instance is accepted.
-/

set_option autoImplicit false

namespace SundanceTactic

open LeanQbe.T.Examples.Sundance.Tactic

/-! The proof of `Goal.Holds` is assembled from these introduction rules, over a node list built
as a balanced tree of `List.append`s. Matching `⟨h, hs⟩` against `NodesHold c funs k (n :: ns)`
node by node makes the kernel unfold the structural recursion at every node (quadratic:
0.7 s / 3.6 s / 18 s for 200 / 400 / 800 nodes); a `cons` rule avoids the unfolding but each
step's type still mentions its suffix list (n^1.6: 3200 nodes 0.35 s); the balanced `append`
rule keeps the proof term `O(n log n)` (3200 nodes 0.18 s, 12800 nodes 0.9 s). -/

public theorem nodesHold_one {c : Ctx} {funs : List FnSig} {k : Nat} {n : Node}
    (h : n.Holds c funs k) : NodesHold c funs k [n] :=
  ⟨h, trivial⟩

public theorem nodesHold_append {c : Ctx} {funs : List FnSig} {xs ys : List Node} {k m : Nat}
    (hm : k + xs.length = m) (hx : NodesHold c funs k xs) (hy : NodesHold c funs m ys) :
    NodesHold c funs k (xs ++ ys) := by
  subst hm
  induction xs generalizing k with
  | nil => simpa using hy
  | cons x xs ih => exact ⟨hx.1, ih hx.2 (by simpa [Nat.add_assoc, Nat.add_comm 1] using hy)⟩

public theorem rootsHold_nil {c : Ctx} : RootsHold c [] := trivial

public theorem rootsHold_cons {c : Ctx} {r : Nat} {rs : List Nat} (h : c.get r .bool)
    (hs : RootsHold c rs) : RootsHold c (r :: rs) :=
  ⟨h, hs⟩

public theorem goal_holds {g : Goal} {c : Ctx} (hn : NodesHold c g.funs 0 g.nodes)
    (hr : RootsHold c g.roots) : g.Holds c :=
  ⟨hn, hr⟩

/-- Classical `Prop → Int` indicator (`1` if `p` holds, `0` otherwise), used to lower
`Prop`-valued uninterpreted predicates into `Int`-valued function symbols when mixed with `Int`. -/
public noncomputable def propInd (p : Prop) : Int :=
  @ite _ p (Classical.propDecidable p) 1 0

public theorem propInd_eq_one_iff (p : Prop) : p = (propInd p = 1) := by
  apply propext; unfold propInd; split <;> simp [*]

public theorem bvLe_eq_ule {w : Nat} (a b : BitVec w) : (a ≤ b) = (a.ule b = true) :=
  propext BitVec.ule_iff_le.symm

public theorem bvLt_eq_ult {w : Nat} (a b : BitVec w) : (a < b) = (a.ult b = true) :=
  propext BitVec.ult_iff_lt.symm

public theorem bool_eq_false (b : Bool) : (b = false) = ¬ (b = true) := by
  cases b <;> simp

public theorem true_eq_bool (b : Bool) : (true = b) = (b = true) := by
  cases b <;> simp

public theorem false_eq_bool (b : Bool) : (false = b) = ¬ (b = true) := by
  cases b <;> simp

public meta section

open Lean Meta LeanQbe.T.Examples.Sundance.Tactic

/-- Reification state. Node `k` has operation `nodes[k]` (expression `nodeEs[k]`), sort
`srts[k]`, value `vals[k]` and proof `pfs[k]` of `Node.Holds c funs k nodes[k]`. -/
structure State where
  nodes : Array Node := #[]
  nodeEs : Array Expr := #[]
  srts : Array Srt := #[]
  vals : Array Expr := #[]
  pfs : Array Expr := #[]
  /-- Reified subterms. -/
  cache : Std.HashMap Sym.ExprPtr Nat := {}
  /-- Non-atom `(node, value)` pairs, for structural deduplication at identical context values. -/
  nodeOf : Std.HashMap (Node × Expr) Nat := {}
  /-- Uninterpreted sorts: `(type, inhabitant)`. -/
  sorts : Array (Expr × Expr) := #[]
  sortOf : Std.HashMap Sym.ExprPtr (Option Srt) := {}
  /-- Function symbols: `(value, signature)`. -/
  funs : Array (Expr × FnSig) := #[]
  funOf : Std.HashMap (Sym.ExprPtr × FnSig) Nat := {}
  /-- Canonical instance of each instance type. -/
  canonInst : Std.HashMap Sym.ExprPtr (Option Expr) := {}
  /-- Lower `Prop`-valued UF applications (`reifyApp .bool`) via `propInd`. -/
  usePropInd : Bool := false
  /-- Whether any `.int` sort was seen during this pass. -/
  hasInt : Bool := false
  /-- Whether any `.bool`-returning `Node.app` was emitted during this pass. -/
  hasBoolApp : Bool := false
  /-- Declared `BitVec` widths (`0 < w < maxBvWidth`), deduplicated in encounter order. -/
  bvWidths : Array Nat := #[]
  /-- Datatypes (types with a `SmtDatatype` instance): slot, constructors, and
  `SmtDatatype.laws` of the slot's type. -/
  dts : Array (Nat × Array CtorSpec × Expr) := #[]
  /-- Selector of field `i` of constructor `C` of slot `j`, keyed by `(j, C, i)`. -/
  selOf : Std.HashMap (Nat × Name × Nat) Nat := {}
  /-- Types reified as uninterpreted sorts for lack of a `SmtDatatype` instance, whose
  inductive type supports `deriving SmtDatatype`. -/
  noDtInsts : Array Expr := #[]
  /-- Types reified as uninterpreted sorts whose `SizeOf` instance is not the derived one. -/
  customSizeOf : Array Expr := #[]
  /-- Types reified as uninterpreted sorts whose `SmtDatatype` instance could not be read. -/
  badDtInsts : Array Expr := #[]
  /-- Reify types with a `SmtDatatype` instance as datatypes (else as uninterpreted sorts). -/
  useDts : Bool := true
  /-- Roots added by the reifier (`(node, proof)`), asserted after the hypotheses. -/
  extraRoots : Array (Nat × Expr) := #[]
  /-- Quantified propositions outside the quantifier fragment, reified as atoms. -/
  qAtoms : Array Expr := #[]
  /-- A binder or body term under a quantifier was rejected because its sort is a datatype. -/
  qDtAtom : Bool := false

abbrev ReifyM := StateRefT State Sym.SymM

def srtE : Srt → Expr
  | .bool => mkConst ``Srt.bool
  | .int => mkConst ``Srt.int
  | .usort j => mkApp (mkConst ``Srt.usort) (mkNatLit j)
  | .bv w => mkApp (mkConst ``Srt.bv) (mkNatLit w)
  | .dt j => mkApp (mkConst ``Srt.dt) (mkNatLit j)

/-- List literal at universe `u`. -/
def listE (u : Level) (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (mkApp3 (mkConst ``List.cons [u]) ty) (mkApp (mkConst ``List.nil [u]) ty)

def natsE (ns : List Nat) : Expr := listE Level.zero (mkConst ``Nat) (ns.map mkNatLit)

def sigE (sig : FnSig) : Expr :=
  mkApp2 (mkConst ``FnSig.mk) (listE Level.zero (mkConst ``Srt) (sig.args.map srtE)) (srtE sig.ret)

/-- `@Eq.refl T v`, at universe 1 (`T` is `Prop`, `Int` or a type of an uninterpreted sort). -/
def refl1 (T v : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) T v

/-- Carrier type of a sort (the type of the node values of that sort). -/
def carrierE (s : Srt) : ReifyM Expr := do
  match s with
  | .bool => return mkSort Level.zero
  | .int => return Int.mkType
  | .usort j => return (← get).sorts[j]!.1
  | .bv w => return mkApp (mkConst ``BitVec) (mkNatLit w)
  | .dt j => return (← get).sorts[j]!.1

/-- Record `w` in `st.bvWidths` when sort `.bv w` is actually emitted into the goal. -/
def State.pushBvSrt (st : State) : Srt → State
  | .bv w => if st.bvWidths.contains w then st else { st with bvWidths := st.bvWidths.push w }
  | _ => st

/-- Add node `n` (expression `nE`, sort `s`, value `v`, local proof `pf`), unless an equal
non-atom node with value `v` already exists. -/
def mkNode (n : Node) (nE : Expr) (s : Srt) (v pf : Expr) : ReifyM Nat := do
  let isAtom := n matches .atom _
  if !isAtom then
    if let some k := (← get).nodeOf[(n, v)]? then return k
  modifyGet fun st =>
    let k := st.nodes.size
    let st := st.pushBvSrt s
    (k, { st with nodes := st.nodes.push n, nodeEs := st.nodeEs.push nE, srts := st.srts.push s
                  vals := st.vals.push v, pfs := st.pfs.push pf
                  nodeOf := if isAtom then st.nodeOf else st.nodeOf.insert (n, v) k
                  hasInt := st.hasInt || s == .int })

def atom (s : Srt) (e : Expr) : ReifyM Nat :=
  mkNode (.atom s) (mkApp (mkConst ``Node.atom) (srtE s)) s e (mkConst ``True.intro)

/-- `inst` is (up to instance defeq) the instance that type class resolution picks. -/
def instOk (inst : Expr) : ReifyM Bool := do
  let ty ← Sym.inferType inst
  let canon ← match (← get).canonInst[(⟨ty⟩ : Sym.ExprPtr)]? with
    | some c => pure c
    | none =>
      let c ← (← synthInstance? ty).mapM fun i => (Sym.shareCommon i : Sym.SymM Expr)
      modify fun st => { st with canonInst := st.canonInst.insert ⟨ty⟩ c }
      pure c
  let some canon := canon | return false
  Sym.isDefEqI inst canon

def isInt (e : Expr) : Bool := e.isConstOf ``Int

/-- Value of an integer literal `n`, `Int.ofNat n` or `-l` (with `n` a raw numeral). -/
partial def intLit? (e : Expr) : ReifyM (Option Int) := do
  match_expr e with
  | OfNat.ofNat α n inst =>
    let some n := n.rawNatLit? | return none
    return if isInt α && (← instOk inst) then some n else none
  | Int.ofNat n => return n.rawNatLit?.map Int.ofNat
  | Neg.neg α inst a =>
    unless isInt α && (← instOk inst) do return none
    return (← intLit? a).map (- ·)
  | _ => return none

/-- Value of a closed `Nat` numeral or definitional constant `Nat` expression. -/
def natVal? (e : Expr) : ReifyM (Option Nat) := do
  if let some n := e.rawNatLit? then return some n
  match_expr e with
  | Nat.zero => return some 0
  | OfNat.ofNat α n inst =>
    if α.isConstOf ``Nat then
      if let some v := n.rawNatLit? then
        if ← instOk inst then return some v
  | _ => pure ()
  if e.hasLooseBVars || e.hasMVar then return none
  let e' ← whnfD e
  if let some n := e'.rawNatLit? then return some n
  if e'.isConstOf ``Nat.zero then return some 0
  return none

/-- Parse width `wE` when `0 < w < maxBvWidth` (without pre-registering `st.bvWidths`). -/
def bvWidthLit? (wE : Expr) : ReifyM (Option Nat) := do
  let some w ← natVal? wE | return none
  return if 0 < w && w < LeanQbe.T.Examples.Cpc.Wire.maxBvWidth then some w else none

/-- Width `w` of `BitVec wE` (`0 < w < maxBvWidth`, without pre-registering `st.bvWidths`). -/
def bvWidth? (ty : Expr) : ReifyM (Option Nat) := do
  match_expr ty with
  | BitVec wE => bvWidthLit? wE
  | _ => return none

/-- Index of function symbol `(key, sig)` with context value `val`, registering it if new. -/
def funIdx (key val : Expr) (sig : FnSig) : ReifyM Nat := do
  if let some f := (← get).funOf[((⟨key⟩ : Sym.ExprPtr), sig)]? then return f
  modifyGet fun st =>
    let st := sig.args.foldl State.pushBvSrt (st.pushBvSrt sig.ret)
    (st.funs.size,
      { st with funs := st.funs.push (val, sig)
                funOf := st.funOf.insert (⟨key⟩, sig) st.funs.size
                hasInt := st.hasInt || sig.hasInt })

/-- The elements of a list literal (up to `whnfD`). -/
partial def listElems (e : Expr) : MetaM (Array Expr) := do
  let e ← whnfD e
  match_expr e with
  | List.cons _ h t => return #[h] ++ (← listElems t)
  | List.nil _ => return #[]
  | _ => throwError "sundance: expected a list literal, got{indentExpr e}"

mutual

/-- Sort of the (shared) type `ty`, registering a new sort inhabited by `ex`: a datatype if `ty`
has a `SmtDatatype` instance, an uninterpreted sort otherwise. -/
partial def sortOf? (ty ex : Expr) : ReifyM (Option Srt) := do
  if let some r := (← get).sortOf[(⟨ty⟩ : Sym.ExprPtr)]? then return r
  let r ← do
    if ty.isProp then pure (some .bool)
    else if isInt ty then pure (some .int)
    else if let some w ← bvWidth? ty then pure (some (.bv w))
    else if ty.hasLooseBVars || ty.hasMVar then pure none
    else match ← whnfD (← Sym.inferType ty) with
      | .sort u =>
        if (← instantiateLevelMVars u).normalize == Level.one then
          if let some s ← (if (← get).useDts then dtSort? ty ex else pure none) then
            pure (some s)
          else
            if let .const n _ := ty.getAppFn then
              if (← get).useDts && n != ``Nat && n != ``Bool && !(← getEnv).isConstructor n &&
                  (← isInductive n) && !(← get).noDtInsts.contains ty &&
                  !(← get).customSizeOf.contains ty && !(← get).badDtInsts.contains ty then
                let sz? ← synthInstance? (mkApp (mkConst ``SizeOf [Level.one]) ty)
                if sz?.any (·.getAppFn.constName? != some (n ++ `_sizeOf_inst)) then
                  modify fun st => { st with customSizeOf := st.customSizeOf.push ty }
                else
                  let ok ← try discard (SundanceTactic.smtDatatypeInfo n); pure true
                    catch _ => pure false
                  if ok then modify fun st => { st with noDtInsts := st.noDtInsts.push ty }
            modifyGet fun st =>
              (some (.usort st.sorts.size), { st with sorts := st.sorts.push (ty, ex) })
        else pure none
      | _ => pure none
  modify fun st => { st with sortOf := st.sortOf.insert ⟨ty⟩ r }
  return r

/-- Register `ty` (inhabited by `ex`) as a datatype slot if it has a `SmtDatatype` instance: its
constructors and selectors become function symbols (the instance's `con` and `sels`). -/
partial def dtSort? (ty ex : Expr) : ReifyM (Option Srt) := do
  let some sz ← synthInstance? (mkApp (mkConst ``SizeOf [Level.one]) ty) | return none
  let some inst ← synthInstance? (mkApp2 (mkConst ``SmtDatatype) ty sz) | return none
  let st0 ← get
  try
    let j ← modifyGet fun st => (st.sorts.size, { st with sorts := st.sorts.push (ty, ex) })
    modify fun st => { st with sortOf := st.sortOf.insert ⟨ty⟩ (some (.dt j)) }
    let mut ctors := #[]
    for c in ← listElems (mkApp3 (mkConst ``SmtDatatype.ctors) ty sz inst) do
      let_expr CtorV.mk _ fields con sels := (← whnfD c)
        | throwError "sundance: cannot read the `SmtDatatype` constructors of{indentExpr ty}"
      let con ← Sym.shareCommon con
      let mut args := #[]
      let mut selEs := #[]
      let mut sels := sels
      for fld in ← listElems fields do
        let_expr Sigma.mk _ _ τ _ := (← whnfD fld)
          | throwError "sundance: cannot read the `SmtDatatype` constructors of{indentExpr ty}"
        let_expr Prod.mk _ _ sel rest := (← whnfD sels)
          | throwError "sundance: cannot read the `SmtDatatype` constructors of{indentExpr ty}"
        sels := rest
        let τ ← Sym.shareCommon τ
        let sel ← Sym.shareCommon sel
        let some srt ← sortOf? τ (mkApp sel ex)
          | throwError
              "sundance: unsupported field type{indentExpr τ}\nof the datatype{indentExpr ty}"
        args := args.push srt
        selEs := selEs.push sel
      let fn ← funIdx con con ⟨args.toList, .dt j⟩
      let selFns ← (selEs.zip args).mapM fun (sel, srt) => funIdx sel sel ⟨[.dt j], srt⟩
      if let some cn := con.getAppFn.constName? then
        for h : i in [:selFns.size] do
          modify fun st => { st with selOf := st.selOf.insert (j, cn, i) selFns[i] }
      ctors := ctors.push ({ fn, args := args.toList, sels := selFns.toList } : CtorSpec)
    let laws := mkApp3 (mkConst ``SmtDatatype.laws) ty sz inst
    modify fun st => { st with dts := st.dts.push (j, ctors, laws) }
    return some (.dt j)
  catch e =>
    if e.isInterrupt || e.isRuntime then throw e
    -- unreadable instance or unsupported field type: an uninterpreted sort, as without instance
    set { st0 with badDtInsts := st0.badDtInsts.push ty }
    return none

end

/-- The first `k` binders of `t`, if they are explicit and non-dependent (shared domains). -/
def arrows? (t : Expr) : Nat → ReifyM (Option (List Expr × Expr))
  | 0 => return some ([], t)
  | k + 1 => do
    let t ← if t.isForall then pure t else Sym.share (← whnf t)
    let .forallE _ d b bi := t | return none
    if b.hasLooseBVars || !bi.isExplicit then return none
    let some (ds, r) ← arrows? b k | return none
    return some (d :: ds, r)

/-- An `if-then-else`-like term `e`: condition `c`, branches `a` and `b`, and the proofs
`pos h : e = a` (for `h : c`) and `neg h : e = b` (for `h : ¬c`). -/
structure IteView where
  c : Expr
  a : Expr
  b : Expr
  pos : Expr → Expr
  neg : Expr → Expr

/-- `e` of sort `s` as an `IteView`: `ite`, `dite` with branches that ignore the hypothesis,
`cond`, and `max`/`min` on `Int` and `BitVec w`. -/
def iteView? (s : Srt) (e : Expr) : ReifyM (Option IteView) := do
  let us := if e.getAppFn.isConst then e.getAppFn.constLevels! else []
  let le (α a b : Expr) : ReifyM Expr := do
    let leInst ← synthInstance (mkApp (mkConst ``LE [Level.zero]) α)
    Sym.share (mkApp4 (mkConst ``LE.le [Level.zero]) α leInst a b)
  match_expr e with
  | ite α c inst a b =>
    return some { c, a, b
                  pos := fun h => mkAppN (mkConst ``ite_eq_left us) #[c, inst, h, α, a, b]
                  neg := fun h => mkAppN (mkConst ``ite_eq_right us) #[c, inst, h, α, a, b] }
  | dite α c inst t f =>
    let (.lam _ _ a _, .lam _ _ b _) := (t, f) | return none
    if a.hasLooseBVars || b.hasLooseBVars then return none
    return some { c, a, b
                  pos := fun h => mkAppN (mkConst ``dite_eq_left us) #[c, inst, h, α, t, f]
                  neg := fun h => mkAppN (mkConst ``dite_eq_right us) #[c, inst, h, α, t, f] }
  | cond α bE x y =>
    if let some (p, inst) := (match_expr bE with
        | Decidable.decide p inst => some (p, inst)
        | _ => none) then
      return some { c := p, a := x, b := y
                    pos := fun h => mkAppN (mkConst ``cond_decide_pos us) #[α, p, inst, x, y, h]
                    neg := fun h => mkAppN (mkConst ``cond_decide_neg us) #[α, p, inst, x, y, h] }
    let c ← Sym.share (mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) bE (mkConst ``Bool.true))
    return some { c, a := x, b := y
                  pos := fun h => mkAppN (mkConst ``cond_pos_of us) #[α, bE, x, y, h]
                  neg := fun h => mkAppN (mkConst ``cond_neg_of us) #[α, bE, x, y, h] }
  | Max.max α inst a b =>
    unless ← instOk inst do return none
    if s == .int && isInt α then
      return some { c := ← le α a b, a := b, b := a
                    pos := fun h => mkApp3 (mkConst ``int_max_pos) a b h
                    neg := fun h => mkApp3 (mkConst ``int_max_neg) a b h }
    if let .bv w := s then
      if (← bvWidth? α) == some w then
        return some { c := ← le α a b, a := b, b := a
                      pos := fun h => mkApp4 (mkConst ``bv_max_pos) (mkNatLit w) a b h
                      neg := fun h => mkApp4 (mkConst ``bv_max_neg) (mkNatLit w) a b h }
    return none
  | Min.min α inst a b =>
    unless ← instOk inst do return none
    if s == .int && isInt α then
      return some { c := ← le α a b, a, b
                    pos := fun h => mkApp3 (mkConst ``int_min_pos) a b h
                    neg := fun h => mkApp3 (mkConst ``int_min_neg) a b h }
    if let .bv w := s then
      if (← bvWidth? α) == some w then
        return some { c := ← le α a b, a, b
                      pos := fun h => mkApp4 (mkConst ``bv_min_pos) (mkNatLit w) a b h
                      neg := fun h => mkApp4 (mkConst ``bv_min_neg) (mkNatLit w) a b h }
    return none
  | _ => return none

/-- Whether `e` mentions one of the bound variables `bvs` (local fvars). -/
def hasBound (bvs : Array (Expr × Srt)) (e : Expr) : Bool :=
  !bvs.isEmpty && e.hasAnyFVar fun fv => bvs.any fun (x, _) => x.fvarId! == fv

/-- Sort of a bound variable of type `d` (closed in the bound variables): `Int`, `BitVec w`, or
an uninterpreted sort, registered with an `Inhabited`/`Nonempty` witness when new (Lean `Bool`
and `Nat` are uninterpreted sorts here). `none` for `Prop` (never the sort `.bool`), function
types, other universes, types without a witness, and sorts other than uninterpreted ones found in
the sort cache. -/
def binderSort? (d : Expr) : ReifyM (Option Srt) := do
  if isInt d then return some .int
  if let some w ← bvWidth? d then
    -- declare the width through an atom when no node or symbol uses it yet
    unless (← get).bvWidths.contains w do
      discard <| atom (.bv w) (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit 0))
    return some (.bv w)
  if let some r := (← get).sortOf[(⟨d⟩ : Sym.ExprPtr)]? then
    match r with
    | some (.usort j) => return some (.usort j)
    | some (.dt _) => modify ({ · with qDtAtom := true }); return none
    | _ => return none
  if d.isProp || d.hasMVar || (← whnfR d).isForall then return none
  let .sort u ← whnfD (← Sym.inferType d) | return none
  unless (← instantiateLevelMVars u).normalize == Level.one do return none
  let ex? ← do
    if let some i ← synthInstance? (mkApp (mkConst ``Inhabited [Level.one]) d) then
      pure (some (mkApp2 (mkConst ``Inhabited.default [Level.one]) d i))
    else if let some i ← synthInstance? (mkApp (mkConst ``Nonempty [Level.one]) d) then
      pure (some (mkApp2 (mkConst ``Classical.ofNonempty [Level.one]) d i))
    else pure none
  let some ex := ex? | return none
  let some srt ← sortOf? d ex | return none
  if srt matches .dt _ then modify ({ · with qDtAtom := true })
  let .usort j := srt | return none
  -- declare the new sort through an atom (its witness), as `Goal.nU` counts node sorts
  discard <| atom (.usort j) ex
  return some (.usort j)

/-- Sort of the type `d` of the term `a` under the bound variables `bvs`. -/
def qSort? (bvs : Array (Expr × Srt)) (d a : Expr) : ReifyM (Option Srt) := do
  if hasBound bvs d then return none
  if !hasBound bvs a then return ← sortOf? d a
  if d.isProp then return some .bool
  binderSort? d

/-- The next binder of a `∀` (`all`) or `∃` block at `e`: name, domain and body. -/
def qBinder? (all : Bool) (e : Expr) : ReifyM (Option (Name × Expr × (Expr → Expr))) := do
  if all then
    let .forallE n d b _ := e | return none
    if (← Meta.isProp d) then return none
    return some (n, d, b.instantiate1)
  else
    match_expr e with
    | Exists _ p =>
      match p with
      | .lam n d b _ => return some (n, d, b.instantiate1)
      | _ =>
        let .forallE n d _ _ ← whnfR (← Sym.inferType p) | return none
        return some (n, d, mkApp p)
    | _ => return none

/-- Expression of a quantifier body. -/
partial def qtermE : QTerm → Expr
  | .gnd k => mkApp (mkConst ``QTerm.gnd) (mkNatLit k)
  | .bvar i => mkApp (mkConst ``QTerm.bvar) (mkNatLit i)
  | .app f as => mkApp2 (mkConst ``QTerm.app) (mkNatLit f) (qargsE as)
  | .not a => mkApp (mkConst ``QTerm.not) (qtermE a)
  | .and a b => mkApp2 (mkConst ``QTerm.and) (qtermE a) (qtermE b)
  | .or a b => mkApp2 (mkConst ``QTerm.or) (qtermE a) (qtermE b)
  | .imp a b => mkApp2 (mkConst ``QTerm.imp) (qtermE a) (qtermE b)
  | .iff a b => mkApp2 (mkConst ``QTerm.iff) (qtermE a) (qtermE b)
  | .eq s a b => mkApp3 (mkConst ``QTerm.eq) (srtE s) (qtermE a) (qtermE b)
  | .add a b => mkApp2 (mkConst ``QTerm.add) (qtermE a) (qtermE b)
  | .sub a b => mkApp2 (mkConst ``QTerm.sub) (qtermE a) (qtermE b)
  | .neg a => mkApp (mkConst ``QTerm.neg) (qtermE a)
  | .mulLit k a => mkApp2 (mkConst ``QTerm.mulLit) (toExpr k) (qtermE a)
  | .le a b => mkApp2 (mkConst ``QTerm.le) (qtermE a) (qtermE b)
  | .lt a b => mkApp2 (mkConst ``QTerm.lt) (qtermE a) (qtermE b)
  | .qall ss b =>
    mkApp2 (mkConst ``QTerm.qall) (listE Level.zero (mkConst ``Srt) (ss.map srtE)) (qtermE b)
  | .qex ss b =>
    mkApp2 (mkConst ``QTerm.qex) (listE Level.zero (mkConst ``Srt) (ss.map srtE)) (qtermE b)
where
  qargsE : QArgs → Expr
    | .nil => mkConst ``QArgs.nil
    | .cons a as => mkApp2 (mkConst ``QArgs.cons) (qtermE a) (qargsE as)

/-- Expression of the node `qall p q ss b` (`all`) or `qex p q ss b`. -/
def qNodeE (all p q : Bool) (ss : List Srt) (b : QTerm) : Expr :=
  mkApp4 (mkConst (if all then ``Node.qall else ``Node.qex)) (toExpr p) (toExpr q)
    (listE Level.zero (mkConst ``Srt) (ss.map srtE)) (qtermE b)

mutual

/-- Reify the shared term `e` of sort `s`. -/
partial def reify (s : Srt) (e : Expr) : ReifyM Nat := do
  if let some k := (← get).cache[(⟨e⟩ : Sym.ExprPtr)]? then
    if (← get).srts[k]! == s then return k
  let k ← if let some v ← iteView? s e then reifyIte s e v else
    match s with
    | .bool => reifyP e
    | .int => reifyI e
    | .usort _ => reifyApp s e
    | .bv w => reifyBV w e
    | .dt _ => reifyApp s e
  modify fun st => { st with cache := st.cache.insert ⟨e⟩ k }
  return k

/-- Reify the `if-then-else`-like term `e` of sort `s` (see the module docstring). -/
partial def reifyIte (s : Srt) (e : Expr) (v : IteView) : ReifyM Nat := do
  let propT := mkSort Level.zero
  let imp (p q : Expr) : Expr := .forallE `h p q .default
  let nat := mkNatLit
  let notC := mkApp (mkConst ``Not) v.c
  let pfPos := Expr.lam `h v.c (v.pos (.bvar 0)) .default
  let pfNeg := Expr.lam `h notC (v.neg (.bvar 0)) .default
  let impNode (c a : Nat) (val : Expr) : ReifyM Nat :=
    mkNode (.imp c a) (mkApp2 (mkConst ``Node.imp) (nat c) (nat a)) .bool val (refl1 propT val)
  let notNode (c : Nat) : ReifyM Nat :=
    mkNode (.not c) (mkApp (mkConst ``Node.not) (nat c)) .bool notC (refl1 propT notC)
  match s with
  | .bv _ | .bool =>
    let (c, a, b) := (← reify .bool v.c, ← reify s v.a, ← reify s v.b)
    let T ← carrierE s
    let eqE (x : Expr) := mkApp3 (mkConst ``Eq [Level.one]) T e x
    let pf := mkApp4 (mkConst ``And.intro) (imp v.c (eqE v.a)) (imp notC (eqE v.b)) pfPos pfNeg
    mkNode (.ite s c a b) (mkApp4 (mkConst ``Node.ite) (srtE s) (nat c) (nat a) (nat b)) s e pf
  | .int =>
    let k ← atom s e
    let (c, a, b) := (← reify .bool v.c, ← reify s v.a, ← reify s v.b)
    let leInst ← synthInstance (mkApp (mkConst ``LE [Level.zero]) Int.mkType)
    let leE (x y : Expr) := mkApp4 (mkConst ``LE.le [Level.zero]) Int.mkType leInst x y
    let leNode (x y : Nat) (xE yE : Expr) : ReifyM Nat :=
      mkNode (.le x y) (mkApp2 (mkConst ``Node.le) (nat x) (nat y)) .bool (leE xE yE)
        (refl1 propT (leE xE yE))
    let bothNode (x : Nat) (xE : Expr) : ReifyM (Nat × Expr) := do
      let val := mkApp2 (mkConst ``And) (leE e xE) (leE xE e)
      let (l₁, l₂) := (← leNode k x e xE, ← leNode x k xE e)
      return (← mkNode (.and l₁ l₂) (mkApp2 (mkConst ``Node.and) (nat l₁) (nat l₂)) .bool val
        (refl1 propT val), val)
    let (ea, eaE) ← bothNode a v.a
    let ia ← impNode c ea (imp v.c eaE)
    let nc ← notNode c
    let (eb, ebE) ← bothNode b v.b
    let ib ← impNode nc eb (imp notC ebE)
    let lePos := Expr.lam `h v.c
      (mkApp3 (mkConst ``int_le_ge_of_eq) e v.a (v.pos (.bvar 0))) .default
    let leNeg := Expr.lam `h notC
      (mkApp3 (mkConst ``int_le_ge_of_eq) e v.b (v.neg (.bvar 0))) .default
    modify fun st => { st with extraRoots := (st.extraRoots.push (ia, lePos)).push (ib, leNeg) }
    return k
  | .usort _ | .dt _ =>
    let k ← atom s e
    let (c, a, b) := (← reify .bool v.c, ← reify s v.a, ← reify s v.b)
    let T ← carrierE s
    let eqNode (x : Nat) (xE : Expr) : ReifyM (Nat × Expr) := do
      let val := mkApp3 (mkConst ``Eq [Level.one]) T e xE
      let id ← mkNode (.eq s k x) (mkApp3 (mkConst ``Node.eq) (srtE s) (nat k) (nat x)) .bool val
        (refl1 propT val)
      return (id, val)
    let (ea, eaE) ← eqNode a v.a
    let ia ← impNode c ea (imp v.c eaE)
    let nc ← notNode c
    let (eb, ebE) ← eqNode b v.b
    let ib ← impNode nc eb (imp notC ebE)
    modify fun st => { st with extraRoots := (st.extraRoots.push (ia, pfPos)).push (ib, pfNeg) }
    return k

/-- `e` as a function symbol applied to its maximal suffix of fragment-sorted arguments, else
an atom. -/
partial def reifyApp (s : Srt) (e : Expr) : ReifyM Nat := do
  if let some f := (← get).funOf[((⟨e⟩ : Sym.ExprPtr), ({ args := [], ret := s } : FnSig))]? then
    return ← mkNode (.app f []) (mkApp2 (mkConst ``Node.app) (mkNatLit f) (natsE [])) s e
      (refl1 (← carrierE s) e)
  if let some k ← projSel? s e then return k
  let fn := e.getAppFn
  if fn.isConst || fn.isFVar then
    let n := e.getAppNumArgs
    let args := e.getAppArgs
    -- `heads[i]` = `e` without its last `i` arguments (a shared subterm of `e`)
    let mut heads := #[e]
    for _ in [:n] do heads := heads.push heads.back!.appFn!
    for k' in [:n] do
      let k := n - k'
      let head := heads[k]!
      let some (doms, ret) ← arrows? (← Sym.inferType head) k | continue
      let as := (args.extract (n - k) n).toList
      let some argSorts := (← (doms.zip as).mapM fun (d, a) => sortOf? d a).mapM id | continue
      unless (← sortOf? ret e) == some s do continue
      if s == .bool && (← get).usePropInd then
        let sig : FnSig := ⟨argSorts, .int⟩
        let applied := mkAppN head ((List.range k).map fun i => .bvar (k - 1 - i)).toArray
        let wrapHead := doms.foldr (fun d acc => Expr.lam `x d acc .default)
          (mkApp (mkConst ``propInd) applied)
        let f ← funIdx head wrapHead sig
        let ids ← (argSorts.zip as).mapM fun (s, a) => reify s a
        let propIndE := mkApp (mkConst ``propInd) e
        let appId ← mkNode (.app f ids) (mkApp2 (mkConst ``Node.app) (mkNatLit f) (natsE ids))
          .int propIndE (refl1 Int.mkType propIndE)
        let oneE := mkApp (mkConst ``Int.ofNat) (mkRawNatLit 1)
        let oneId ← mkNode (.intLit 1) (mkApp (mkConst ``Node.intLit) oneE)
          .int oneE (refl1 Int.mkType oneE)
        return ← mkNode (.eq .int appId oneId)
          (mkApp3 (mkConst ``Node.eq) (srtE .int) (mkNatLit appId) (mkNatLit oneId))
          .bool e (mkApp (mkConst ``propInd_eq_one_iff) e)
      let sig : FnSig := ⟨argSorts, s⟩
      let f ← funIdx head head sig
      let ids ← (argSorts.zip as).mapM fun (s, a) => reify s a
      if s == .bool then
        modify fun st => { st with hasBoolApp := true }
      return ← mkNode (.app f ids) (mkApp2 (mkConst ``Node.app) (mkNatLit f) (natsE ids)) s e
        (refl1 (← carrierE s) e)
  atom s e

/-- A projection `x.i` of a datatype structure `x`, as its selector. -/
partial def projSel? (s : Srt) (e : Expr) : ReifyM (Option Nat) := do
  let env ← getEnv
  let some (ctorName, i, x) ← (match e with
    | .proj sn i x => pure ((getStructureCtor env sn).name, i, x)
    | _ => do
      let .const n _ := e.getAppFn | return none
      let some info ← getProjectionFnInfo? n | return none
      if info.fromClass || e.getAppNumArgs != info.numParams + 1 then return none
      pure (info.ctorName, info.i, e.appArg!) : ReifyM (Option (Name × Nat × Expr)))
    | return none
  let some (.dt j) ← sortOf? (← Sym.share (← Sym.inferType x)) x | return none
  let some f := (← get).selOf[(j, ctorName, i)]? | return none
  unless (← get).funs[f]!.2.ret == s do return none
  let id ← reify (.dt j) x
  return some (← mkNode (.app f [id]) (mkApp2 (mkConst ``Node.app) (mkNatLit f) (natsE [id])) s e
    (refl1 (← carrierE s) e))

/-- Reify a (shared) proposition. -/
partial def reifyP (e : Expr) : ReifyM Nat := do
  let node (n : Node) (nE : Expr) (pf : Expr := refl1 (mkSort Level.zero) e) : ReifyM Nat :=
    mkNode n nE .bool e pf
  let bin (mk : Nat → Nat → Node) (ctor : Name) (s : Srt) (a b : Expr) : ReifyM Nat := do
    let (a, b) := (← reify s a, ← reify s b)
    node (mk a b) (mkApp2 (mkConst ctor) (mkNatLit a) (mkNatLit b))
  let bvCmp? (cmp : Expr) :
      ReifyM (Option ((Nat → Nat → Nat → Node) × Name × Nat × Expr × Expr)) := do
    match_expr cmp with
    | BitVec.ult wE x y =>
      return (← bvWidthLit? wE).map (.bvult, ``Node.bvult, ·, x, y)
    | BitVec.ule wE x y =>
      return (← bvWidthLit? wE).map (.bvule, ``Node.bvule, ·, x, y)
    | BitVec.slt wE x y =>
      return (← bvWidthLit? wE).map (.bvslt, ``Node.bvslt, ·, x, y)
    | BitVec.sle wE x y =>
      return (← bvWidthLit? wE).map (.bvsle, ``Node.bvsle, ·, x, y)
    | _ => return none
  match_expr e with
  | True => return 0
  | False => return 1
  | Not a =>
    let a ← reify .bool a
    node (.not a) (mkApp (mkConst ``Node.not) (mkNatLit a))
  | And a b => bin .and ``Node.and .bool a b
  | Or a b => bin .or ``Node.or .bool a b
  | Iff a b => bin .iff ``Node.iff .bool a b
  | Eq α a b =>
    if α.isProp then
      let (a', b') := (← reify .bool a, ← reify .bool b)
      return ← node (.iff a' b') (mkApp2 (mkConst ``Node.iff) (mkNatLit a') (mkNatLit b'))
        (mkApp3 (mkConst ``propext) e (mkApp2 (mkConst ``Iff) a b)
          (mkApp2 (mkConst ``eq_iff_iff) a b))
    if α.isConstOf ``Bool then
      let cmpSide? :=
        if b.isConstOf ``Bool.true then some (a, true, false)
        else if b.isConstOf ``Bool.false then some (a, false, false)
        else if a.isConstOf ``Bool.true then some (b, true, true)
        else if a.isConstOf ``Bool.false then some (b, false, true)
        else none
      if let some (cmp, wantTrue, flipped) := cmpSide? then
        if let some (mk, ctor, w, x, y) ← bvCmp? cmp then
          let (x', y') := (← reify (.bv w) x, ← reify (.bv w) y)
          let nE := mkApp3 (mkConst ctor) (mkNatLit w) (mkNatLit x') (mkNatLit y')
          if wantTrue then
            return ← if flipped then
              node (mk w x' y') nE (mkApp (mkConst ``true_eq_bool) cmp)
            else
              node (mk w x' y') nE
          let eqTrue :=
            mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) cmp (mkConst ``Bool.true)
          let cId ← mkNode (mk w x' y') nE .bool eqTrue (refl1 (mkSort Level.zero) eqTrue)
          let thm := if flipped then ``false_eq_bool else ``bool_eq_false
          return ← node (.not cId) (mkApp (mkConst ``Node.not) (mkNatLit cId))
            (mkApp (mkConst thm) cmp)
    match ← sortOf? α a with
    | some s =>
      let (a', b') := (← reify s a, ← reify s b)
      node (.eq s a' b') (mkApp3 (mkConst ``Node.eq) (srtE s) (mkNatLit a') (mkNatLit b'))
    | none => atom .bool e
  | LE.le α inst a b =>
    if isInt α && (← instOk inst) then return ← bin .le ``Node.le .int a b
    if let some w ← bvWidth? α then
      if ← instOk inst then
        let (a', b') := (← reify (.bv w) a, ← reify (.bv w) b)
        return ← node (.bvule w a' b')
          (mkApp3 (mkConst ``Node.bvule) (mkNatLit w) (mkNatLit a') (mkNatLit b'))
          (mkApp3 (mkConst ``bvLe_eq_ule) (mkNatLit w) a b)
    reifyApp .bool e
  | LT.lt α inst a b =>
    if isInt α && (← instOk inst) then return ← bin .lt ``Node.lt .int a b
    if let some w ← bvWidth? α then
      if ← instOk inst then
        let (a', b') := (← reify (.bv w) a, ← reify (.bv w) b)
        return ← node (.bvult w a' b')
          (mkApp3 (mkConst ``Node.bvult) (mkNatLit w) (mkNatLit a') (mkNatLit b'))
          (mkApp3 (mkConst ``bvLt_eq_ult) (mkNatLit w) a b)
    reifyApp .bool e
  | Exists _ _ => reifyQuant false e
  | _ =>
    if let .forallE _ d b _ := e then
      if !b.hasLooseBVars && (← Sym.inferType d).isProp then
        return ← bin .imp ``Node.imp .bool d b
      return ← reifyQuant true e
    reifyApp .bool e

/-- Reify a (shared) integer term. -/
partial def reifyI (e : Expr) : ReifyM Nat := do
  let node (n : Node) (nE : Expr) (pf : Expr := refl1 Int.mkType e) : ReifyM Nat :=
    mkNode n nE .int e pf
  let bin (mk : Nat → Nat → Node) (ctor : Name) (a b : Expr) : ReifyM Nat := do
    let (a, b) := (← reify .int a, ← reify .int b)
    node (mk a b) (mkApp2 (mkConst ctor) (mkNatLit a) (mkNatLit b))
  let arith (α β γ inst : Expr) : ReifyM Bool :=
    return isInt α && isInt β && isInt γ && (← instOk inst)
  if !e.isAppOf ``Neg.neg then
    if let some z ← intLit? e then return ← node (.intLit z) (mkApp (mkConst ``Node.intLit) e)
  match_expr e with
  | HAdd.hAdd α β γ inst a b =>
    if ← arith α β γ inst then bin .add ``Node.add a b else reifyApp .int e
  | HSub.hSub α β γ inst a b =>
    if ← arith α β γ inst then bin .sub ``Node.sub a b else reifyApp .int e
  | Neg.neg α inst a =>
    unless isInt α && (← instOk inst) do return ← reifyApp .int e
    let a ← reify .int a
    node (.neg a) (mkApp (mkConst ``Node.neg) (mkNatLit a))
  | HMul.hMul α β γ inst a b =>
    unless ← arith α β γ inst do return ← reifyApp .int e
    if let some z ← intLit? a then
      let b' ← reify .int b
      return ← node (.mulLit z b') (mkApp2 (mkConst ``Node.mulLit) a (mkNatLit b'))
    if let some z ← intLit? b then
      let a' ← reify .int a
      return ← node (.mulLit z a') (mkApp2 (mkConst ``Node.mulLit) b (mkNatLit a'))
        (mkApp2 (mkConst ``Int.mul_comm) a b)
    reifyApp .int e
  | _ => reifyApp .int e

/-- Reify a (shared) `BitVec w` term (`0 < w < maxBvWidth`).
Lean `HDiv.hDiv` (`x / y`, where `x / 0#w = 0#w`) is intentionally omitted so it falls back to
`reifyApp` (safe UF), avoiding SMT-LIB `bvudiv x 0#w = allOnes w` unsoundness. -/
partial def reifyBV (w : Nat) (e : Expr) : ReifyM Nat := do
  let s := Srt.bv w
  let wLit := mkNatLit w
  let tyE := mkApp (mkConst ``BitVec) wLit
  let litFits : Bool := (w + 63) / 64 ≤ maxBvLimbs
  let node (n : Node) (nE : Expr) (pf : Expr := refl1 tyE e) : ReifyM Nat :=
    mkNode n nE s e pf
  let un (mk : Nat → Nat → Node) (ctor : Name) (a : Expr) : ReifyM Nat := do
    let a' ← reify s a
    node (mk w a') (mkApp2 (mkConst ctor) wLit (mkNatLit a'))
  let bin (mk : Nat → Nat → Nat → Node) (ctor : Name) (a b : Expr) : ReifyM Nat := do
    let (a', b') := (← reify s a, ← reify s b)
    node (mk w a' b') (mkApp3 (mkConst ctor) wLit (mkNatLit a') (mkNatLit b'))
  let isBvW (ty : Expr) : ReifyM Bool := return (← bvWidth? ty) == some w
  let homOk (α β γ inst : Expr) : ReifyM Bool :=
    return (← isBvW α) && (← isBvW β) && (← isBvW γ) && (← instOk inst)
  let wEq (wE : Expr) : ReifyM Bool := return (← natVal? wE) == some w
  let natShift? (mk : Nat → Nat → Nat → Node) (ctor : Name) (a kE : Expr) :
      ReifyM (Option Nat) := do
    match_expr kE with
    | BitVec.toNat wE' b =>
      if ← wEq wE' then return some (← bin mk ctor a b)
    | _ => pure ()
    unless litFits do return none
    let some k ← natVal? kE | return none
    unless k < 2 ^ w do return none
    let a' ← reify s a
    let kLit := mkNatLit k
    let bvLitE := mkApp2 (mkConst ``BitVec.ofNat) wLit kLit
    let b' ← mkNode (.bvLit w k) (mkApp2 (mkConst ``Node.bvLit) wLit kLit) s bvLitE
      (refl1 tyE bvLitE)
    return some (← node (mk w a' b') (mkApp3 (mkConst ctor) wLit (mkNatLit a') (mkNatLit b')))
  match_expr e with
  | OfNat.ofNat α nE inst =>
    if litFits && (← isBvW α) && (← instOk inst) then
      if let some val ← natVal? nE then
        return ← node (.bvLit w val) (mkApp2 (mkConst ``Node.bvLit) wLit (mkNatLit val))
    reifyApp s e
  | BitVec.ofNat wE nE =>
    if litFits && (← wEq wE) then
      if let some val ← natVal? nE then
        return ← node (.bvLit w val) (mkApp2 (mkConst ``Node.bvLit) wLit (mkNatLit val))
    reifyApp s e
  | BitVec.zero wE =>
    if litFits && (← wEq wE) then
      return ← node (.bvLit w 0) (mkApp2 (mkConst ``Node.bvLit) wLit (mkNatLit 0))
    reifyApp s e
  | Complement.complement α inst a =>
    if (← isBvW α) && (← instOk inst) then un .bvnot ``Node.bvnot a else reifyApp s e
  | BitVec.not wE a =>
    if ← wEq wE then un .bvnot ``Node.bvnot a else reifyApp s e
  | Neg.neg α inst a =>
    if (← isBvW α) && (← instOk inst) then un .bvneg ``Node.bvneg a else reifyApp s e
  | BitVec.neg wE a =>
    if ← wEq wE then un .bvneg ``Node.bvneg a else reifyApp s e
  | HAnd.hAnd α β γ inst a b =>
    if ← homOk α β γ inst then bin .bvand ``Node.bvand a b else reifyApp s e
  | BitVec.and wE a b =>
    if ← wEq wE then bin .bvand ``Node.bvand a b else reifyApp s e
  | HOr.hOr α β γ inst a b =>
    if ← homOk α β γ inst then bin .bvor ``Node.bvor a b else reifyApp s e
  | BitVec.or wE a b =>
    if ← wEq wE then bin .bvor ``Node.bvor a b else reifyApp s e
  | HXor.hXor α β γ inst a b =>
    if ← homOk α β γ inst then bin .bvxor ``Node.bvxor a b else reifyApp s e
  | BitVec.xor wE a b =>
    if ← wEq wE then bin .bvxor ``Node.bvxor a b else reifyApp s e
  | HAdd.hAdd α β γ inst a b =>
    if ← homOk α β γ inst then bin .bvadd ``Node.bvadd a b else reifyApp s e
  | BitVec.add wE a b =>
    if ← wEq wE then bin .bvadd ``Node.bvadd a b else reifyApp s e
  | HSub.hSub α β γ inst a b =>
    if ← homOk α β γ inst then bin .bvsub ``Node.bvsub a b else reifyApp s e
  | BitVec.sub wE a b =>
    if ← wEq wE then bin .bvsub ``Node.bvsub a b else reifyApp s e
  | HMul.hMul α β γ inst a b =>
    if ← homOk α β γ inst then bin .bvmul ``Node.bvmul a b else reifyApp s e
  | BitVec.mul wE a b =>
    if ← wEq wE then bin .bvmul ``Node.bvmul a b else reifyApp s e
  | HMod.hMod α β γ inst a b =>
    if ← homOk α β γ inst then bin .bvurem ``Node.bvurem a b else reifyApp s e
  | BitVec.umod wE a b =>
    if ← wEq wE then bin .bvurem ``Node.bvurem a b else reifyApp s e
  | BitVec.smtUDiv wE a b =>
    if ← wEq wE then bin .bvudiv ``Node.bvudiv a b else reifyApp s e
  | BitVec.smtSDiv wE a b =>
    if ← wEq wE then bin .bvsdiv ``Node.bvsdiv a b else reifyApp s e
  | BitVec.srem wE a b =>
    if ← wEq wE then bin .bvsrem ``Node.bvsrem a b else reifyApp s e
  | BitVec.smod wE a b =>
    if ← wEq wE then bin .bvsmod ``Node.bvsmod a b else reifyApp s e
  | HAppend.hAppend α β γ inst a b =>
    if let (some w₁, some w₂) := (← bvWidth? α, ← bvWidth? β) then
      if w₁ + w₂ == w && (← isBvW γ) && (← instOk inst) then
        let (a', b') := (← reify (.bv w₁) a, ← reify (.bv w₂) b)
        return ← node (.bvconcat w₁ w₂ a' b')
          (mkApp4 (mkConst ``Node.bvconcat) (mkNatLit w₁) (mkNatLit w₂)
            (mkNatLit a') (mkNatLit b'))
    reifyApp s e
  | BitVec.append w₁E w₂E a b =>
    if let (some w₁, some w₂) := (← bvWidthLit? w₁E, ← bvWidthLit? w₂E) then
      if w₁ + w₂ == w then
        let (a', b') := (← reify (.bv w₁) a, ← reify (.bv w₂) b)
        return ← node (.bvconcat w₁ w₂ a' b')
          (mkApp4 (mkConst ``Node.bvconcat) (mkNatLit w₁) (mkNatLit w₂)
            (mkNatLit a') (mkNatLit b'))
    reifyApp s e
  | HShiftLeft.hShiftLeft α β γ inst a b =>
    if ← homOk α β γ inst then return ← bin .bvshl ``Node.bvshl a b
    if (← isBvW α) && β.isConstOf ``Nat && (← isBvW γ) && (← instOk inst) then
      if let some id ← natShift? .bvshl ``Node.bvshl a b then return id
    reifyApp s e
  | BitVec.shiftLeft wE a kE =>
    if ← wEq wE then
      if let some id ← natShift? .bvshl ``Node.bvshl a kE then return id
    reifyApp s e
  | HShiftRight.hShiftRight α β γ inst a b =>
    if ← homOk α β γ inst then return ← bin .bvlshr ``Node.bvlshr a b
    if (← isBvW α) && β.isConstOf ``Nat && (← isBvW γ) && (← instOk inst) then
      if let some id ← natShift? .bvlshr ``Node.bvlshr a b then return id
    reifyApp s e
  | BitVec.ushiftRight wE a kE =>
    if ← wEq wE then
      if let some id ← natShift? .bvlshr ``Node.bvlshr a kE then return id
    reifyApp s e
  | BitVec.sshiftRight' w₁E w₂E a b =>
    if (← wEq w₁E) && (← wEq w₂E) then bin .bvashr ``Node.bvashr a b else reifyApp s e
  | BitVec.sshiftRight wE a kE =>
    if ← wEq wE then
      if let some id ← natShift? .bvashr ``Node.bvashr a kE then return id
    reifyApp s e
  | _ => reifyApp s e

/-- Reify the closed proposition `e`, a `∀` (`all`) or `∃` over fragment sorts, as a quantifier
node; an atom if its body is outside the quantifier fragment. -/
partial def reifyQuant (all : Bool) (e : Expr) : ReifyM Nat := do
  match ← reifyQBlock all #[] e with
  | some (.qall ss b) =>
    mkNode (.qall false false ss b) (qNodeE true false false ss b) .bool e
      (refl1 (mkSort Level.zero) e)
  | some (.qex ss b) =>
    mkNode (.qex false false ss b) (qNodeE false false false ss b) .bool e
      (refl1 (mkSort Level.zero) e)
  | _ =>
    modify fun st => { st with qAtoms := st.qAtoms.push e }
    atom .bool e

/-- A maximal block of `∀`/`∃` binders at `e` over the bound variables `bvs`. -/
partial def reifyQBlock (all : Bool) (bvs : Array (Expr × Srt)) (e : Expr) :
    ReifyM (Option QTerm) :=
  go bvs e #[]
where
  go (bvs : Array (Expr × Srt)) (e : Expr) (ss : Array Srt) : ReifyM (Option QTerm) := do
    match ← qBinder? all e with
    | none =>
      if ss.isEmpty then return none
      let some b ← reifyQT bvs .bool e | return none
      return some (if all then .qall ss.toList b else .qex ss.toList b)
    | some (n, d, body) =>
      if hasBound bvs d then return none
      let some s ← binderSort? d | return none
      withLocalDeclD n d fun x => go (bvs.push (x, s)) (body x) (ss.push s)

/-- Reify the term `e` of sort `s` under the bound variables `bvs` (de Bruijn levels). -/
partial def reifyQT (bvs : Array (Expr × Srt)) (s : Srt) (e : Expr) : ReifyM (Option QTerm) := do
  if !hasBound bvs e then return some (.gnd (← reify s e))
  if e.isFVar then
    return match bvs.findIdx? (·.1 == e) with
      | some i => if (bvs[i]?.map (·.2)) == some s then some (.bvar i) else none
      | none => none
  let bin (mk : QTerm → QTerm → QTerm) (s : Srt) (a b : Expr) : ReifyM (Option QTerm) := do
    let some a ← reifyQT bvs s a | return none
    let some b ← reifyQT bvs s b | return none
    return some (mk a b)
  match s with
  | .bool =>
    match_expr e with
    | Not a => return (← reifyQT bvs .bool a).map .not
    | And a b => bin .and .bool a b
    | Or a b => bin .or .bool a b
    | Iff a b => bin .iff .bool a b
    | Eq α a b =>
      if α.isProp then return ← bin (.eq .bool) .bool a b
      let some s ← qSort? bvs α a | return none
      bin (.eq s) s a b
    | LE.le α inst a b =>
      if isInt α && (← instOk inst) then bin .le .int a b else reifyQApp bvs .bool e
    | LT.lt α inst a b =>
      if isInt α && (← instOk inst) then bin .lt .int a b else reifyQApp bvs .bool e
    | Exists _ _ => reifyQBlock false bvs e
    | _ =>
      if let .forallE _ d b _ := e then
        if !b.hasLooseBVars && (← Meta.isProp d) then return ← bin .imp .bool d b
        return ← reifyQBlock true bvs e
      reifyQApp bvs .bool e
  | .int =>
    let arith (α β γ inst : Expr) : ReifyM Bool :=
      return isInt α && isInt β && isInt γ && (← instOk inst)
    match_expr e with
    | HAdd.hAdd α β γ inst a b =>
      if ← arith α β γ inst then bin .add .int a b else reifyQApp bvs .int e
    | HSub.hSub α β γ inst a b =>
      if ← arith α β γ inst then bin .sub .int a b else reifyQApp bvs .int e
    | Neg.neg α inst a =>
      if isInt α && (← instOk inst) then return (← reifyQT bvs .int a).map .neg
      reifyQApp bvs .int e
    | HMul.hMul α β γ inst a b =>
      unless ← arith α β γ inst do return ← reifyQApp bvs .int e
      if hasBound bvs a then return none
      let some z ← intLit? a | return none
      return (← reifyQT bvs .int b).map (.mulLit z)
    | _ => reifyQApp bvs .int e
  | _ => reifyQApp bvs s e

/-- `e` (mentioning bound variables) as a function symbol with a closed head applied to its
maximal suffix of fragment-sorted arguments. -/
partial def reifyQApp (bvs : Array (Expr × Srt)) (s : Srt) (e : Expr) : ReifyM (Option QTerm) := do
  let fn := e.getAppFn
  unless (fn.isConst || fn.isFVar) && !hasBound bvs fn do return none
  let n := e.getAppNumArgs
  let args := e.getAppArgs
  let mut heads := #[e]
  for _ in [:n] do heads := heads.push heads.back!.appFn!
  for k' in [:n] do
    let k := n - k'
    let head := heads[k]!
    if hasBound bvs head then continue
    let some (doms, ret) ← arrows? (← Sym.inferType head) k | continue
    let as := (args.extract (n - k) n).toList
    let some argSorts := (← (doms.zip as).mapM fun (d, a) => qSort? bvs d a).mapM id | continue
    unless (← qSort? bvs ret e) == some s do continue
    let mut qs : Array QTerm := #[]
    for (s', a) in argSorts.zip as do
      let some q ← reifyQT bvs s' a | return none
      qs := qs.push q
    let f ← funIdx head head ⟨argSorts, s⟩
    return some (.app f (qs.foldr .cons .nil))
  return none

end

/-- Ground nodes referenced by a quantifier body. -/
partial def qGnds : QTerm → Array Nat → Array Nat
  | .gnd k, acc => acc.push k
  | .bvar _, acc => acc
  | .app _ as, acc => args as acc
  | .not a, acc | .neg a, acc | .mulLit _ a, acc | .qall _ a, acc | .qex _ a, acc => qGnds a acc
  | .and a b, acc | .or a b, acc | .imp a b, acc | .iff a b, acc | .eq _ a b, acc
  | .add a b, acc | .sub a b, acc | .le a b, acc | .lt a b, acc => qGnds b (qGnds a acc)
where
  args : QArgs → Array Nat → Array Nat
    | .nil, acc => acc
    | .cons a as, acc => args as (qGnds a acc)

/-- Set the polarity hints of the quantifier nodes from their occurrences below `roots`
(both polarities below `↔`, `=`, function arguments and quantifier bodies). -/
def State.setQuantPolarity (st : State) (roots : List Nat) : State := Id.run do
  let n := st.nodes.size
  let mut pol : Array (Bool × Bool) := Array.replicate n (false, false)
  for r in roots do
    if r < n then pol := pol.set! r (true, pol[r]!.2)
  let mut nodes := st.nodes
  let mut nodeEs := st.nodeEs
  for k' in [:n] do
    let k := n - 1 - k'
    let (p, q) := pol[k]!
    if !(p || q) then continue
    let both := p || q
    let kids : List (Nat × Bool × Bool) := match st.nodes[k]! with
      | .not a => [(a, q, p)]
      | .and a b | .or a b => [(a, p, q), (b, p, q)]
      | .imp a b => [(a, q, p), (b, p, q)]
      | .iff a b | .eq _ a b => [(a, both, both), (b, both, both)]
      | .ite _ c a b => [(c, both, both), (a, p, q), (b, p, q)]
      | .app _ as => as.map (·, both, both)
      | .qall _ _ _ b | .qex _ _ _ b => (qGnds b #[]).toList.map (·, both, both)
      | _ => []
    for (c, p', q') in kids do
      if c < k then pol := pol.set! c (pol[c]!.1 || p', pol[c]!.2 || q')
    match st.nodes[k]! with
    | .qall _ _ ss b =>
      nodes := nodes.set! k (.qall p q ss b); nodeEs := nodeEs.set! k (qNodeE true p q ss b)
    | .qex _ _ ss b =>
      nodes := nodes.set! k (.qex p q ss b); nodeEs := nodeEs.set! k (qNodeE false p q ss b)
    | _ => pure ()
  return { st with nodes, nodeEs }

/-- Metadata for one encoded `CPC1` symbol (in `Encode.lean` symbol-ID order): its original Lean
expression `expr`, unlowered signature `sig`, and whether it came from an `atom` node (`isAtom`). -/
structure SymInfo where
  expr : Expr
  sig : FnSig
  isAtom : Bool
  /-- A datatype constructor or selector. -/
  isDtFn : Bool := false

/-- A reified goal: `goal : Goal`, `ctx : Ctx`, and `pf : goal.Holds ctx`; `value` is the goal
as a value (equal to `goal`, built without evaluating it). -/
structure Reified where
  goal : Expr
  value : Goal
  ctx : Expr
  pf : Expr
  nodes : Array Node
  roots : List Nat
  numSorts : Nat
  numFuns : Nat
  symInfo : Array SymInfo := #[]
  /-- Proof of `goal.DtOk ctx` when the goal has datatypes. -/
  dtOk : Option Expr := none
  /-- Types reified as uninterpreted sorts for lack of a `SmtDatatype` instance, whose
  inductive type supports `deriving SmtDatatype`. -/
  noDtInsts : Array Expr := #[]
  /-- Types reified as uninterpreted sorts whose `SizeOf` instance is not the derived one. -/
  customSizeOf : Array Expr := #[]
  /-- Types reified as uninterpreted sorts whose `SmtDatatype` instance could not be read. -/
  badDtInsts : Array Expr := #[]
  /-- Quantified propositions reified as atoms (outside the quantifier fragment). -/
  qAtoms : Array Expr := #[]
  /-- Some quantifier was atomized because a binder or body term has a datatype sort. -/
  qDtAtom : Bool := false

/-- `Sigma.mk` at universes `0, 0` with fibre `fam`. -/
def sigma00 (base fam fst snd : Expr) : Expr :=
  mkApp4 (mkConst ``Sigma.mk [Level.zero, Level.zero]) base fam fst snd

/-- `RArray` literal of a non-empty array. -/
def rarrayE {α : Type} (ty : Expr) (f : α → Expr) (xs : Array α) : MetaM Expr := do
  if h : 0 < xs.size then (RArray.ofArray xs h).toExpr ty f
  else throwError "sundance: internal error: empty node table"

/-- Nodes `lo, …, hi - 1` (`lo < hi`) as a balanced `List.append` tree, and its `NodesHold`
proof from the node proofs `pfs`. -/
partial def nodeTree (ctx funsE : Expr) (nodeEs pfs : Array Expr) (lo hi : Nat) : Expr × Expr :=
  let nodeTy := mkConst ``Node
  if hi ≤ lo + 1 then
    (mkApp3 (mkConst ``List.cons [Level.zero]) nodeTy nodeEs[lo]!
        (mkApp (mkConst ``List.nil [Level.zero]) nodeTy),
      mkAppN (mkConst ``nodesHold_one) #[ctx, funsE, mkNatLit lo, nodeEs[lo]!, pfs[lo]!])
  else
    let mid := (lo + hi) / 2
    let ((l₁, p₁), (l₂, p₂)) :=
      (nodeTree ctx funsE nodeEs pfs lo mid, nodeTree ctx funsE nodeEs pfs mid hi)
    (mkApp3 (mkConst ``List.append [Level.zero]) nodeTy l₁ l₂,
      mkAppN (mkConst ``nodesHold_append) #[ctx, funsE, l₁, l₂, mkNatLit lo, mkNatLit mid,
        mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit mid), p₁, p₂])

/-- Proof of `goal.DtOk ctx`: rank `sizeOf` on every slot, and `SmtDatatype.laws` of each
datatype, which has the type of `DtSpec.Ok` up to definitional unfolding. -/
def dtOkProof (st : State) (sortsE ctx goal : Expr) (dtE : DtSpec → Expr) : MetaM Expr := do
  let ty1 := mkSort Level.one
  let idFam := Expr.lam `α ty1 (.bvar 0) .default
  let entTy := mkApp2 (mkConst ``Sigma [Level.one, Level.zero]) ty1 idFam
  -- `(sizeOf, …, PUnit.unit) : UTab.Ranks tab`, built from the last slot
  let mut suf := mkApp (mkConst ``List.nil [Level.one]) entTy
  let mut ranks := mkConst ``PUnit.unit [Level.one]
  for (t, x) in st.sorts.reverse do
    let sz ← synthInstance (mkApp (mkConst ``SizeOf [Level.one]) t)
    let r := mkApp2 (mkConst ``SizeOf.sizeOf [Level.one]) t sz
    ranks := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero])
      (.forallE `x t (mkConst ``Nat) .default) (mkApp (mkConst ``UTab.Ranks) suf) r ranks
    suf := mkApp3 (mkConst ``List.cons [Level.one]) entTy
      (mkApp4 (mkConst ``Sigma.mk [Level.one, Level.zero]) ty1 idFam t x) suf
  let rank := mkApp2 (mkConst ``UTab.rank) sortsE ranks
  -- `⟨laws₁, ⟨laws₂, …, trivial⟩⟩ : DtsOk ctx rank dts`
  let dtTy := mkConst ``DtSpec
  let mut dsE := mkApp (mkConst ``List.nil [Level.zero]) dtTy
  let mut pf := mkConst ``True.intro
  for (j, cs, laws) in st.dts.reverse do
    let dE := dtE ⟨j, cs.toList⟩
    pf := mkApp4 (mkConst ``And.intro) (mkApp3 (mkConst ``DtSpec.Ok) ctx rank dE)
      (mkApp3 (mkConst ``DtsOk) ctx rank dsE) laws pf
    dsE := mkApp3 (mkConst ``List.cons [Level.zero]) dtTy dE dsE
  let rankTy := Expr.forallE `j (mkConst ``Nat)
    (.forallE `x (mkApp2 (mkConst ``UTab.U) (mkApp (mkConst ``Ctx.sorts) ctx) (.bvar 0))
      (mkConst ``Nat) .default) .default
  let motive := Expr.lam `rank rankTy (mkApp3 (mkConst ``DtsOk) ctx (.bvar 0) dsE) .default
  mkExpectedTypeHint (mkApp4 (mkConst ``Exists.intro [Level.one]) rankTy motive rank pf)
    (mkApp2 (mkConst ``Goal.DtOk) goal ctx)

/-- The `Goal`, `Ctx` and `Goal.Holds` proof of a final state with roots `(node, proof)`. -/
def finish (st : State) (roots : List (Nat × Expr)) : MetaM Reified := do
  let ty1 := mkSort Level.one
  let idFam := Expr.lam `α ty1 (.bvar 0) .default
  let sortsE := listE Level.one (mkApp2 (mkConst ``Sigma [Level.one, Level.zero]) ty1 idFam)
    (st.sorts.toList.map fun (t, x) =>
      mkApp4 (mkConst ``Sigma.mk [Level.one, Level.zero]) ty1 idFam t x)
  let U := mkApp (mkConst ``UTab.U) sortsE
  let valFam := Expr.lam `sig (mkConst ``FnSig) (mkApp2 (mkConst ``FnSig.Val) U (.bvar 0)) .default
  let funsCE := listE Level.zero
    (mkApp2 (mkConst ``Sigma [Level.zero, Level.zero]) (mkConst ``FnSig) valFam)
    (st.funs.toList.map fun (v, sig) => sigma00 (mkConst ``FnSig) valFam (sigE sig) v)
  let carFam := Expr.lam `s (mkConst ``Srt) (mkApp2 (mkConst ``Srt.carrier) U (.bvar 0)) .default
  let valsE ← rarrayE (mkApp (mkConst ``SVal) U)
    (fun (s, v) => sigma00 (mkConst ``Srt) carFam (srtE s) v) (st.srts.zip st.vals)
  let ctx := mkApp3 (mkConst ``Ctx.mk) sortsE funsCE valsE
  let funsE := listE Level.zero (mkConst ``FnSig) (st.funs.toList.map (sigE ·.2))
  let srtsE ← rarrayE (mkConst ``Srt) srtE st.srts
  let some srts := if h : 0 < st.srts.size then some (RArray.ofArray st.srts h) else none
    | throwError "sundance: internal error: empty node table"
  let (tl, pfN) := nodeTree ctx funsE st.nodeEs st.pfs 0 st.nodes.size
  let (rootsE, pfR) := roots.foldr (init := (natsE [], mkApp (mkConst ``rootsHold_nil) ctx))
    fun (r, h) (rs, pf) =>
      (mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Nat) (mkNatLit r) rs,
        mkAppN (mkConst ``rootsHold_cons) #[ctx, mkNatLit r, rs, h, pf])
  let bvs := st.bvWidths.toList
  let dts : List DtSpec := st.dts.toList.map fun (j, cs, _) => ⟨j, cs.toList⟩
  let ctorE (c : CtorSpec) : Expr :=
    mkApp3 (mkConst ``CtorSpec.mk) (mkNatLit c.fn)
      (listE Level.zero (mkConst ``Srt) (c.args.map srtE)) (natsE c.sels)
  let dtE (d : DtSpec) : Expr :=
    mkApp2 (mkConst ``DtSpec.mk) (mkNatLit d.slot) (listE Level.zero (mkConst ``CtorSpec)
      (d.ctors.map ctorE))
  let dtsE := listE Level.zero (mkConst ``DtSpec) (dts.map dtE)
  let goal := mkApp6 (mkConst ``Goal.mk) funsE tl srtsE rootsE (natsE bvs) dtsE
  let pf := mkApp4 (mkConst ``goal_holds) goal ctx pfN pfR
  let value : Goal :=
    { funs := st.funs.toList.map (·.2), nodes := st.nodes.toList, srts, roots := roots.map (·.1),
      bvWidths := bvs, dts }
  let dtOk ← if dts.isEmpty then pure none else some <$> dtOkProof st sortsE ctx goal dtE
  let mut symInfo : Array SymInfo := Array.mkEmpty (st.funs.size + st.nodes.size)
  let dtFns : Std.HashSet Nat := st.dts.foldl (init := {}) fun acc (_, cs, _) =>
    cs.foldl (init := acc) fun acc c => (c.sels.foldl (·.insert ·) acc).insert c.fn
  for h : f in [:st.funs.size] do
    let (v, sig) := st.funs[f]
    symInfo := symInfo.push { expr := v, sig, isAtom := false, isDtFn := dtFns.contains f }
  for k in [2:st.nodes.size] do
    if let .atom s := st.nodes[k]! then
      symInfo := symInfo.push { expr := st.vals[k]!, sig := ⟨[], s⟩, isAtom := true }
  if dts.isEmpty && value.needsLowerUflia then
    let value' := value.lowerUflia
    return { goal := mkApp (mkConst ``Goal.lowerUflia) goal
             value := value'
             ctx := mkApp2 (mkConst ``Ctx.lowerUflia) goal ctx
             pf := mkApp3 (mkConst ``lowerUflia_holds) goal ctx pf
             nodes := value'.nodes.toArray
             roots := value'.roots
             numSorts := value'.nU
             numFuns := st.funs.size
             symInfo, noDtInsts := st.noDtInsts, customSizeOf := st.customSizeOf,
             badDtInsts := st.badDtInsts, qAtoms := st.qAtoms, qDtAtom := st.qDtAtom }
  else
    return { goal, value, ctx, pf, nodes := st.nodes, roots := roots.map (·.1)
             numSorts := st.sorts.size, numFuns := st.funs.size, symInfo, dtOk
             noDtInsts := st.noDtInsts, customSizeOf := st.customSizeOf,
             badDtInsts := st.badDtInsts, qAtoms := st.qAtoms, qDtAtom := st.qDtAtom }

/-- Reify all propositional hypotheses of `g` (in context order). -/
def reifyHyps (g : MVarId) (useDts : Bool := true) : MetaM Reified := g.withContext do
  let mut hyps := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.hasMVar || !(← isProp ty) then continue
    hyps := hyps.push (ty, d.toExpr)
  let runPass (shared : Array (Expr × Expr)) (usePropInd : Bool) :
      Sym.SymM (List (Nat × Expr) × State) :=
    (StateRefT'.run · { usePropInd, useDts }) do
      let propT := mkSort Level.zero
      discard <| mkNode .tt (mkConst ``Node.tt) .bool (← Sym.getTrueExpr)
        (refl1 propT (mkConst ``True))
      discard <| mkNode .ff (mkConst ``Node.ff) .bool (← Sym.getFalseExpr)
        (refl1 propT (mkConst ``False))
      let mut roots := #[]
      for (ty, hE) in shared do
        roots := roots.push (← reify .bool ty, hE)
      return roots.toList ++ (← get).extraRoots.toList
  let (roots, st) ← Sym.SymM.run do
    let shared ← hyps.mapM fun (ty, hE) => return (← Sym.shareCommon ty, hE)
    let (roots, st) ← runPass shared false
    let hasQuant := st.nodes.any fun n => n matches .qall .. | .qex ..
    if st.bvWidths.isEmpty && st.hasInt && st.hasBoolApp && !hasQuant then
      runPass shared true
    else
      return (roots, st)
  finish (st.setQuantPolarity (roots.map (·.1))) roots

/-- Introduce the goal's binders and reduce it to `False`, adding the negated goal as a
hypothesis unless the goal already is `False`. -/
def negateGoal (g : MVarId) : MetaM MVarId := do
  let (_, g) ← g.intros
  let t ← instantiateMVars (← g.getType)
  if t.cleanupAnnotations.isConstOf ``False then return g
  if t.cleanupAnnotations.isAppOfArity ``Not 1 || t.cleanupAnnotations.isAppOfArity ``Ne 3 then
    return (← g.intro1).2
  unless ← isProp t do throwError "sundance: the goal{indentExpr t}\nis not a proposition"
  let [g] ← g.apply (mkConst ``Classical.byContradiction) | throwError "sundance: by_contra failed"
  return (← g.intro1).2

/-- Destructure every hypothesis `∃ x, P x` (repeatedly) into a fresh `x` and `P x`. -/
partial def obtainExists (g : MVarId) : MetaM MVarId := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars d.type)
    if ty.isAppOfArity ``Exists 2 then
      let #[s] ← g.cases d.fvarId | throwError "sundance: internal error: `cases` on `∃` failed"
      return ← obtainExists s.mvarId
  return g

end

end SundanceTactic
