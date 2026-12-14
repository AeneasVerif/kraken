/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.Rat.Basic
public import LeanQbe.T.Examples.BRep.Query.Ref.Syntax

/-!
# Pure-Lean Block-Triangular Decomposition for `PolySystem` (`BRep/Query/Ref/Decompose.lean`)

Zero-Mathlib, `[P-Ref]`-pure (`0` theorems, `0` tactics, `0` `partial def`, `0` C0/Spec/Proof
imports) symbolic pre-solver and structural decomposer for general 0-D semi-algebraic
polynomial systems `PolySystem V k`:
1. **Polynomial Inspection & Exact Substitution**: `expInList`, `removeVarExps`, `polyVars`,
   `polyDegIn`, `polyPow`, `termSubst`, `polySubst`, `ineqSubst`.
2. **Exact Constant-Coefficient Linear Variable Elimination**: `extractConstRat`,
   `splitLinearInVar`, `extractLinearVar`, `elimLinearStep`, and fuel-bounded `elimLinear`.
   Detects equations `q * x_j + R(x_{\neq j}) = 0` with nonzero rational `q`, records
   `x_j ↦ (-1/q) * R` (preserving non-empty term structure so `WellDefined` guards are never
   dropped), and substitutes into all remaining equations and inequalities.
3. **Dulmage-Mendelsohn Block-Triangular Decomposition**: bipartite incidence graph,
   fuel-bounded Kuhn augmenting-path maximum matching (`bipartiteMatch`), directed dependency
   graph orientation, fuel-bounded Kosaraju 2-pass SCC condensation (`kosarajuSCC`), and
   exact-partition finalizer (`finalizePartition`) yielding topologically ordered nonlinear
   solve blocks `List (DecompBlock V k)` in `DecompPlan V k`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Ref

@[expose] public section

/-! ## 1. Pure List & `Fin` Utility Helpers -/

/-- All indices `[0, 1, ..., k - 1]` of type `Fin k`. -/
def allFins : (k : Nat) → List (Fin k)
  | 0 => []
  | k + 1 => ⟨0, Nat.zero_lt_succ k⟩ :: (allFins k).map Fin.succ

/-- Build `[start, start + 1, ..., start + count - 1]`. -/
def natRangeAux (start : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => start :: natRangeAux (start + 1) n

/-- Build `[0, 1, ..., n - 1]`. -/
def natRange (n : Nat) : List Nat :=
  natRangeAux 0 n

/-- Update list element at index `idx` (no-op if out of bounds). -/
def listSet {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, idx + 1, v => x :: listSet xs idx v

/-- Membership check for `Nat` lists. -/
def natListContains (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x == y then true else natListContains x ys

/-- Insert `x` into a `Nat` list if not already present (preserving order). -/
def natListAddUnique (x : Nat) (xs : List Nat) : List Nat :=
  if natListContains x xs then xs else xs ++ [x]

/-- Membership check for `Fin k` lists. -/
def finListContains {k : Nat} (x : Fin k) : List (Fin k) → Bool
  | [] => false
  | y :: ys => if x == y then true else finListContains x ys

/-- Insert `x` into a `Fin k` list if not already present (preserving order). -/
def finListAddUnique {k : Nat} (x : Fin k) (xs : List (Fin k)) : List (Fin k) :=
  if finListContains x xs then xs else xs ++ [x]

/-- Find the 0-based position of `x` in `xs`, if present. -/
def finListIndexOfAux {k : Nat} (x : Fin k) (idx : Nat) : List (Fin k) → Option Nat
  | [] => none
  | y :: ys => if x == y then some idx else finListIndexOfAux x (idx + 1) ys

/-- 0-based position of `x` in `xs`, or `none`. -/
def finListIndexOf {k : Nat} (x : Fin k) (xs : List (Fin k)) : Option Nat :=
  finListIndexOfAux x 0 xs

/-! ## 2. Polynomial Algebra, Variable Analysis, & Exact Substitution -/

/-- Total exponent of variable `j` inside a monomial exponent list `exps`. -/
def expInList {k : Nat} (j : Fin k) : List (Fin k × Nat) → Nat
  | [] => 0
  | (i, e) :: rest => (if i == j then e else 0) + expInList j rest

/-- Remove all entries mentioning variable `j` from a monomial exponent list. -/
def removeVarExps {k : Nat} (j : Fin k) : List (Fin k × Nat) → List (Fin k × Nat)
  | [] => []
  | (i, e) :: rest =>
    if i == j then removeVarExps j rest
    else (i, e) :: removeVarExps j rest

/-- Check whether every exponent in a monomial list is `0` (constant monomial). -/
def expsAllZero {k : Nat} : List (Fin k × Nat) → Bool
  | [] => true
  | (_, e) :: rest => (e == 0) && expsAllZero rest

/-- Distinct variables appearing with positive exponent in a monomial list. -/
def expsVars {k : Nat} : List (Fin k × Nat) → List (Fin k) → List (Fin k)
  | [], acc => acc
  | (i, e) :: rest, acc =>
    let acc' := if e == 0 then acc else finListAddUnique i acc
    expsVars rest acc'

/-- Distinct variables appearing with positive exponent in `p : PolyExpr V k`. -/
def polyVars {V : GTy → Type} {k : Nat} (p : PolyExpr V k) : List (Fin k) :=
  p.foldl (fun acc t => expsVars t.exps acc) []

/-- Maximum degree of variable `j` across all terms of `p : PolyExpr V k`. -/
def polyDegIn {V : GTy → Type} {k : Nat} (j : Fin k) (p : PolyExpr V k) : Nat :=
  p.foldl (fun acc t => max acc (expInList j t.exps)) 0

/-- Exact natural-number power `p ^ n` of a `PolyExpr V k`. -/
def polyPow {V : GTy → Type} {k : Nat} (p : PolyExpr V k) : Nat → PolyExpr V k
  | 0 => polyRat 1
  | n + 1 => polyMul p (polyPow p n)

/-- Substitute `x_j ↦ rhs` into a single `PolyTerm V k`. -/
def termSubst {V : GTy → Type} {k : Nat}
    (t : PolyTerm V k) (j : Fin k) (rhs : PolyExpr V k) : PolyExpr V k :=
  let e := expInList j t.exps
  let base : PolyExpr V k := [⟨t.coeff, removeVarExps j t.exps⟩]
  if e == 0 then base
  else polyMul base (polyPow rhs e)

/-- Substitute `x_j ↦ rhs` into `p : PolyExpr V k`. -/
def polySubst {V : GTy → Type} {k : Nat}
    (p : PolyExpr V k) (j : Fin k) (rhs : PolyExpr V k) : PolyExpr V k :=
  p.flatMap fun t => termSubst t j rhs

/-- Substitute `x_j ↦ rhs` into a `SemiAlgIneq V k`. -/
def ineqSubst {V : GTy → Type} {k : Nat}
    (iq : SemiAlgIneq V k) (j : Fin k) (rhs : PolyExpr V k) : SemiAlgIneq V k :=
  { poly := polySubst iq.poly j rhs, kind := iq.kind }

/-! ## 3. Exact Constant-Coefficient Linear Variable Elimination -/

/-- Extract an exact rational constant from a pure rational arithmetic `RealExpr V`
(returns `none` on variables, projections, or `.sqrt`, guaranteeing `WellDefined`). -/
def extractConstRat {V : GTy → Type} : RealExpr V → Option Rat
  | .rat q => some q
  | .neg a =>
    match extractConstRat a with
    | some q => some (-q)
    | none => none
  | .add a b =>
    match extractConstRat a, extractConstRat b with
    | some qa, some qb => some (qa + qb)
    | _, _ => none
  | .sub a b =>
    match extractConstRat a, extractConstRat b with
    | some qa, some qb => some (qa - qb)
    | _, _ => none
  | .mul a b =>
    match extractConstRat a, extractConstRat b with
    | some qa, some qb => some (qa * qb)
    | _, _ => none
  | .var _ => none
  | .fst _ => none
  | .snd _ => none
  | .sqrt _ => none

/-- Accumulate `p` into `(q, R)` such that `p = q * x_j + R` where `R` is syntactically
free of `x_j` and every term folded into `q` has a constant rational coefficient. -/
def splitLinearInVarAux {V : GTy → Type} {k : Nat} (j : Fin k) :
    PolyExpr V k → Rat → PolyExpr V k → Option (Rat × PolyExpr V k)
  | [], qAcc, rAcc => some (qAcc, rAcc.reverse)
  | t :: ts, qAcc, rAcc =>
    let e := expInList j t.exps
    let restExps := removeVarExps j t.exps
    if e == 0 then
      splitLinearInVarAux j ts qAcc (⟨t.coeff, restExps⟩ :: rAcc)
    else if e == 1 && expsAllZero restExps then
      match extractConstRat t.coeff with
      | some c => splitLinearInVarAux j ts (qAcc + c) rAcc
      | none => none
    else
      none

/-- Split `p` as `q * x_j + R(x_{\neq j})` with nonzero rational `q : Rat`. -/
def splitLinearInVar {V : GTy → Type} {k : Nat} (j : Fin k) (p : PolyExpr V k) :
    Option (Rat × PolyExpr V k) :=
  match splitLinearInVarAux j p 0 [] with
  | some (q, r) => if q == 0 then none else some (q, r)
  | none => none

/-- Build a non-empty substitution polynomial `(-1 / q) * R` (returns `[⟨.rat 0, []⟩]`
instead of `[]` when `R = []` so `polySubst` never drops `WellDefined` guards). -/
def makeLinearRhs {V : GTy → Type} {k : Nat} (q : Rat) (r : PolyExpr V k) : PolyExpr V k :=
  if r.isEmpty then polyRat 0
  else polyScale (.rat (-(1 : Rat) / q)) r

/-- Try a candidate list of variables to find the first linear elimination `(j, rhs)`
for equation `eq`. -/
def extractLinearVarAux {V : GTy → Type} {k : Nat} (eq : PolyExpr V k) :
    List (Fin k) → Option (Fin k × PolyExpr V k)
  | [] => none
  | j :: js =>
    match splitLinearInVar j eq with
    | some (q, r) => some (j, makeLinearRhs q r)
    | none => extractLinearVarAux eq js

/-- Detect whether `eq` can be solved linearly as `x_j = rhs(x_{\neq j})` with a nonzero
rational leading coefficient. -/
def extractLinearVar {V : GTy → Type} {k : Nat} (eq : PolyExpr V k) :
    Option (Fin k × PolyExpr V k) :=
  extractLinearVarAux eq (allFins k)

/-- Single recorded linear elimination `x_var = rhs`. -/
structure LinearSubst (V : GTy → Type) (k : Nat) where
  var : Fin k
  rhs : PolyExpr V k

/-- Search `eqs` for the first linearly eliminable equation, returning
`(subst, remainingEqsBeforeSubstitution)`. -/
def findLinearEqAux {V : GTy → Type} {k : Nat} :
    List (PolyExpr V k) → List (PolyExpr V k) →
      Option (LinearSubst V k × List (PolyExpr V k))
  | [], _ => none
  | eq :: rest, seenRev =>
    match extractLinearVar eq with
    | some (j, rhs) => some (⟨j, rhs⟩, seenRev.reverse ++ rest)
    | none => findLinearEqAux rest (eq :: seenRev)

/-- Perform one exact linear elimination step on `(eqs, ineqs)`. -/
def elimLinearStep {V : GTy → Type} {k : Nat}
    (eqs : List (PolyExpr V k)) (ineqs : List (SemiAlgIneq V k)) :
    Option (LinearSubst V k × List (PolyExpr V k) × List (SemiAlgIneq V k)) :=
  match findLinearEqAux eqs [] with
  | none => none
  | some (sub, restEqs) =>
    let eqs' := restEqs.map fun e => polySubst e sub.var sub.rhs
    let ineqs' := ineqs.map fun iq => ineqSubst iq sub.var sub.rhs
    some (sub, eqs', ineqs')

/-- Fuel-bounded iterative linear variable elimination. Returns
`(substsInElimOrder, remainingEqs, remainingIneqs)`. -/
def elimLinearLoop {V : GTy → Type} {k : Nat} :
    Nat → List (LinearSubst V k) → List (PolyExpr V k) → List (SemiAlgIneq V k) →
      List (LinearSubst V k) × List (PolyExpr V k) × List (SemiAlgIneq V k)
  | 0, accRev, eqs, ineqs => (accRev.reverse, eqs, ineqs)
  | fuel + 1, accRev, eqs, ineqs =>
    match elimLinearStep eqs ineqs with
    | none => (accRev.reverse, eqs, ineqs)
    | some (sub, eqs', ineqs') => elimLinearLoop fuel (sub :: accRev) eqs' ineqs'

/-- Run iterative linear elimination on `sys` with bounded fuel `min k sys.eqs.length`. -/
def elimLinear {V : GTy → Type} {k : Nat} (sys : PolySystem V k) :
    List (LinearSubst V k) × List (PolyExpr V k) × List (SemiAlgIneq V k) :=
  elimLinearLoop (min k sys.eqs.length) [] sys.eqs sys.ineqs

/-! ## 4. Bipartite Maximum Matching (Fuel-Bounded Kuhn Augmenting Paths) -/

/-- Collect all distinct variables occurring across a list of equations. -/
def eqsActiveVars {V : GTy → Type} {k : Nat} (eqs : List (PolyExpr V k)) : List (Fin k) :=
  eqs.foldl (fun acc eq => (polyVars eq).foldl (fun a v => finListAddUnique v a) acc) []

/-- Build bipartite adjacency list `eqAdj[e]` listing variable positions in `activeVars`. -/
def buildEqVarAdj {V : GTy → Type} {k : Nat}
    (eqs : List (PolyExpr V k)) (activeVars : List (Fin k)) : List (List Nat) :=
  eqs.map fun eq =>
    (polyVars eq).foldl
      (fun acc v =>
        match finListIndexOf v activeVars with
        | some pos => natListAddUnique pos acc
        | none => acc)
      []

mutual
  /-- Try to find an augmenting path from equation `e` using explicit DFS `fuel`. -/
  def augmentFromEq (eqAdj : List (List Nat)) :
      Nat → Nat → List Nat → List (Option Nat) → Option (List (Option Nat))
    | 0, _, _, _ => none
    | fuel + 1, e, visited, matchV =>
      augmentTryNeighbors eqAdj fuel e (eqAdj.getD e []) visited matchV

  /-- Scan neighbor variables of equation `e` for an augmenting path. -/
  def augmentTryNeighbors (eqAdj : List (List Nat)) (fuel : Nat) (e : Nat) :
      List Nat → List Nat → List (Option Nat) → Option (List (Option Nat))
    | [], _, _ => none
    | v :: vs, visited, matchV =>
      if natListContains v visited then
        augmentTryNeighbors eqAdj fuel e vs visited matchV
      else
        let visited' := v :: visited
        match matchV.getD v none with
        | none => some (listSet matchV v (some e))
        | some e' =>
          match augmentFromEq eqAdj fuel e' visited' matchV with
          | some matchV' => some (listSet matchV' v (some e))
          | none => augmentTryNeighbors eqAdj fuel e vs visited' matchV
end

/-- Run Kuhn's augmenting-path loop over equation indices `eqIndices`. -/
def bipartiteMatchLoop (eqAdj : List (List Nat)) (dfsFuel : Nat) :
    List Nat → List (Option Nat) → List (Option Nat)
  | [], matchV => matchV
  | e :: es, matchV =>
    match augmentFromEq eqAdj dfsFuel e [] matchV with
    | some matchV' => bipartiteMatchLoop eqAdj dfsFuel es matchV'
    | none => bipartiteMatchLoop eqAdj dfsFuel es matchV

/-- Maximum bipartite matching mapping each variable position `v < nVars` to `Option eqIdx`. -/
def bipartiteMatch (eqAdj : List (List Nat)) (nVars : Nat) : List (Option Nat) :=
  let m := eqAdj.length
  let initMatch : List (Option Nat) := List.replicate nVars none
  let dfsFuel := nVars + m + 1
  bipartiteMatchLoop eqAdj dfsFuel (natRange m) initMatch

/-- Extract matched `(eqIdx, varPos)` pairs from `matchV : List (Option Nat)`. -/
def extractMatchedPairsAux (vPos : Nat) : List (Option Nat) → List (Nat × Nat)
  | [] => []
  | none :: rest => extractMatchedPairsAux (vPos + 1) rest
  | some e :: rest => (e, vPos) :: extractMatchedPairsAux (vPos + 1) rest

/-- Matched `(eqIdx, varPos)` pairs from `matchV`. -/
def extractMatchedPairs (matchV : List (Option Nat)) : List (Nat × Nat) :=
  extractMatchedPairsAux 0 matchV

/-! ## 5. Directed Dependency Graph & Fuel-Bounded Kosaraju SCC Condensation -/

/-- Find the pair index `w < pairs.length` whose matched variable is `vPos`. -/
def findPairByVarAux (vPos : Nat) (idx : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | (_, v) :: rest => if v == vPos then some idx else findPairByVarAux vPos (idx + 1) rest

/-- Build directed dependency graph on matched pairs: `u → w` iff equation `e_u` uses `v_w`. -/
def buildDepGraph (eqAdj : List (List Nat)) (pairs : List (Nat × Nat)) : List (List Nat) :=
  pairs.map fun (e, vSelf) =>
    (eqAdj.getD e []).foldl
      (fun acc v =>
        if v == vSelf then acc
        else
          match findPairByVarAux v 0 pairs with
          | some w => natListAddUnique w acc
          | none => acc)
      []

/-- Reverse a directed adjacency-list graph on `n` vertices. -/
def reverseGraph (n : Nat) (adj : List (List Nat)) : List (List Nat) :=
  let emptyRev : List (List Nat) := List.replicate n []
  let rec loop : Nat → List (List Nat) → List (List Nat) → List (List Nat)
    | _, [], acc => acc
    | u, nbrs :: rest, acc =>
      let acc' := nbrs.foldl
        (fun g w =>
          let cur := g.getD w []
          listSet g w (natListAddUnique u cur))
        acc
      loop (u + 1) rest acc'
  loop 0 adj emptyRev

mutual
  /-- Fuel-bounded post-order DFS visiting vertex `u` and appending `u` after its descendants. -/
  def dfsPostOrder (adj : List (List Nat)) :
      Nat → Nat → List Nat → List Nat → List Nat × List Nat
    | 0, _, visited, order => (visited, order)
    | fuel + 1, u, visited, order =>
      if natListContains u visited then (visited, order)
      else
        let visited1 := u :: visited
        let (visited2, order2) :=
          dfsPostOrderList adj fuel (adj.getD u []) visited1 order
        (visited2, u :: order2)

  /-- Visit a list of neighbors in `dfsPostOrder`. -/
  def dfsPostOrderList (adj : List (List Nat)) (fuel : Nat) :
      List Nat → List Nat → List Nat → List Nat × List Nat
    | [], visited, order => (visited, order)
    | w :: ws, visited, order =>
      let (visited1, order1) := dfsPostOrder adj fuel w visited order
      dfsPostOrderList adj fuel ws visited1 order1
end

/-- Run Kosaraju Pass 1 over vertices `verts` to compute reverse-finish-time order. -/
def kosarajuPass1 (adj : List (List Nat)) (fuel : Nat) :
    List Nat → List Nat → List Nat → List Nat
  | [], _, order => order
  | u :: us, visited, order =>
    let (visited', order') := dfsPostOrder adj fuel u visited order
    kosarajuPass1 adj fuel us visited' order'

/-- Run Kosaraju Pass 2 on the reversed graph `revAdj` over `order` (highest finish time first). -/
def kosarajuPass2 (revAdj : List (List Nat)) (fuel : Nat) :
    List Nat → List Nat → List (List Nat) → List (List Nat)
  | [], _, compsRev => compsRev.reverse
  | u :: us, visited, compsRev =>
    if natListContains u visited then
      kosarajuPass2 revAdj fuel us visited compsRev
    else
      let (visited', comp) := dfsPostOrder revAdj fuel u visited []
      kosarajuPass2 revAdj fuel us visited' (comp :: compsRev)

/-- Fuel-bounded Kosaraju SCC decomposition on `n` vertices, ordered sinks-first
(topological solve order: components with no outgoing dependencies appear first). -/
def kosarajuSCC (n : Nat) (adj : List (List Nat)) : List (List Nat) :=
  let fuel := n + 1
  let order := kosarajuPass1 adj fuel (natRange n) [] []
  let revAdj := reverseGraph n adj
  let comps := kosarajuPass2 revAdj fuel order [] []
  comps.reverse

/-! ## 6. Exact-Partition Finalizer & Complete `DecompPlan` Assembly -/

/-- Filter one candidate index block to valid, not-yet-used indices `< m`. -/
def filterFreshIndices (m : Nat) :
    List Nat → List Nat → List Nat × List Nat
  | [], used => ([], used)
  | idx :: rest, used =>
    if idx < m && !natListContains idx used then
      let (kept, used') := filterFreshIndices m rest (idx :: used)
      (idx :: kept, used')
    else
      filterFreshIndices m rest used

/-- Filter a list of candidate equation-index blocks into disjoint valid blocks. -/
def filterFreshBlocks (m : Nat) :
    List (List Nat) → List Nat → List (List Nat) × List Nat
  | [], used => ([], used)
  | blk :: rest, used =>
    let (blk', used1) := filterFreshIndices m blk used
    let (rest', used2) := filterFreshBlocks m rest used1
    if blk'.isEmpty then (rest', used2)
    else (blk' :: rest', used2)

/-- Collect all indices in `0 .. m - 1` not present in `used`. -/
def collectMissingIndices (m : Nat) (used : List Nat) : List Nat :=
  (natRange m).filter fun i => !natListContains i used

/-- Guarantee an exact partition of `0 .. m - 1` from candidate blocks `rawBlocks`:
preserves disjoint valid blocks and places any unmatched/leftover indices in a final block. -/
def finalizePartition (m : Nat) (rawBlocks : List (List Nat)) : List (List Nat) :=
  let (cleanBlocks, used) := filterFreshBlocks m rawBlocks []
  let missing := collectMissingIndices m used
  if missing.isEmpty then cleanBlocks
  else cleanBlocks ++ [missing]

/-- Single nonlinear strongly-connected solve block in topological order. -/
structure DecompBlock (V : GTy → Type) (k : Nat) where
  vars : List (Fin k)
  eqs  : List (PolyExpr V k)

/-- Build a `DecompBlock` from a list of equation indices into `eqs`. -/
def buildBlockFromIndices {V : GTy → Type} {k : Nat}
    (eqs : List (PolyExpr V k)) (idxs : List Nat) : DecompBlock V k :=
  let blockEqs := idxs.map fun i => eqs.getD i polyZero
  let blockVars := eqsActiveVars blockEqs
  { vars := blockVars, eqs := blockEqs }

/-- Dulmage-Mendelsohn block-triangular equation decomposition of `eqs`. -/
def dmDecomposeEqs {V : GTy → Type} {k : Nat}
    (eqs : List (PolyExpr V k)) : List (DecompBlock V k) :=
  let m := eqs.length
  if m == 0 then []
  else
    let activeVars := eqsActiveVars eqs
    let eqAdj := buildEqVarAdj eqs activeVars
    let matchV := bipartiteMatch eqAdj activeVars.length
    let pairs := extractMatchedPairs matchV
    let depAdj := buildDepGraph eqAdj pairs
    let sccs := kosarajuSCC pairs.length depAdj
    let rawEqBlocks : List (List Nat) :=
      sccs.map fun comp =>
        comp.map fun u => (pairs.getD u (0, 0)).1
    let eqIdxBlocks := finalizePartition m rawEqBlocks
    eqIdxBlocks.map (buildBlockFromIndices eqs)

/-- Complete decomposition plan for a `PolySystem V k`:
1. `substs`: exact linear eliminations (evaluate in reverse order for back-substitution).
2. `blocks`: topologically ordered SCC blocks of remaining equations.
3. `remainingEqs`: all equations remaining after linear elimination.
4. `remainingIneqs`: all inequalities after applying linear substitutions. -/
structure DecompPlan (V : GTy → Type) (k : Nat) where
  substs         : List (LinearSubst V k)
  blocks         : List (DecompBlock V k)
  remainingEqs   : List (PolyExpr V k)
  remainingIneqs : List (SemiAlgIneq V k)

/-- Full pure-Lean symbolic decomposition pass:
iterative linear elimination followed by Dulmage-Mendelsohn SCC block triangularization. -/
def decomposeSystem {V : GTy → Type} {k : Nat} (sys : PolySystem V k) : DecompPlan V k :=
  let (substs, remEqs, remIneqs) := elimLinear sys
  let blocks := dmDecomposeEqs remEqs
  { substs := substs
    blocks := blocks
    remainingEqs := remEqs
    remainingIneqs := remIneqs }

/-- Flatten all equations across the ordered SCC blocks of a `DecompPlan`. -/
def DecompPlan.allBlockEqs {V : GTy → Type} {k : Nat}
    (plan : DecompPlan V k) : List (PolyExpr V k) :=
  plan.blocks.flatMap (·.eqs)

/-- Residual polynomial system formed by the ordered SCC blocks and substituted inequalities. -/
def DecompPlan.toResidualSystem {V : GTy → Type} {k : Nat}
    (plan : DecompPlan V k) : PolySystem V k :=
  { eqs := plan.allBlockEqs, ineqs := plan.remainingIneqs }

/-- Reconstruct a single flat `PolySystem V k` equivalent to `plan` by converting each
linear substitution `x_j = rhs` back to `x_j - rhs = 0` alongside all block equations
and substituted inequalities. -/
def DecompPlan.reconstructSys {V : GTy → Type} {k : Nat}
    (plan : DecompPlan V k) : PolySystem V k :=
  let substEqs := plan.substs.map fun s => polySub (polyVar s.var) s.rhs
  { eqs := substEqs ++ plan.allBlockEqs
    ineqs := plan.remainingIneqs }

/-- True iff linear elimination solved all equations (zero residual nonlinear blocks). -/
def DecompPlan.isLinearlySolved {V : GTy → Type} {k : Nat}
    (plan : DecompPlan V k) : Bool :=
  plan.blocks.isEmpty

/-- Largest equation count among all nonlinear blocks in `plan` (`0` if linearly solved). -/
def DecompPlan.maxBlockSize {V : GTy → Type} {k : Nat}
    (plan : DecompPlan V k) : Nat :=
  plan.blocks.foldl (fun acc b => max acc b.eqs.length) 0

/-- Pure structural check that every linear substitution `s` is syntactically free of `s.var`. -/
def DecompPlan.checkAcyclicSubsts {V : GTy → Type} {k : Nat}
    (plan : DecompPlan V k) : Bool :=
  plan.substs.all fun s => !finListContains s.var (polyVars s.rhs)

end

end LeanQbe.T.Examples.BRep.Query.Ref
