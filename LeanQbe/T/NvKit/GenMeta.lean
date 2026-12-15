/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.NvKit.Shard

/-!
# Off-TCB Sharding Planner & Lean Source Emitter (`NvKit.GenMeta`)

Pure Lean 4 (`0` `unsafe`, `0` `sorry`, `0` `meta import`, `0` ISA/Kraken imports) offline
generator and call-tree shard planner for `NvKit.Shard`:
- `compileModuleU` / `subsetUTbl`: compiles a `Module` to `UFlat`s + 8-way `UTbl`.
- `diffWTreeWords` / `diffWSlabWords`: fast `O(|diff|)` word-level delta encoder skipping
  identical subtrees via `WTree.beq`, paired with `WSlab.patchWords`.
- `profileUMemo`: exact call-tree profiler counting IR steps, exact fuel, and call boundaries.
- `planShards`: greedy call-tree shard planner splitting subtrees whenever `totalSteps > budget`
  into topologically ordered `ShardPlan` DAGs with memoized `UCallMemo` caches.
- `renderUFlat` / `renderUTbl` / `renderWTree` / `renderWSlab` / `renderShardModule` /
  `renderUTblCertModule`: pure `String` emitters for `#eval`-driven proof-file generation.
-/

set_option autoImplicit false

namespace LeanQbe.T.NvKit

open LeanQbe.T

@[expose] public section

/-! ## 1. Module Compilation & Minimal `UTbl` Construction -/

/-- Compiled untyped function table bundle for a QBE `Module`. -/
structure CompiledUTbl where
  tblD : Nat
  sigs : List SigEntry
  entries : List (Nat × UFlat)
  utbl : UTbl

def minTblDepthAux : Nat → Nat → Nat → Nat
  | 0, _, d => d
  | fuel + 1, n, d =>
    if n ≤ 8 ^ d then d else minTblDepthAux fuel n (d + 1)

/-- Minimum 8-way tree depth `d` such that `n ≤ 8 ^ d`. -/
def minTblDepth (n : Nat) : Nat :=
  minTblDepthAux 16 n 1

def compileFnsAux (sigs : List SigEntry) :
    Nat → List Fn → List (Nat × UFlat) → Except String (List (Nat × UFlat))
  | _, [], acc => .ok acc.reverse
  | idx, fn :: rest, acc =>
    match compileU sigs [] (pushTypes fn.as []) (reifyFunc fn.body) with
    | some uf => compileFnsAux sigs (idx + 1) rest ((idx, uf) :: acc)
    | none => .error s!"compileU failed for fn #{idx} ({fn.name})"

/-- Compile every function of `M` into `UFlat` and assemble an 8-way `UTbl`.
If `tblD = 0`, chooses `minTblDepth M.fns.length`. -/
def compileModuleU (M : Module) (tblD : Nat := 0) : Except String CompiledUTbl := do
  let sigs := M.fns.map Fn.sig
  let d := if tblD == 0 then minTblDepth M.fns.length else tblD
  let entries ← compileFnsAux sigs 0 M.fns []
  return { tblD := d, sigs := sigs, entries := entries, utbl := UTbl.ofList d entries }

/-- Restrict a `CompiledUTbl` to only those `fnId`s listed in `usedIds`. -/
def subsetUTbl (c : CompiledUTbl) (usedIds : List Nat) : CompiledUTbl :=
  let entries := c.entries.filter fun p => usedIds.any (fun id => id == p.1)
  { c with entries := entries, utbl := UTbl.ofList c.tblD entries }

/-! ## 2. Word-Level `WTree` / `WSlab` Delta Differ -/

def wtreeChildren : WTree →
    WTree × WTree × WTree × WTree × WTree × WTree × WTree × WTree
  | .node c0 c1 c2 c3 c4 c5 c6 c7 => (c0, c1, c2, c3, c4, c5, c6, c7)
  | _ => (.zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero)

/-- Compute the sorted list of `(wordIdx, newWord)` differences between `t1` and `t2` at depth `d`,
skipping identical subtrees in `O(1)` via `WTree.beq`. -/
def diffWTreeWords : Nat → Nat → WTree → WTree → List (Nat × Nat)
  | 0, baseWord, t1, t2 =>
    let v1 := WTree.get 0 t1 0
    let v2 := WTree.get 0 t2 0
    if v1 == v2 then [] else [(baseWord, v2)]
  | d + 1, baseWord, t1, t2 =>
    if t1.beq t2 then []
    else
      let (a0, a1, a2, a3, a4, a5, a6, a7) := wtreeChildren t1
      let (b0, b1, b2, b3, b4, b5, b6, b7) := wtreeChildren t2
      let step := 8 ^ d
      diffWTreeWords d (baseWord + 0 * step) a0 b0 ++
      diffWTreeWords d (baseWord + 1 * step) a1 b1 ++
      diffWTreeWords d (baseWord + 2 * step) a2 b2 ++
      diffWTreeWords d (baseWord + 3 * step) a3 b3 ++
      diffWTreeWords d (baseWord + 4 * step) a4 b4 ++
      diffWTreeWords d (baseWord + 5 * step) a5 b5 ++
      diffWTreeWords d (baseWord + 6 * step) a6 b6 ++
      diffWTreeWords d (baseWord + 7 * step) a7 b7

/-- Compute the `(wordIdx, newWord)` patch list turning `sIn` into `sOut` via `WSlab.patchWords`. -/
def diffWSlabWords (sIn sOut : WSlab) : List (Nat × Nat) :=
  diffWTreeWords sIn.depth 0 sIn.tree sOut.tree

/-- Count the number of non-zero 64-bit word leaves stored in a `WTree`. -/
def countNonZeroWords : WTree → Nat
  | .zero => 0
  | .leaf v => if v == 0 then 0 else 1
  | .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    countNonZeroWords c0 + countNonZeroWords c1 + countNonZeroWords c2 + countNonZeroWords c3 +
    countNonZeroWords c4 + countNonZeroWords c5 + countNonZeroWords c6 + countNonZeroWords c7

/-! ## 3. Call-Tree Profiler (`ProfileNode`, `profileUMemo`) -/

/-- Dynamic call-tree profile of one `interpUMemo` function invocation. -/
structure ProfileNode where
  fnId : Nat
  args : List Nat
  memIn : WSlab
  rets : List Nat
  memOut : WSlab
  selfSteps : Nat
  totalSteps : Nat
  fuelUsed : Nat
  children : List ProfileNode

structure ProfileRes where
  rets : List Nat
  memOut : WSlab
  selfSteps : Nat
  totalSteps : Nat
  fuelUsed : Nat
  children : List ProfileNode

def profileUMemoStep (tblD : Nat) (utbl : UTbl)
    (go : List UFrame → List Nat → UFlat → WSlab → Option ProfileRes)
    (ls : List UFrame) (vs : List Nat) (uf : UFlat) (s : WSlab) : Option ProfileRes :=
  match uf with
  | .let1 op a k =>
    match evalUArg vs a with
    | some av =>
      match profileUMemoStep tblD utbl go ls (evalUOp1 op av :: vs) k s with
      | some r => some { r with selfSteps := r.selfSteps + 1, totalSteps := r.totalSteps + 1 }
      | none => none
    | none => none
  | .let2 op a b k =>
    match evalUArg vs a, evalUArg vs b with
    | some av, some bv =>
      match profileUMemoStep tblD utbl go ls (evalUOp2 op av bv :: vs) k s with
      | some r => some { r with selfSteps := r.selfSteps + 1, totalSteps := r.totalSteps + 1 }
      | none => none
    | _, _ => none
  | .let2D op a b k =>
    match evalUArg vs a, evalUArg vs b with
    | some av, some bv =>
      match evalUOp2D op av bv with
      | some rv =>
        match profileUMemoStep tblD utbl go ls (rv :: vs) k s with
        | some r => some { r with selfSteps := r.selfSteps + 1, totalSteps := r.totalSteps + 1 }
        | none => none
      | none => none
    | _, _ => none
  | .let2_2 op a b k =>
    match evalUArg vs a, evalUArg vs b with
    | some av, some bv =>
      let (r0, r1) := evalUOp2R2 op av bv
      match profileUMemoStep tblD utbl go ls (r1 :: r0 :: vs) k s with
      | some r => some { r with selfSteps := r.selfSteps + 1, totalSteps := r.totalSteps + 1 }
      | none => none
    | _, _ => none
  | .let3 op c a b k =>
    match evalUArg vs c, evalUArg vs a, evalUArg vs b with
    | some cv, some av, some bv =>
      match profileUMemoStep tblD utbl go ls (evalUOp3 op cv av bv :: vs) k s with
      | some r => some { r with selfSteps := r.selfSteps + 1, totalSteps := r.totalSteps + 1 }
      | none => none
    | _, _, _ => none
  | .let3_2 op a b c k =>
    match evalUArg vs a, evalUArg vs b, evalUArg vs c with
    | some av, some bv, some cv =>
      let (r0, r1) := evalUOp3R2 op av bv cv
      match profileUMemoStep tblD utbl go ls (r1 :: r0 :: vs) k s with
      | some r => some { r with selfSteps := r.selfSteps + 1, totalSteps := r.totalSteps + 1 }
      | none => none
    | _, _, _ => none
  | .load nb a k =>
    match evalUArg vs a with
    | some av =>
      match s.load nb av with
      | some v =>
        match profileUMemoStep tblD utbl go ls (v :: vs) k s with
        | some r => some { r with selfSteps := r.selfSteps + 1, totalSteps := r.totalSteps + 1 }
        | none => none
      | none => none
    | none => none
  | .store nb v a k =>
    match evalUArg vs v, evalUArg vs a with
    | some vv, some av =>
      match s.store nb av vv with
      | some s' =>
        match profileUMemoStep tblD utbl go ls vs k s' with
        | some r => some { r with selfSteps := r.selfSteps + 1, totalSteps := r.totalSteps + 1 }
        | none => none
      | none => none
    | _, _ => none
  | .call fnId args k =>
    match evalUArgs vs args with
    | some vargs =>
      match UTbl.get tblD utbl fnId with
      | some callee =>
        match go [] (pushListRev vargs []) callee s with
        | some cr =>
          let child : ProfileNode := {
            fnId := fnId, args := vargs, memIn := s, rets := cr.rets, memOut := cr.memOut,
            selfSteps := cr.selfSteps, totalSteps := cr.totalSteps,
            fuelUsed := cr.fuelUsed, children := cr.children
          }
          match profileUMemoStep tblD utbl go ls (pushListRev cr.rets vs) k cr.memOut with
          | some kr =>
            some {
              rets := kr.rets, memOut := kr.memOut,
              selfSteps := kr.selfSteps + 1,
              totalSteps := cr.totalSteps + kr.totalSteps + 1,
              fuelUsed := Nat.max (cr.fuelUsed + 1) kr.fuelUsed,
              children := child :: kr.children
            }
          | none => none
        | none => none
      | none => none
    | none => none
  | .jnz c t e =>
    match evalUArg vs c with
    | some cv =>
      match Nat.beq cv 0 with
      | true =>
        match profileUMemoStep tblD utbl go ls vs e s with
        | some r => some { r with selfSteps := r.selfSteps + 1, totalSteps := r.totalSteps + 1 }
        | none => none
      | false =>
        match profileUMemoStep tblD utbl go ls vs t s with
        | some r => some { r with selfSteps := r.selfSteps + 1, totalSteps := r.totalSteps + 1 }
        | none => none
    | none => none
  | .jump j args =>
    match evalUArgs vs args with
    | some vargs =>
      match lookupULabel ls j with
      | some (b, vs_tgt, ls_tgt) =>
        match go ls_tgt (pushListRev vargs vs_tgt) b s with
        | some r =>
          some {
            r with
            selfSteps := r.selfSteps + 1,
            totalSteps := r.totalSteps + 1,
            fuelUsed := r.fuelUsed + 1
          }
        | none => none
      | none => none
    | none => none
  | .ret vs' =>
    match evalUArgs vs vs' with
    | some rets =>
      some { rets := rets, memOut := s, selfSteps := 1, totalSteps := 1,
             fuelUsed := 1, children := [] }
    | none => none
  | .hlt => none
  | .group bodies k =>
    profileUMemoStep tblD utbl go (⟨bodies, vs⟩ :: ls) vs k s

def profileUMemoAux (tblD : Nat) (utbl : UTbl) :
    Nat → List UFrame → List Nat → UFlat → WSlab → Option ProfileRes :=
  Nat.rec
    (fun _ _ _ _ => none)
    (fun _ go ls vs uf s => profileUMemoStep tblD utbl go ls vs uf s)

/-- Profile a full call to `fnId` on `(args, s)` with fuel budget `maxFuel`. -/
def profileCall (tblD : Nat) (utbl : UTbl) (maxFuel fnId : Nat) (args : List Nat)
    (s : WSlab) : Option ProfileNode :=
  match UTbl.get tblD utbl fnId with
  | none => none
  | some uf =>
    match profileUMemoAux tblD utbl maxFuel [] (pushListRev args []) uf s with
    | none => none
    | some r =>
      some {
        fnId := fnId, args := args, memIn := s, rets := r.rets, memOut := r.memOut,
        selfSteps := r.selfSteps, totalSteps := r.totalSteps,
        fuelUsed := r.fuelUsed, children := r.children
      }

def insertUniqueNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if x == y then y :: ys
    else if x < y then x :: y :: ys
    else y :: insertUniqueNat x ys

def collectUsedAux : Nat → ProfileNode → List Nat → List Nat
  | 0, _, acc => acc
  | fuel + 1, ⟨fnId, _, _, _, _, _, _, _, children⟩, acc =>
    children.foldl (fun a c => collectUsedAux fuel c a) (insertUniqueNat fnId acc)

/-- Sorted deduplicated list of all `fnId`s executed in a profiled call tree. -/
def collectUsedFns (root : ProfileNode) : List Nat :=
  collectUsedAux (root.fuelUsed + 2) root []

/-! ## 4. Greedy Call-Tree Shard Planner (`ShardPlan`, `planShards`) -/

/-- Specification of one checkpointed `interpUMemo` shard in a topological DAG. -/
structure ShardPlan where
  id : Nat
  fnId : Nat
  fnName : String
  args : List Nat
  memIn : WSlab
  rets : List Nat
  memOut : WSlab
  fuel : Nat
  steps : Nat
  deps : List Nat
  cache : List UCallMemo

def sigName (sigs : List SigEntry) (fnId : Nat) : String :=
  match sigs[fnId]? with
  | some (name, _, _) => name
  | none => s!"fn_{fnId}"

def insertByStepsDesc (item : Nat × ProfileNode) :
    List (Nat × ProfileNode) → List (Nat × ProfileNode)
  | [] => [item]
  | h :: t =>
    if item.2.totalSteps ≥ h.2.totalSteps then item :: h :: t
    else h :: insertByStepsDesc item t

def sortChildrenDesc (cs : List ProfileNode) : List (Nat × ProfileNode) :=
  let rec go (idx : Nat) : List ProfileNode → List (Nat × ProfileNode)
    | [] => []
    | c :: rest => insertByStepsDesc (idx, c) (go (idx + 1) rest)
  go 0 cs

def pickOffloadIndices (budget : Nat) :
    Nat → List (Nat × ProfileNode) → List Nat → Nat × List Nat
  | rem, [], picked => (rem, picked)
  | rem, (idx, child) :: rest, picked =>
    if rem ≤ budget then (rem, picked)
    else if child.totalSteps ≤ 1 then (rem, picked)
    else
      let saved := child.totalSteps - 1
      pickOffloadIndices budget (rem - saved) rest (idx :: picked)

def nodeToMemo (n : ProfileNode) : UCallMemo :=
  { fnId := n.fnId, args := n.args, memIn := n.memIn, rets := n.rets, memOut := n.memOut }

def planNode (sigs : List SigEntry) (budget : Nat) :
    Nat → ProfileNode → Nat → List ShardPlan → Nat × Nat × List ShardPlan
  | 0, node, nextId, acc =>
    let sp : ShardPlan := {
      id := nextId, fnId := node.fnId, fnName := sigName sigs node.fnId,
      args := node.args, memIn := node.memIn, rets := node.rets, memOut := node.memOut,
      fuel := node.fuelUsed + 1, steps := node.totalSteps, deps := [], cache := []
    }
    (nextId, nextId + 1, acc ++ [sp])
  | depth + 1, node, nextId, acc =>
    if node.totalSteps ≤ budget || node.children.isEmpty then
      let sp : ShardPlan := {
        id := nextId, fnId := node.fnId, fnName := sigName sigs node.fnId,
        args := node.args, memIn := node.memIn, rets := node.rets, memOut := node.memOut,
        fuel := node.fuelUsed + 1, steps := node.totalSteps, deps := [], cache := []
      }
      (nextId, nextId + 1, acc ++ [sp])
    else
      let sorted := sortChildrenDesc node.children
      let (remSteps, offIdxs) := pickOffloadIndices budget node.totalSteps sorted []
      let init : Nat × List Nat × List UCallMemo × Nat × List ShardPlan :=
        (0, [], [], nextId, acc)
      let (_, depsRev, cacheRev, nextId', acc') :=
        node.children.foldl (fun (idx, deps, cache, nid, a) c =>
          if offIdxs.any (fun k => k == idx) then
            let (cid, nid1, a1) := planNode sigs budget depth c nid a
            (idx + 1, cid :: deps, nodeToMemo c :: cache, nid1, a1)
          else
            (idx + 1, deps, cache, nid, a)) init
      let sp : ShardPlan := {
        id := nextId', fnId := node.fnId, fnName := sigName sigs node.fnId,
        args := node.args, memIn := node.memIn, rets := node.rets, memOut := node.memOut,
        fuel := node.fuelUsed + 1, steps := remSteps,
        deps := depsRev.reverse, cache := cacheRev.reverse
      }
      (nextId', nextId' + 1, acc' ++ [sp])

/-- Partition a profiled call tree into topologically ordered `ShardPlan`s targeting at most
`budget` IR steps per shard. The final shard in the returned list proves `root`. -/
def planShards (sigs : List SigEntry) (budget : Nat) (root : ProfileNode) : List ShardPlan :=
  (planNode sigs budget (root.fuelUsed + 2) root 1 []).2.2

/-! ## 5. Pure Lean 4 Source Emitters (`render*`) -/

def renderWidth : UWidth → String
  | .w8 => ".w8" | .w16 => ".w16" | .w32 => ".w32" | .w64 => ".w64"

def renderCmpOp : CmpOp → String
  | .eq => ".eq" | .ne => ".ne" | .ult => ".ult" | .ule => ".ule"
  | .ugt => ".ugt" | .uge => ".uge" | .slt => ".slt" | .sle => ".sle"
  | .sgt => ".sgt" | .sge => ".sge"

def renderUArg : UArg → String
  | .var i => s!"(.var {i})"
  | .imm v => s!"(.imm {v})"

def renderUOp1 : UOp1 → String
  | .id => ".id" | .bnot => ".bnot"
  | .neg w => s!"(.neg {renderWidth w})"
  | .not w => s!"(.not {renderWidth w})"
  | .trunc w => s!"(.trunc {renderWidth w})"
  | .sext a b => s!"(.sext {renderWidth a} {renderWidth b})"
  | .bswap w => s!"(.bswap {renderWidth w})"
  | .clz w => s!"(.clz {renderWidth w})"
  | .ctz w => s!"(.ctz {renderWidth w})"
  | .popcnt w => s!"(.popcnt {renderWidth w})"

def renderUOp2 : UOp2 → String
  | .fst => ".fst" | .and => ".and" | .or => ".or" | .xor => ".xor" | .udiv0 => ".udiv0"
  | .add w => s!"(.add {renderWidth w})" | .sub w => s!"(.sub {renderWidth w})"
  | .mul w => s!"(.mul {renderWidth w})" | .shl w => s!"(.shl {renderWidth w})"
  | .lshr w => s!"(.lshr {renderWidth w})" | .ashr w => s!"(.ashr {renderWidth w})"
  | .rotl w => s!"(.rotl {renderWidth w})" | .rotr w => s!"(.rotr {renderWidth w})"
  | .sdiv0 w => s!"(.sdiv0 {renderWidth w})"
  | .cmp o w => s!"(.cmp {renderCmpOp o} {renderWidth w})"
  | .bcmp o => s!"(.bcmp {renderCmpOp o})"

def renderUOp2D : UOp2D → String
  | .udiv => ".udiv" | .urem => ".urem"
  | .sdiv w => s!"(.sdiv {renderWidth w})"
  | .srem w => s!"(.srem {renderWidth w})"

def renderUOp2R2 : UOp2R2 → String
  | .umulw w => s!"(.umulw {renderWidth w})"

def renderUOp3 : UOp3 → String
  | .select => ".select"

def renderUOp3R2 : UOp3R2 → String
  | .addc w => s!"(.addc {renderWidth w})"
  | .subb w => s!"(.subb {renderWidth w})"

def renderList (xs : List String) : String :=
  "[" ++ String.intercalate ", " xs ++ "]"

def renderUArgs (xs : List UArg) : String :=
  renderList (xs.map renderUArg)

def renderNatList (xs : List Nat) : String :=
  renderList (xs.map toString)

mutual
/-- Render a `UFlat` term as compact Lean 4 source syntax. -/
def renderUFlat : UFlat → String
  | .let1 op a k => s!"(.let1 {renderUOp1 op} {renderUArg a} {renderUFlat k})"
  | .let2 op a b k => s!"(.let2 {renderUOp2 op} {renderUArg a} {renderUArg b} {renderUFlat k})"
  | .let2D op a b k =>
    s!"(.let2D {renderUOp2D op} {renderUArg a} {renderUArg b} {renderUFlat k})"
  | .let2_2 op a b k =>
    s!"(.let2_2 {renderUOp2R2 op} {renderUArg a} {renderUArg b} {renderUFlat k})"
  | .let3 op c a b k =>
    s!"(.let3 {renderUOp3 op} {renderUArg c} {renderUArg a} {renderUArg b} {renderUFlat k})"
  | .let3_2 op a b c k =>
    s!"(.let3_2 {renderUOp3R2 op} {renderUArg a} {renderUArg b} {renderUArg c} {renderUFlat k})"
  | .load nb a k => s!"(.load {nb} {renderUArg a} {renderUFlat k})"
  | .store nb v a k => s!"(.store {nb} {renderUArg v} {renderUArg a} {renderUFlat k})"
  | .call id args k => s!"(.call {id} {renderUArgs args} {renderUFlat k})"
  | .jnz c t e => s!"(.jnz {renderUArg c} {renderUFlat t} {renderUFlat e})"
  | .jump j args => s!"(.jump {j} {renderUArgs args})"
  | .ret vs => s!"(.ret {renderUArgs vs})"
  | .hlt => ".hlt"
  | .group bodies k => s!"(.group {renderUFlatList bodies} {renderUFlat k})"

def renderUFlatList : List UFlat → String
  | xs => renderList (renderUFlatElems xs)

def renderUFlatElems : List UFlat → List String
  | [] => []
  | x :: xs => renderUFlat x :: renderUFlatElems xs
end

/-- Render a `WTree` literal as Lean 4 source syntax. -/
def renderWTree : WTree → String
  | .zero => ".zero"
  | .leaf v => s!"(.leaf {v})"
  | .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    s!"(.node {renderWTree c0} {renderWTree c1} {renderWTree c2} {renderWTree c3} " ++
    s!"{renderWTree c4} {renderWTree c5} {renderWTree c6} {renderWTree c7})"

/-- Render a `WSlab` literal as Lean 4 source syntax. -/
def renderWSlab (s : WSlab) : String :=
  s!"(\{ base := {s.base}, depth := {s.depth}, len := {s.len}, " ++
  s!"tree := {renderWTree s.tree} } : WSlab)"

/-- Render `sOut` as a compact `WSlab.patchWords` delta from `sInExpr` when smaller than a full
`WTree` literal, otherwise as a full `WSlab` literal. -/
def renderDeltaWSlab (sInExpr : String) (sIn sOut : WSlab) : String :=
  if sIn.base == sOut.base && sIn.depth == sOut.depth && sIn.len == sOut.len then
    let deltas := diffWSlabWords sIn sOut
    if deltas.length * 2 < countNonZeroWords sOut.tree then
      let ps := renderList (deltas.map fun p => s!"({p.1}, {p.2})")
      s!"({sInExpr}.patchWords {ps})"
    else
      renderWSlab sOut
  else
    renderWSlab sOut

/-- Render an 8-way `UTbl` referencing per-function leaf names `leafPrefix ++ toString fnId`. -/
def renderUTblRef (leafPrefix : String) : Nat → Nat → UTbl → String
  | _, _, .empty => ".empty"
  | _, base, .leaf _ => s!"(.leaf {leafPrefix}{base})"
  | d + 1, base, .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    let step := 8 ^ d
    s!"(.node {renderUTblRef leafPrefix d (base + 0 * step) c0} " ++
    s!"{renderUTblRef leafPrefix d (base + 1 * step) c1} " ++
    s!"{renderUTblRef leafPrefix d (base + 2 * step) c2} " ++
    s!"{renderUTblRef leafPrefix d (base + 3 * step) c3} " ++
    s!"{renderUTblRef leafPrefix d (base + 4 * step) c4} " ++
    s!"{renderUTblRef leafPrefix d (base + 5 * step) c5} " ++
    s!"{renderUTblRef leafPrefix d (base + 6 * step) c6} " ++
    s!"{renderUTblRef leafPrefix d (base + 7 * step) c7})"
  | 0, _, .node _ _ _ _ _ _ _ _ => ".empty"

/-- Render a structural `UTblOkAt` proof term referencing per-leaf theorems
`okPrefix ++ toString fnId`. -/
def renderUTblOkAtProof (okPrefix : String) : Nat → Nat → UTbl → String
  | d, base, .empty => s!"(.empty {d} {base})"
  | _, base, .leaf _ => s!"{okPrefix}{base}"
  | d + 1, base, .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    let step := 8 ^ d
    s!"(.node {renderUTblOkAtProof okPrefix d (base + 0 * step) c0} " ++
    s!"{renderUTblOkAtProof okPrefix d (base + 1 * step) c1} " ++
    s!"{renderUTblOkAtProof okPrefix d (base + 2 * step) c2} " ++
    s!"{renderUTblOkAtProof okPrefix d (base + 3 * step) c3} " ++
    s!"{renderUTblOkAtProof okPrefix d (base + 4 * step) c4} " ++
    s!"{renderUTblOkAtProof okPrefix d (base + 5 * step) c5} " ++
    s!"{renderUTblOkAtProof okPrefix d (base + 6 * step) c6} " ++
    s!"{renderUTblOkAtProof okPrefix d (base + 7 * step) c7})"
  | 0, _, .node _ _ _ _ _ _ _ _ => "(.empty 0 0)"

/-- Render a standalone Lean 4 shard module proving `interpUMemo ... = some (rets, sOut)` via
`t_kernel_rfl` and exporting its `USlabRun` theorem. -/
def renderShardModule (modName tblImport modExpr sigsExpr utblExpr : String)
    (tblD : Nat) (depImports : List String) (sp : ShardPlan) : String :=
  let impLines := (tblImport :: depImports).map fun m => s!"public import {m}"
  let depCache := renderList (sp.deps.map fun d => s!"shard{d}Memo")
  let runProofLines : List String :=
    match sp.deps with
    | [] =>
      [ s!"      shard{sp.id}Args shard{sp.id}In shard{sp.id}Rets shard{sp.id}Out :="
      , s!"  USlabRun.of_interpUMemo_nil utbl_compiles (fnId := {sp.fnId}) rfl rfl"
      , s!"    shard{sp.id}_eval"
      ]
    | [d] =>
      [ s!"      shard{sp.id}Args shard{sp.id}In shard{sp.id}Rets shard{sp.id}Out :="
      , s!"  USlabRun.of_interpUMemo_singleton utbl_compiles (e := shard{d}Memo)"
      , s!"    rfl shard{d}_run (fnId := {sp.fnId}) rfl rfl shard{sp.id}_eval"
      ]
    | _ =>
      let pats := String.intercalate " | " (sp.deps.map fun _ => "rfl")
      let tactics := sp.deps.map fun d =>
        s!"  · cases hsig; exact shard{d}_run"
      [ s!"      shard{sp.id}Args shard{sp.id}In shard{sp.id}Rets shard{sp.id}Out := by"
      , s!"  refine USlabRun.of_interpUMemo utbl_compiles (cache := {depCache})"
      , s!"    ?_ rfl rfl shard{sp.id}_eval"
      , "  intro e he f as bs hsig"
      , "  simp only [List.mem_cons, List.not_mem_nil, or_false] at he"
      , s!"  rcases he with {pats}"
      ] ++ tactics
  let lines : List String := [
    "module",
    "",
    "public import LeanQbe.T.NvKit.Shard",
    "import LeanQbe.T.FlatLemmas"
  ] ++ impLines ++ [
    "",
    "set_option autoImplicit false",
    s!"namespace {modName}",
    "open LeanQbe.T LeanQbe.T.NvKit",
    "",
    "public section",
    "",
    s!"@[expose] noncomputable def shard{sp.id}Args : List Nat := {renderNatList sp.args}",
    s!"@[expose] noncomputable def shard{sp.id}Rets : List Nat := {renderNatList sp.rets}",
    s!"@[expose] noncomputable def shard{sp.id}In : WSlab := {renderWSlab sp.memIn}",
    s!"@[expose] noncomputable def shard{sp.id}Out : WSlab := " ++
      renderDeltaWSlab s!"shard{sp.id}In" sp.memIn sp.memOut,
    s!"@[expose] noncomputable def shard{sp.id}Memo : UCallMemo :=",
    s!"  \{ fnId := {sp.fnId}, args := shard{sp.id}Args, memIn := shard{sp.id}In,",
    s!"    rets := shard{sp.id}Rets, memOut := shard{sp.id}Out }",
    "",
    s!"private theorem shard{sp.id}_eval :",
    s!"    interpUMemo {tblD} {utblExpr} {depCache} {sp.fuel} []",
    s!"      (pushListRev shard{sp.id}Args []) (UTbl.get {tblD} {utblExpr} {sp.fnId} |>.getD .hlt)",
    s!"      shard{sp.id}In = some (shard{sp.id}Rets, shard{sp.id}Out) := by",
    "  t_kernel_rfl",
    "",
    s!"theorem shard{sp.id}_run :",
    s!"    USlabRun {modExpr} \"{sp.fnName}\" (({sigsExpr})[{sp.fnId}]?.getD (\"\", [], [])).2.1",
    s!"      (({sigsExpr})[{sp.fnId}]?.getD (\"\", [], [])).2.2"
  ] ++ runProofLines ++ [
    "",
    "end",
    s!"end {modName}"
  ]
  String.intercalate "\n" lines ++ "\n"

/-! ## 6. Suite-Parametric Formatting, Multi-Run Planning & Certificate Emitters -/

/-- Standard Apache-2.0 file header for generated `NvKit` modules. -/
def nvLicenseHeader : String := String.intercalate "\n"
  [ "/-"
  , "Copyright (c) 2026 LeanQbe Contributors. All rights reserved."
  , "Released under Apache 2.0 license as described in the file LICENSE."
  , "-/" ]

/-- Split an overlong single token (such as deep `))))...` paren tails) into chunks of at most
`limit` characters so emitted lines obey the 100-column limit. -/
def splitLongToken (limit : Nat) (tok : String) : List String :=
  let rec go (fuel : Nat) (cs : List Char) (acc : List String) : List String :=
    match fuel, cs with
    | 0, _ | _, [] => acc.reverse
    | fuel' + 1, _ =>
      let chunk := cs.take limit
      let rest := cs.drop limit
      go fuel' rest (String.ofList chunk :: acc)
  let cs := tok.toList
  if cs.length ≤ limit || limit == 0 then [tok]
  else go (cs.length + 1) cs []

/-- Word-wrap a space-separated expression to fit within `maxCol` columns with `indent`. -/
def wrapExpr (indent : String) (maxCol : Nat) (text : String) : String :=
  let limit := maxCol - indent.length
  let tokens := (text.splitOn " ").flatMap (splitLongToken limit)
  let init : List String × String := ([], "")
  let (linesRev, cur) := tokens.foldl (fun (acc, line) tok =>
    if line.isEmpty then
      (acc, indent ++ tok)
    else if line.length + 1 + tok.length ≤ maxCol then
      (acc, line ++ " " ++ tok)
    else
      (line :: acc, indent ++ tok)) init
  let all := if cur.isEmpty then linesRev.reverse else (cur :: linesRev).reverse
  String.intercalate "\n" all

/-- Render a QBEIR `Ty` as concise Lean 4 syntax. -/
def renderTy : Ty → String
  | .bool => ".bool"
  | .bits 8 => "i8"
  | .bits 16 => "i16"
  | .bits 32 => "i32"
  | .bits 64 => "i64"
  | .bits n => s!"(.bits {n})"
  | .float .h => "(.float .h)"
  | .float .s => "(.float .s)"
  | .float .d => "(.float .d)"
  | .float .q => "(.float .q)"
  | .pair a b => s!"(.pair {renderTy a} {renderTy b})"

def renderTyList (ts : List Ty) : String :=
  renderList (ts.map renderTy)

def renderSigEntry (se : SigEntry) : String :=
  s!"(\"{se.1}\", {renderTyList se.2.1}, {renderTyList se.2.2})"

/-- Render a 64-bit unsigned `Nat` as uppercase `0x...` hex. -/
def toHex64 (n : Nat) : String :=
  let digits : Array Char := #['0','1','2','3','4','5','6','7','8','9','A','B','C','D','E','F']
  let rec go (fuel v : Nat) (acc : List Char) : List Char :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
      if v == 0 then acc
      else go fuel' (v / 16) (digits[v % 16]! :: acc)
  let cs := go 16 n []
  let body := if cs.isEmpty then "0" else String.ofList cs
  "0x" ++ body

/-- Source-module position of a function inside a concatenated `Module.fns` list. -/
structure FnLoc where
  fnId : Nat
  modName : String
  localIdx : Nat
  fn : Fn

/-- Build the global `FnLoc` index from ordered `(subModuleName, fns)` source segments. -/
def buildFnLocs (mods : List (String × List Fn)) : Array FnLoc :=
  let (_, rev) := mods.foldl (fun (gid, acc) (mName, fns) =>
    let (gid', _, acc') := fns.foldl (fun (g, li, a) fn =>
      (g + 1, li + 1, { fnId := g, modName := mName, localIdx := li, fn := fn } :: a))
      (gid, 0, acc)
    (gid', acc')) (0, [])
  rev.reverse.toArray

def findFnIdByName (locs : Array FnLoc) (name : String) : Option FnLoc :=
  locs.find? fun l => l.fn.name == name

/-- Cached `WSlab` reference used to deduplicate identical pre/post slabs across shards. -/
structure SlabRef where
  expr : String
  impMod : Option String
  slab : WSlab

def findMatchingSlab (known : List SlabRef) (target : WSlab) : Option SlabRef :=
  known.find? fun r => r.slab.beq target

def addUniqueStr (xs : List String) (x : String) : List String :=
  if xs.contains x then xs else xs ++ [x]

/-- Union two sorted deduplicated `Nat` lists. -/
def unionUsedFns (a b : List Nat) : List Nat :=
  b.foldl (fun acc x => insertUniqueNat x acc) a

/-- Greedily partition leaf text blocks within byte and line limits. -/
def partitionLeaves (maxBytes maxLines : Nat) (items : List String) :
    List (List String) :=
  let rec go (rem : List String) (cur : List String) (curBytes curLines : Nat)
      (acc : List (List String)) : List (List String) :=
    match rem with
    | [] =>
      let acc' := if cur.isEmpty then acc else cur.reverse :: acc
      acc'.reverse
    | item :: rest =>
      let iBytes := item.utf8ByteSize + 2
      let iLines := (item.splitOn "\n").length + 1
      if !cur.isEmpty && (curBytes + iBytes > maxBytes || curLines + iLines > maxLines) then
        go rest [item] iBytes iLines (cur.reverse :: acc)
      else
        go rest (item :: cur) (curBytes + iBytes) (curLines + iLines) acc
  go items [] 0 0 []

/-- Declarative configuration for generating `NvKit.Shard` certificates for any QBE suite. -/
structure NvSuiteCfg where
  nsName : String
  modImport : String
  openModules : List String := []
  sigsExtraOpens : List String := []
  srcPrefix : String := "Src."
  modExpr : String
  modDisp : String := ""
  modWfExpr : String
  sigsName : String := "suiteSigs"
  utblName : String := "suiteUTbl"
  selfThmName : String := "suiteFns_self"
  title : String := "NvKit Certificate"
  shortNs : String := ""
  suiteLabel : String := ""
  noProofTag : String := ""
  shardNoProofTag : String := "Proof.*"
  shardTitlePfx : String := "Checkpointed Shard"
  runDesc : String := ""
  /-- Optional pre-materialized `TFlatFn` import & symbol prefix (e.g. `ariscaFlatMod.flat.f`)
  to emit 1-line `compileU` leaf definitions instead of literal `UFlat` trees. -/
  flatImport? : Option String := none
  flatFnPrefix? : Option String := none

/-- One concrete profiled run inside a suite certificate. -/
structure NvRunSpec where
  runName : String
  fnName : String
  args : List Nat
  initSlab : WSlab
  initExpr : String
  initImport? : Option String := none
  expectedRets : List Nat
  budget : Nat := 12000
  maxFuel : Nat := 4096
  /-- Optional read-only prefix check `(baseBvExpr, roLen, roBytesExpr)` emitted inside the
  certificate module so `OutSlab` can remain opaque in the public `.olean`. -/
  roCheck? : Option (String × Nat × String) := none

/-- Render a suite-parametric `Sigs.lean` module with O(1) prefix membership proofs. -/
def renderSuiteSigsFile (cfg : NvSuiteCfg) (sigs : List SigEntry)
    (mods : List (String × List Fn)) : String :=
  let sigBody := wrapExpr "  " 99 (renderList (sigs.map renderSigEntry))
  let modArr := mods.toArray
  let nMods := modArr.size
  let pfxLines := (List.range nMods).map fun i =>
    let mName := modArr[i]!.1
    if i == 0 then
      s!"private abbrev pfx_0 : List Fn := {cfg.srcPrefix}{mName}.fns"
    else
      s!"private abbrev pfx_{i} : List Fn := pfx_{i - 1} ++ {cfg.srcPrefix}{mName}.fns"
  let lastIdx := nMods - 1
  let rec mkMemLines (i : Nat) (acc : List String) : List String :=
    match i with
    | 0 =>
      let mName := modArr[0]!.1
      let line :=
        s!"theorem mem_of_{mName} : ∀ f ∈ {cfg.srcPrefix}{mName}.fns, " ++
        s!"f ∈ {cfg.modExpr}.fns := prefix_0"
      (line :: acc).reverse
    | i' + 1 =>
      let mName := modArr[i' + 1]!.1
      let prevThm := if i' + 1 == lastIdx then cfg.selfThmName else s!"prefix_{i' + 1}"
      let memLine :=
        s!"theorem mem_of_{mName} : ∀ f ∈ {cfg.srcPrefix}{mName}.fns, " ++
        s!"f ∈ {cfg.modExpr}.fns := sub_r {prevThm}"
      let pfxLine :=
        s!"private theorem prefix_{i'} : ∀ f ∈ pfx_{i'}, " ++
        s!"f ∈ {cfg.modExpr}.fns := sub_l {prevThm}"
      mkMemLines i' (pfxLine :: memLine :: acc)
  let memLines := if nMods == 0 then [] else mkMemLines lastIdx []
  let allOpens := (cfg.sigsExtraOpens ++ cfg.openModules).map fun m => s!"open {m}"
  let dispMod := if cfg.modDisp.isEmpty then cfg.modExpr else cfg.modDisp
  let nsTag := if cfg.shortNs.isEmpty then cfg.title else s!"{cfg.shortNs}.Sigs"
  let docLines :=
    if cfg.noProofTag.isEmpty then
      [ s!"# Literal Signature Table & Membership Bridges ({cfg.title})" ]
    else
      [ s!"# Literal Signature Table & Membership Bridges for `{dispMod}` (`{nsTag}`)"
      , ""
      , s!"Zero `{cfg.noProofTag}` imports (`<= std3`, arch-free)." ]
  let lines : List String :=
    [ nvLicenseHeader
    , "module"
    , ""
    , "public import LeanQbe.T.NvKit.Shard"
    , s!"public import {cfg.modImport}"
    , "import LeanQbe.T.NvKit.SigsCommon"
    , ""
    , "/-!" ] ++ docLines ++
    [ "-/"
    , ""
    , "set_option autoImplicit false"
    , ""
    , s!"namespace {cfg.nsName}"
    , ""
    , "open LeanQbe.T"
    , "open LeanQbe.T.NvKit" ] ++ allOpens ++
    [ ""
    , "public section"
    , ""
    , s!"/-- Literal `{sigs.length}`-entry signature table matching `{dispMod}.fns` 1-to-1. -/"
    , s!"@[expose] def {cfg.sigsName} : List SigEntry :="
    , sigBody
    , "" ] ++ pfxLines ++
    [ ""
    , s!"private theorem {cfg.selfThmName} : ∀ f ∈ pfx_{lastIdx}, f ∈ {cfg.modExpr}.fns :="
    , "  fun _ hf => hf"
    , "" ] ++ memLines ++
    [ ""
    , "/-- Certify one `UTblOkAt` leaf from `xs[localIdx]? = some fn` " ++
        "and a kernel `compileU` check. -/"
    , "theorem utbl_leaf_of_src {xs : List Fn} {localIdx fnId : Nat} {fn : Fn} {uf : UFlat}"
    , s!"    (hsub : ∀ f ∈ xs, f ∈ {cfg.modExpr}.fns)"
    , "    (hget : xs[localIdx]? = some fn)"
    , s!"    (hsig : {cfg.sigsName}[fnId]? = some fn.sig)"
    , s!"    (hcomp : compileU {cfg.sigsName} [] (pushTypes fn.as []) " ++
        "(reifyFunc fn.body) = some uf) :"
    , s!"    UTblOkAt {cfg.modExpr} {cfg.sigsName} 0 fnId (.leaf uf) :="
    , s!"  utbl_leaf_of_sub (fun _ h => h) {cfg.modWfExpr} hsub hget hsig hcomp"
    , ""
    , "end"
    , ""
    , s!"end {cfg.nsName}" ]
  String.intercalate "\n" lines ++ "\n"

/-- Render one `uf_<id>` + `ok_<id>` pair using `utbl_leaf_of_src`. -/
def renderSuiteLeafEntry (cfg : NvSuiteCfg) (loc : FnLoc) (uf : UFlat) : String :=
  let body := wrapExpr "  " 99 (renderUFlat uf)
  String.intercalate "\n"
    [ s!"/-- `UFlat` for `{loc.fn.name}` (id {loc.fnId}, " ++
        s!"`{cfg.srcPrefix}{loc.modName}[{loc.localIdx}]`). -/"
    , s!"@[expose] noncomputable def uf_{loc.fnId} : UFlat :="
    , body
    , ""
    , s!"theorem ok_{loc.fnId} : UTblOkAt {cfg.modExpr} {cfg.sigsName} 0 {loc.fnId} " ++
        s!"(.leaf uf_{loc.fnId}) :="
    , s!"  utbl_leaf_of_src (localIdx := {loc.localIdx}) mem_of_{loc.modName} " ++
        "rfl rfl (by t_kernel_rfl)" ]

/-- Render a suite-parametric `UTblLeaf<k>.lean` partition module. -/
def renderSuiteLeafFile (cfg : NvSuiteCfg) (sigsImport : String) (partIdx : Nat)
    (entries : List String) : String :=
  let openLines := cfg.openModules.map fun m => s!"open {m}"
  let lblPfx := if cfg.suiteLabel.isEmpty then "" else s!"{cfg.suiteLabel} "
  let nsTag := if cfg.shortNs.isEmpty then cfg.title else s!"{cfg.shortNs}.UTblLeaf{partIdx}"
  let docLines :=
    if cfg.noProofTag.isEmpty then
      [ s!"# {lblPfx}`UTbl` Leaf Certification Partition {partIdx} (`{nsTag}`)" ]
    else
      [ s!"# {lblPfx}`UTbl` Leaf Certification Partition {partIdx} (`{nsTag}`)"
      , ""
      , s!"Certifies {entries.length} pre-compiled `UFlat` leaves via " ++
          "`utbl_leaf_of_src` + `t_kernel_rfl`"
      , s!"(`0` `{cfg.noProofTag}` imports, `<= std3`)." ]
  let header : List String :=
    [ nvLicenseHeader
    , "module"
    , ""
    , s!"public import {sigsImport}"
    , "import LeanQbe.T.FlatLemmas"
    , ""
    , "/-!" ] ++ docLines ++
    [ "-/"
    , ""
    , "set_option autoImplicit false"
    , ""
    , s!"namespace {cfg.nsName}"
    , ""
    , "open LeanQbe.T"
    , "open LeanQbe.T.NvKit" ] ++ openLines ++
    [ ""
    , "public section"
    , "" ]
  let footer : List String :=
    [ ""
    , "end"
    , ""
    , s!"end {cfg.nsName}" ]
  String.intercalate "\n" header ++ "\n" ++ String.intercalate "\n\n" entries ++ "\n" ++
    String.intercalate "\n" footer ++ "\n"

/-- Render a suite-parametric `UTbl.lean` assembly module. -/
def renderSuiteUTblFile (cfg : NvSuiteCfg) (sigsImport leafModPrefix : String)
    (numLeafParts numUsed tblD : Nat) (utbl : UTbl) : String :=
  let leafImps := (List.range numLeafParts).map fun i =>
    s!"public import {leafModPrefix}{i + 1}"
  let openLines := cfg.openModules.map fun m => s!"open {m}"
  let utblBody := wrapExpr "  " 99 (renderUTblRef "uf_" tblD 0 utbl)
  let okBody := wrapExpr "  " 99 (renderUTblOkAtProof "ok_" tblD 0 utbl)
  let dispMod := if cfg.modDisp.isEmpty then cfg.modExpr else cfg.modDisp
  let nsTag := if cfg.shortNs.isEmpty then cfg.title else s!"{cfg.shortNs}.UTbl"
  let lblMid := if cfg.suiteLabel.isEmpty then "functions" else s!"{cfg.suiteLabel} functions"
  let runTail := if cfg.runDesc.isEmpty then "" else s!" executed by {cfg.runDesc}"
  let lines : List String :=
    [ nvLicenseHeader
    , "module"
    , ""
    , s!"public import {sigsImport}" ] ++ leafImps ++
    [ ""
    , "/-!"
    , s!"# Certified {numUsed}-Fn 8-Way `UTbl` for `{dispMod}` (`{nsTag}`)"
    , ""
    , s!"Assembles `{cfg.utblName}` from the {numLeafParts} leaf certification partitions " ++
        "and proves"
    , s!"`{cfg.utblName}_compiles : UTblCompiles {cfg.modExpr} {tblD} {cfg.sigsName} " ++
        s!"{cfg.utblName}` (`<= std3`, `0` hyps)."
    , "-/"
    , ""
    , "set_option autoImplicit false"
    , ""
    , s!"namespace {cfg.nsName}"
    , ""
    , "open LeanQbe.T"
    , "open LeanQbe.T.NvKit" ] ++ openLines ++
    [ ""
    , "public section"
    , ""
    , s!"/-- Depth-{tblD} 8-way `UTbl` covering all {numUsed} {lblMid}{runTail}. -/"
    , s!"@[expose] noncomputable def {cfg.utblName} : UTbl :="
    , utblBody
    , ""
    , s!"/-- Structural `UTblOkAt` proof assembling all {numUsed} certified leaves. -/"
    , s!"theorem {cfg.utblName}_okAt : " ++
        s!"UTblOkAt {cfg.modExpr} {cfg.sigsName} {tblD} 0 {cfg.utblName} :="
    , okBody
    , ""
    , s!"/-- Zero-hypothesis `UTblCompiles` certificate for `{cfg.utblName}`. -/"
    , s!"theorem {cfg.utblName}_compiles : " ++
        s!"UTblCompiles {cfg.modExpr} {tblD} {cfg.sigsName} {cfg.utblName} :="
    , s!"  utblCompiles_of_okAt {cfg.utblName}_okAt"
    , ""
    , "end"
    , ""
    , s!"end {cfg.nsName}" ]
  String.intercalate "\n" lines ++ "\n"

/-- Render a suite-parametric `Shard<k>.lean` module with cross-shard `SlabRef` deduplication. -/
def renderSuiteShardFile (cfg : NvSuiteCfg) (utblImport shardModPrefix : String)
    (tblD : Nat) (sigs : List SigEntry) (known : List SlabRef) (sp : ShardPlan) :
    String × List SlabRef :=
  let (inExpr, inImps) :=
    match findMatchingSlab known sp.memIn with
    | some ref =>
      let imps := match ref.impMod with | some m => [m] | none => []
      (ref.expr, imps)
    | none => (wrapExpr "  " 99 (renderWSlab sp.memIn), [])
  let (outExpr, outImp?) :=
    if sp.memOut.beq sp.memIn then (s!"shard{sp.id}In", none)
    else
      match findMatchingSlab known sp.memOut with
      | some ref => (ref.expr, ref.impMod)
      | none =>
        (wrapExpr "  " 99 (renderDeltaWSlab s!"shard{sp.id}In" sp.memIn sp.memOut), none)
  let impsWithDeps := sp.deps.foldl (fun acc d =>
    addUniqueStr acc s!"{shardModPrefix}{d}") inImps
  let depImps := match outImp? with
    | some m => addUniqueStr impsWithDeps m
    | none => impsWithDeps
  let impLines :=
    (s!"public import {utblImport}" :: depImps.map (fun m => s!"public import {m}")) ++
    ["import LeanQbe.T.FlatLemmas"]
  let depCache := renderList (sp.deps.map fun d => s!"shard{d}Memo")
  let sig := sigs[sp.fnId]?.getD (sp.fnName, [], [])
  let asStr := renderTyList sig.2.1
  let rsStr := renderTyList sig.2.2
  let openLines := cfg.openModules.map fun m => s!"open {m}"
  let runProof : List String :=
    if sp.deps.isEmpty then
      [ s!"  USlabRun.of_interpUMemo {cfg.utblName}_compiles (cache := []) (fnId := {sp.fnId})"
      , s!"    (fun _ h => by cases h) rfl rfl shard{sp.id}_eval" ]
    else
      let pats := String.intercalate " | " (sp.deps.map fun _ => "rfl")
      let tactics := sp.deps.map fun d => s!"  · cases hsig; exact shard{d}_run"
      [ "by"
      , s!"  refine USlabRun.of_interpUMemo {cfg.utblName}_compiles"
      , s!"    (cache := {depCache}) (fnId := {sp.fnId})"
      , s!"    ?_ rfl rfl shard{sp.id}_eval"
      , "  intro e he f as bs hsig"
      , "  simp only [List.mem_cons, List.not_mem_nil, or_false] at he"
      , s!"  rcases he with {pats}" ] ++ tactics
  let lines : List String :=
    [ nvLicenseHeader
    , "module"
    , "" ] ++ impLines ++
    [ ""
    , "/-!"
    , s!"# {cfg.shardTitlePfx} {sp.id}: `{sp.fnName}` (`{sp.steps}` IR steps)"
    , ""
    , s!"Kernel-checked `USlabRun` shard (fuel `{sp.fuel}`, deps `{renderNatList sp.deps}`, " ++
        s!"`<= std3`, `0` `{cfg.shardNoProofTag}`)."
    , "-/"
    , ""
    , "set_option autoImplicit false"
    , ""
    , s!"namespace {cfg.nsName}"
    , ""
    , "open LeanQbe.T"
    , "open LeanQbe.T.NvKit" ] ++ openLines ++
    [ ""
    , "public section"
    , ""
    , s!"@[expose] noncomputable def shard{sp.id}Args : List Nat :="
    , s!"  {renderNatList sp.args}"
    , ""
    , s!"@[expose] noncomputable def shard{sp.id}Rets : List Nat := {renderNatList sp.rets}"
    , ""
    , s!"@[expose] noncomputable def shard{sp.id}In : WSlab :="
    , inExpr
    , ""
    , s!"@[expose] noncomputable def shard{sp.id}Out : WSlab :="
    , outExpr
    , ""
    , s!"@[expose] noncomputable def shard{sp.id}Memo : UCallMemo :="
    , s!"  \{ fnId := {sp.fnId}, args := shard{sp.id}Args, memIn := shard{sp.id}In,"
    , s!"    rets := shard{sp.id}Rets, memOut := shard{sp.id}Out }"
    , ""
    , s!"private theorem shard{sp.id}_eval :"
    , s!"    interpUMemo {tblD} {cfg.utblName} {depCache} {sp.fuel} []"
    , s!"      (pushListRev shard{sp.id}Args []) uf_{sp.fnId} shard{sp.id}In ="
    , s!"      some (shard{sp.id}Rets, shard{sp.id}Out) := by"
    , "  t_kernel_rfl"
    , ""
    , s!"/-- Certified `USlabRun` witness for `{sp.fnName}` " ++
        s!"(shard {sp.id}, `{sp.steps}` IR steps). -/"
    , s!"theorem shard{sp.id}_run :"
    , s!"    USlabRun {cfg.modExpr} \"{sp.fnName}\" {asStr} {rsStr}"
    , s!"      shard{sp.id}Args shard{sp.id}In shard{sp.id}Rets shard{sp.id}Out :=" ] ++
    runProof ++
    [ ""
    , "end"
    , ""
    , s!"end {cfg.nsName}" ]
  let thisMod := some s!"{shardModPrefix}{sp.id}"
  let known' := known ++
    [ { expr := s!"shard{sp.id}In", impMod := thisMod, slab := sp.memIn }
    , { expr := s!"shard{sp.id}Out", impMod := thisMod, slab := sp.memOut } ]
  (String.intercalate "\n" lines ++ "\n", known')

/-- Concrete CDCL header & workspace counters extracted from the final `kissat_solve_bytes`
post-state `WSlab` for `FullNvCdcl.lean` generation. -/
structure CdclCounters where
  conflicts : Nat
  drState : Nat
  decisions : Nat
  learnedLits : Nat
  searchTicks : Nat
  probings : Nat
  inconsistent : Nat
  preprocInconsistent : Nat

/-- Render `FullNvCdcl.lean` composing the checkpointed Kissat `3v8c` CDCL shards into
`fullNvCdcl_run`, `cdcl_counters_of_rel`, `cdcl_solve_bytes_nv`, and `cdcl_uSlabRunEnv_witness`. -/
def renderFullNvCdclFile (tblD numUsed numShards totalSteps maxShardSteps : Nat)
    (solveLoc : FnLoc) (lastShardId preprocShardId : Nat) (needPreprocImp : Bool)
    (rootFuel : Nat) (c : CdclCounters) : String :=
  let preprocImp :=
    if needPreprocImp then
      [s!"public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard{preprocShardId}"]
    else []
  let drHex := toHex64 c.drState
  let lines : List String :=
    [ nvLicenseHeader
    , "module"
    , ""
    , "public import LeanQbe.T.Examples.Kissat.NvCdcl.Input"
    , s!"public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard{lastShardId}" ] ++ preprocImp ++
    [ "import LeanQbe.T.FlatLemmas"
    , ""
    , "/-!"
    , "# Sharded Kernel-Verified `3v8c` Genuine-CDCL Non-Vacuity Witness (`NvCdcl.FullNvCdcl`)"
    , ""
    , s!"Composes {numShards} checkpointed `NvKit.Shard` shards (`{totalSteps}` IR steps total,"
    , s!"`<= {maxShardSteps}` steps/shard, `<= 4 GiB` RSS) with the " ++
        s!"zero-hypothesis {numUsed}-function"
    , "`cdclUTbl_compiles` certificate to establish a closed, arch-free, `<= std3` CDCL"
    , "non-vacuity witness for `Src.Full.kissatModule` on `3v8c` (`p cnf 3 8`, `86 B`, `6,144 B`"
    , "workspace, `0` `Kissat.Proof.*` imports):"
    , ""
    , "- **`fullNvCdcl_run`**: `USlabRun kissatModule \"kissat_solve_bytes\" ...` returning `20`."
    , s!"- **Preprocess non-refutation**: `shard{preprocShardId}_run` " ++
        "(`kissat_preprocess` returns `1`,"
    , s!"  with `inconsistent = {c.preprocInconsistent}` at `hdr + 1024`)."
    , "- **Genuine CDCL counters on `Mem 64` (`cdcl_counters_of_rel`)**:"
    , s!"  `conflicts = {c.conflicts} ≥ 1` (`hdr + 336`), `decisions = {c.decisions} ≥ 1`"
    , s!"  (`workBase + 8`, low 56 bits of `M6W_DR_STATE`), `learned_lits = {c.learnedLits} ≥ 1`"
    , s!"  (`hdr + 344`), `search_ticks = {c.searchTicks}` (`hdr + 600`),"
    , s!"  `probings = {c.probings}` (`hdr + 984`), and " ++
        s!"`inconsistent = {c.inconsistent}` (`hdr + 1024`)."
    , "- **`cdcl_solve_bytes_nv`**: `USlabRun.wp_pin` pinning every `Func.wp` postcondition"
    , "  under any `ModuleOk Γ kissatModule`."
    , "- **`cdcl_uSlabRunEnv_witness` & `cdcl_uSlabRunEnv_wp`**: `uSlabRunEnv` +"
    , "  `uSlabRunEnv_wp_of_mem` witnesses ready for dual-arch x86-64 / AArch64 lifting."
    , "-/"
    , ""
    , "set_option autoImplicit false"
    , ""
    , "namespace LeanQbe.T.Examples.Kissat.NvCdcl"
    , ""
    , "open Std Std.Internal.Sat Std.ExtHashMap"
    , "open LeanQbe.T"
    , "open LeanQbe.T.NvKit"
    , "open LeanQbe.T.Examples.Kissat"
    , "open LeanQbe.T.Examples.Kissat.Ref"
    , "open LeanQbe.T.Examples.Kissat.Src.Full"
    , "open LeanQbe.T.Examples.Kissat.Spec"
    , ""
    , "public section"
    , ""
    , "/-- Typed `kissat_solve_bytes` entry arguments for `3v8c` (`6,144 B` workspace," ++
        " `fuel = 1024`). -/"
    , "@[expose] noncomputable def cdclArgs : Tup Val [i64, i64, i64, i64, i64] :="
    , "  (nvM6CnfPtr, BitVec.ofNat 64 cdclBytes.length, cdclWorkPtr, BitVec.ofNat 64 m6NvWorkLen,"
    , "    1024#64, ())"
    , ""
    , "/-- Untyped `Nat` arguments matching `cdclArgs` (`TupValRep`). -/"
    , "@[expose] noncomputable def cdclUArgs : List Nat :="
    , "  [nvM6CnfPtr.toNat, cdclBytes.length, cdclWorkPtr.toNat, m6NvWorkLen, 1024]"
    , ""
    , s!"/-- Final post-state `WSlab` of `kissat_solve_bytes` on `3v8c` " ++
        s!"(identical to `shard{lastShardId}Out`). -/"
    , s!"@[expose] noncomputable def cdclOutSlab : WSlab := shard{lastShardId}Out"
    , ""
    , s!"private theorem shard{lastShardId + 1}_eval :"
    , s!"    interpUMemo {tblD} cdclUTbl [shard{lastShardId}Memo] {rootFuel} [] " ++
        "(pushListRev cdclUArgs [])"
    , s!"      uf_{solveLoc.fnId} cdclInitSlab = some ([20], cdclOutSlab) := by"
    , "  t_kernel_rfl"
    , ""
    , "/-- Top-level checkpointed `USlabRun` certificate for `kissat_solve_bytes` on `3v8c`,"
    , s!"`{totalSteps}` IR steps across {numShards} checkpointed shards + 1-step entry wrapper). -/"
    , "theorem fullNvCdcl_run :"
    , "    USlabRun kissatModule \"kissat_solve_bytes\" [i64, i64, i64, i64, i64] [i64]"
    , "      cdclUArgs cdclInitSlab [20] cdclOutSlab := by"
    , s!"  refine USlabRun.of_interpUMemo cdclUTbl_compiles (cache := [shard{lastShardId}Memo])"
    , s!"    (fnId := {solveLoc.fnId}) ?_ rfl rfl shard{lastShardId + 1}_eval"
    , "  intro e he f as bs hsig"
    , "  simp only [List.mem_cons, List.not_mem_nil, or_false] at he"
    , "  subst he"
    , "  cases hsig"
    , s!"  exact shard{lastShardId}_run"
    , ""
    , "private theorem cdcl_out_base : cdclOutSlab.base = nvM6CnfPtr.toNat := by t_kernel_rfl"
    , "private theorem cdcl_out_len : cdclOutSlab.len = 6230 := by t_kernel_rfl"
    , ""
    , "private theorem cdcl_out_bytes :"
    , "    cdclOutSlab.loadBytes nvM6CnfPtr 86 = some cdclBytes := by"
    , "  t_kernel_rfl"
    , ""
    , "private theorem cdcl_load_conflicts :"
    , s!"    cdclOutSlab.load 8 (cdclHdrPtr + 336#64).toNat = some {c.conflicts} := by"
    , "  t_kernel_rfl"
    , ""
    , "private theorem cdcl_load_dr_state :"
    , s!"    cdclOutSlab.load 8 (cdclWorkBase + 8#64).toNat = some {drHex} := by"
    , "  t_kernel_rfl"
    , ""
    , "private theorem cdcl_load_learned_lits :"
    , s!"    cdclOutSlab.load 8 (cdclHdrPtr + 344#64).toNat = some {c.learnedLits} := by"
    , "  t_kernel_rfl"
    , ""
    , "private theorem cdcl_load_search_ticks :"
    , s!"    cdclOutSlab.load 8 (cdclHdrPtr + 600#64).toNat = some {c.searchTicks} := by"
    , "  t_kernel_rfl"
    , ""
    , "private theorem cdcl_load_probings :"
    , s!"    cdclOutSlab.load 8 (cdclHdrPtr + 984#64).toNat = some {c.probings} := by"
    , "  t_kernel_rfl"
    , ""
    , "private theorem cdcl_load_inconsistent :"
    , s!"    cdclOutSlab.load 8 (cdclHdrPtr + 1024#64).toNat = some {c.inconsistent} := by"
    , "  t_kernel_rfl"
    , ""
    , "private theorem cdcl_preproc_load_inconsistent :"
    , s!"    shard{preprocShardId}Out.load 8 (cdclHdrPtr + 1024#64).toNat = " ++
        s!"some {c.preprocInconsistent} := by"
    , "  t_kernel_rfl"
    , ""
    , s!"/-- Preprocessing (`kissat_preprocess`, `shard{preprocShardId}_run`) finishes" ++
        " with `rc = 1`"
    , s!"and `inconsistent = {c.preprocInconsistent}`, confirming `3v8c` is NOT refuted by" ++
        " preprocessing. -/"
    , s!"theorem cdcl_preprocess_not_inconsistent \{m_pp : Mem 64} " ++
        s!"(hm : shard{preprocShardId}Out.Rel m_pp) :"
    , s!"    loadVal m_pp i64 (cdclHdrPtr + 1024#64) = some {c.preprocInconsistent}#64 :="
    , "  WSlab.loadVal_of_load hm rfl cdcl_preproc_load_inconsistent"
    , ""
    , "/-- Extract all concrete Kissat CDCL header counters from any `Mem 64` matching" ++
        " `cdclOutSlab`:"
    , s!"`conflicts = {c.conflicts}`, `decisions = {c.decisions}`, " ++
        s!"`learned_lits = {c.learnedLits}`,"
    , s!"`search_ticks = {c.searchTicks}`, `probings = {c.probings}`, " ++
        s!"`inconsistent = {c.inconsistent}`. -/"
    , "theorem cdcl_counters_of_rel {m' : Mem 64} (hm' : cdclOutSlab.Rel m') :"
    , s!"    loadVal m' i64 (cdclHdrPtr + 336#64) = some {c.conflicts}#64 ∧"
    , "    (∃ dr, loadVal m' i64 (cdclWorkBase + 8#64) = some dr ∧"
    , s!"      (dr &&& 0x00FFFFFFFFFFFFFF#64) = {c.decisions}#64) ∧"
    , s!"    loadVal m' i64 (cdclHdrPtr + 344#64) = some {c.learnedLits}#64 ∧"
    , s!"    loadVal m' i64 (cdclHdrPtr + 600#64) = some {c.searchTicks}#64 ∧"
    , s!"    loadVal m' i64 (cdclHdrPtr + 984#64) = some {c.probings}#64 ∧"
    , s!"    loadVal m' i64 (cdclHdrPtr + 1024#64) = some {c.inconsistent}#64 :="
    , "  ⟨WSlab.loadVal_of_load hm' rfl cdcl_load_conflicts,"
    , s!"   ⟨{drHex}#64, WSlab.loadVal_of_load hm' rfl cdcl_load_dr_state, by decide⟩,"
    , "   WSlab.loadVal_of_load hm' rfl cdcl_load_learned_lits,"
    , "   WSlab.loadVal_of_load hm' rfl cdcl_load_search_ticks,"
    , "   WSlab.loadVal_of_load hm' rfl cdcl_load_probings,"
    , "   WSlab.loadVal_of_load hm' rfl cdcl_load_inconsistent⟩"
    , ""
    , "private theorem cdclArgs_rep : TupValRep cdclArgs cdclUArgs :="
    , "  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩"
    , ""
    , "private theorem cdclRets_rep : TupValRep (ts := [i64]) (20#64, ()) [20] :="
    , "  ⟨rfl, rfl⟩"
    , ""
    , "/-- Canonical `Fn` entry for `\"kissat_solve_bytes\"` in `Src.Full.kissatModule`. -/"
    , "@[expose] noncomputable def cdclSolveBytesFn : Fn :="
    , "  ⟨\"kissat_solve_bytes\", [i64, i64, i64, i64, i64], [i64]," ++
        " Src.Search.kissat_solve_bytes_body⟩"
    , ""
    , "theorem cdclSolveBytesFn_mem : cdclSolveBytesFn ∈ kissatModule.fns :="
    , s!"  mem_of_{solveLoc.modName} cdclSolveBytesFn"
    , "    (List.mem_of_getElem? " ++
        s!"(rfl : Src.{solveLoc.modName}.fns[{solveLoc.localIdx}]? = some cdclSolveBytesFn))"
    , ""
    , "/-- Core IR `Func.wp` pin for `kissat_solve_bytes` on `3v8c`: any valid `Func.wp` post"
    , "under `Env.ofModule kissatModule Γ` MUST hold at `(20#64, m')` with `cdclCnf.Unsat`,"
    , "preserved `(bytes ⋆ region)` memory, and genuine CDCL counters" ++
        s!" (`conflicts = {c.conflicts}`,"
    , s!"`decisions = {c.decisions}`, `learned_lits = {c.learnedLits}`, " ++
        s!"`inconsistent = {c.inconsistent}`). -/"
    , "theorem cdcl_solve_bytes_nv {Γ : Env} (hM : ModuleOk Γ kissatModule) :"
    , "    ∀ (Q : Post [i64]),"
    , "      Func.wp (Env.ofModule kissatModule Γ) Src.Search.kissat_solve_bytes_body"
    , "        cdclArgs cdclMem Q (fun _ _ _ _ => False) →"
    , "      ∃ m' : Mem 64,"
    , "        Q (20#64, ()) m' ∧"
    , "        cdclCnf.Unsat ∧"
    , "        (bytes nvM6CnfPtr cdclBytes ⋆ region cdclWorkPtr m6NvWorkLen ⋆ emp) m' ∧"
    , s!"        loadVal m' i64 (cdclHdrPtr + 336#64) = some {c.conflicts}#64 ∧"
    , "        (∃ dr, loadVal m' i64 (cdclWorkBase + 8#64) = some dr ∧"
    , s!"          (dr &&& 0x00FFFFFFFFFFFFFF#64) = {c.decisions}#64) ∧"
    , s!"        loadVal m' i64 (cdclHdrPtr + 344#64) = some {c.learnedLits}#64 ∧"
    , s!"        loadVal m' i64 (cdclHdrPtr + 1024#64) = some {c.inconsistent}#64 := by"
    , "  intro Q hwp"
    , "  have hnd : (kissatModule.fns.map Fn.name).Nodup := (List.nodup_append.mp hM.nodup).1"
    , "  obtain ⟨vrets, m', hvr, hm', hQ⟩ :="
    , "    USlabRun.wp_pin hM hnd cdclSolveBytesFn_mem fullNvCdcl_run cdclArgs_rep" ++
        " cdclInitSlab_rel hwp"
    , "  have hreq : vrets = (20#64, ()) := TupValRep.inj hvr cdclRets_rep"
    , "  subst hreq"
    , "  have ⟨hc, hd, hl, _, _, hi⟩ := cdcl_counters_of_rel hm'"
    , "  exact ⟨m', hQ, cdclCnf_unsat,"
    , "    cdcl_mem_sep_of_wslab hm' cdcl_out_base cdcl_out_len cdcl_out_bytes,"
    , "    hc, hd, hl, hi⟩"
    , ""
    , "/-- `uSlabRunEnv` witness for `kissat_solve_bytes` on `3v8c` ready for dual-arch x64/Arm64"
    , "`fullCert.host` machine lifts via `ModuleOk.or_uSlabRunEnv`. -/"
    , "theorem cdcl_uSlabRunEnv_witness :"
    , "    uSlabRunEnv kissatModule \"kissat_solve_bytes\" [i64, i64, i64, i64, i64] [i64]"
    , "      cdclArgs cdclMem"
    , "      (fun rets m' =>"
    , "        rets = (20#64, ()) ∧"
    , "        cdclCnf.Unsat ∧"
    , "        (bytes nvM6CnfPtr cdclBytes ⋆ region cdclWorkPtr m6NvWorkLen ⋆ emp) m' ∧"
    , s!"        loadVal m' i64 (cdclHdrPtr + 336#64) = some {c.conflicts}#64 ∧"
    , "        (∃ dr, loadVal m' i64 (cdclWorkBase + 8#64) = some dr ∧"
    , s!"          (dr &&& 0x00FFFFFFFFFFFFFF#64) = {c.decisions}#64) ∧"
    , s!"        loadVal m' i64 (cdclHdrPtr + 344#64) = some {c.learnedLits}#64 ∧"
    , s!"        loadVal m' i64 (cdclHdrPtr + 1024#64) = some {c.inconsistent}#64)"
    , "      (fun _ _ _ _ => False) :="
    , "  uSlabRunEnv_of_run_q cdclArgs_rep cdclRets_rep cdclInitSlab_rel fullNvCdcl_run _"
    , "    (fun _ hm' =>"
    , "      let ⟨hc, hd, hl, _, _, hi⟩ := cdcl_counters_of_rel hm'"
    , "      ⟨rfl, cdclCnf_unsat,"
    , "       cdcl_mem_sep_of_wslab hm' cdcl_out_base cdcl_out_len cdcl_out_bytes,"
    , "       hc, hd, hl, hi⟩)"
    , "    (fun _ _ _ _ => False)"
    , ""
    , "/-- Direct `uSlabRunEnv_wp_of_mem` completeness instantiation for `kissatModule`. -/"
    , "theorem cdcl_uSlabRunEnv_wp {Γ : Env} (hnd : (kissatModule.fns.map Fn.name).Nodup)"
    , "    (hΓ : ∀ f as bs xs m P E,"
    , "      uSlabRunEnv kissatModule f as bs xs m P E → Γ f as bs xs m P E) :"
    , "    ∀ fn ∈ kissatModule.fns, ∀ xs m Q X,"
    , "      uSlabRunEnv kissatModule fn.name fn.as fn.rs xs m Q X → Func.wp Γ fn.body xs m Q X :="
    , "  uSlabRunEnv_wp_of_mem hnd hΓ"
    , ""
    , "end"
    , ""
    , "end LeanQbe.T.Examples.Kissat.NvCdcl" ]
  String.intercalate "\n" lines ++ "\n"

/-- Render an inline checkpointed shard block inside a single compact certificate module. -/
def renderInlineShardBlock (cfg : NvSuiteCfg) (runPfx : String) (tblD : Nat)
    (sigs : List SigEntry) (known : List SlabRef) (sp : ShardPlan) :
    String × List SlabRef :=
  let sfx := s!"{runPfx}_s{sp.id}"
  let inExpr :=
    match findMatchingSlab known sp.memIn with
    | some ref => "  " ++ ref.expr
    | none => wrapExpr "  " 99 (renderWSlab sp.memIn)
  let outExpr :=
    if sp.memOut.beq sp.memIn then s!"  {sfx}In"
    else
      match findMatchingSlab known sp.memOut with
      | some ref => "  " ++ ref.expr
      | none => wrapExpr "  " 99 (renderDeltaWSlab s!"{sfx}In" sp.memIn sp.memOut)
  let depCache := renderList (sp.deps.map fun d => s!"{runPfx}_s{d}Memo")
  let sig := sigs[sp.fnId]?.getD (sp.fnName, [], [])
  let asStr := renderTyList sig.2.1
  let rsStr := renderTyList sig.2.2
  let runProof : List String :=
    if sp.deps.isEmpty then
      [ s!"  USlabRun.of_interpUMemo_nil {cfg.utblName}_compiles (fnId := {sp.fnId})"
      , s!"    rfl rfl {sfx}_eval" ]
    else if sp.deps.length == 1 then
      let d := sp.deps.head!
      [ s!"  USlabRun.of_interpUMemo_singleton {cfg.utblName}_compiles (e := {runPfx}_s{d}Memo)"
      , s!"    rfl {runPfx}_s{d}_run (fnId := {sp.fnId}) rfl rfl {sfx}_eval" ]
    else
      let pats := String.intercalate " | " (sp.deps.map fun _ => "rfl")
      let tactics := sp.deps.map fun d => s!"  · cases hsig; exact {runPfx}_s{d}_run"
      [ "by"
      , s!"  refine USlabRun.of_interpUMemo {cfg.utblName}_compiles"
      , wrapExpr "    " 99 s!"(cache := {depCache})"
      , s!"    (fnId := {sp.fnId}) ?_ rfl rfl {sfx}_eval"
      , "  intro e he f as bs hsig"
      , "  simp only [List.mem_cons, List.not_mem_nil, or_false] at he"
      , s!"  rcases he with {pats}" ] ++ tactics
  let lines : List String :=
    [ s!"private noncomputable def {sfx}Args : List Nat := {renderNatList sp.args}"
    , s!"private noncomputable def {sfx}Rets : List Nat := {renderNatList sp.rets}"
    , s!"private noncomputable def {sfx}In : WSlab :="
    , inExpr
    , s!"private noncomputable def {sfx}Out : WSlab :="
    , outExpr
    , s!"private noncomputable def {sfx}Memo : UCallMemo :="
    , s!"  \{ fnId := {sp.fnId}, args := {sfx}Args, memIn := {sfx}In,"
    , s!"    rets := {sfx}Rets, memOut := {sfx}Out }"
    , s!"private theorem {sfx}_eval :"
    , s!"    interpUMemo {tblD} {cfg.utblName} {depCache} {sp.fuel} []"
    , s!"      (pushListRev {sfx}Args []) uf_{sp.fnId} {sfx}In ="
    , s!"      some ({sfx}Rets, {sfx}Out) := by"
    , "  t_kernel_rfl"
    , s!"private theorem {sfx}_run :"
    , s!"    USlabRun {cfg.modExpr} \"{sp.fnName}\" {asStr} {rsStr}"
    , s!"      {sfx}Args {sfx}In {sfx}Rets {sfx}Out :=" ] ++ runProof
  let known' := known ++
    [ { expr := s!"{sfx}In", impMod := none, slab := sp.memIn }
    , { expr := s!"{sfx}Out", impMod := none, slab := sp.memOut } ]
  (String.intercalate "\n" lines, known')

/-- Render a single compact multi-run certificate module (`UTbl` + all runs' shards + public
`USlabRun` theorems) for small/medium QBE modules such as `Arisca`. -/
def renderCompactMultiRunCert (cfg : NvSuiteCfg) (extraImports : List String)
    (mods : List (String × List Fn)) (cu : CompiledUTbl) (usedIds : List Nat)
    (runs : List (NvRunSpec × List ShardPlan)) : Except String String := do
  let locs := buildFnLocs mods
  let sub := subsetUTbl cu usedIds
  let sigBody := wrapExpr "  " 99 (renderList (cu.sigs.map renderSigEntry))
  let modArr := mods.toArray
  let nMods := modArr.size
  let pfxLines := (List.range nMods).map fun i =>
    let mName := modArr[i]!.1
    if i == 0 then s!"private abbrev pfx_0 : List Fn := {cfg.srcPrefix}{mName}.fns"
    else s!"private abbrev pfx_{i} : List Fn := pfx_{i - 1} ++ {cfg.srcPrefix}{mName}.fns"
  let lastIdx := nMods - 1
  let rec mkMemLines (i : Nat) (acc : List String) : List String :=
    match i with
    | 0 =>
      let mName := modArr[0]!.1
      let line :=
        s!"private theorem mem_of_{mName} :\n" ++
        s!"    ∀ f ∈ {cfg.srcPrefix}{mName}.fns, f ∈ {cfg.modExpr}.fns :=\n  prefix_0"
      (line :: acc).reverse
    | i' + 1 =>
      let mName := modArr[i' + 1]!.1
      let prevThm := if i' + 1 == lastIdx then "suiteFns_self" else s!"prefix_{i' + 1}"
      let memLine :=
        s!"private theorem mem_of_{mName} :\n" ++
        s!"    ∀ f ∈ {cfg.srcPrefix}{mName}.fns, f ∈ {cfg.modExpr}.fns :=\n  sub_r {prevThm}"
      let pfxLine :=
        s!"private theorem prefix_{i'} : ∀ f ∈ pfx_{i'}, " ++
        s!"f ∈ {cfg.modExpr}.fns := sub_l {prevThm}"
      mkMemLines i' (pfxLine :: memLine :: acc)
  let memLines := if nMods == 0 then [] else mkMemLines lastIdx []
  let leafBlocks := usedIds.filterMap fun fnId =>
    match locs[fnId]?, sub.entries.find? (fun p => p.1 == fnId) with
    | some loc, some (_, uf) =>
      let defLines :=
        match cfg.flatFnPrefix? with
        | some fpfx =>
          let fnRef := s!"{fpfx}{loc.fnId}"
          [ s!"private noncomputable def uf_{loc.fnId} : UFlat :="
          , s!"  let fn := {fnRef}"
          , s!"  (compileU {cfg.sigsName} [] (pushTypes fn.as []) fn.body).getD .hlt" ]
        | none =>
          [ s!"private noncomputable def uf_{loc.fnId} : UFlat :="
          , wrapExpr "  " 99 (renderUFlat uf) ]
      some <| String.intercalate "\n"
        (defLines ++
        [ s!"private theorem ok_{loc.fnId} : UTblOkAt {cfg.modExpr} {cfg.sigsName} 0 {loc.fnId} " ++
            s!"(.leaf uf_{loc.fnId}) :="
        , s!"  utbl_leaf_of_src (localIdx := {loc.localIdx}) mem_of_{loc.modName} " ++
            "rfl rfl (by t_kernel_rfl)" ])
    | _, _ => none
  let utblBody := wrapExpr "  " 99 (renderUTblRef "uf_" sub.tblD 0 sub.utbl)
  let okBody := wrapExpr "  " 99 (renderUTblOkAtProof "ok_" sub.tblD 0 sub.utbl)
  let utblKw := "private noncomputable def"
  let mut runSections : List String := []
  for (rs, plans) in runs do
    match plans.getLast? with
    | none => throw s!"run '{rs.runName}' produced 0 shards"
    | some lastSp =>
      let mut known : List SlabRef :=
        [{ expr := rs.initExpr, impMod := none, slab := rs.initSlab }]
      let mut blocks : List String := []
      for sp in plans do
        let (blk, known') := renderInlineShardBlock cfg rs.runName sub.tblD cu.sigs known sp
        blocks := blocks ++ [blk]
        known := known'
      let sig := cu.sigs[lastSp.fnId]?.getD (lastSp.fnName, [], [])
      let asStr := renderTyList sig.2.1
      let rsStr := renderTyList sig.2.2
      let lastSfx := s!"{rs.runName}_s{lastSp.id}"
      let roLines : List String :=
        match rs.roCheck? with
        | none => []
        | some (baseBvExpr, roLen, roBytesExpr) =>
          [ ""
          , s!"public theorem {rs.runName}_out_base :"
          , s!"    {rs.runName}OutSlab.base = ({baseBvExpr}).toNat := by t_kernel_rfl"
          , ""
          , s!"public theorem {rs.runName}_out_len :"
          , s!"    {rs.runName}OutSlab.len = {lastSp.memOut.len} := by t_kernel_rfl"
          , ""
          , s!"public theorem {rs.runName}_out_ro :"
          , s!"    {rs.runName}OutSlab.loadBytes ({baseBvExpr}) {roLen} ="
          , s!"      some ({roBytesExpr}) := by"
          , "  t_kernel_rfl" ]
      let pubBlock := String.intercalate "\n"
        ([ s!"public noncomputable def {rs.runName}OutSlab : WSlab := {lastSfx}Out"
         , ""
         , s!"public theorem {rs.runName}_run :"
         , s!"    USlabRun {cfg.modExpr} \"{lastSp.fnName}\" {asStr} {rsStr}"
         , s!"      {renderNatList rs.args} {rs.initExpr} {renderNatList rs.expectedRets} " ++
             s!"{rs.runName}OutSlab :="
         , s!"  {lastSfx}_run" ] ++ roLines)
      runSections := runSections ++
        [s!"/-! ## Run `{rs.runName}` (`{plans.length}` shard(s)) -/\n\n" ++
          String.intercalate "\n\n" (blocks ++ [pubBlock])]
  let openLines := cfg.openModules.map fun m => s!"open {m}"
  let flatImpLines := match cfg.flatImport? with | some m => [s!"import {m}"] | none => []
  let impLines :=
    [ "public import LeanQbe.T.NvKit.Shard"
    , s!"public import {cfg.modImport}" ] ++
    (extraImports.map fun m => s!"public import {m}") ++
    [ "import LeanQbe.T.NvKit.SigsCommon"
    , "import LeanQbe.T.FlatLemmas" ] ++ flatImpLines
  let lines : List String :=
    [ nvLicenseHeader
    , "module"
    , "" ] ++ impLines ++
    [ ""
    , "/-!"
    , s!"# Generated `NvKit.Shard` Certificate ({cfg.title})"
    , ""
    , s!"Auto-generated by `scripts/GenNvCert.lean` (`{usedIds.length}` used fns, " ++
        s!"`{runs.length}` run(s), `<= std3`)."
    , "-/"
    , ""
    , "set_option autoImplicit false"
    , ""
    , s!"namespace {cfg.nsName}"
    , ""
    , "open LeanQbe.T"
    , "open LeanQbe.T.NvKit" ] ++ openLines ++
    [ ""
    , s!"private noncomputable def {cfg.sigsName} : List SigEntry :="
    , sigBody
    , "" ] ++ pfxLines ++
    [ ""
    , s!"private theorem suiteFns_self : ∀ f ∈ pfx_{lastIdx}, f ∈ {cfg.modExpr}.fns :="
    , "  fun _ hf => hf"
    , "" ] ++ memLines ++
    [ ""
    , "private theorem utbl_leaf_of_src {xs : List Fn} {localIdx fnId : Nat} {fn : Fn} {uf : UFlat}"
    , s!"    (hsub : ∀ f ∈ xs, f ∈ {cfg.modExpr}.fns)"
    , "    (hget : xs[localIdx]? = some fn)"
    , s!"    (hsig : {cfg.sigsName}[fnId]? = some fn.sig)"
    , s!"    (hcomp : compileU {cfg.sigsName} [] (pushTypes fn.as []) " ++
        "(reifyFunc fn.body) = some uf) :"
    , s!"    UTblOkAt {cfg.modExpr} {cfg.sigsName} 0 fnId (.leaf uf) :="
    , s!"  utbl_leaf_of_sub (fun _ h => h) {cfg.modWfExpr} hsub hget hsig hcomp"
    , ""
    , String.intercalate "\n\n" leafBlocks
    , ""
    , s!"{utblKw} {cfg.utblName} : UTbl :="
    , utblBody
    , ""
    , s!"private theorem {cfg.utblName}_okAt : " ++
        s!"UTblOkAt {cfg.modExpr} {cfg.sigsName} {sub.tblD} 0 {cfg.utblName} :="
    , okBody
    , ""
    , s!"private theorem {cfg.utblName}_compiles : " ++
        s!"UTblCompiles {cfg.modExpr} {sub.tblD} {cfg.sigsName} {cfg.utblName} :="
    , s!"  utblCompiles_of_okAt {cfg.utblName}_okAt"
    , ""
    , String.intercalate "\n\n" runSections
    , ""
    , s!"end {cfg.nsName}" ]
  return String.intercalate "\n" lines ++ "\n"

end

end LeanQbe.T.NvKit
