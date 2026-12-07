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
    s!"@[expose] def shard{sp.id}Args : List Nat := {renderNatList sp.args}",
    s!"@[expose] def shard{sp.id}Rets : List Nat := {renderNatList sp.rets}",
    s!"@[expose] def shard{sp.id}In : WSlab := {renderWSlab sp.memIn}",
    s!"@[expose] def shard{sp.id}Out : WSlab := " ++
      renderDeltaWSlab s!"shard{sp.id}In" sp.memIn sp.memOut,
    s!"@[expose] def shard{sp.id}Memo : UCallMemo :=",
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

end

end LeanQbe.T.NvKit
