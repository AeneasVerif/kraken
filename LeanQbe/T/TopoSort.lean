module

public import LeanQbe.T.Main
import Std.Data.HashMap

/-!
# Call-Graph Extraction & Topological Ordering (`TopoSort`)

Shared IR call-graph collector (`collectCalls`) and Kosaraju-based acyclic topological
ordering (`topoOrderIndices`, `topoSortFns`) used by Wasm guest emitters and tests to order
functions strictly callees-first for `Module.checkAcyclic`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-- Collect distinct callee function names referenced anywhere inside `f` (optionally
after `Fn.earlyOpt` dead-branch pruning). -/
def collectCalls (f : Fn) (useEarlyOpt : Bool := true) : List String :=
  let ff := if useEarlyOpt then f.earlyOpt else f
  let rec goExpr {rs : List Ty} : Expr (fun _ => Unit) (fun _ => Unit) rs → List String
    | .let_ _ k => goExpr (k (Tup.units _))
    | .roAddr _ k => goExpr (k ())
    | .fnAddr _ k => goExpr (k ())
    | .load _ _ k => goExpr (k ())
    | .store _ _ k => goExpr k
    | .call g _ k _ => g :: goExpr (k (Tup.units _))
    | .callTable tbl _ _ k => tbl.targets ++ goExpr (k (Tup.units _))
    | .callInd _ _ k => goExpr (k (Tup.units _))
    | .stackalloc _ _ (ts := ts) body k => goExpr (body () ()) ++ goExpr (k (Tup.units ts))
    | .exit _ _ => []
    | .jnz _ t e => goExpr t ++ goExpr e
    | .jump _ _ => []
    | .ret _ => []
    | .hlt => []
    | .group bodies k =>
      let rec goBlocks {s : List (List Ty)} :
          Blocks (fun _ => Unit) (fun _ => Unit) _ s → List String
        | .nil => []
        | .cons (ts := ts) hd tl => goExpr (hd (Tup.units ts)) ++ goBlocks tl
      goBlocks (bodies (Tup.units _)) ++ goExpr (k (Tup.units _))
  (goExpr (ff.body (fun _ => Unit) (fun _ => Unit) (Tup.units ff.as))).eraseDups

/-- Compute a callees-first topological ordering of `[0 .. names.size - 1]` from per-node
callee name lists, failing with `"cyclic SCC detected: ..."` on any cycle. -/
def topoOrderIndices (names : Array String) (calls : Array (List String)) :
    Except String (List Nat) := do
  let n := names.size
  let mut idxMap : Std.HashMap String Nat := {}
  for i in [0:n] do
    idxMap := idxMap.insert names[i]! i
  let adj : Array (List Nat) := calls.map fun cs => cs.filterMap (idxMap[·]?)
  let mut vis := Array.replicate n false
  let mut order : List Nat := []
  for start in [0:n] do
    if !vis[start]! then
      let mut stk : List (Nat × Bool) := [(start, false)]
      while !stk.isEmpty do
        let (u, done) := stk.head!
        stk := stk.tail!
        if done then
          order := u :: order
        else if !vis[u]! then
          vis := vis.set! u true
          stk := (u, true) :: stk
          for v in adj[u]! do
            if !vis[v]! then
              stk := (v, false) :: stk
  let mut radj := Array.replicate n ([] : List Nat)
  for u in [0:n] do
    for v in adj[u]! do
      radj := radj.set! v (u :: radj[v]!)
  let mut vis2 := Array.replicate n false
  let mut topoIdxs : List Nat := []
  for u in order do
    if !vis2[u]! then
      let mut comp : List Nat := []
      let mut stk : List Nat := [u]
      vis2 := vis2.set! u true
      while !stk.isEmpty do
        let x := stk.head!
        stk := stk.tail!
        comp := x :: comp
        for y in radj[x]! do
          if !vis2[y]! then
            vis2 := vis2.set! y true
            stk := y :: stk
      let hasSelf := comp.length == 1 && (adj[comp.head!]!.contains comp.head!)
      if comp.length > 1 || hasSelf then
        throw s!"cyclic SCC detected: {comp.map (names[·]!)}"
      for x in comp do
        topoIdxs := x :: topoIdxs
  .ok topoIdxs

/-- Reorder `fns` into strict callees-first topological order, failing on cyclic SCCs. -/
def topoSortFns (fns : List Fn) (useEarlyOpt : Bool := true) : Except String (List Fn) :=
  let names := (fns.map Fn.name).toArray
  let calls := (fns.map (collectCalls · useEarlyOpt)).toArray
  match topoOrderIndices names calls with
  | .error e => .error e
  | .ok topoIdxs => .ok (topoIdxs.filterMap (fun i => fns[i]?))

end LeanQbe.T
