import LeanQbe.T.Driver
import LeanQbe.T.Wasm.Normalize
import LeanQbe.T.Arm64.Isa
import LeanQbe.T.Arm64.Asm.Lower
import LeanQbe.T.Arm64.Asm.EmitElf
import Std.Data.HashMap

set_option autoImplicit false

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Arm64

private def guestExports : List String := ["arisca_wasm_solve_aig"]

private def collectCalls (f : Fn) : List String :=
  let ff := f.earlyOpt
  let rec goExpr {rs : List Ty} : Expr (fun _ => Unit) (fun _ => Unit) rs → List String
    | .let_ _ k => goExpr (k (Tup.units _))
    | .load _ _ k => goExpr (k ())
    | .store _ _ k => goExpr k
    | .call g _ k => g :: goExpr (k (Tup.units _))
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

private def topoOrderIndices (names : Array String) (calls : Array (List String)) :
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

private def withTopoGuest (wasmPath : String) (k : List Fn → IO Unit) : IO Unit := do
  let bs ← IO.FS.readBinFile wasmPath
  -- Strict checked-bounds Wasm32 lowering (`decodeNormalizeAndLowerWasm`, `.checked` mode only).
  let cfg : WNormConfig := { maxParams := 4, resetSpOnExportedEntry := true }
  match decodeNormalizeAndLowerWasm cfg bs with
  | .error e =>
    throw (IO.userError s!"arm64 arisca_guest decodeNormalizeAndLowerWasm failed: {e}")
  | .ok (wm, mod) =>
    if wm.funcs.isEmpty || wm.funcs.length != mod.fns.length ||
        !wm.funcs.any (·.name == "arisca_wasm_solve_aig") then
      throw (IO.userError
        s!"arm64 arisca_guest unexpected shape: wm={wm.funcs.length}, mod={mod.fns.length}")
    let names := (mod.fns.map Fn.name).toArray
    let calls := (mod.fns.map collectCalls).toArray
    let topoIdxs ← IO.ofExcept (topoOrderIndices names calls)
    let topoFns := topoIdxs.filterMap (fun i => mod.fns[i]?)
    let topoMod : Module := { mod with fns := topoFns }
    if !topoMod.checkAcyclic then
      throw (IO.userError "arm64 arisca_guest failed Module.checkAcyclic")
    k topoFns

def main (args : List String) : IO Unit := do
  let [wasmPath, outPath] := args
    | throw (IO.userError "usage: emit_arisca_guest_obj_arm64.lean <in.wasm> <out.o>")
  withTopoGuest wasmPath fun topoFns => do
    let tasks := topoFns.map fun f =>
      Task.spawn fun () => LeanQbe.T.Driver.compileFnFlat armIsa armLegalTarget f
    let mut dirsArr : Array armIsa.Directive := #[]
    for t in tasks do
      match t.get with
      | .ok ds => dirsArr := dirsArr ++ ds.toArray
      | .error e => throw (IO.userError s!"arm64 arisca_guest compileFnFlat failed: {e}")
    let globals := topoFns.map (·.name)
    let lm ← match LeanQbe.T.Arm64.Asm.lowerDirectives globals dirsArr.toList false true with
      | .ok lm => pure lm
      | .error e => throw (IO.userError s!"arm64 arisca_guest lowerDirectives failed: {e}")
    if !lm.relocs.isEmpty then
      throw (IO.userError s!"arm64 arisca_guest expected 0 relocations, got {lm.relocs.length}")
    let elf ← match LeanQbe.T.Arm64.Asm.emitElf64 lm (some guestExports) with
      | .ok bytes => pure bytes
      | .error e => throw (IO.userError s!"arm64 arisca_guest emitElf64 failed: {e}")
    IO.FS.writeBinFile outPath elf
