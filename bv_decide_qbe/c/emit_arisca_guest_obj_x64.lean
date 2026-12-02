import EmitCommon
import LeanQbe.T.TopoSort
import LeanQbe.T.Wasm.Normalize
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.Asm.Lower
import LeanQbe.T.Amd64.Asm.EmitElf

set_option autoImplicit false

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Amd64

private def withTopoGuest (wasmPath : String) (k : List Fn → IO Unit) : IO Unit := do
  let bs ← IO.FS.readBinFile wasmPath
  -- Strict checked-bounds Wasm32 lowering (`decodeNormalizeAndLowerWasm`, `.checked` mode only).
  let cfg : WNormConfig := { maxParams := 4, resetSpOnExportedEntry := true }
  match decodeNormalizeAndLowerWasm cfg bs with
  | .error e => throw (IO.userError s!"x64 arisca_guest decodeNormalizeAndLowerWasm failed: {e}")
  | .ok (wm, mod) =>
    if wm.funcs.isEmpty || wm.funcs.length != mod.fns.length ||
        !wm.funcs.any (·.name == "arisca_wasm_solve_aig") then
      throw (IO.userError
        s!"x64 arisca_guest unexpected shape: wm={wm.funcs.length}, mod={mod.fns.length}")
    match topoSortFns mod.fns with
    | .error e => throw (IO.userError e)
    | .ok topoFns =>
      let topoMod : Module := { mod with fns := topoFns }
      if !topoMod.checkAcyclic then
        throw (IO.userError "x64 arisca_guest failed Module.checkAcyclic")
      k topoFns

def main (args : List String) : IO Unit := do
  let [wasmPath, outPath] := args
    | throw (IO.userError "usage: emit_arisca_guest_obj_x64.lean <in.wasm> <out.o>")
  withTopoGuest wasmPath fun topoFns => do
    let dirs ← EmitCommon.compileFnsParallel x64Isa x64LegalTarget topoFns "x64 arisca_guest"
    EmitCommon.emitElfFile "x64 arisca_guest" outPath
      (LeanQbe.T.Amd64.Asm.lowerDirectives (topoFns.map (·.name)) dirs true true)
      (·.relocs) EmitCommon.expectNoRelocs
      (LeanQbe.T.Amd64.Asm.emitElf64 · (some ["arisca_wasm_solve_aig"]))
