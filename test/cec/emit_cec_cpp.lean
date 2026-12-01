import LeanQbe.T.PrintCpp
import LeanQbe.T.Module
import LeanQbe.T.Examples.Bitblast.Src.Aig
import LeanQbe.T.Examples.Bitblast.Src.Tseitin
import LeanQbe.T.Examples.Kissat.Src.Full
import LeanQbe.T.Examples.Arisca.WasmFull.Module
import LeanQbe.T.Examples.Cec.Src.HybModule

/-!
# C++20 Code Emitter for Linked Hybrid CEC v2 (`test/cec/emit_cec_cpp.lean`)

Emits standalone C++20 (`cec_linked.cpp` and `cec_linked.hpp`) for the combined
`Kissat + Bitblast + hostAriscaFullMod + cecHybFns` module (`1` guest extern
`arisca_wasm_solve_aig`, zero LRAT) via `PrintCpp.ppTModule`.
-/

set_option autoImplicit false

open LeanQbe.T
open LeanQbe.T.PrintCpp
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbe.T.Examples.Cec.Src.HybModule

private def hostAriscaDedupFns : List Fn :=
  -- `Kissat.Src.Float64` and `Arisca.Src.Header` define identical `u64_mul128`;
  -- keep Kissat's copy earlier in topological order so `linkedCecModule` is nodup & acyclic.
  hostAriscaFullMod.fns.filter fun f => f.name != "u64_mul128"

private def linkedCecModule : Module where
  fns := kissatModule.fns ++ Aig.fns ++ Tseitin.fns ++ hostAriscaDedupFns ++ cecHybFns
  externs := [wasmGuestExtern]
  exits := []

private def entryNames : List Sym :=
  [ "cec_init_ctx"
  , "cec_run_ctx"
  , "cec_check_bytes"
  , "cec_run_ctx_hybrid"
  , "cec_check_bytes_hybrid" ]

public def main (args : List String) : IO UInt32 := do
  let outDir := args.headD "/tmp/leanqbe-cec-smoke"
  if !linkedCecModule.checkAcyclic then
    throw (IO.userError "linkedCecModule is not acyclic")
  let symMap ← match buildSymMapNames linkedCecModule.names with
    | .ok m => pure m
    | .error e => throw (IO.userError s!"buildSymMapNames failed: {e}")
  let cpp ← match ppTModule linkedCecModule with
    | .ok s => pure s
    | .error e => throw (IO.userError s!"ppTModule failed: {e}")
  let extDecls := String.join (linkedCecModule.externs.map (ppExternDecl symMap))
  let declFns := linkedCecModule.fns.filter fun f => entryNames.contains f.name
  let decls := extDecls ++ String.join (declFns.map (ppFnDecl symMap))
  let hpp := "#pragma once\n#include \"tqbe_rt.hpp\"\n\n" ++ decls
  IO.FS.createDirAll outDir
  IO.FS.writeFile s!"{outDir}/cec_linked.cpp" cpp
  IO.FS.writeFile s!"{outDir}/cec_linked.hpp" hpp
  IO.println s!"Emitted cec_linked.cpp ({cpp.length} B, {linkedCecModule.fns.length} fns)"
  pure 0
