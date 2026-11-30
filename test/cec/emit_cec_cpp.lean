import LeanQbe.T.PrintCpp
import LeanQbe.T.Module
import LeanQbe.T.Examples.Bitblast.Src.Aig
import LeanQbe.T.Examples.Bitblast.Src.Tseitin
import LeanQbe.T.Examples.Kissat.Src.Full
import LeanQbe.T.Examples.Cec.Src.Module

/-!
# C++20 Code Emitter for Linked CEC v2 Core (`test/cec/emit_cec_cpp.lean`)

Emits standalone C++20 (`cec_linked.cpp` and `cec_linked.hpp`) for the closed
`Kissat + Bitblast + Cec` module (`cecCoreFns`, zero LRAT) via `PrintCpp.ppTModule`.
-/

set_option autoImplicit false

open LeanQbe.T
open LeanQbe.T.PrintCpp
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Cec.Src.Module

private def linkedCecModule : Module where
  fns := kissatModule.fns ++ Aig.fns ++ Tseitin.fns ++ cecCoreFns
  externs := []
  exits := []

private def entryNames : List Sym :=
  ["cec_init_ctx", "cec_run_ctx", "cec_check_bytes"]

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
  let declFns := linkedCecModule.fns.filter fun f => entryNames.contains f.name
  let decls := String.join (declFns.map (ppFnDecl symMap))
  let hpp := "#pragma once\n#include \"tqbe_rt.hpp\"\n\n" ++ decls
  IO.FS.createDirAll outDir
  IO.FS.writeFile s!"{outDir}/cec_linked.cpp" cpp
  IO.FS.writeFile s!"{outDir}/cec_linked.hpp" hpp
  IO.println s!"Emitted cec_linked.cpp ({cpp.length} B, {linkedCecModule.fns.length} fns)"
  pure 0
