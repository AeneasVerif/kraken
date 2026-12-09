/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

meta import Lean
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Examples.Sundance.Src.Driver

/-!
# C99 emission of `sundanceSolverMod` for the native `sundance-solve` CLI

Not part of the `SundanceTactic` library: `native/build.sh` elaborates this file with
`lake env lean native/Emit.lean`, which renders every function of the unified Sundance solver
module through the (untrusted) `PrintC` printer into `$SUNDANCE_NATIVE_GEN` (default
`native/build/gen`): `sundance_solver_decls.h` plus `NSHARDS` translation units
`sundance_solver_<i>.c`. The resulting binary is untrusted, like the interpreter path: the tactic
re-checks every certificate with the verified checker.
-/

open LeanQbe.T LeanQbe.T.PrintC

/-- Number of C translation units (parallel `cc` jobs). -/
meta def numShards : Nat := 16

#eval show IO Unit from do
  let outDir := (← IO.getEnv "SUNDANCE_NATIVE_GEN").getD "build/gen"
  IO.FS.createDirAll outDir
  let t0 ← IO.monoMsNow
  let fns := LeanQbe.T.Examples.Sundance.Src.Driver.sundanceSolverMod.fns
  let symMap ← IO.ofExcept (buildSymMap fns)
  let tasks := fns.map fun f => Task.spawn fun _ => ppFnWithTypes symMap f
  let mut shards : Array (Array String) := Array.replicate numShards #[]
  let mut tys : List Ty := []
  let mut rets : List (List Ty) := []
  let mut i := 0
  for tk in tasks do
    let (s, ts, rs) := tk.get
    shards := shards.modify (i % numShards) (·.push s)
    tys := tys ++ ts
    rets := rets ++ rs
    i := i + 1
  let hdr := "#ifndef SUNDANCE_SOLVER_DECLS_H\n#define SUNDANCE_SOLVER_DECLS_H\n" ++
    "#include \"tqbe_rt.h\"\n\n" ++ emitTypeDecls false tys rets ++
    String.join (fns.map (ppFnDecl symMap)) ++ "\n#endif\n"
  IO.FS.writeFile s!"{outDir}/sundance_solver_decls.h" hdr
  for si in [0:numShards] do
    IO.FS.writeFile s!"{outDir}/sundance_solver_{si}.c"
      ("#include \"sundance_solver_decls.h\"\n\n" ++ "\n".intercalate shards[si]!.toList)
  -- The CLI calls the driver entry point by this exact C name.
  let entry := symMap "sundance_solve_smt2_bytes"
  unless entry == "sundance_solve_smt2_bytes" do
    throw (IO.userError s!"unexpected mangled entry name {entry}")
  IO.println s!"emitted {fns.length} fns into {numShards} shards in {(← IO.monoMsNow) - t0} ms"
