/-
Native Lean 4 (`lean -c` → `clang -O3`) benchmark driver for `bench/lcnf/run_lcnf_vs_lean_bench.sh`.

`run_lcnf_vs_lean_bench.sh` compiles `BenchKernelsMod.lean` (`namespace LcnfBench` wrapping
`BenchKernels.lean`) into `kernels_lean.o` with `clang -O3` so `.text` sizes are measured on the
exact kernel object file, and links this driver against `kernels_lean.o`.

Outputs `ab_robust.py`-compatible `case=<name> rc=0 ms=<ms> chk=<result>` lines.
-/

import BenchKernelsMod

open LcnfBench

private def timeOne (name : String) (f : Unit → Nat) : IO Unit := do
  let t0 ← IO.monoNanosNow
  let r := f ()
  if r == 4611686018427387903 then IO.eprintln "-"
  let t1 ← IO.monoNanosNow
  let ms := (t1 - t0).toFloat / 1.0e6
  IO.println s!"case={name} rc=0 ms={ms} chk={r}"

private def runSuite (quick : Bool) (k : Nat) : IO Unit := do
  if quick then
    timeOne "ast_eval"      fun () => astEvalBench (12 + k) 4
    timeOne "list_pipeline" fun () => listPipeBench (5000 + k) 4
    timeOne "array_stencil" fun () => arrayStencilBench (8192 + k) 4
    timeOne "collatz_sweep" fun () => collatzSweepBench (25000 + k) 2
    timeOne "byte_parser"   fun () => byteParserBench (4000 + k) 5
    timeOne "bignat_lucas"  fun () => bignatLucasBench (600 + k) 40
  else
    timeOne "ast_eval"      fun () => astEvalBench (16 + k) 10
    timeOne "list_pipeline" fun () => listPipeBench (40000 + k) 10
    timeOne "array_stencil" fun () => arrayStencilBench (65536 + k) 16
    timeOne "collatz_sweep" fun () => collatzSweepBench (200000 + k) 4
    timeOne "byte_parser"   fun () => byteParserBench (32768 + k) 20
    timeOne "bignat_lucas"  fun () => bignatLucasBench (2000 + k) 200

def main (args : List String) : IO Unit := do
  let quick := args.contains "--quick"
  -- `k` is dynamically 0 at runtime (`args.filter (· == "--never") |>.length`) to prevent
  -- constant-folding across the `main` boundary in either compiler.
  let k := (args.filter (· == "--never")).length
  runSuite quick k
