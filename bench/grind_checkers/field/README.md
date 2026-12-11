# 4-Way Empirical Benchmark: `GrindCheckers.Field` (`field_rat_eq_bytes`)

A pinned single-core benchmark that compares Lean 4 `grind` with the verified 27-function C0
solver `field_rat_eq_bytes` in `LeanQbe/T/Examples/GrindCheckers/Field/`. The solver checks direct
rational equalities (`Rat` RPN, mode 0) and multivariate common-denominator `PolyQ` equalities
(mode 1). It consists of 18 functions in `Program.lean` plus the 9 `bn_*` primitives of
`LeanQbe/T/LeanLCNF/LcnfC0BigNum.lean`. The four lanes are:

1. **Lean 4 `grind`**: the full tactic time, plus the C++ kernel check of the resulting
   declaration (best of `R` via `Common.MetaBench`), in
   `tier1/Bench/GrindCheckers/field/GrindKernelBench.lean`.
2. **Verified `FastInterp` `Pack64`** (`Common.ExecJit.loadFastInterpPolyProgram`): compiled
   execution time, plus the kernel check of the C0 `denoteK` statement
   (`denoteRpnLhsK` / `denotePolyQOfNatLhsK`).
3. **Verified `LeanQbeNative` W^X x86-64 JIT** (`Common.ExecJit.loadX64ModuleProgram`:
   `compileX64ModuleImage` + `Code.load .x86_64`): execution time, plus the same kernel check.
4. **Extracted C99 `field_rat_eq_bytes`** (`clang -O3`): `extract_field_c0.py`, a wrapper for
   `../extract_cutsat_c0.py --suite field`, extracts the C0 sources from `Program.lean` and
   `LcnfC0BigNum.lean`, and they are linked with `c_field_bench.c`.

Lanes 2 and 3 are run by `tier1/Bench/GrindCheckers/field/FieldBench.lean`, which is the
`lean_exe field_bench` in `tier1/lakefile.toml`.

## Reproduce

```bash
bash bench/grind_checkers/field/run_bench.sh
```

Environment knobs: `FIELD_BENCH_REPS` (default 5), `FIELD_BENCH_CPU` (default `auto`, the idlest
allowed core), and `BENCH_TIMEOUT` (default 1200 s). The script builds
`LeanQbe.T.Examples.GrindCheckers.Field.Proc` and `native/` if their `.olean`s are missing. It then
runs `lake build --wfail Common field_bench` in `tier1/`. The 16 `.frat` payloads and the other
temporaries go in a `mktemp -d` directory under `$TMPDIR`, which is removed on exit.
`bash scripts/tier1_check.sh --suite bench` also builds `field_bench` on x86-64.

## Results (x86-64 Linux, best-of-5)

These numbers come from the run reported with the solver in f6ab0c535. Since then the harness was
refactored onto `LeanQbe.T.Exec` (5950a2114, 44903aa42) and moved into `tier1/` (7f46b7284). The
numbers have not been re-measured.

One-time setup:
* `FastInterp` (`compile` + `slotAlloc` + `fuse` + `pack64` + `checkPacked`): `75.054 ms`
  (`1,772` `Pack64` instructions)
* SysV x86-64 `CodeImage` + W^X `Code.load .x86_64`: `0.067 ms` (`12,820` machine-code bytes)

| Case | Mode | Bytes | `grind` tac (ms) | `grind` kernel (ms) | `FastInterp` exec (ms) | `JIT` exec (ms) | `clang -O3` (ms) | C0 `denoteK` kernel (ms) | `FastInterp`+ker (ms) | `JIT`+ker (ms) | `grind`-ker / `FI`+ker | `grind`-ker / `JIT`+ker | `grind`-ker / `FI`-exec | `grind`-ker / `JIT`-exec |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Harmonic_10` | RPN | 704 | 21.287 | 5.433 | 0.0346 | 0.0137 | 0.00136 | 4.902 | 4.936 | 4.915 | **1.10x** | **1.11x** | 157.1x | 396.7x |
| `Harmonic_25` | RPN | 1664 | 38.396 | 22.716 | 0.0844 | 0.0163 | 0.00436 | 12.344 | 12.428 | 12.360 | **1.83x** | **1.84x** | 269.3x | 1389.9x |
| `Harmonic_50` | RPN | 3264 | 63.740 | 80.781 | 4.4341 | 0.0910 | 0.05511 | 25.244 | 29.678 | 25.335 | **2.72x** | **3.19x** | 18.2x | 887.8x |
| `Harmonic_100` | RPN | 6464 | 130.382 | 426.653 | 140.0134 | 1.9454 | 1.42412 | 59.785 | 199.798 | 61.730 | **2.14x** | **6.91x** | 3.0x | 219.3x |
| `FibCF_10` | RPN | 304 | 24.567 | 21.353 | 0.0153 | 0.0131 | 0.00047 | 2.208 | 2.223 | 2.221 | **9.60x** | **9.61x** | 1398.0x | 1633.5x |
| `FibCF_25` | RPN | 664 | 55.168 | 41.727 | 0.0320 | 0.0141 | 0.00173 | 6.223 | 6.255 | 6.237 | **6.67x** | **6.69x** | 1304.1x | 2960.6x |
| `FibCF_50` | RPN | 1264 | 131.210 | 59.427 | 0.0737 | 0.0178 | 0.00582 | 10.147 | 10.221 | 10.165 | **5.81x** | **5.85x** | 806.3x | 3336.6x |
| `FibCF_100` | RPN | 2496 | 193.061 | 154.087 | 2.9046 | 0.0844 | 0.05697 | 16.699 | 19.604 | 16.783 | **7.86x** | **9.18x** | 53.0x | 1824.9x |
| `HighPow_10` | RPN | 992 | 19.664 | 19.021 | 0.0469 | 0.0142 | 0.00153 | 6.438 | 6.485 | 6.452 | **2.93x** | **2.95x** | 405.6x | 1343.6x |
| `HighPow_25` | RPN | 2432 | 41.477 | 68.590 | 0.1093 | 0.0169 | 0.00479 | 22.017 | 22.126 | 22.034 | **3.10x** | **3.11x** | 627.4x | 4047.1x |
| `HighPow_50` | RPN | 4832 | 74.130 | 519.562 | 6.3659 | 0.1188 | 0.07787 | 32.422 | 38.788 | 32.541 | **13.39x** | **15.97x** | 81.6x | 4372.2x |
| `HighPow_100` | RPN | 9632 | 406.201 | 9507.243 | 60.6625 | 0.8167 | 0.67892 | 69.225 | 129.888 | 70.042 | **73.20x** | **135.74x** | 156.7x | 11640.5x |
| `PolyQ_10` | PolyQ | 512 | 81.549 | 59.141 | 0.0354 | 0.0139 | 0.00040 | 6.112 | 6.148 | 6.126 | **9.62x** | **9.65x** | 1670.7x | 4240.4x |
| `PolyQ_25` | PolyQ | 1232 | 195.753 | 178.942 | 0.0890 | 0.0141 | 0.00119 | 16.633 | 16.722 | 16.647 | **10.70x** | **10.75x** | 2011.7x | 12651.4x |
| `PolyQ_50` | PolyQ | 2432 | 132.176 | 577.602 | 0.2164 | 0.0187 | 0.00212 | 29.585 | 29.801 | 29.604 | **19.38x** | **19.51x** | 2669.7x | 30825.2x |
| `PolyQ_100` | PolyQ | 4832 | 260.516 | 2342.666 | 0.4285 | 0.0272 | 0.00463 | 63.971 | 64.399 | 63.998 | **36.38x** | **36.61x** | 5467.4x | 85972.5x |
| **TOTAL (16 cases)** | — | — | **1869.28** | **14084.95** | **215.546** | **3.237** | **2.3214** | **383.95** | **599.50** | **387.19** | **23.49x** | **36.38x** | **65.3x** | **4351.8x** |
| **GEOMEAN speedup** | — | — | — | — | — | — | — | — | — | — | **6.82x** | **7.89x** | **338.2x** | **3205.7x** |
