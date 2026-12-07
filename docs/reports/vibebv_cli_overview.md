# VibeBV Standalone SMT-LIB2 `QF_BV` Solver CLI Overview

## 1. Summary

`tools/vibebv/` provides a standalone, zero-external-dependency SMT-LIB2 `QF_BV`
command-line solver front door on top of LeanQbe's machine-code-verified bitvector
and SAT/algebraic kernels:

```
SMT-LIB2 (.smt2)
   │
   ▼  tools/vibebv/smt2_to_bvp1.py  (untrusted front-end + DAG lowerer)
BVP1 Binary Wire Format (.bvp1, 32 opcodes, little-endian u32 words)
   │
   ├──► [mode=arisca / auto mul-miter] ──► bv_solve_bytes_arisca
   │      (LeanQbe/T/Examples/Bitblast/Src/ArtSolver.lean
   │       + WasmFull SFI guest + verified ARiSCA polynomial checker)
   │       └─► rc == 20: UNSAT (certified polynomial equivalence)
   │       └─► rc == 0 : fallback to Bitblast + Kissat in auto mode
   │
   └──► [mode=kissat / auto fallback]  ──► bv_solve_bytes
          (LeanQbe/T/Examples/Bitblast/Src/Driver.lean
           + Tseitin COI DIMACS + Kissat 4.0.4 CDCL kernel)
           └─► rc == 20: UNSAT
           └─► rc == 10: SAT -> bit-model decode -> independent QF_BV check
```

All repository additions live strictly under `tools/vibebv/` and this overview
report; native build products (`vibebv_bvp1_cli`, `libvibebv_qbe.so`, and ELF64
`.o` caches) are emitted into `/tmp`.

---

## 2. Repository Layout (`tools/vibebv/`)

| File | Role |
| :--- | :--- |
| `tools/vibebv/smt2_to_bvp1.py` | Iterative SMT-LIB 2.6 lexer/parser, hash-consed `QF_BV` AST, pure-combinational `BVP1` serializer, `BVProgInit`-mirror `BVP1` validator/evaluator, and reference `QF_BV` model checker |
| `tools/vibebv/vibebv.py` | Top-level SMT-LIB2 `QF_BV` CLI & Python driver (`--mode auto\|kissat\|arisca`, `--model`, incremental `push`/`pop`/`get-model`/`get-value`, `--stats`, `--json`) |
| `tools/vibebv/vibebv_bvp1_cli.c` | Guarded-`mmap` (`PROT_NONE`) C99 native runner & `ctypes` shared library wrapper around `bv_solve_bytes` and `bv_solve_bytes_arisca` |
| `tools/vibebv/build_vibebv_cli.sh` | Bounded Lake + LeanQbe verified ELF64 assembler (`AsmV2.lowerDirectives` + `AsmV2.emitElf64`) build script for `x64` and `arm64` |
| `tools/vibebv/test_vibebv.py` | Differential test & mini-benchmark suite (`61` SMT-LIB2 `QF_BV` problems across `8` categories) |
| `tools/vibebv/README.md` | User-facing CLI guide, supported SMT-LIB2 subset, and benchmark summary |

---

## 3. `BVP1` Wire Format & Semantic Bridging

The `BVP1` binary wire format (`LeanQbe/T/Examples/Bitblast/Ref/BVProgInit.lean`
and `LeanQbe/T/Examples/Bitblast/Src/Validate.lean`) consists of 32-bit
little-endian words:

1. **Header (`8` words / `32` bytes)**:
   `[0x31505642 ("BVP1"), 1, n_vars, n_nodes, n_cwords, root, 0, 0]`.
2. **Variable Table (`2 * n_vars` words)**:
   `(bv_idx, width)` pairs assigning 1-based contiguous AIG atom slices
   `atom_base[0] = 1`, `atom_base[k + 1] = atom_base[k] + width[k]` with total
   bits `< 2^28`.
3. **Constant Pool (`n_cwords` words)**:
   Little-endian 32-bit limbs (`ceil(w / 32)` words per `OP_CONST`).
4. **Topological DAG Nodes (`5 * n_nodes` words)**:
   `(op, w, a, b, c)` across `22` `BVExpr` opcodes (`0..21`) and `10`
   `BVLogicalExpr` opcodes (`22..31`).

### Key Semantic Bridges in `smt2_to_bvp1.py`

- **Unsigned & Signed Division (`bvudiv`, `bvurem`, `bvsdiv`, `bvsrem`, `bvsmod`)**:
  `BVP1` opcode `8` (`OP_UDIV`) implements Lean `BitVec` division (`x / 0 = 0`),
  whereas SMT-LIB 2.6 specifies `(bvudiv x 0) = ~0`. `smt2_to_bvp1.py` masks
  `OP_UDIV(x, y)` with `replicate(w, ~msb(y | -y))` so `y = 0` yields `~0` with
  zero auxiliary variables. `bvsdiv`, `bvsrem`, and `bvsmod` normalize operands
  to unsigned magnitudes, invoke a single `OP_UDIV`/`OP_UMOD` node, and restore
  output signs matching SMT-LIB 2.6 on all `y = 0` and `INT_MIN / -1` cases.
- **Zero-Variable Term-Level `ite`**:
  Boolean conditions inside BitVec `(ite c t f)` terms are lowered into 1-bit
  `BVExpr` shadows (`OP_REPLICATE` bitwise muxes), avoiding Skolem variables and
  preserving `OP_BNOT(OP_EQ(lhs, rhs))` miter roots for `ARiSCA`.

---

## 4. Verification Boundary & Runtime Guards

- **Verified Kernel Code**:
  - `bv_solve_bytes`: `Bitblast` (`Validate` + AIG bitblaster + COI Tseitin
    DIMACS writer) linked with `Kissat` (`482` C0/IR functions lowered through
    `LeanQbe.T` and `AsmV2.emitElf64` with `0` relocations).
  - `bv_solve_bytes_arisca`: `Bitblast` core + `ArtSolver` + `WasmFull` SFI
    runtime + `GuestEmit` (`114` host + `310` guest functions) verifying
    algebraic polynomial equivalence certificates over `1..128`-bit miters.
- **Untrusted Front-End & Safeguards**:
  - `smt2_to_bvp1.py` and `vibebv_bvp1_cli.c` sit outside the Lean proof kernel.
  - `bv_validate` inside `bv_solve_bytes` / `bv_solve_bytes_arisca` rejects any
    malformed, out-of-bounds, or cyclic `BVP1` payload fail-closed (`rc = 0`).
  - `vibebv_bvp1_cli.c` seals `BVP1` inputs `PROT_READ` and brackets both input
    and scratch workspaces with `PROT_NONE` guard pages.
  - On `sat`, `vibebv.py` decodes the bit assignment and independently evaluates
    all original SMT-LIB2 assertions before reporting `sat`.

---

## 5. Benchmark Latency Summary

<!-- BENCH_REPORT_START -->
Measured on Linux `x86_64` across `61` SMT-LIB2 `QF_BV` differential test cases
(`16` SAT + `45` UNSAT, widths `1..128` bits, `6.80 s` total wall time, `100%`
verdict agreement via `python3 -B tools/vibebv/test_vibebv.py --bench-table`):

| Category | Cases | SAT / UNSAT | Avg Encode (ms) | Avg Solve (ms) | Max Solve (ms) |
| :--- | ---: | :---: | ---: | ---: | ---: |
| `arith` | 8 | 2 / 6 | 0.359 | 4.314 | 20.050 |
| `div` | 11 | 3 / 8 | 0.297 | 12.111 | 59.713 |
| `shift` | 8 | 2 / 6 | 0.226 | 0.443 | 1.036 |
| `slice` | 8 | 1 / 7 | 0.220 | 0.237 | 0.651 |
| `cmp_bool` | 8 | 3 / 5 | 0.249 | 1.364 | 5.391 |
| `bitwise` | 5 | 1 / 4 | 0.272 | 2.353 | 7.696 |
| `dag` | 6 | 2 / 4 | 0.781 | 227.020 | 1339.838 |
| `mul_arisca` | 7 | 2 / 5 | 0.300 | 742.062 | 2204.359 |
<!-- BENCH_REPORT_END -->
