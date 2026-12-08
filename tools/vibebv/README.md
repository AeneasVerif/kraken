# VibeBV (`tools/vibebv/`)

Standalone zero-external-dependency SMT-LIB2 `QF_BV` solver CLI front door for
LeanQbe, wiring:

1. `smt2_to_bvp1.py` — iterative SMT-LIB 2.6 `QF_BV` parser, typechecker,
   hash-consed DAG lowerer, `BVP1` binary wire-format codec, and independent
   arbitrary-width `QF_BV` reference evaluator / SAT model checker.
2. `build_vibebv_cli.sh` + `vibebv_bvp1_cli.c` — native ELF64 object builder
   and guarded-`mmap` C99 runner compiling LeanQbe's verified `Bitblast + Kissat`
   (`bv_solve_bytes`) and verified `Bitblast + WasmFull ARiSCA`
   (`bv_solve_bytes_arisca`) IR kernels into `/tmp` (no binaries written into
   the repository). Note that `build_vibebv_cli.sh` compiles the verified IR
   dynamically via `Driver.compileFnFlatWith { copyWiden := false }` +
   `AsmV2.emitElf64` rather than the pre-checked `KEmitData`/`AEmitData`
   certificates, and `smt2_to_bvp1.py`, `vibebv_bvp1_cli.c`, ELF64 container
   serialization, and host linking sit outside kernel proofs (every `sat` model
   is checked at runtime against the original SMT-LIB2 AST).
3. `vibebv.py` — end-to-end SMT-LIB2 `QF_BV` CLI supporting `--mode auto`
   (polynomial miter fast-path via `ARiSCA` with automatic fallback to
   `Bitblast + Kissat`), `--mode kissat`, `--mode arisca`, `--model`,
   incremental `push`/`pop`/`get-model`/`get-value`, `--stats`, and `--json`.

---

## Quick Start

Solve an SMT-LIB2 `QF_BV` file (first run builds and caches the native solver
artifacts under `/tmp/vibebv-cache-*`):

```bash
python3 -B tools/vibebv/vibebv.py problem.smt2
```

Read from `stdin`, print the verified SAT assignment, and emit timing stats:

```bash
python3 -B tools/vibebv/vibebv.py - --model --stats <<'SMT'
(set-logic QF_BV)
(declare-const x (_ BitVec 16))
(declare-const y (_ BitVec 16))
(assert (= (bvadd (bvmul x #x0003) (bvmul y #x0005)) #x1234))
(assert (= (bvsub x y) #x0042))
(check-sat)
SMT
```

Prove a 64-bit multiplier commutativity miter using the verified `ARiSCA`
algebraic polynomial engine:

```bash
python3 -B tools/vibebv/vibebv.py - --mode arisca --stats <<'SMT'
(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(declare-const y (_ BitVec 64))
(assert (not (= (bvmul x y) (bvmul y x))))
(check-sat)
SMT
```

Compile SMT-LIB2 directly to a standalone `.bvp1` binary and invoke the native
C runner (`exit 10` = SAT, `exit 20` = UNSAT, `exit 0` = UNKNOWN):

```bash
python3 -B tools/vibebv/smt2_to_bvp1.py problem.smt2 -o /tmp/problem.bvp1 --stats
bash tools/vibebv/build_vibebv_cli.sh -o /tmp/vibebv_bvp1_cli
/tmp/vibebv_bvp1_cli /tmp/problem.bvp1 --mode auto --dump-model
```

Run the differential test & mini-benchmark suite:

```bash
python3 -B -m unittest tools/vibebv/test_vibebv.py
python3 -B tools/vibebv/test_vibebv.py --bench-table
```

---

## CLI Options (`vibebv.py`)

| Option | Description |
| :--- | :--- |
| `<input.smt2 \| ->` | Input SMT-LIB2 `QF_BV` script path or `-` for `stdin` |
| `--mode auto\|kissat\|arisca` | Dispatch mode (`auto` tries `ARiSCA` on `1..128`-bit mul miters, then `Kissat`) |
| `-m`, `--model` | Print `(define-fun ...)` model block after each `sat` result |
| `--no-verify-model` | Skip independent Python `QF_BV` model verification on `sat` |
| `--backend ctypes\|cli` | In-process `libvibebv_qbe.so` (`ctypes`, default) or `vibebv_bvp1_cli` subprocess |
| `--timeout SEC` | Per-query Kissat fuel timeout in seconds (default: `10.0`, `1.5e7` ticks/s) |
| `--fuel N` | Explicit deterministic Kissat search/propagation fuel budget |
| `--work-mb N` | Initial scratch arena size in MiB (`0` = auto-sized from `BVP1` DAG stats) |
| `--max-work-mb N` | Maximum scratch arena size in MiB on `2x` OOM retry (default: `1024`) |
| `--emit-bvp1 PATH` | Save the serialized `BVP1` wire-format payload to `PATH` |
| `--stats` | Print encoding, native kernel time, engine, and arena metrics to `stderr` |
| `--json` | Emit structured JSON result(s) to `stdout` |

---

## Supported SMT-LIB2 `QF_BV` Subset

### Commands
- `(set-logic QF_BV)` (also accepts `ALL`, `QF_ABV`, `QF_UFBV` when restricted to
  0-ary `Bool` / `BitVec` declarations)
- `(set-info :keyword value)` and `(set-option :keyword value)`
- `(declare-const x Sort)` and 0-ary `(declare-fun x () Sort)`
- `(define-const x Sort body)` and 0-ary / parameterized `(define-fun f ((p Sort) ...) Sort body)`
- `(assert term)`
- `(push [n])`, `(pop [n])`, `(reset-assertions)`, `(reset)`
- `(check-sat)`, `(get-model)`, `(get-value (t1 ...))`, `(echo "...")`, `(exit)`

### Sorts, Literals & Scoping
- Sorts: `Bool` and `(_ BitVec w)` for `1 <= w < 2^28`
- Literals: `true`, `false`, `#b...`, `#x...`, `(_ bv<N> <w>)`
- Identifiers: bare symbols, quoted symbols `|...|`, `;` line comments, term
  annotations `(! term :named sym)`
- Parallel `(let ((v1 e1) ... (vk ek)) body)` with hash-consed `O(|DAG|)` sharing
  and iterative stack-safe elaboration

### Operators
- **Core Boolean**: `not`, `and`, `or`, `xor`, `=>` (right-associative),
  `=` (chainable), `distinct` (pairwise), `ite`
- **BitVec Arithmetic**: `bvadd`, `bvsub`, `bvmul`, `bvneg`, `bvudiv`, `bvurem`,
  `bvsdiv`, `bvsrem`, `bvsmod`
- **BitVec Bitwise**: `bvand`, `bvor`, `bvxor`, `bvnot`, `bvnand`, `bvnor`,
  `bvxnor`, `bvcomp`
- **BitVec Shifts & Rotates**: `bvshl`, `bvlshr`, `bvashr`,
  `(_ rotate_left n)`, `(_ rotate_right n)`
- **BitVec Slicing & Extensions**: `concat` (variadic left-associative),
  `(_ extract hi lo)`, `(_ zero_extend k)`, `(_ sign_extend k)`, `(_ repeat n)`
- **BitVec Predicates**: `=`, `distinct`, `bvult`, `bvule`, `bvugt`, `bvuge`,
  `bvslt`, `bvsle`, `bvsgt`, `bvsge`
- **Overflow & Bit-Count Extensions**: `bvnego`, `bvuaddo`, `bvsaddo`,
  `bvusubo`, `bvssubo`, `bvsdivo`, `bvclz`, `bvcpop`, `bvbitrev`

---

## Key Lowering & Soundness Details

1. **Exact SMT-LIB 2.6 Division-by-Zero Semantics**:
   Lean's `BitVec` `OP_UDIV` evaluates `x / 0 = 0` (`LeanQbe/T/Examples/Bitblast/Src/OpsDivCpop.lean`),
   whereas SMT-LIB 2.6 defines `(bvudiv x 0) = ~0` (all ones). `smt2_to_bvp1.py`
   lowers `(bvudiv x y)` to `OP_OR(OP_UDIV(x, y), zero_mask(y))` using a
   zero-variable MSB non-zero test `msb(y | -y)`, and lowers `bvsdiv`, `bvsrem`,
   and `bvsmod` via single-divider sign-magnitude circuits matching SMT-LIB 2.6
   across all edge cases (`y = 0` with positive/negative `x`, and `INT_MIN / -1`).
2. **Pure Combinational Term-Level `ite` (`0` Synthetic Variables)**:
   Because `BVP1` separates `BVExpr` (`0..21`) from `BVLogicalExpr` (`22..31`),
   Boolean conditions feeding `(ite cond t f)` on `BitVec w` are lowered to a
   memoized 1-bit `BVExpr` shadow (`OP_REPLICATE` bitwise mux) rather than fresh
   Skolem variables. Unconditional miters `(assert (not (= lhs rhs)))` and
   `(assert (distinct lhs rhs))` therefore preserve exact `OP_BNOT(OP_EQ(lhs, rhs))`
   root structure for `ARiSCA` (`bv_check_miter_root`).
3. **Defense-in-Depth Model Verification**:
   Every `sat` assignment decoded from `bv_solve_bytes` is independently checked
   against the original SMT-LIB2 `AstNode` assertions before reporting `sat`.

---

## Initial Differential Suite & Mini-Benchmark Results

Evaluated on Linux `x86_64` via `python3 -B tools/vibebv/test_vibebv.py --bench-table`
(`61` SMT-LIB2 `QF_BV` problems: `16` SAT + `45` UNSAT, widths `1..128` bits,
`6.80 s` total wall time, `100%` verdict parity against the built-in reference
evaluator, `2^N` exhaustive truth-table oracle on `<= 12`-bit instances, and
`BVP1` round-trip checker):

<!-- BENCH_TABLE_START -->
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
<!-- BENCH_TABLE_END -->
