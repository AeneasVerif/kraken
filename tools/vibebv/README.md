# VibeBV (`tools/vibebv/`)

A standalone SMT-LIB2 `QF_BV` solver CLI built on LeanQbe's verified
bit-vector solver kernels, with no Python dependencies outside the standard
library. It has three parts:

1. [`smt2_to_bvp1.py`](smt2_to_bvp1.py): iterative SMT-LIB 2.6 `QF_BV` parser
   and typechecker, hash-consed DAG lowering to the `BVP1` binary wire format,
   a `BVP1` validator/evaluator, and an independent arbitrary-width `QF_BV`
   reference evaluator used to check SAT models.
2. [`build_vibebv_cli.sh`](build_vibebv_cli.sh) and
   [`vibebv_bvp1_cli.c`](vibebv_bvp1_cli.c): compile LeanQbe's verified IR for
   `bv_solve_bytes` (Bitblast + Kissat) and, unless `--no-arisca` is given,
   `bv_solve_bytes_arisca` (Bitblast + the WasmFull ARiSCA guest, from
   `LeanQbe.T.Examples.Bitblast.Src.ArtSolver` and
   `LeanQbe.T.Examples.Arisca.Build.GuestEmit`) into ELF64 objects. The objects
   are then linked with the C99 runner, which maps its buffers between
   `PROT_NONE` guard pages. Everything is written under `/tmp`, never into the
   repository.
3. [`vibebv.py`](vibebv.py): end-to-end SMT-LIB2 CLI with incremental
   `push`/`pop`, `get-model`/`get-value`, model verification, and JSON output.

Trust boundary: `build_vibebv_cli.sh` compiles the IR on the fly with
`Driver.compileFnFlatWith { copyWiden := false }`, then
`AsmV2.lowerDirectives` + `AsmV2.emitElf64`. It does not reuse the pre-checked
`KEmitData`/`AEmitData` certificates under `LeanQbe/T/Examples/Bitblast/Build/`.
`smt2_to_bvp1.py`, `vibebv_bvp1_cli.c`, ELF64 serialization, and host linking
are outside the kernel proofs. Every `sat` model is checked at runtime against
the original SMT-LIB2 AST unless you pass `--no-verify-model`.

---

## Quick start

Solve an SMT-LIB2 `QF_BV` file. The first run builds the native solver and
caches it under `${TMPDIR:-/tmp}/vibebv-cache-*`:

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

Prove a 64-bit multiplier commutativity miter with the ARiSCA algebraic engine:

```bash
python3 -B tools/vibebv/vibebv.py - --mode arisca --stats <<'SMT'
(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(declare-const y (_ BitVec 64))
(assert (not (= (bvmul x y) (bvmul y x))))
(check-sat)
SMT
```

Compile SMT-LIB2 to a standalone `.bvp1` file and run the native C runner.
Exit code 10 means SAT, 20 means UNSAT, 0 means unknown/timeout, and 1 means a
usage, I/O, or `mmap` error:

```bash
python3 -B tools/vibebv/smt2_to_bvp1.py problem.smt2 -o /tmp/problem.bvp1 --stats
bash tools/vibebv/build_vibebv_cli.sh -o /tmp/vibebv_bvp1_cli
/tmp/vibebv_bvp1_cli /tmp/problem.bvp1 --mode auto --dump-model
```

Run the differential tests and the mini-benchmark:

```bash
python3 -B -m unittest tools/vibebv/test_vibebv.py
python3 -B tools/vibebv/test_vibebv.py --bench-table
```

The native solver tests are skipped when `RUN_VIBEBV_NATIVE=0` is set, or when
`CHECK_NO_LAKE_TESTS=1` is set without prebuilt `VIBEBV_CLI_PATH` /
`VIBEBV_SO_PATH` artifacts.

---

## CLI options

### `vibebv.py`

| Option | Description |
| :--- | :--- |
| `<input.smt2 \| ->` | Input SMT-LIB2 script path, or `-` for `stdin` |
| `--mode auto\|kissat\|arisca` | Dispatch mode (default `auto`: tries ARiSCA on 1..128-bit miters that contain a multiplication and no division, then falls back to Kissat) |
| `-m`, `--model` | Print a `(define-fun ...)` model after each `sat` result |
| `--no-verify-model` | Skip the independent Python `QF_BV` model check on `sat` |
| `--backend ctypes\|cli` | In-process `libvibebv_qbe.so` via `ctypes` (default) or a `vibebv_bvp1_cli` subprocess |
| `--timeout SEC` | Per-`check-sat` budget in seconds, converted to Kissat fuel at 15,000,000 per second (default `10.0`) |
| `--fuel N` | Explicit deterministic Kissat fuel budget (overrides `--timeout`) |
| `--work-mb N` | Initial scratch arena in MiB (`0`, the default, estimates it from the `BVP1` DAG) |
| `--max-work-mb N` | Maximum scratch arena in MiB when retrying after running out of space (default `1024`) |
| `--emit-bvp1 PATH` | Save the serialized `BVP1` payload to `PATH` |
| `--stats` | Print encoding time, native time, engine, and arena metrics to `stderr` |
| `--json` | Emit structured JSON results on `stdout` |

### `build_vibebv_cli.sh`

`[--arch x64|arm64] [--no-arisca] [--rebuild-objs] [-o OUTPUT_BIN] [--shared OUTPUT_SO]`.
`--arch` defaults to the host (from `uname -m`), and `-o` defaults to
`/tmp/vibebv_bvp1_cli` (with an `-arm64` suffix for arm64). Verified objects are
cached in `${TMPDIR:-/tmp}/vibebv-objs-<uid>-<arch>-<fingerprint>`, keyed on the
git tree hashes of `LeanQbe/T/Examples/{Bitblast,Kissat,Arisca}`. Set
`STAGE_LEAN_PATH` to reuse prebuilt `.olean` files instead of running
`scripts/build_bounded.sh`.

### `vibebv_bvp1_cli`

`<problem.bvp1 | -> [--mode auto|kissat|arisca] [--work-mb N] [--max-work-mb N] [--timeout SEC] [--fuel N] [--dump-model] [-q|--quiet]`.

---

## Supported SMT-LIB2 `QF_BV` subset

### Commands

- `(set-logic QF_BV)` (also accepts `ALL`, `QF_ABV`, and `QF_UFBV` when
  restricted to 0-ary `Bool` / `BitVec` declarations)
- `(set-info :keyword value)` and `(set-option :keyword value)`
- `(declare-const x Sort)` and 0-ary `(declare-fun x () Sort)`
- `(define-const x Sort body)`, and 0-ary or parameterized
  `(define-fun f ((p Sort) ...) Sort body)`
- `(assert term)`
- `(push [n])`, `(pop [n])`, `(reset-assertions)`, `(reset)`
- `(check-sat)`, `(get-model)`, `(get-value (t1 ...))`, `(echo "...")`, `(exit)`

### Sorts, literals, and scoping

- Sorts: `Bool` and `(_ BitVec w)` for `1 <= w < 2^28`
- Literals: `true`, `false`, `#b...`, `#x...`, `(_ bv<N> <w>)`
- Identifiers: bare symbols, quoted symbols `|...|`, `;` line comments, and term
  annotations `(! term :named sym)`
- Parallel `(let ((v1 e1) ... (vk ek)) body)`, with hash-consed sharing and
  iterative (stack-safe) elaboration

### Operators

- **Core Boolean**: `not`, `and`, `or`, `xor`, `=>` (right-associative),
  `=` (chainable), `distinct` (pairwise), `ite`
- **BitVec arithmetic**: `bvadd`, `bvsub`, `bvmul`, `bvneg`, `bvudiv`, `bvurem`,
  `bvsdiv`, `bvsrem`, `bvsmod`
- **BitVec bitwise**: `bvand`, `bvor`, `bvxor`, `bvnot`, `bvnand`, `bvnor`,
  `bvxnor`, `bvcomp`
- **BitVec shifts and rotates**: `bvshl`, `bvlshr`, `bvashr`,
  `(_ rotate_left n)`, `(_ rotate_right n)`
- **BitVec slicing and extensions**: `concat` (variadic, left-associative),
  `(_ extract hi lo)`, `(_ zero_extend k)`, `(_ sign_extend k)`, `(_ repeat n)`
- **BitVec predicates**: `bvult`, `bvule`, `bvugt`, `bvuge`, `bvslt`, `bvsle`,
  `bvsgt`, `bvsge`
- **Overflow and bit-count extensions**: `bvnego`, `bvuaddo`, `bvsaddo`,
  `bvusubo`, `bvssubo`, `bvsdivo`, `bvclz`, `bvcpop`, `bvbitrev`

---

## Lowering and soundness details

1. **SMT-LIB 2.6 division by zero.** The Bitblast `OP_UDIV` follows Lean's
   `BitVec` semantics, `x / 0 = 0` (see
   `LeanQbe/T/Examples/Bitblast/Src/OpsDivCpop.lean`). SMT-LIB 2.6 instead
   defines `(bvudiv x 0)` as all ones. `smt2_to_bvp1.py` therefore lowers
   `(bvudiv x y)` to `OP_UDIV(x, y)` OR-ed with an all-ones mask when `y = 0`,
   and lowers `bvsdiv`, `bvsrem`, and `bvsmod` through sign-magnitude circuits
   that match SMT-LIB 2.6, including `y = 0` and `INT_MIN / -1`.
2. **Term-level `ite` without fresh variables.** `BVP1` separates `BVExpr`
   opcodes (`0..21`) from `BVLogicalExpr` opcodes (`22..31`). Boolean
   conditions feeding `(ite c t f)` on `BitVec w` are therefore lowered to a
   memoized 1-bit `BVExpr` and an `OP_REPLICATE` bitwise mux, rather than to
   fresh Skolem variables. Miters `(assert (not (= lhs rhs)))` and
   `(assert (distinct lhs rhs))` keep an `OP_BNOT(OP_EQ(lhs, rhs))` root, which
   is the shape ARiSCA's `bv_check_miter_root` recognizes.
3. **Model verification.** Every `sat` assignment decoded from the native
   solver is checked against the original SMT-LIB2 assertions before `sat` is
   reported.

---

## Mini-benchmark results

These results were recorded when the tool was added (a79ffdf55, also reported in
[docs/reports/vibebv_cli_overview.md](../../docs/reports/vibebv_cli_overview.md))
on Linux `x86_64` with `python3 -B tools/vibebv/test_vibebv.py --bench-table`.
The suite has 61 SMT-LIB2 `QF_BV` problems (16 SAT, 45 UNSAT, widths 1..128
bits). Total wall time was 6.80 s, with 100% verdict parity against the
built-in reference evaluator, the exhaustive truth-table oracle for instances
of at most 12 bits, and the `BVP1` round-trip checker. The problem counts below
match `PROBLEMS` in `test_vibebv.py` at HEAD. The timings have not been
re-measured since.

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
