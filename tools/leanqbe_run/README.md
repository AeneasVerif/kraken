# `leanqbe_run`: Unified LeanQbe CLI

`tools/leanqbe_run/leanqbe_run.py` is a Python 3 command-line interface, with no
dependencies outside the standard library, for exploring, compiling, auditing,
and running programs with LeanQbe. Helper modules: `lean_drivers.py` generates
the Lean driver snippets, and `qbe_frontend.py` converts stock QBE IL and
collects C0 `#include` headers.

Any repository targets the CLI needs that are not built yet are built with
`./scripts/build_bounded.sh -j 2 -m 12G -t 900 --wfail`. Other Lake/Lean
commands are wrapped in `timeout 900` and, when `systemd-run --user --scope`
works, a `MemoryMax=12G` scope. The global `--root DIR` flag overrides the
auto-detected repository root.

## Quickstart

```bash
# 1. List curated newcomer examples, or build and smoke-run one
python3 -B tools/leanqbe_run/leanqbe_run.py examples
python3 -B tools/leanqbe_run/leanqbe_run.py examples --smoke wordloop

# 2. Compile a built-in program, .qbe/.ssa file, .c0 file, .wasm guest, or Lean module
python3 -B tools/leanqbe_run/leanqbe_run.py compile --arch x64 --format asm sumto
python3 -B tools/leanqbe_run/leanqbe_run.py compile --arch arm64 --format elf \
  examples/regex_c0/c/rxm.c0 -o /tmp/rxm_arm64.o
python3 -B tools/leanqbe_run/leanqbe_run.py compile --arch x64 --format asm \
  LeanQbe.T.Examples.UnionFindProg

# 3. Audit a WebAssembly guest (decode, validate, SFI theorem, acyclicity, optional asm)
python3 -B tools/leanqbe_run/leanqbe_run.py wasm-check guest.wasm --arch x64 --emit-asm /tmp/g.s

# 4. Run the fast claims/hygiene/parity audit and summarize the LeanQbe/Claims modules
python3 -B tools/leanqbe_run/leanqbe_run.py verify-claims

# 5. Execute a scalar function in LeanQbe's interpreter
python3 -B tools/leanqbe_run/leanqbe_run.py run sumto 100
```

## Subcommands

### `examples`

Lists, and optionally builds and smoke-runs, the five curated examples:

| Name | Location | Summary |
|---|---|---|
| `wordloop` | [`examples/wordloop`](../../examples/wordloop) | 64-bit word language (about 1,160 lines of Lean) with a PHOAS program logic, total interpreter, and zero-axiom `word_exec` Collatz proof |
| `collatz_onefile` | [`examples/collatz_onefile`](../../examples/collatz_onefile) | Single-file QBE-IR Collatz spec, WP proof, `qbe_realize` native image, and `qbe_exec` tactic |
| `regex_c0` | [`examples/regex_c0`](../../examples/regex_c0) | Verified derivative-based extended-regex matcher in C0 (`c/rxm.c0`) with the `regex_c0!` tactic |
| `poly_denote` | [`tier1/Examples/PolyDenote`](../../tier1/Examples/PolyDenote) | `Nat`-packed W16 polynomial `denoteK` and a verified C0 commutative-ring normalizer |
| `native_cec` | [`tier1/Examples/NativeCec`](../../tier1/Examples/NativeCec) | In-process combinational and sequential equivalence checking via `LeanQbe.Attest.runExec` |

Flags: `-l`/`--list`, `--smoke [NAME ...]` (alias `--run`), `--full` (runs the
larger demo commands, such as `RegexC0Demo`, `PolyNorm`, or
`scripts/tier1_check.sh --suite examples`), `--dry-run` (print the bounded
commands without running them), and `--json`. Example names can also be passed
as positional arguments. Any `lake-manifest.json` files created inside the
standalone example packages, `native/`, or `attest/` during a run are removed
afterwards.

### `compile`

```bash
python3 -B tools/leanqbe_run/leanqbe_run.py compile \
  [--arch x64|arm64] [--format asm|elf] [-o OUT] [-O0|-O1|-O2|-O3] [--opt-flags SPEC] \
  [--no-loop-align] [--decl NAME] [-I DIR ...] [--list-builtins] <INPUT>
```

`--arch` defaults to the host architecture and `--format` defaults to `asm`.
`--format elf` requires `-o` (use `-o -` for stdout).

Supported `<INPUT>` forms:

- **`.qbe` / `.tqbe` / `.ssa` files:** stock QBE IL (`[export] function w|l $f(...)`
  with `@label` blocks and `phi` joins), converted by `qbe_frontend.py`, or
  native `tqbe` typed IR.
- **`.c0` / `.c` files:** Extended C0 source lowered through
  `LeanQbe.T.Frontend.C0.{Parser,Lower,ToFlat}`. Local `#include "..."` headers are resolved
  relative to the input file's directory and any `-I DIR` paths.
- **Lean modules or `.lean` files:** repository module names (such as
  `LeanQbe.T.Examples.UnionFindProg` or `LeanQbe.T.Examples.LitmusProgsProg:sumto`)
  or standalone `.lean` files defining a `LeanQbe.T.Module`, `List LeanQbe.T.Fn`,
  or `LeanQbe.T.Fn`. Use `--decl NAME` or `MODULE:NAME` to pick a declaration.
- **`.wasm` binaries:** decoded, validated, and lowered through `LeanQbe.T.Wasm`.
- **Built-in programs:** passed to the `leanqbe` / `leanqbe-arm64` executables
  (`--list-builtins` lists the names).

`--format asm` emits AT&T x86-64 or AArch64 assembly. `--format elf` emits an
ELF64 relocatable object through LeanQbe's pure-Lean `AsmV2` assembler
(`LeanQbe.T.{Amd64,Arm64}.AsmV2.assembleDirectivesToElf64`). The CLI itself,
`qbe_frontend.py`, and the generated Lean drivers are not verified.

### `wasm-check`

```bash
python3 -B tools/leanqbe_run/leanqbe_run.py wasm-check <INPUT.wasm> \
  [--pipeline auto|core|normalize] [--arch x64|arm64] [--emit-asm OUT.s | -o OUT.s] [--json]
```

Decodes the module with the strict core decoder or the normalizing pipeline
(`auto` tries core first), checks `validateModule = true`, and reports which
`LeanQbe.Claims.Core.WasmSfi` theorem gives the SFI guarantee for that pipeline
(`decodeAndLowerWasm_semScc`, `decodeNormalizeAndLowerWasm_semScc`, or
`decodeNormalizeAndLowerWasm_state_semScc`). It then checks direct
`checkAcyclic` and topological `wasmOrderAcyclic` acyclicity. With `--arch` it
also lowers to x86-64 or AArch64; with `--emit-asm` it writes the assembly.

### `verify-claims`

```bash
python3 -B tools/leanqbe_run/leanqbe_run.py verify-claims [--filter SUBSTR] [--json]
```

Runs, in parallel, `scripts/check_readme_claims.py` checks (`fast=True` with
headline verification), `scripts/lean_imports.py` static headline checks, and
`scripts/check_claims_parity.py`, then loads the claims manifest. It prints a
summary of every `LeanQbe/Claims/{Core,X64,Arm64}/*.lean` module (79 at the
time of writing), with line, theorem, and `#guard_msgs` axiom-check counts.

### `run`

```bash
python3 -B tools/leanqbe_run/leanqbe_run.py run <INPUT> [ARGS...] \
  [--fn NAME] [--fuel N] [--mem-pages N] [--json]
```

Executes a scalar function from a `.c0`, `.qbe`, `.wasm`, `.lean`, or built-in
input with `LeanQbe.T.Native.interpFlatFast` (in
`LeanQbe/T/Native/InterpVM.lean`). Arguments are decimal or `0x` hex integers.
`--fn` defaults to the last function, `--fuel` defaults to 1000000, and
`--mem-pages` (default 2, 64 KiB pages) sizes the scratch arena or the minimum
Wasm linear memory. For `.wasm` guests, a VM context region and a
linear-memory region are set up automatically.

## Running tests

```bash
python3 -B -m unittest tools/leanqbe_run/test_leanqbe_run.py
```
