# `leanqbe_run`: Unified LeanQbe CLI

`tools/leanqbe_run/leanqbe_run.py` is a zero-external-dependency Python 3 command-line interface
for exploring, compiling, auditing, and running programs with LeanQbe.

Any on-demand Lean build triggered by the CLI uses the repository's resource-bounded wrapper
(`./scripts/build_bounded.sh -j 2 -m 12G -t 900 --wfail`).

## Quickstart

```bash
# 1. List curated newcomer examples (or smoke-run one in a 12 GiB bounded cgroup)
python3 -B tools/leanqbe_run/leanqbe_run.py examples
python3 -B tools/leanqbe_run/leanqbe_run.py examples --smoke wordloop

# 2. Compile a built-in program, .qbe/.ssa file, .c0 file, .wasm guest, or .lean module
python3 -B tools/leanqbe_run/leanqbe_run.py compile --arch x64 --format asm sumto
python3 -B tools/leanqbe_run/leanqbe_run.py compile --arch arm64 --format elf \
  examples/regex_c0/c/rxm.c0 -o /tmp/rxm_arm64.o
python3 -B tools/leanqbe_run/leanqbe_run.py compile --arch x64 --format asm \
  LeanQbe.T.Examples.UnionFindProg

# 3. Audit a WebAssembly guest (decode, validate, SFI isolation, acyclicity, optional asm)
python3 -B tools/leanqbe_run/leanqbe_run.py wasm-check guest.wasm --arch x64 --emit-asm /tmp/g.s

# 4. Run the <1s Claims/ hygiene, manifest, and X64/Arm64 parity audit (all 79 modules)
python3 -B tools/leanqbe_run/leanqbe_run.py verify-claims

# 5. Execute a scalar .c0, .qbe, .wasm, .lean, or built-in function in the verified InterpVM
python3 -B tools/leanqbe_run/leanqbe_run.py run sumto 100
```

## Subcommands

### `examples`

Lists and smoke-runs the five curated newcomer packages under `examples/`:

1. `wordloop` (`examples/wordloop`) — ~1,160-line 64-bit word language, PHOAS program logic,
   total interpreter, and zero-axiom `word_exec` Collatz proof.
2. `collatz_onefile` (`examples/collatz_onefile`) — single-file QBE-IR Collatz specification,
   WP proof, `qbe_realize` native image, and `qbe_exec` proof tactic.
3. `regex_c0` (`examples/regex_c0`) — verified Antimirov-derivative extended-regex matcher in C0
   (`c/rxm.c0`) with `regex_c0!` tactic.
4. `poly_denote` (`tier1/Examples/PolyDenote`) — kernel-fast `Nat`-packed W16 polynomial `denoteK` and
   verified 5-function C0 commutative-ring normalizer.
5. `native_cec` (`tier1/Examples/NativeCec`) — in-process combinational and sequential hardware
   equivalence checking via `LeanQbe.Attest.runExec`.

Flags: `--list`, `--smoke [NAME ...]` (alias `--run`), `--full`, `--dry-run`, `--json`.
Temporary `lake-manifest.json` files generated inside standalone example subpackages are cleaned
up automatically so `git status` remains clean.

### `compile`

```bash
python3 -B tools/leanqbe_run/leanqbe_run.py compile \
  --arch x64|arm64 --format asm|elf [-o OUT] [-O0|-O1|-O2|-O3] [--opt-flags SPEC] <INPUT>
```

Supported `<INPUT>` forms:

- **`.qbe` / `.tqbe` / `.ssa` files:** accepts both stock QBE IL (`[export] function w|l $f(...)`
  with `@label` blocks, `phi` joins, loads/stores, comparisons, extensions, and calls) and native
  `tqbe` typed IR (`$f(%x:l) -> l { ... }`).
- **`.c0` / `.c` files:** lowers Extended C0 source through `LeanQbe.T.Frontend.C0.ToFlat`,
  resolving local `#include "..."` headers from the input file's directory and `-I <dir>`.
- **`.lean` modules or `.lean` files:** accepts repository module names (such as
  `LeanQbe.T.Examples.UnionFindProg` or `LeanQbe.T.Examples.LitmusProgsProg:sumto`) as well as
  standalone `.lean` files defining a `LeanQbe.T.Module`, `List LeanQbe.T.Fn`, or `LeanQbe.T.Fn`
  (use `--decl NAME` or `MODULE:NAME` to pick a specific declaration).
- **`.wasm` binaries:** decodes, normalizes, validates, topologically orders when acyclic, and
  lowers to target assembly or ELF64.
- **Built-in programs:** fast path via `leanqbe` / `leanqbe-arm64` (`--list-builtins` lists all).

`--format asm` emits GNU/AT&T x86-64 or AArch64 assembly (`.s`); `--format elf` emits an ELF64
relocatable `.o` using `AsmV2`'s pure-Lean vendor-table instruction encoders (`Elf64` container
serialization, live `Driver` passes, relocations `relocs ≠ []`, and unverified input
parsing/elaboration sit outside per-binary kernel certificates).

### `wasm-check`

```bash
python3 -B tools/leanqbe_run/leanqbe_run.py wasm-check <INPUT.wasm> \
  [--pipeline auto|core|normalize] [--arch x64|arm64] [--emit-asm OUT.s] [--json]
```

Decodes `<INPUT.wasm>` through `LeanQbe.T.Wasm` (strict core decoder or normalizing pipeline),
verifies `validateModule = true`, reports the SFI host-memory and auxiliary-state isolation
contract (`WasmMemInv` / `WasmStateMemInv` and backing `LeanQbe.Claims.Core.WasmSfi` theorem),
checks both direct `Module.checkAcyclic` and topological `wasmOrderAcyclic`, and optionally emits
x86-64 or AArch64 assembly via `Driver`.

### `verify-claims`

```bash
python3 -B tools/leanqbe_run/leanqbe_run.py verify-claims [--filter SUBSTR] [--json]
```

Runs the `<1s` static claims, README link/count, manifest, `headlines.d`, hygiene, and X64/Arm64
declaration-parity checks in parallel, then prints an indexed human-readable summary of all 79
`LeanQbe/Claims/{Core,X64,Arm64}/*.lean` audit modules.

### `run`

```bash
python3 -B tools/leanqbe_run/leanqbe_run.py run <INPUT> [ARGS...] [--fn NAME] [--fuel N] [--json]
```

Executes a scalar function from a `.c0`, `.qbe`, `.wasm`, `.lean` module, or built-in program
directly inside LeanQbe's verified machine-free interpreter (`LeanQbe.T.Native.InterpVM`),
initializing a sandboxed `vmCtx` and linear-memory arena automatically for `.wasm` guests.

## Running Tests

```bash
python3 -B -m unittest tools/leanqbe_run/test_leanqbe_run.py
```
