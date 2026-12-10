# Kraken RISC-V Assembly Test Suite

Assembly-level tests that check Kraken's RISC-V semantics (RV64IM, and RV32IM
with `--rv32`) against execution under QEMU user mode (`qemu-riscv64` /
`qemu-riscv32`). The suite was added with the Milestone 1 `Kraken/RISCV` port
(38373c3f1, merged in 549ef7293).

Contents:

- `asm/`: test programs (`test_alu.S`, `test_branch.S`, `test_mem.S`,
  `test_muldiv.S`, `test_rv64.S`). The Lean tests `Kraken/RISCV/ParserTests.lean`
  and `Kraken/RISCV/PrintTests.lean` also read these files.
- [`asm_tests.py`](asm_tests.py): assembles each test with a harness, runs it
  under QEMU, runs the same instructions through `krakenrunner_riscv`, and
  compares the final register states.
- [`fuzz_riscv.py`](fuzz_riscv.py): batched differential fuzzer (RV64IM only).

The runner is the `krakenrunner_riscv` executable declared in `lakefile.toml`
(root [`KrakenRunnerRISCV.lean`](../../../KrakenRunnerRISCV.lean)):

```text
krakenrunner_riscv [--rv32|--rv64] <assembly.S> [init_regs.json]
krakenrunner_riscv --generate < request.json   # random deterministic sequences (RV64IM)
krakenrunner_riscv --batch < sequences.json    # predict final states (RV64IM)
```

## Writing tests

Tests are sequences of GNU RISC-V instructions, using `x0`..`x31` or standard
ABI register names, with `#` line comments. Add a `# Requires: rv64` line to
tests that use RV64-only instructions; `--rv32` runs skip them.

RISC-V has no condition-flags register, so tests compare only the 32
general-purpose registers. To check memory, load the value back into a
register. In the initial state, `x0` is hardwired to zero, `x2`/`sp` is
`0xcafe200`, the 800-byte stack at `[sp - 800, sp)` is filled with `0xff`, and
all other registers are zero (unless `--fuzz` randomizes them). No
`# Undefined flags:` preamble is needed.

When testing `jal`/`jalr` or `auipc`, do not leave raw code addresses in
registers at the end of a test (take the difference of two PCs instead). The
QEMU harness places `.text` at a different address than Kraken's
`Program.fakeLayout`.

## Running tests

Requirements:

- A RISC-V assembler and linker: GNU `riscv64-linux-gnu-as`/`-ld`, or `clang`
  plus `ld.lld` (an `ld.lld` shipped with an elan toolchain is also found).
- `qemu-riscv64` / `qemu-riscv32` (or their `-static` variants).
- The runner, built with `lake build krakenrunner_riscv`.

On Ubuntu:

```bash
sudo apt-get update && sudo apt-get install -y gcc-riscv64-linux-gnu qemu-user
```

```bash
# Run all RISC-V tests (RV64IM by default)
python3 Kraken/RISCV/Test/asm_tests.py Kraken/RISCV/Test/asm

# Run a specific test
python3 Kraken/RISCV/Test/asm_tests.py Kraken/RISCV/Test/asm/test_alu.S

# Run each test with several random initial register states
python3 Kraken/RISCV/Test/asm_tests.py Kraken/RISCV/Test/asm --fuzz 20 --seed 42

# RV32IM mode (qemu-riscv32; passes --rv32 to krakenrunner_riscv)
python3 Kraken/RISCV/Test/asm_tests.py --rv32 Kraken/RISCV/Test/asm

# Inspect Kraken's output directly
./.lake/build/bin/krakenrunner_riscv Kraken/RISCV/Test/asm/test_alu.S
```

## Differential fuzzing

`fuzz_riscv.py` asks `krakenrunner_riscv --generate` for random RV64IM
instruction sequences, runs them under `qemu-riscv64`, and compares the results
with Kraken's `--batch` predictions. It uses the shared driver in
`Kraken/Test/fuzz.py` (flags `--seed`, `--batches`, `--batch-size`, `--length`,
and `--only`). See [Kraken/X64/Test/README.md](../../X64/Test/README.md) for a
fuller description of the fuzzer.

```bash
# Default run; reports the pool size and the least-run mnemonics
python3 Kraken/RISCV/Test/fuzz_riscv.py --batches 1 --batch-size 50

# Fuzz only mnemonics that start with one of the given prefixes
python3 Kraken/RISCV/Test/fuzz_riscv.py --only lb,lh,lw,ld,sb,sh,sw,sd

# Show the instruction pool without running QEMU
echo '{"seed": 42, "count": 0, "length": 12, "only": ["mul"]}' | ./.lake/build/bin/krakenrunner_riscv --generate
```
