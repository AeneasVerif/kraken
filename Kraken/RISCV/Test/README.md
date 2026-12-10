# Kraken RISC-V Assembly Test Suite

This directory contains the assembly-level test suite used to validate Kraken's RISC-V (RV64IM and RV32IM) semantics against execution under QEMU (`qemu-riscv64` / `qemu-riscv32`).

## Writing Tests

Tests are written as sequences of canonical GNU RISC-V instructions (`x0`..`x31` or standard ABI names, `#` line comments).

Unlike x86-64 and AArch64, RISC-V has no condition flags register, so tests compare only the 32 general-purpose registers `x0`..`x31` (`x0` is hardwired to zero; `x2`/`sp` starts at `0xcafe200` with an 800-byte stack mapped at `[sp - 800, sp)` filled with `0xff`). No `# Undefined flags:` preamble is needed.

When testing `jal`/`jalr` or `auipc`, avoid leaving raw code addresses in output registers at the end of a test (or take differences between two PCs), because QEMU's `.text` offset after the harness prologue differs from Kraken's `fakeLayout` base address.

## Running Tests

Ensure you have a RISC-V cross-assembler/linker (`gcc-riscv64-linux-gnu` or `clang` + `lld`), `qemu-user` (`qemu-riscv64` / `qemu-riscv32`), and the runner built (`lake build krakenrunner_riscv`).

### CI Setup (Ubuntu)
```bash
sudo apt-get update && sudo apt-get install -y gcc-riscv64-linux-gnu qemu-user
```

### Execution Commands
```bash
# Run all RISC-V tests (RV64IM default)
python3 Kraken/RISCV/Test/asm_tests.py Kraken/RISCV/Test/asm

# Run a specific test
python3 Kraken/RISCV/Test/asm_tests.py Kraken/RISCV/Test/asm/test_alu.S

# Fuzz a test with multiple random initial register states
python3 Kraken/RISCV/Test/asm_tests.py Kraken/RISCV/Test/asm --fuzz 20 --seed 42

# Run tests in RV32IM mode (uses qemu-riscv32 and passes --rv32 to krakenrunner_riscv)
python3 Kraken/RISCV/Test/asm_tests.py --rv32 Kraken/RISCV/Test/asm

# Manual inspection of Kraken output
./.lake/build/bin/krakenrunner_riscv Kraken/RISCV/Test/asm/test_alu.S
```

## Differential Fuzzing

`fuzz_riscv.py` runs semi-random RV64IM sequences of instructions under `qemu-riscv64`, checking them against Kraken semantics. More details are in `Kraken/X64/Test/README.md`.

```bash
# Default run; reports the pool size and the mnemonics run least often.
python3 Kraken/RISCV/Test/fuzz_riscv.py --batches 1 --batch-size 50

# Fuzz only mnemonics that start with one of the given prefixes.
python3 Kraken/RISCV/Test/fuzz_riscv.py --only lb,lh,lw,ld,sb,sh,sw,sd

# Reports what would be included in the pool without running QEMU.
echo '{"seed": 42, "count": 0, "length": 12, "only": ["mul"]}' | ./.lake/build/bin/krakenrunner_riscv --generate
```
