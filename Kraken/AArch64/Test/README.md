# Kraken AArch64 Assembly Test Suite

This directory contains the assembly-level test suite used to validate Kraken’s AArch64 semantics against execution under QEMU (`qemu-aarch64`).

## Writing Tests

Tests are written as sequences of ARM64/AArch64 instructions.

### Handling Undefined Flags

If an instruction leaves flags undefined, exclude them using a preamble comment:
```assembly
# Undefined flags: n, z, c, v
add x1, x1, #10
```

### Symbols Resolved by the Linker

Kraken runs the test under a fake layout, so a test gives the values that the linker supplies for
the GOT and TLS relocation operators, one per preamble comment
`# Resolved: <modifier> <symbol> = <value>`:
```assembly
# Resolved: tprel tv = 0x1240
add x0, x1, :tprel_hi12:tv
```
`<modifier>` is `got`, `gottprel` or `tlsdesc` (the address of the symbol's GOT entry) or `tprel`
(its offset from the thread pointer), and `<value>` a decimal or `0x` hexadecimal integer in the
`Int64` range, optionally negative. The runner rejects a malformed line, a second line for the
same modifier and symbol, and a missing or unused value. Leading whitespace is
allowed. The test compares the final registers with the linked binary under QEMU, so a value is
checked only through the results that depend on it. The values describe the binary only if every
relocation is in range, as AAELF64 requires; GNU ld can truncate some out-of-range GOT and TLS
displacements without an error. GNU ld relaxes the small initial-exec and the TLS-descriptor
sequences of the static test binary, and the runner does not map the GOT that the tiny
initial-exec load reads, so only local-exec TLS runs here; `SemanticsTests.lean` runs the other
sequences.

## Running Tests

Ensure you have an AArch64 cross-assembler/linker (`gcc-aarch64-linux-gnu` or `clang` + `lld`), `qemu-user` (`qemu-aarch64`), and the runner built (`lake build krakenrunner_aarch64`).

### Execution Commands
```bash
# Run all AArch64 tests
python3 Kraken/AArch64/Test/asm_tests.py Kraken/AArch64/Test/asm

# Run a specific test
python3 Kraken/AArch64/Test/asm_tests.py Kraken/AArch64/Test/asm/test_add.S

# Manual inspection of Kraken output
./.lake/build/bin/krakenrunner_aarch64 Kraken/AArch64/Test/asm/test_add.S
```

Kraken's initial state has no pointer authentication (`MachineData.pauth = none`), so both
`asm_tests.py` and `fuzz_aarch64.py` run `qemu-aarch64 -cpu cortex-a57`, which has no FEAT_PAuth
either, rather than whichever CPU qemu picks by default. On it, `paciasp`, `autiasp` and the other
PAC hints are `nop`s, which `test_pac_hints.S` checks: under `-cpu max`, which has FEAT_PAuth, it
fails (`autiasp` raises SIGILL). Kraken's semantics with FEAT_PAuth (`MachineData.pauth = some _`)
are tested in `SemanticsTests.lean` against a stand-in PAC function, not on hardware: qemu's PAC
algorithm uses keys that the program cannot read.

## Differential Fuzzing

`fuzz_aarch64.py` runs semi-random sequences of instructions under qemu, checking them
against Kraken semantics. More details are in `Kraken/X64/Test/README.md`.

```bash
# Default run; reports the pool size and the mnemonics run least often.
python3 Kraken/AArch64/Test/fuzz_aarch64.py --batches 1 --batch-size 50
#   pool: 97 mnemonics
#   batch 1/1: 50 seqs, 90 seq/s, 0 failures
#   never accepted into a sequence (jumps, or every form faults): b, b.al, b.ls, b.nv, b.vc, bl, blr, br, ret
#   least run: ldursb (1), b.cc (1), b.pl (2), b.ne (2), b.gt (2)
# (the fuzzer runs straight-line code only: a branch is accepted only when it is not taken)

# Fuzz only mnemonics that start with one of the given prefixes.
python3 Kraken/AArch64/Test/fuzz_aarch64.py --only ldr,str

# Reports what would be included in the pool (e.g., {"pool":["ldr","ldrb","ldrh","ldrsb","ldrsh","ldrsw"],"runs":{},"seqs":[]})
echo '{"seed": 42, "count": 0, "length": 12, "only": ["ldr"]}' | ./.lake/build/bin/krakenrunner_aarch64 --generate
```
