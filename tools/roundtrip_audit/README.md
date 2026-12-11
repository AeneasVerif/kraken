# Assembly Roundtrip Lifter and 3-Oracle Regret Audit (`tools/roundtrip_audit/`)

A self-diagnostic for LeanQbe's backends: lift existing assembly back into
LeanQbe IR, recompile it, and score how much worse (or better) LeanQbe's output
is than the original. This corresponds to phase `PR-RT-0a..0d` of the
"no worse than roundtrip" backend effort (introduced in 46659063f and extended
to the crypto, codecs, and Hare corpora in ecb49a146).

```text
asm A --Kraken.{X64,AArch64}.Parser.parse--> AST --AsmLift{X64,Arm64}--> TFlatFn
      --LeanQbe (Profile A: -O2, Profile B: -O0 + dceP)--> asm A'
```

## Components

- **Lifters** (Lean, in `LeanQbeTest/T/`):
  - `LeanQbeTest/T/AsmLiftCommon.lean`: architecture-independent `TFlat` SSA
    builder, constant-folding smart constructors, multi-block `TFlat.group` CFG
    builder, well-formedness checks, and JSON helpers.
  - `LeanQbeTest/T/AsmLiftX64.lean`: x86-64 lifter over `Kraken.X64`. It tracks
    flags lazily with backward `CF`/`OF` liveness, so carry chains such as
    `adc`/`sbb`/`adcx`/`adox` lift to `.addc`/`.subb` only when needed. It
    promotes `[rsp + k]` / `[rbp + k]` stack slots to SSA (`mem2reg`), lowers
    `cmp`/`test`/`jcc`/`jmp` CFGs, and optionally accepts `clc`/`bzhi` crypto
    extension markers.
  - `LeanQbeTest/T/AsmLiftArm64.lean`: AArch64 lifter over `Kraken.AArch64`. It
    tracks `NZCV` lazily, fuses adjacent `MUL` + `UMULH`/`SMULH` pairs (in
    either order) into wide multiplies, constant-folds `MOVZ`/`MOVN`/`MOVK`,
    materializes literal-pool `LDR =imm` loads, and lowers `B`/`B.cond`/`CBZ`/
    `CBNZ`/`TBZ` CFGs.
- **Lean batch drivers** (run with `lake env lean --run`):
  - [`RoundtripX64.lean`](RoundtripX64.lean): subcommands `oracle1 <out_dir>`,
    `batch <manifest.tsv> <out_dir>`, `census <out_dir>`, and `dump_c <out_dir>`
    (emits `PrintC` C99 for Oracle 2).
  - [`RoundtripArm64.lean`](RoundtripArm64.lean): subcommands `oracle1`,
    `batch`, and `census`.
- **Lean tests:** `LeanQbeTest/T/AsmRoundtripMvpTest.lean`,
  `LeanQbeTest/T/AsmRoundtripMvpX64Test.lean`, and
  `LeanQbeTest/T/AsmRoundtripMvpArm64Test.lean`.
- **Python tooling:**
  - [`split_asm.py`](split_asm.py): splits multi-function `.s` files
    (and converts NASM `.asm` to AT&T) into per-function snippets and records a
    mnemonic census (`--out-dir` is required; also accepts `--arch`,
    `--allow-crypto-ext`, and `--abi`).
  - [`score_roundtrip.py`](score_roundtrip.py): scores `(before, after)` pairs
    with `clang -c`, `llvm-objdump`, and `llvm-mca` (default CPUs `znver3` and
    `znver5` for x86-64, `neoverse-v2` for AArch64) and assigns loss-class blame
    tags. Subcommands: `compare` and `baseline`.
  - [`audit.py`](audit.py): end-to-end scoreboard generator that runs all
    three oracles (below) and writes Markdown and optional JSON.
  - [`test_roundtrip_audit.py`](test_roundtrip_audit.py): fast Python unit
    tests.

## Oracles (`audit.py`)

1. **LeanQbe idempotence (x86-64 and AArch64):** LeanQbe's own output for the
   baseline suites (`Litmus`, `Collatz`, `Curve25519`, `UnionFind`, `LratBytes`,
   `LratTrim`), plus `Ed25519`, `X25519`, `P256Ecc`, `Sha512`, `Codecs`, and
   `Hare`, is lifted and recompiled.
2. **`clang -O3` output (x86-64 and AArch64):** C sources extracted with
   `bench/fastinterp/extract_c0_prog.py` and `bench/kissat/extract_c0_direct.py`,
   plus `bench/fastinterp/c0_bench_driver.c`, `bench/fastinterp/lrat_bytes_c.c`,
   and the `PrintC` output of `RoundtripX64.lean dump_c`.
3. **`fiat-amd64` / CryptOpt kernels (x86-64):** `.asm` files from
   `--fiat-dir` (default `$LEANQBE_FIAT_DIR`, or
   `${XDG_CACHE_HOME:-~/.cache}/lean-qbe/fiat_amd64`; this corpus is not
   vendored in the repository). Each lifted kernel is also checked with a
   10,000-iteration randomized native C differential test.

`audit.py` flags: `--md-out PATH` (required), `--json-out PATH`,
`--work-dir DIR`, `--fiat-dir DIR`, `--llvm-bin DIR`, `--mem-max` (default
`18G`), and `--max-suite-fns` (default 16). Lean drivers run under
`systemd-run --user --scope` with the given memory cap.

## Quick start

```bash
# 1. Python unit tests
python3 -B tools/roundtrip_audit/test_roundtrip_audit.py

# 2. Build the Lean lifter and roundtrip tests
./scripts/build_bounded.sh -j 4 -m 18G -t 1500 --wfail \
  LeanQbeTest.T.AsmRoundtripMvpTest \
  LeanQbeTest.T.AsmRoundtripMvpX64Test \
  LeanQbeTest.T.AsmRoundtripMvpArm64Test

# 3. Compare a single (before.s, after.s) pair
python3 -B tools/roundtrip_audit/score_roundtrip.py compare before.s after.s

# 4. Full 3-oracle audit
python3 -B tools/roundtrip_audit/audit.py \
  --md-out /tmp/roundtrip_baseline_scoreboard.md \
  --json-out /tmp/roundtrip_baseline_scoreboard.json
```
