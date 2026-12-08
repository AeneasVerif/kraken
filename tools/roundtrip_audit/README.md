# Assembly Roundtrip Diagnostic Lifter & 3-Oracle Regret Audit (`tools/roundtrip_audit/`)

Self-diagnostic engine implementing **Phase 0 (`PR-RT-0a..0d`)** of the LeanQbe
*"No-Worse-Than-Roundtrip"* backend guarantee (`0` compiler/Kraken/backend edits):

$$\text{asm } A \xrightarrow{\text{Kraken.Parser.parse}} \text{AST} \xrightarrow{\text{AsmLift\{X64,Arm64\}}} \text{TFlatFn} \xrightarrow{\text{LeanQbe (-O2 / -O0)}} \text{asm } A'$$

## Components

- **Dual-ISA `TFlat` SSA Lifters (`LeanQbeTest/T/`):**
  - `LeanQbeTest/T/AsmLiftCommon.lean`: Arch-free de Bruijn level-to-index `TFlat` SSA builder,
    constant-folding smart constructors, multi-block `TFlat.group` CFG builder, `wfCheck && noHlt`
    verification, and JSON helpers.
  - `LeanQbeTest/T/AsmLiftX64.lean`: Tier-0 (+ simple CFG) x86-64 lifter over `Kraken.X64`
    (lazy `CF`/`OF`/`ZF`/`SF` flag tracking with backward `CF` carry-chain liveness, dual-carry
    `mulx`+`adcx`+`adox`+`adc`+`sbb`, `shrd`/`shld` -> `.fshr`/`.fshl`, lazy `W8`/`W16`/`W32`
    sub-register tracking, `[rsp + k]` / `[rbp + k]` `mem2reg` promotion, `cmp`/`test`/`jcc`/`jmp`
    CFGs, and optional `clc`/`bzhi` crypto extension markers).
  - `LeanQbeTest/T/AsmLiftArm64.lean`: Tier-0 (+ simple CFG) AArch64 lifter over `Kraken.AArch64`
    (lazy `NZCV` tracking with Arm64 `!C` borrow semantics for `SUBS`/`SBCS`, adjacent
    `[MUL; UMULH]` & `[UMULH; MUL]` -> `.umulw 64` fusion, `EXTR` -> `.fshr`, `UBFM`/`SBFM`/`BFM`,
    `CSEL`/`CSINC`/`CSINV`/`CSNEG`, `CCMP`/`CCMN`, `MOVZ`+`MOVK` constant folding, literal-pool
    `LDR =imm`, pre/post-indexed `STP`/`LDP` `[sp, #-sz]!` `mem2reg`, and `B`/`B.cond`/`CBZ`/`TBZ`
    CFGs).
- **Lean Batch CLI Runners & Unit Tests:**
  - `tools/roundtrip_audit/RoundtripX64.lean` & `RoundtripArm64.lean` (`oracle1`, `batch`, `census`,
    and `dump_c` subcommands covering baseline 6 suites + expanded `Ed25519`, `X25519`, `P256Ecc`,
    `Sha512`, `Codecs` [CRC32C, LZ4, UTF-8], and `Hare` compiled modules across x86-64 & AArch64)
  - `LeanQbeTest/T/AsmRoundtripMvpTest.lean`, `AsmRoundtripMvpX64Test.lean`,
    `AsmRoundtripMvpArm64Test.lean`
- **Splitter, Scorer & 3-Oracle Audit Driver:**
  - `tools/roundtrip_audit/split_asm.py`: Multi-function `.s` splitter + NASM `.asm` -> AT&T
    converter + per-function mnemonic census.
  - `tools/roundtrip_audit/score_roundtrip.py`: `clang -c` + `llvm-objdump` + `llvm-mca`
    (`znver3`/`znver5`/`neoverse-v2`) regret scorer & automated Loss-Class Blame Tagger.
  - `tools/roundtrip_audit/audit.py`: End-to-end 3-Oracle Baseline Scoreboard generator (including
    10,000-vector native C ABI differential execution on `fiat-amd64`!).

## Quick Start

```bash
# 1. Run Python unit tests (<1s):
python3 -B tools/roundtrip_audit/test_roundtrip_audit.py

# 2. Build & run Lean unit + Oracle-1 idempotence tests:
./scripts/build_bounded.sh -j 4 -m 18G -t 1500 --wfail \
  LeanQbeTest.T.AsmRoundtripMvpTest \
  LeanQbeTest.T.AsmRoundtripMvpX64Test \
  LeanQbeTest.T.AsmRoundtripMvpArm64Test

# 3. Compare any single (before.s, after.s) pair with static + llvm-mca metrics:
python3 -B tools/roundtrip_audit/score_roundtrip.py compare before.s after.s

# 4. Run the full 3-Oracle Baseline Roundtrip Regret Audit:
python3 -B tools/roundtrip_audit/audit.py \
  --md-out /tmp/roundtrip_baseline_scoreboard.md \
  --json-out /tmp/roundtrip_baseline_scoreboard.json
```
