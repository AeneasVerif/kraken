# Fiat-Crypto Benchmark Harness & Parity Checker (`bench/fiat/`)

Self-contained C/Python harness implementing **CryptOpt Appendix A (Algorithm 3)** cycle measurement and **`2^20` differential parity + aliasing + ABI verification** across five finite-field arithmetic families targeted by LeanQbe:

- `curve25519_fe51`: `2^255 - 19` in 5 × 51-bit limbs (`mul`, `sqr`, `carry`, `add`, `sub`)
- `curve25519_fe64`: `2^255 - 19` in 4 × 64-bit limbs (`mul`, `sqr`, `add`, `sub`)
- `p256_mont`: NIST P-256 Montgomery domain (`mul`, `sqr`, `add`, `sub`, `opp`)
- `poly1305_fe44`: `2^130 - 5` in 3 × 44-bit limbs (`mul`, `sqr`, `carry`, `add`)
- `secp256k1_fe52`: `2^256 - 2^32 - 977` in 5 × 52-bit limbs (`mul`, `sqr`)

## Files

- `measure.h`: Cycle counters (`lfence; rdtsc; lfence` serialized on x86-64 with 1-cycle `add` TSC/core clock ratio calibration; Linux `perf_event_open` `PERF_COUNT_HW_CPU_CYCLES` on AArch64 with explicit `CLOCK_MONOTONIC` ns/op fallback warning), batch-size calibration to ~10,000 cycles, `nob = 31` randomly interleaved batches, and SysV x86-64 / AAPCS64 callee-saved ABI probes.
- `fiat_bench.c`: C11 harness with dynamic (`--cand` / `dlopen`) and compile-time (`-DCANDIDATE_MUL_SYM=...`) C ABI candidate slots, optional OpenSSL `libcrypto` `BN_mod_mul_montgomery` benchmark (`-DHAVE_OPENSSL_LIBCRYPTO`), `2^20` PRNG parity (`xoshiro256**`), edge/single-bit/aliasing/immutability checks, and involuntary context-switch / hypervisor-steal filtering across trials.
- `vectors.py`: Independent arbitrary-precision Python reference specs (`mod p` and Montgomery reduction), deterministic test vector generator, and shared-object sanity verifier.
- `fetch_refs.sh [--force]`: sparse-checks out pinned upstream baselines into the git-ignored directory bench/fiat/vendor/, which is not in the repository until this script runs. It also writes vendor/VERSIONS.json there, recording the pins. `run_fiat_bench.py --fetch` does the same checkout. The pins are:
  - upstream mit-plv/fiat-crypto at `5899c99a657329d6453530345e23d5898f96dcf4` (its fiat-c/src directory and the CryptOpt fiat-amd64 kernel directories for curve25519, p256, poly1305, and secp256k1; 260 `.asm` kernels are benchmarked)
  - upstream openssl/openssl at `openssl-3.6.5` = `c8bd5a57108599ac650bbae77fcabe3109dab2e8` (crypto/ec/asm and crypto/perlasm, used for `ecp_nistz256-x86_64.pl` and `x25519-x86_64.pl`)
- `run_fiat_bench.py`: Orchestrator that builds `fiat-c` (`clang` and `gcc` `-O3 -march=native`) into the git-ignored bench/fiat/build/, mechanically translates NASM `fiat-amd64` `.asm` files to GAS `.intel_syntax noprefix`, compiles OpenSSL perlasm, verifies `vectors.py` parity + `2^20` C parity across all 308 candidates, runs 3 independent pairwise-interleaved CryptOpt runs across verified-uncontended physical cores (`<= ±1%` median stability), and writes `baseline_zen3.json` by default (`--out`).
- `baseline_zen3.json`: Pinned AMD EPYC 7B13 (Zen 3) baseline measurements, timestamp `2026-12-07T09:16:02Z` (all 308 candidates, `323,316,260` parity checks, max 3-run median deviation `0.983%`). The table below is taken from this file.

## Quick Start

### 1. Re-run full baseline suite

```bash
bash bench/fiat/fetch_refs.sh
python3 bench/fiat/run_fiat_bench.py --out bench/fiat/baseline_myhost.json
```

Other `run_fiat_bench.py` options: `--fetch`, `--cpu`, `--nob`, `--trials`, `--cores`, `--clean-cores`, `--only family:op,...`, `--cycle-goal`, `--parity-iters`, `--runs`, `--scratch-copy`.

### 2. Evaluate a LeanQbe candidate `.s` / `.o` / `.so`

Candidates expose standard C ABI slots:
- Binary ops (`mul`, `add`, `sub`): `void sym(uint64_t *out, const uint64_t *a, const uint64_t *b)`
- Unary ops (`sqr`, `carry`, `opp`): `void sym(uint64_t *out, const uint64_t *a)`

```bash
python3 bench/fiat/run_fiat_bench.py \
  --candidate path/to/leanqbe_p256_mul.s \
  --family p256_mont --op mul --symbol leanqbe_p256_mul
```

Pass `--parity-mode canon` if a candidate uses a different redundant carry schedule that preserves canonical residue `mod p`. Pass `--no-alias` only if evaluating third-party assembly (such as `fiat-amd64` CryptOpt `.asm` kernels) that requires disjoint `out, a, b` buffers: alias failures are then recorded as `alias_ok` metadata instead of failing parity.

### 3. Direct C harness invocation (x86-64 / AArch64)

The `--ref` example below loads the shared object bench/fiat/build/fiat_c_clang.so. That file is a build output of `run_fiat_bench.py` and is not checked in.

```bash
clang -std=c11 -O3 -march=native -DHAVE_OPENSSL_LIBCRYPTO bench/fiat/fiat_bench.c -ldl -lm -lcrypto -o /tmp/fiat_bench
taskset -c 0 /tmp/fiat_bench --family p256_mont --op mul --nob 31 --trials 10 --cycle-goal 10000 --parity --bench \
  --ref fiat_c:bench/fiat/build/fiat_c_clang.so:c_fiat_p256_mul:2:exact \
  --cand leanqbe:path/to/cand.so:sym:2:exact
```

## Measured Baselines (`AMD EPYC 7B13`, Zen 3)

Measured with `clang 23.1.3` and `gcc 15.2.0` (`-O3 -march=native`), OpenSSL `3.6.5` (`BMI2` + `ADX` enabled), serialized `rdtsc` (`2.450 GHz` TSC, `tsc_per_core_cycle = 0.7601`, estimated core clock `3.223 GHz`), `cycle_goal = 10000`, `nob = 31`, 3 independent runs:

| Workload | `fiat-c` Clang (TSC / Core cy) | `fiat-c` GCC (TSC / Core cy) | Best `fiat-amd64` `.asm` (TSC / Core cy, Latency) | OpenSSL Baseline (TSC / Core cy, Latency) | Max 3-Run Dev |
|---|---:|---:|---|---|---:|
| `curve25519_fe51:mul` | 47.07 / 62.44 | 51.45 / 68.09 | 37.47 / 49.41 (`lat=38.82`) `seed0000000641682462` | 39.91 / 52.89 (`lat=40.70`) `x25519_fe51_mul` | <= 0.24% |
| `curve25519_fe51:sqr` | 32.27 / 42.71 | 38.24 / 50.67 | 27.77 / 36.83 (`lat=36.48`) `seed0000000450405503` | 26.09 / 34.58 (`lat=28.70`) `x25519_fe51_sqr` | <= 0.24% |
| `curve25519_fe51:carry` | 7.09 / 9.40 | 8.59 / 11.35 | — | — | <= 0.24% |
| `curve25519_fe51:add` | 6.40 / 8.49 | 5.65 / 7.49 | — | — | <= 0.24% |
| `curve25519_fe51:sub` | 6.49 / 8.59 | 5.73 / 7.60 | — | — | <= 0.51% |
| `curve25519_fe64:mul` | 49.24 / 65.17 | 69.97 / 92.72 | 29.39 / 38.96 (`lat=35.03`) `seed0000000732691112` | 28.40 / 37.58 (`lat=34.02`) `x25519_fe64_mul` | <= 0.24% |
| `curve25519_fe64:sqr` | 31.54 / 41.80 | 52.19 / 69.17 | 20.71 / 27.44 (`lat=29.75`) `seed3579199592384032` | 21.44 / 28.35 (`lat=30.18`) `x25519_fe64_sqr` | <= 0.14% |
| `curve25519_fe64:add` | — | — | — | 6.40 / 8.49 (`lat=9.81`) `x25519_fe64_add` | 0.02% |
| `curve25519_fe64:sub` | — | — | — | 6.40 / 8.49 (`lat=9.81`) `x25519_fe64_sub` | 0.02% |
| `p256_mont:mul` | 69.42 / 92.08 | 90.35 / 119.21 | 43.72 / 57.65 (`lat=45.99`) `seed0000000046596830` | 33.69 / 44.59 (`lat=35.54`) `ecp_nistz256_mul_mont`; 106.07 / 140.52 `BN_mod_mul_montgomery` | <= 0.48% |
| `p256_mont:sqr` | 63.70 / 84.39 | 91.00 / 120.48 | 41.19 / 54.36 (`lat=51.37`) `seed0000000912026684` | 28.05 / 37.21 (`lat=35.54`) `ecp_nistz256_sqr_mont` | <= 0.48% |
| `p256_mont:add` | 14.56 / 19.23 | 21.28 / 28.15 | — | 7.17 / 9.47 (`lat=6.98`) `ecp_nistz256_add` | <= 0.07% |
| `p256_mont:sub` | 8.71 / 11.54 | 12.95 / 17.16 | — | 7.17 / 9.50 (`lat=6.98`) `ecp_nistz256_sub` | <= 0.04% |
| `p256_mont:opp` | 8.39 / 11.09 | 11.05 / 14.65 | — | 7.07 / 9.38 (`lat=12.46`) `ecp_nistz256_neg` | <= 0.05% |
| `poly1305_fe44:mul` | 18.74 / 24.83 | 19.21 / 25.38 | 16.37 / 21.67 (`lat=26.91`) `seed0000000871462770` | — | <= 0.35% |
| `poly1305_fe44:sqr` | 14.67 / 19.43 | 15.39 / 20.37 | 13.11 / 17.34 (`lat=22.68`) `seed2915432465497440` | — | <= 0.18% |
| `poly1305_fe44:carry` | 6.31 / 8.34 | 6.31 / 8.34 | — | — | <= 0.09% |
| `poly1305_fe44:add` | 5.64 / 7.49 | 5.65 / 7.48 | — | — | <= 0.28% |
| `secp256k1_fe52:mul` | 51.58 / 68.33 | 55.66 / 73.83 | 45.50 / 60.34 (`lat=51.38`) `seed0000000081311827` | — | <= 0.96% |
| `secp256k1_fe52:sqr` | 36.93 / 48.94 | 45.61 / 60.21 | 35.35 / 46.81 (`lat=41.65`) `seed0000000124204574` | — | <= 0.47% |

### Hardware & Methodology Notes

- **Unavailable targets**: Neither AMD Zen 5 nor Arm Neoverse-V2 / AArch64 hardware is available on this host. AArch64 compilation of `bench/fiat/fiat_bench.c` and `bench/fiat/measure.h` was cross-compile verified (`-Wall -Wextra -Werror`) against `PERF_COUNT_HW_CPU_CYCLES`.
- **Aliasing**: All `fiat-c` and OpenSSL perlasm baselines pass strict `out == a`, `out == b`, and `out == a == b` aliasing tests (`alias_ok = true`). Among the 260 `fiat-amd64` CryptOpt `.asm` files (which assume non-overlapping `out` in general, e.g., `seed0000000482209796` writes output limbs before reading all inputs), `254` pass aliasing and `6` record `alias_ok = false`, while all `260` pass 100% parity on disjoint buffers.
- **OpenSSL census**: For `openssl_ecp_nistz256_mul_mont` and `openssl_ecp_nistz256_sqr_mont`, `objdump --disassemble=<sym>` measures only the public dispatch wrapper (`35` / `33` instructions) before its tail jump to the BMI2/ADX inner loop (`__ecp_nistz256_*_montx`).
