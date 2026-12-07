# FastInterp ARM64 Neoverse-V2 Readiness, Static 8-Suite Staging Kit & Dispatch Feasibility (`W3-FI-ARM64-READY`)

- **Base commit:** `37596ed12` (`perf/fastinterp-arm64-devrez-kit`)
- **Rule:** **100% Pure-Bytecode Interpreter ONLY** (`Pack64VM`; zero input-program native code, zero `Hot*` / T3-lite / JIT specialization).
- **Tooling delivered:**
  - [stage_fi_8suite_static.py](../../scripts/perf/stage_fi_8suite_static.py) — dual-arch (`x86_64` + `aarch64`) static 3-lane (`clang -O3`, `LeanQbe`, `FastInterp Pack64VM`) staging & JSONL summary script
  - [fi_pack64_rt.c](../../scripts/perf/fi_pack64_rt.c) — zero-dependency static C99 Lean-object shim + `.p64` pure-bytecode driver + Kissat SAT model verifier
  - [fi_suite_runner.c](../../scripts/perf/fi_suite_runner.c) — zero-dependency static C99 3-lane `ABCCBA` interleaved runner (`sched_setaffinity` Socket-0 core pinning, 64-bit checksum/verdict parity, JSONL telemetry)
  - [test_fi_8suite_kit.py](../../scripts/perf/test_fi_8suite_kit.py) — unit & static-link integration test suite

---

## 1. Executive Summary

1. **Zero-Dependency Dual-Arch Static 8-Suite Kit (`x86_64` + `aarch64`):**
   `stage_fi_8suite_static.py --arch both` stages self-contained, relocatable static ELF bundles (`PT_INTERP=False`, `PT_DYNAMIC=False`, `0` dynamic library dependencies in `readelf -d`) for **Zen 5 x86-64** and **Neoverse-V2 ARM64** DevRez hosts requiring **zero Lean or Python** on the remote host:
   - **Pure-Bytecode Guarantee:** All 8 C0 suites (`Collatz`, `LRAT`, `UnionFind`, `BigNum`, `Arisca`, `Bitblast`, `Cec`, `Kissat`) execute through **one single generic VM binary** (`bin/fi_pack64`, hardlinked across `bin/{collatz,lrat,uf,bignum,arisca,bv,cec,kissat}_fi` with identical `SHA-256`) interpreting external `checkPacked`-validated `bytecode/*.p64` files (`dirty_ok=true` on 9/9 bytecode images).
   - **Live Local `x86_64` 3-Lane Smoke Test:** `174/174` runs (`29/29` workloads across all 8 suites + 18 Kissat CNFs in symmetric `ABCCBA` order) passed with **`0` parity failures** (`8`-suite median geomean: `LeanQbe / clang -O3 = 1.050x`, `FastInterp / clang -O3 = 15.345x`, `FastInterp / LeanQbe = 14.612x`; Kissat 18-CNF `FastInterp / clang -O3 = 13.143x`).
2. **Critical Neoverse-V2 `switch` Dispatch Finding (`ind_br = 1` vs `240–254` on x86-64):**
   Cross-compiling `Pack64VM.c` (`opt_pack64_c.py` 128-way `switch`) with Clang 23.1.3 (`--target=aarch64-linux-gnu -mcpu=neoverse-v2 -O3`) reveals that **every `switch` flag profile (`-O3`, `FI-6` `td_p12_i20`, and `lakefile.toml` `DEFAULT_LEANC_ARGS`) emits only `1` indirect `br x9` in `runPackedLoop___redArg`** (`238–274` unconditional `b` backedges to a single central dispatch header), whereas x86-64 emits **`240–254` tail-duplicated `jmpq *%rcx`** instructions (`15–33` `jmp`s).
   - **Root cause:** On AArch64, LLVM lowers `switch` jump tables to `JumpTableDest16`/`JumpTableDest32` (`adr x9, .Ltmp0; ldrh w10, [x20, x8, lsl #1]; add x9, x9, x10, lsl #2; br x9`), whose `.LJTI` entries are PC-relative to `.Ltmp0` and marked `isNotDuplicable = 1` in `AArch64InstrInfo.td`. Consequently, `-mllvm -enable-tail-merge=false` yields **zero** extra indirect branches on AArch64 `switch` while inflating `stepPacked+stepPackSecondary` `.text` by **`+142%`** (`14,208 -> 34,448 B`).
3. **Neoverse-V2 64 KiB L1i Headroom & Register Spill Advantage:**
   Under `FI-6` portable flags (`-mcpu=neoverse-v2 -O3 -mllvm -tail-dup-placement-threshold=12 -mllvm -tail-dup-indirect-size=20`), `runPackedLoop___redArg` occupies only **`10,324 B` (`10.08 KiB` = `15.75%` of Neoverse-V2's 64 KiB 4-way L1i)** with a `256 B` 16-bit `.rodata` jump table and only **`20` total stack ops (`7` non-callee)** — **37x fewer non-callee stack ops than x86-64 (`261`)** thanks to AArch64's 31 GPRs.
4. **Clang 23.1.3 Threaded Dispatch & `s0..s7` Pinned Virtual-Slot Prototypes (`/tmp/fi_arm64_proto`):**
   - **128-Way Computed-Goto (`cgoto_notm`):** Bypasses `JumpTableDest16`, delivering **`289` per-arm `br xN` indirect branches** (`uncond_br: 238 -> 58`) in **`20,568 B` (`31.38%` of 64 KiB L1i)** with **`7` non-callee stack ops** — an immediate, zero-bytecode-change upgrade for `opt_pack64_c.py` on ARM64.
   - **Clang 23 `[[clang::preserve_none]]` + `[[clang::musttail]]` (`musttail_noexcl_k8` / `musttail_pall_k8`):** Works cleanly on `aarch64-linux-gnu` Clang 23.1.3 and passes **up to `24` 64-bit integer arguments in hardware GPRs** (`x20..x28`, `x0..x7`, `x10..x14`, `x9`, `x15`, keeping `x8, x16, x17, x19` free as scratch/branch-target registers) vs **only `12` GPRs on x86-64** (where `K >= 5` fails Clang register allocation). All **`8` virtual slots `s0..s7` (`K = 8`)** — and up to **`K = 12` (`s0..s11`)** — stay **100% pinned in hardware registers without spilling** across hot ALU/load/store/branch/superop handlers (`10,820 B` = **`16.51%` of 64 KiB L1i**, **`182` `br xN` tail dispatches**) when paired with fixed-slot opcodes (whereas dynamic `switch(pb_slot)` multiplexing bloats `.text` to `75.1–88.8 KiB`, exceeding 64 KiB L1i).

---

## 2. Dual-Arch Static ELF Integrity & Pure-Bytecode `.p64` Bundle Verification

Staged via:
```bash
PATH="$SCRATCH/bin:$PATH" python3 -B scripts/perf/stage_fi_8suite_static.py \
  --arch both --suites all -j 16 --out-dir /tmp/fi_8suite_both
```

### 2.1 Staged Static Binary Verification (`readelf -h` & `readelf -d`)

Every binary in both bundles (`27` ELFs per arch: `8` `*_c`, `8` `*_qbe`, `fi_pack64` + `8` hardlinked `*_fi` aliases, `c0_suite_runner`, and `fi_suite_runner`) passed `verify_static_binary`:

| Staged Binary | Target Arch | `readelf -h` Machine | ELF Type | `PT_INTERP` / `PT_DYNAMIC` | `readelf -d` Dynamic Deps | Size (Bytes) | `SHA-256` (Prefix) |
|---|---|---|---|---|---:|---:|---|
| `bin/fi_pack64` (`== *_fi`) | `x86_64` | `Advanced Micro Devices X86-64` | `EXEC` (`ELF64`) | `False` / `False` | `0` (`no dynamic section`) | `876,968` | `890933f7028c` |
| `bin/fi_suite_runner` | `x86_64` | `Advanced Micro Devices X86-64` | `EXEC` (`ELF64`) | `False` / `False` | `0` (`no dynamic section`) | `985,824` | `d881b1b2a40c` |
| `bin/fi_pack64` (`== *_fi`) | `aarch64` | `AArch64` | `EXEC` (`ELF64`) | `False` / `False` | `0` (`no dynamic section`) | `1,979,192` | `c7e250604fa9` |
| `bin/fi_suite_runner` | `aarch64` | `AArch64` | `EXEC` (`ELF64`) | `False` / `False` | `0` (`no dynamic section`) | `2,375,952` | `ee356d86c169` |

### 2.2 Pure-Bytecode `.p64` Corpus (`checkPacked = true` & Round-Trip Verified)

| Bytecode File | Entry Function | Functions | Bytecode Insns | `words` (B) | `consts` (B) | Cold Escapes | `LimbKernel`s | `dirty_ok` | `.p64` Total (B) |
|---|---|---:|---:|---:|---:|---:|---:|---|---:|
| `collatz.p64` | `collatz_fi` | 2 | 28 | 224 | 0 | 1 | 0 | `true` | 336 |
| `collatz_sweep.p64` | `collatz_sweep_fi` | 2 | 65 | 520 | 8 | 0 | 0 | `true` | 600 |
| `uf.p64` | `uf_fi` | 4 | 138 | 1,104 | 32 | 0 | 0 | `true` | 1,240 |
| `lrat.p64` | `lrat_check_bytes` | 8 | 948 | 7,584 | 16 | 0 | 0 | `true` | 7,768 |
| `bignum.p64` | `bignum_fi` | 81 | 3,765 | 30,120 | 136 | 125 | 5 | `true` | 36,752 |
| `arisca.p64` | `arisca_check_fi` | 46 | 6,921 | 55,368 | 112 | 0 | 0 | `true` | 56,256 |
| `kissat.p64` | `kissat_solve_fi` | 419 | 63,277 | 506,216 | 752 | 28 (`0.044%`) | 0 | `true` | 514,832 |
| `bv.p64` | `bv_solve_fi` | 483 | 68,877 | 551,016 | 768 | 98 (`0.142%`) | 0 | `true` | 563,472 |
| `cec.p64` | `cec_check_fi` | 521 | 70,737 | 565,896 | 816 | 72 (`0.102%`) | 0 | `true` | 577,968 |

---

## 3. Neoverse-V2 (`aarch64`) vs `x86_64` `Pack64VM` Static Codegen Analysis

Compiled from `HEAD` (`37596ed12`) `.lake/build/ir/LeanQbe/T/FastInterp/Pack64VM.c` + `Pack64VMStep.c` using Lean's Clang `23.1.3` (`--target=aarch64-linux-gnu -mcpu=neoverse-v2` vs `--target=x86_64-linux-gnu`):

### 3.1 Baseline & `FI-6` Flag Sweep Matrix (`runPackedLoop___redArg` + `stepPacked`)

| Arch | Variant | `runPackedLoop` `.text` (B) | `%` of 64 KiB L1i | Active Insns | Indirect `br`/`jmp*` | Uncond `b`/`jmp` | Stack Ops (Non-Callee) | `.rodata` JT (B) | `stepPacked+Sec` `.text` (B) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`aarch64`** (`neoverse-v2`) | `raw_o3` (if-ladder) | 9,728 | 14.84% | 2,432 | 3 | 236 | 30 (17) | 684 | 13,824 |
| **`aarch64`** (`neoverse-v2`) | `opt_o3` (128-switch) | 10,164 | 15.51% | 2,535 | **1** | 241 | **20 (7)** | **256** | 13,824 |
| **`aarch64`** (`neoverse-v2`) | **`opt_fi6_only` (`td_p12_i20`)** | **10,324** | **15.75%** | **2,574** | **1** | **238** | **20 (7)** | **256** | **14,208** |
| **`aarch64`** (`neoverse-v2`) | `opt_fi6_no_tm` (`+ no-tail-merge`) | 12,584 | 19.20% | 3,146 | 1 | 274 | 20 (7) | 256 | 34,448 |
| **`aarch64`** (`neoverse-v2`) | `opt_lake_def` (`lakefile.toml`) | 13,032 | 19.89% | 3,258 | 1 | 268 | 20 (7) | 256 | 46,200 |
| **`aarch64`** (`neoverse-v2`) | `opt_lake_plus_fi6` | 12,592 | 19.21% | 3,148 | 1 | 274 | 20 (7) | 256 | 34,448 |
| **`x86_64`** | `opt_o3` (128-switch) | 9,300 | 14.19% | 2,078 | 1 | 219 | 135 (135) | 512 | 13,980 |
| **`x86_64`** | `opt_fi6_only` (`td_p12_i20`) | 9,497 | 14.49% | 2,115 | 1 | 215 | 137 (137) | 512 | 15,161 |
| **`x86_64`** | `opt_lake_def` (`lakefile.toml`) | 22,186 | 33.85% | 4,904 | **254** | **15** | 263 (263) | 512 | 42,504 |
| **`x86_64`** | **`opt_lake_plus_fi6`** | **20,890** | **31.88%** | **4,623** | **240** | **33** | **261 (261)** | **512** | **36,669** |

### 3.2 Why `switch` Tail-Duplication Fails on AArch64 (`JumpTableDest16` Invariant)

Disassembly of `runPackedLoop___redArg` (`0x44..0x60`) on Neoverse-V2 (`opt_lake_def` / `opt_fi6_only`):
```asm
  44: add   x28, x26, x22, lsl #3     // &w[pc * 8]
  48: lsl   x24, x22, #3
  4c: ldrb  w8, [x28]                 // op = w[pc * 8]
  50: and   w8, w8, #0x7f             // op & 127
  54: adr   x9, 0x40                  // JumpTableDest16 PC anchor!
  58: ldrh  w10, [x20, x8, lsl #1]    // 16-bit compressed offset from .rodata
  5c: add   x9, x9, x10, lsl #2       // target = anchor + (offset << 2)
  60: br    x9                        // SINGLE shared indirect jump for all 128 opcodes
```
Even with `-fno-pic -mllvm -aarch64-enable-compress-jump-tables=0`, LLVM lowers AArch64 `switch` tables to `.Ltmp0: adr x12, .Ltmp0; ldrsw x13, [x8, x11, lsl #2]; add x12, x12, x13; br x12`. Because `.LJTI` entries encode `(TargetBB - .Ltmp0)` relative to a **single unique PC label `.Ltmp0`** (whereas x86-64 PIC jump tables encode `(TargetBB - .LJTI)` relative to `.rodata`), LLVM marks `JumpTableDest*` **`isNotDuplicable = 1`** in `AArch64InstrInfo.td`. Every bytecode handler therefore terminates in `b 0x44`, funneling all 128 opcode transitions through one indirect branch predictor entry at `0x60`.

---

## 4. Neoverse-V2 Threaded Dispatch & Pinned Virtual-Slot Prototypes (`/tmp/fi_arm64_proto`)

### 4.1 Exact `[[clang::preserve_none]]` Hardware Register Mapping (`Clang 23.1.3`)

Probing `1..26` `uint64_t` parameters with `[[clang::preserve_none]]` + `[[clang::musttail]]` confirms that Clang 23.1.3 supports `preserve_none` + `musttail` natively on `aarch64-linux-gnu` with **2.0x the GPR argument capacity of `x86_64`**:

| ISA | GPR Arg Capacity (`0` Stack Spills) | Exact Parameter Register Assignment (`arg0 .. argN`) | Dedicated Scratch / Tail-Target GPRs | Max `Pack64VM` Pinned Virtual Slots (`K_max` beyond 7 VM state args) |
|---|---:|---|---|---:|
| **`aarch64`** (`neoverse-v2`) | **`24` GPRs** | `x20..x28` (`0..8`), `x0..x7` (`9..16`), `x10..x14` (`17..21`), `x9` (`22`), `x15` (`23`); `arg24+` on `[sp]` | **`x8, x16, x17, x19` (`4` free GPRs)** | **`K_max = 17` (`s0..s16`)** |
| **`x86_64`** (`znver4`) | **`12` GPRs** | `r12..r15` (`0..3`), `rdi, rsi, rdx, rcx, r8, r9` (`4..9`), `r11` (`10`), `rax` (`11`); `arg12+` on `(%rsp)` | `r10` only (`0` free at 12 args!) | **`K_max = 4` (`s0..s3`)** (`K >= 5` fails regalloc!) |

### 4.2 Full Neoverse-V2 Prototype Census (`Pack64VM.c` Rewrites in `/tmp/fi_arm64_proto`)

Of the 128 `Pack64VM` dispatch slots (`0..127`), **124 handlers (`96.9%`) are pure ALU / memory / branch / superop handlers** with zero VM frame calls; only 4 slots (`68` `execRet`, `70` `execCall`, `89` `vmMulHi64`, `127` `stepPackCold`) call external helpers.

| Prototype Architecture (`aarch64 -mcpu=neoverse-v2 -O3`) | `.text` (B) | `%` of 64 KiB L1i | Active Insns | `br xN` (`ind_br`) | `uncond_br` | Total `sp` Ops (Non-Callee) | Zero-Spill Hot Handlers (`/ 124`) |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`opt_fi6_only`** (current 128-switch baseline) | 10,324 | 15.75% | 2,574 | 1 | 238 | 20 (7) | *(monolithic)* |
| **`cgoto_o3`** (128-way computed-goto, `-O3`) | 15,896 | 24.26% | 3,823 | **184** | 80 | 29 (**7**) | *(monolithic)* |
| **`cgoto_notm`** (128-way computed-goto, `no-tail-merge`) | **20,568** | **31.38%** | **4,912** | **289** | **58** | **31 (7)** | *(monolithic)* |
| `loop_cgoto_dir_k8` (monolithic cgoto + `s0..s7` in `x19..x28`) | 14,692 | 22.42% | 3,496 | 190 | 57 | 118 (106) | *(spills in loop)* |
| `loop_cgoto_dyn_k8` (monolithic cgoto + `switch(slot)` `s0..s7`) | 88,836 | **135.55%** | 22,209 | 1 | 1,638 | 314 (271) | *(L1i overflow)* |
| `musttail_pnone_k0` (128 `preserve_none` fns, AAPCS64 COW) | 19,256 | 29.38% | 4,814 | 153 | 188 | 245 (14) | 18 / 124 |
| `musttail_pnone_dyn_k8` (`musttail` + dynamic `switch(slot)` `s0..s7`) | 75,076 | **114.56%** | 18,769 | 146 | 1,771 | 984 (705) | 18 / 124 *(L1i overflow)* |
| **`musttail_pall_k4`** (`musttail` + `preserve_all` COW, `s0..s3`) | 12,256 | 18.70% | 3,064 | 182 | 80 | 90 (4) | **91 / 124** |
| **`musttail_pall_k8`** (`musttail` + `preserve_all` COW, `s0..s7`) | 14,232 | 21.72% | 3,558 | 178 | 100 | 119 (29) | **91 / 124** |
| **`musttail_noexcl_k0`** (`musttail` + `RC=1` exclusive `hi`/`mem`, `K=0`) | 12,388 | 18.90% | 3,097 | **184** | **22** | 25 (**0**) | **121 / 124** |
| **`musttail_noexcl_k4`** (`musttail` + `RC=1` exclusive, `s0..s3`) | 10,008 | 15.27% | 2,502 | 182 | 40 | 24 (2) | **121 / 124** |
| **`musttail_noexcl_k8`** (`musttail` + `RC=1` exclusive, **`s0..s7`**) | **10,820** | **16.51%** | **2,705** | **182** | **56** | **35 (3)** | **121 / 124** (`100%` non-`st1`) |
| **`musttail_noexcl_k12`** (`musttail` + `RC=1` exclusive, `s0..s11`) | 11,648 | 17.77% | 2,912 | 182 | 72 | 43 (11) | **121 / 124** |
| `musttail_noexcl_k16` (`musttail` + `RC=1` exclusive, `s0..s15`) | 12,684 | 19.35% | 3,171 | 182 | 88 | 70 (21) | 115 / 124 |
| `musttail_noexcl_k17` (`musttail` + `RC=1` exclusive, `s0..s16`, 24 GPRs) | 13,008 | 19.85% | 3,252 | 181 | 93 | 83 (27) | 112 / 124 |
| `musttail_noexcl_k18` (`musttail` + `RC=1` exclusive, `s0..s17`, 25 args) | 13,708 | 20.92% | 3,427 | 171 | 107 | 224 (166) | 68 / 124 *(spill cliff)* |

### 4.3 Key Microarchitectural Takeaways for Tier-1 FastInterp Lanes

1. **Immediate Zero-Bytecode-Change ARM64 Win (`cgoto_notm` in `opt_pack64_c.py`):**
   Replacing `opt_pack64_c.py`'s C `switch` emission on `__aarch64__` with a 128-entry `static const void * const tbl[128]` computed-goto dispatch macro (`goto *tbl[op & 127]`) unlocks **`289` private `br xN` indirect branches** (`vs 1`), fits easily in **31.4% of Neoverse-V2's 64 KiB L1i** (`20.1 KiB`), and preserves **`7` non-callee stack ops** without touching `Pack64.lean`.
2. **How `s0..s7` Stay 100% Spill-Free under `preserve_none` + `musttail` on Neoverse-V2:**
   - **COW interaction:** Standard AAPCS64 `bl lean_copy_sarray_nonlinear` inside `Frame.set` / `Mem.set` clobbers `x0..x17`, forcing stack saves in `106/124` (`K=0`) or `33/124` (`K=8`, `preserve_all` reduces spill cost by `4.2x`) handlers. Because `CallBank` + `initMemRaw` already maintain `m_rc == 1` (`lean_is_exclusive`), asserting exclusivity (`musttail_noexcl_k8`) eliminates `bl` from hot handlers — leaving **all `8` virtual slots `s0..s7` (and up to `12` slots `s0..s11`) 100% register-resident with zero spills** (the only 3 residual `st1` handlers `40, 77, 102` come from `lean_byte_array_uset`'s inline COW check in `lean.h`).
   - **Sample Neoverse-V2 handler (`fi_mt_op_0` = `jult s0, s1, tgt` in `musttail_noexcl_k8`, `16` insns / `64 B` total, `0` memory slot loads, `0` spills):**
     ```asm
       add  x8, x21, #0x18          // w_data
       cmp  x27, x28                // compare pinned s0 (x27) vs s1 (x28) in GPRs!
       b.hs 0x28
       add  x9, x8, x22, lsl #3
       ldr  w22, [x9, #0x4]         // taken target PC
       lsl  x9, x22, #3
       ldrb w8, [x8, x9]
       and  x8, x8, #0x7f
       ldr  x6, [x26, x8, lsl #3]
       br   x6                      // per-arm indirect branch (taken)
     ```
   - **Why fixed-slot opcodes beat dynamic `switch(slot)` multiplexing:** Routing dynamic `uint8_t` slot indices through `switch (off)` at every operand read/write (`musttail_pnone_dyn_k8`: `75.1 KiB` = `114.6%` of 64 KiB L1i) overflows Neoverse-V2 L1i, whereas fixed-slot register opcodes (`s0..s7` encoded in opcode IDs alongside general memory-slot opcodes) keep total `.text` at **`10.8 KiB` (`16.5%` of 64 KiB L1i)** and outperform monolithic `x19..x28` loop pinning (`loop_cgoto_dir_k8`: `106` non-callee stack ops vs `3`).

---

## 5. Live Local `x86_64` 3-Lane Smoke Benchmark (`29/29` Workloads, `100%` Parity)

Executed via `./bin/fi_suite_runner --manifest workloads.tsv --out x64_3lane_smoke.jsonl --rounds 1 --reps 1` (`174` runs, `ABCCBA` palindrome order, pinned to Socket-0 core `21`, `0` parity failures):

| Suite | Workloads | `LeanQbe / clang -O3` | `FastInterp / clang -O3` | `FastInterp / LeanQbe` | Parity (`rc` + `chk` + SAT Model) |
|---|---:|---:|---:|---:|---|
| **Collatz** | 1 (`collatz_sweep`) | 0.984x | 7.848x | 7.972x | `6/6` OK (`rc=1`) |
| **LRAT** | 1 (`lrat_chain` x50) | 1.114x | 21.860x | 19.626x | `6/6` OK (`rc=1`) |
| **UnionFind** | 2 (`call`, `inline`) | 0.994x | 14.302x | 14.390x | `12/12` OK (`64`-bit `chk`) |
| **BigNum** | 4 (`mul16`, `mul64`, `add64`, `divmod`) | 1.014x | 13.329x | 13.140x | `24/24` OK (`5` `LimbKernel`s + `chk`) |
| **Arisca** | 1 (`u_array_16` x20) | 1.070x | 30.941x | 28.928x | `6/6` OK (`rc=20`) |
| **Bitblast** | 1 (`bv_mul_dist5`) | 1.044x | 14.658x | 14.034x | `6/6` OK (`rc=20`) |
| **Cec** | 1 (`cec_mul5_fraig` x5) | 1.088x | 15.769x | 14.499x | `6/6` OK (`rc=20`) |
| **Kissat** | 18 (`8` PHP/3SAT + `10` canaries) | 1.101x | 13.143x | 11.933x | `108/108` OK (`SAT` models verified) |
| **8-Suite Geomean** | **29** | **1.050x** | **15.345x** | **14.612x** | **`174/174` (`100%` PASS)** |

---

## 6. Bare-Metal Zen 5 & Neoverse-V2 DevRez Usage Runbook

### 6.1 Stage Dual-Arch Static Bundles on Build Host

```bash
# Stage both x86_64 and aarch64 (-mcpu=neoverse-v2) static 3-lane bundles:
PATH="$SCRATCH/bin:$PATH" python3 -B scripts/perf/stage_fi_8suite_static.py \
  --arch both --suites all -j 16 --out-dir /tmp/fi_8suite_bundle

# Optional: stage only FastInterp VM + .p64 bytecode + fixtures + runner (~5s warm):
PATH="$SCRATCH/bin:$PATH" python3 -B scripts/perf/stage_fi_8suite_static.py \
  --arch aarch64 --fi-only --skip-build -j 16 --out-dir /tmp/fi_arm64_only
```

### 6.2 Execute Zero-Dependency Static Benchmark on Remote Bare-Metal Host

Copy `/tmp/fi_8suite_bundle/aarch64` (for Neoverse-V2) or `/tmp/fi_8suite_bundle/x86_64` (for Zen 5) to the remote host and run directly with **zero** Lean/Python dependencies:

```bash
# 1. Verify all 8 pure-bytecode .p64 programs on the target CPU:
./bin/fi_pack64 self-test --fi-bundle-dir .

# 2. Run 3-lane pinned ABCCBA benchmark (clang -O3 vs LeanQbe vs FastInterp Pack64VM):
./bin/fi_suite_runner --manifest workloads.tsv --out results_3lane.jsonl --rounds 5 --reps 1

# 3. Optional 2-lane fastinterp-vs-clang or compatible c0_suite_runner run:
./bin/fi_suite_runner --manifest workloads.tsv --lanes clang,fastinterp --out fi_vs_c.jsonl --rounds 5
./bin/c0_suite_runner --manifest workloads_fi_vs_c.tsv --out compat_fi_vs_c.jsonl --rounds 5
```

### 6.3 Summarize Collected JSONL Locally

```bash
python3 -B scripts/perf/stage_fi_8suite_static.py --summarize results_3lane.jsonl --metric internal
python3 -B scripts/perf/analyze_c0_8suite.py compat_fi_vs_c.jsonl --format both
```
