# Differential ISA Fuzzing & Kraken Semantics Hardening Report (W3-6-ISA-DIFF-FUZZ)

## 1. Executive Summary

We ran baseline validation on `test/kraken_isa/`, fixed five harness/environment issues exposed on `main` (`37596ed12`) and on this host (`AMD EPYC 7B13` x86-64 without `avx512f` or `qemu-aarch64`), and built a targeted Wave-2 differential ISA fuzzing suite (`LeanQbeTest/T/IsaDiffFuzz{X64,Arm64}Test.lean` + `test/kraken_isa/wave2_diff_fuzz.py`) exercising **11 x86-64** and **8 AArch64** compiler instruction families and boundary/flag/partial-register edge cases.

- **Result:** **`0` genuine Kraken semantic bugs found** (`STATUS=SUCCESS`), **`0` divergences** across **15,956** Wave-2 differential checks (**5,677** Python/hardware x86-64 cases + **3,230** Python/LLVM/ArmXml/Kraken AArch64 cases + **2,845** Lean x64 AST/`AsmV2`/`XedSpec`/`ByteSem` checks + **4,204** Lean Arm64 AST/`AsmV2`/`ArmXmlSpec`/`ByteSem` checks) plus the full Tier-1 and Tier-2 `test/kraken_isa/run.sh all` regression suite.
- **Standalone Runner Provisioning (Without Editing `Kraken/` or `KrakenRunner*.lean`):** Existing `KrakenRunnerX64.lean` and `KrakenRunnerAArch64.lean` fail to build on `main` (`37596ed12`, commit `ea1e948af`) due to missing `Gen PrefetchLevel` / `Gen PrefetchOp` instances. We added drop-in `LeanQbeTest/T/IsaDiffFuzzRunnerX64.lean` and `LeanQbeTest/T/IsaDiffFuzzRunnerArm64.lean` and taught `test/kraken_isa/run.sh` to build and link them on demand into `$OUT/kisa_bin/.lake/build/bin/`.

---

## 2. Host Environment & Oracle Availability

| Component | Status on `andreser-xl` | Handling |
|---|---|---|
| Host CPU | `AMD EPYC 7B13` (`x86_64`) | Native hardware execution via `as` + `ld` (`abm`, `adx`, `avx`, `avx2`, `bmi1`, `bmi2`, `popcnt`, `sha_ni`, `sse4_2`; **no `avx512f`**) |
| AVX-512F (`%zmm`, EVEX) | `HAS_AVX512 = False` | Verified in Kraken + GNU `as` + LLVM `clang` + XED `v2026.08.23` + Lean `AvxOperation.interp`; live HW skipped cleanly |
| `qemu-aarch64` / `qemu-aarch64-static` | **Not installed** | `tier1 arm64` skipped cleanly in `run.sh`; AArch64 verified against Kraken (`krakenrunner_aarch64` + `Executable.eval`), `Arm64.AsmV2`, Clang/LLVM MC (`llvm-objdump`), Arm `ISA_A64_xml`, and Python ARMv8-A behavioral model |
| `llvm-mc` / `aarch64-linux-gnu-*` | Not on `PATH` | Fallback to google3 crosstool v18 LLVM (`clang --target=... -c -x assembler`, `llvm-objcopy`, `llvm-objdump`) via `common.find_tool` & `tier2/asm_xcheck.py` |
| Vendor Specs | Available locally | Intel XED `v2026.08.23` (`third_party/xed-v2026.08.23/dgen/all-dec-instructions.txt`, 33 Wave-2 iclasses) & Arm `ISA_A64_xml` `Instructions.json` (7,560 encoding masks) |

---

## 3. Baseline Findings & Harness Fixes (`test/kraken_isa/`)

1. **Broken `KrakenRunnerX64.lean` / `KrakenRunnerAArch64.lean` on `main` (`37596ed12`):**
   - Commit `ea1e948af` added `Operation.prefetch` (`PrefetchLevel`) on x86-64 and `Operation.PRFM` (`PrefetchOp`) on AArch64 without adding `Gen` instances in `KrakenRunner*.lean`.
   - Fix (without touching `Kraken/`, `KrakenRunner*.lean`, or `lakefile.toml`): added `LeanQbeTest/T/IsaDiffFuzzRunner{X64,Arm64}.lean` and wired automatic build+link into `test/kraken_isa/run.sh`.
2. **`test/kraken_isa/x64/tier1.py` Baseline Failures on EPYC 7B13:**
   - 6 harvested `popq %r*` instructions faulted in Kraken's `[STACK]` boundary probe because `[STACK]` itself is unmapped (valid mapped stack is `[STACK-800, STACK)`). Fix: prepend `subq $16, %rsp` for `pop*`.
   - Hardware batch execution crashed with `SIGILL` (no `avx512f`) and failed `as` (`Error: no EVEX encoding for vmovdqu`) when vector memory reload selected `z_rel = info.spare_vecs[0]` (`%ymm31`). Fix: use `vmovdqu` with `< 16` spare vector register (`next(i for i in info.spare_vecs if i < 16)`) when `not HAS_AVX512` and gate AVX-512 instructions out of hardware batch when `not HAS_AVX512`.
   - Also reduced default chunk/worker parallelism (`--kraken-chunk 200 --workers 4`) so `run.sh all` respects host memory limits alongside concurrent builds.
3. **`test/kraken_isa/x64/branch_files.py`:**
   - Used `asm_tests.test_file` in-process after `common.load_kraken_modules("x64")` so `KISA_BIN_ROOT` works seamlessly (instead of spawning raw `asm_tests.py` which hardcoded `PROJECT_DIR/.lake/build/bin`). Passed `34/34` (`0` failures).
4. **`test/kraken_isa/tier2/asm_xcheck.py` & `tier2/allow_x64.txt`:**
   - Added google3 crosstool v18 LLVM fallback (`clang`, `llvm-objcopy`, `llvm-objdump`) and clean dual-asm skip when GNU `aarch64-linux-gnu-as` is absent.
   - Updated `allow_x64.txt`: added `.p2align 5,,12` NOP padding diff on `nested` (`80B == 80B`, 100% identical when `.p2align` stripped) and updated the 4 emitted base-less SIB `lea` strings (`lea 1(,%rsi,2), %rbx`, `lea 4(,%rdi,4), %rcx`, `lea 11(,%rdi,4), %r14`, `lea (,%r8,8), %r14`) whose direct `Kraken` + `AsmV2` + live CPU equivalence is now verified via `idxOnly` AST fuzzing.
5. **`test/kraken_isa/run.sh`:**
   - Added automatic `KISA_BIN_ROOT` provisioning, `qemu-aarch64` presence check for `tier1 arm64`, bounded `scripts/build_bounded.sh -j 2 -m 12G -t 900 --wfail` in `tier2`, and `diff-fuzz` mode (included in `run.sh all`).

---

## 4. Wave-2 Differential ISA Fuzzing Coverage & Results

Executed via `test/kraken_isa/wave2_diff_fuzz.py --seed 2026` (`wall = 97.8s`):

### 4.1 Lean AST, ISel & `AsmV2` Suites
- `LeanQbeTest/T/IsaDiffFuzzX64Test.lean`: **2,845 / 2,845** cases passed (`0` diffs) across base-less SIB `lea` (`idxOnly`), `x*{3,5,9} +/- disp32`, `mulx`, `adcx`/`adox`, `movzx`/`movsx`, `setcc`/`cmovcc`, shift boundary counts, `bswap`, `lzcnt`/`tzcnt`/`popcnt`, and `IselVec` (`AvxOperation.interp`).
- `LeanQbeTest/T/IsaDiffFuzzArm64Test.lean`: **4,204 / 4,204** cases passed (`0` diffs) across `A3-BF` (`ubfx`/`sbfx`/`ubfiz`/`bfi`/`bfxil` + `IselBitfield`), `A3-EXT`, `umulh`/`smulh`, `adds`/`adcs`/`subs`/`sbcs`, `csel`/`csinc`/`cset`, `ldp`/`stp`, `tbz`/`tbnz` `Executable.eval`, and shifted-operand ALU.

### 4.2 x86-64 Differential Matrix (`5,677 / 5,677` agree, `0` divergences, `0` rejects)

| Family | Key Edge Cases Exercised | Cases | Live CPU | `AsmV2` `.byte` HW | Div/Rej |
|---|---|---:|---:|---:|---:|
| `mulx` | 32/64 reg/mem/SIB, `hi==lo`, `src==rdx`, `hi/lo==rdx`, flags preserved | 200 | 200 | 120 | 0/0 |
| `adcx_adox` | 32/64 reg/mem, 13 flags, interleaved CF+OF chains | 260 | 260 | 120 | 0/0 |
| `bt` | 16/32/64 imm/reg/mem incl. signed `[-64..+95]` cross-qword bit offsets | 504 | 504 | 0 (out-of-scope) | 0/0 |
| `lea_narrow_sib` | 8/16/32/64 narrow disps (`-48`,`-256`), `x*{3,5,9} +/- disp32` (`INT32_MIN/MAX`), `r12`/`r13`/`rbp`/`rsp` | 272 | 272 | 120 | 0/0 |
| `lea_idxonly` | Base-less SIB `lea disp(,%idx,scale), %rd` (`1/2/4/8` across GPRs via AST+AsmV2) | 432 | 432 | 432 | 0/0 |
| `shift_edge` | `shl`/`shr`/`sar` `8/16/32/64` by `0,1,w-1,31,32,63,64,255` (`%cl`/imm/mem), `AF`/`CF` undef + BMI2 `shlx/shrx/sarx/rorx` | 872 | 872 | 120 | 0/0 |
| `cmovcc` | All 20 conditions, `16/32/64` reg/mem, dirty upper-32 zeroing on false CC | 900 | 900 | 120 | 0/0 |
| `setcc` | All 20 conditions, legacy + REX low bytes (`spl`/`bpl`/`sil`/`dil`/`r8b..r15b`) + `%ah` + mem | 1,160 | 1,160 | 120 | 0/0 |
| `bswap` | `bswap` 32/64 across GPRs (dirty-upper zeroing + flag preservation) + `rolw $8` | 140 | 140 | 120 | 0/0 |
| `bitcnt` | `lzcnt`/`tzcnt`/`popcnt` `16/32/64` reg/mem (`0`, MSB, dirty upper) | 207 | 207 | 120 | 0/0 |
| `movzx_movsx` | All pairs (`8->16/32/64`, `16->32/64`, `32->64`) + REX low bytes + SIB mem | 246 | 246 | 120 | 0/0 |
| `simd_vec` | SSE/AVX/AVX2 (`movups`/`movaps`/`movdqu`/`movdqa`/`vmovups`/`vmovdqu`/`paddd`/`vpaddd`/`vpsrld`/`vmovd`/`vmovq`/`pshufd`/`pshufb`/`palignr`/`pblendw`/`addps`/`subps`/`psubd`/`pxor`/`vpsubd`/`vpxor`/`vaddps`/`vsubps`/`sha256*`) + AVX-512 (`vmovdqu32`/`vpaddd`/`vprord`/`vpternlogd` via Kraken+LLVM+XED) | 484 | 400 | 0 (`Codec` excludes AVX) | 0/0 |
| **Total x86-64** | | **5,677** | **5,593** | **1,512** | **0/0** |

### 4.3 AArch64 Differential Matrix (`3,230 / 3,230` agree, `0` divergences, `0` rejects)

| Family | Key Edge Cases Exercised | Cases | LLVM + `ArmXml` Parity | Div/Rej |
|---|---|---:|---|---:|
| `a3_bf` | `ubfx`/`sbfx`/`bfxil` (`32/64`) boundary `(lsb, width)` slices | 420 | `ubfx`/`sbfx` exact 32b (`bfxil` Kraken+LLVM+model) | 0/0 |
| `a3_ext` | `uxtb`/`uxth`/`sxtb`/`sxth`/`sxtw`, extended ALU `add`/`sub`/`adds`/`subs` `sh #0..4` | 416 | Exact 32b on canonical forms (`0xd3401c20` vs `0x53001c20` note below) | 0/0 |
| `mulh` | `umulh`/`smulh` 128-bit high half across signed/unsigned boundary products | 240 | Exact 32b LLVM + `ISA_A64_xml` | 0/0 |
| `carry_flags` | `adds`/`adcs`/`subs`/`sbcs` W32/W64 across all 16 `NZCV` states | 512 | Exact 32b LLVM + `ISA_A64_xml` | 0/0 |
| `condsel` | `csel`/`csinc`/`cset` W32/W64 across 14 conditions x 16 `NZCV` states | 1,008 | Exact 32b LLVM + `ISA_A64_xml` | 0/0 |
| `ldp_stp` | Min/max scaled offsets (`-256..252`, `-512..504`) + SP pre/post writeback | 56 | Exact 32b LLVM + `ISA_A64_xml` | 0/0 |
| `cond_branch` | `cbz`/`cbnz`/`tbz`/`tbnz` W32 dirty-upper & W64 bits `>= 32` (`--eval-progs`) | 182 | Exact branch sequence word parity vs LLVM (`<= 40` progs checked) | 0/0 |
| `shifted_alu` | `add`/`sub`/`adds`/`subs`/`and`/`orr`/`orn`/`eor`/`ands`/`bic`/`bics`/`eon` (`lsl/lsr/asr/ror`) | 396 | Exact 32b on `Arm64.AsmV2`-supported ops (`bic/bics/eon` Kraken+LLVM) | 0/0 |
| **Total AArch64** | | **3,230** | | **0/0** |

---

## 5. Documented Scope Boundaries & Alias Findings (Non-Bugs)

1. **`bt` / `bts` / `btr` (x86-64):** Out of scope in `Kraken.X64.Operation` (`Kraken/X64/Syntax.lean`); confirmed cleanly rejected by `krakenrunner_x64` (`24/24` sample check), verified present in `XED v2026.08.23` `all-dec-instructions.txt`, and `504/504` cases agree between live native silicon and Intel SDM carry-flag specification (including negative/cross-qword memory bit offsets).
2. **Base-less SIB `lea disp(,%idx,scale), %rd` (`idxOnly`):** Emitted by `LeanQbe.T.Amd64.Isel.atIdx`; `Kraken.X64.Parser` still rejects base-less memory syntax (`allow_x64.txt`), so we added direct AST evaluation + `AsmV2` encoding (`IsaDiffFuzzX64Test --eval-idxonly`), verifying **432 / 432** `.byte` executions on live hardware (`0` mismatches).
3. **High-byte `%ah..%dh` & `AvxOperation` in `Amd64.AsmV2.Codec`:** Intentionally excluded in `LeanQbe/T/Amd64/AsmV2/Codec.lean`; tested via Kraken + dual assemblers + live silicon (`1160/1160` `setcc`, `400/400` native SIMD).
4. **AArch64 `uxtb x0, w1` / `uxth x0, w1` Alias Width Choice:** Arm `ISA_A64_xml` specifies `UXTB Wd, Wn` / `UXTH Wd, Wn` (`UBFM_32M_bitfield`: `0x53001c20` / `0x53003c20`), whereas `Kraken.AArch64.Parser` elaborates `uxtb x0, w1` to `W64` `UBFM_64M_bitfield` (`0xd3401c20` / `0xd3403c20`). Both encodings produce identical 64-bit architectural state (32-bit zero-extending writes), and `LeanQbe` itself prints canonical `ubfm x0, x0, #0, #7` (`0xd3401c00`), avoiding any assembly mismatch.
5. **`Arm64.AsmV2.Encode` Unsupported Opcodes:** `BFM` (`bfi`/`bfxil`) and `BIC_s`/`BICS_s`/`EON_s` are not yet encoded in `LeanQbe/T/Arm64/AsmV2/Encode.lean`; they are validated via Kraken + Clang/LLVM MC + `ISA_A64_xml` + `Arm64.Isel*` proofs.

---

## 6. Turnkey End-to-End Verification (`test/kraken_isa/run.sh all`)

Executed cleanly without pre-seeded binaries (`KISA_BIN_ROOT` auto-provisioned via `IsaDiffFuzzRunner{X64,Arm64}` + `./scripts/build_bounded.sh -j 2 -m 12G -t 900 --wfail`):

- **Tier 1 (`x86-64` straight-line):** `41,822 / 41,822` agree (`41,418` live native CPU executions, `404` AVX-512F skipped on host silicon, `0` rejections, `0` divergences), **178 / 178 (`100.0%`)** §1.1 coverage, `291 / 291` Intel SDM definedness probes with **`0` mismatches**, `899 / 903` harvested lines accepted (`4` expected base-less SIB parser gaps).
- **Tier 1 (`x86-64` branches):** `34 / 34 [PASS] (native)` across `8 / 8` control-flow families (`jcc` all 20 codes, `jmp` rel/reg/mem, `call` rel/reg, `ret`, `push`, `pop`, `nop`, `.align`).
- **Tier 1 (`AArch64` QEMU):** cleanly `SKIP`ped on host (`qemu-aarch64` / `qemu-aarch64-static` not installed).
- **Tier 2 (`asm_xcheck.py` + Lean Round-Trip):**
  - `[x64] dual-asm`: `raw_eq=16/19 (allow=3)`, `stripped_eq=19/19`, `unexp_raw=0`, `unexp_strip=0`.
  - `[x64] disasm->Kraken`: `899/903` lines x `4` vecs agree (`allow_gaps=4`, `unexp_gaps=0`, `mismatches=0`).
  - `[arm64] disasm->Kraken`: `1012/1012` lines x `4` vecs agree (`allow_gaps=0`, `unexp_gaps=0`, `mismatches=0`).
  - `KrakenIsaRoundTripX64Test` + `KrakenIsaRoundTripArm64Test`: built cleanly (`591` jobs, `--wfail`).
- **`diff-fuzz` (`wave2_diff_fuzz.py`):** `2,845` x64 Lean + `4,204` Arm64 Lean + `5,677` x64 differential + `3,230` Arm64 differential (**15,956 total checks**, `0` failures).

## 7. Modified / Added Files

- New Lean test & runner modules:
  - `LeanQbeTest/T/IsaDiffFuzzRunnerX64.lean`
  - `LeanQbeTest/T/IsaDiffFuzzRunnerArm64.lean`
  - `LeanQbeTest/T/IsaDiffFuzzX64Test.lean`
  - `LeanQbeTest/T/IsaDiffFuzzArm64Test.lean`
- Updated & new harness scripts:
  - `test/kraken_isa/wave2_diff_fuzz.py`
  - `test/kraken_isa/run.sh`
  - `test/kraken_isa/common.py`
  - `test/kraken_isa/README.md`
  - `test/kraken_isa/x64/tier1.py`
  - `test/kraken_isa/x64/branch_files.py`
  - `test/kraken_isa/tier2/asm_xcheck.py`
  - `test/kraken_isa/tier2/allow_x64.txt`
- Report:
  - `docs/reports/isa_diff_fuzz_report.md`
- Zero edits in `Kraken/`, `KrakenRunner*.lean`, `lakefile.toml`, or `LeanQbe/`.
