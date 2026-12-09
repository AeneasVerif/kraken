# Dual-Architecture Native Performance & Proof-Overhead Report — DevRez 6 (`05e693bb3`)

- **Base Commit:** `05e693bb3` (post-Wave-8 codegen `PR-W8-1..3`, Kissat fidelity fixes `FID-FIX-1..7` + `FID-CI-1`, and Sundance `SUN-ROAD-1..9`) + full dual-arch `regen_all_certs.py --stage all --jobs 4` certificate refresh (`segs=41, fns=418, heavy=171, cross_shards=78, fidelity_obj=20, detreloc=OK`)
- **Dedicated Evaluation Hosts (`0` Leaked Leases Across All Runs):**
  - **x86-64 (`AMD EPYC Zen 5`):** `AMD EPYC 9B45 128-Core Processor` (`tjbp30` / `tjbm10`, `clang 23.1.3 -O3`)
  - **AArch64 (`Arm Neoverse-V2`):** `Arm Neoverse-V2` (`yscwi16-n1`, `80` cores, `aarch64-clang -O3`, `0` Arm64 `FallNOP` bytes across all `9` suites)
- **Soundness & Parity Audit:**
  - `0` parity errors across `31/31` (`620/620` runs per ISA) 8-suite + 9th `SundanceCheck` C0 workloads
  - `0` cross-solver or cross-ISA disagreements across `107` landing CNFs (`3×` reps) and `1,120` Suite A Reconciled CNFs (`1×` rep, `512 MiB` adaptive workspace)
  - `102/102` (`100%`) 48-key algorithmic telemetry parity between `C0direct_bm` and `C4_obj_bm` on both ISAs
  - `0` contradictions, `0` invalid SAT models, and `56/56` (`100%`) verified UNSAT CPCP certificates on Sundance `dev` across both ISAs

---

## 1. Verified C0 8-Suite + 9th `SundanceCheck` Gate (`LeanQbe` vs. `clang -O3`, `5×` ABBA)

| Suite | Workloads | x64 clang Med (ms) | x64 QBE Med (ms) | x64 Ratio (Med / Min) | x64 `.text` Ratio | ARM64 clang Med (ms) | ARM64 QBE Med (ms) | ARM64 Ratio (Med / Min) | ARM64 `.text` Ratio |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **Collatz** | 1 | 30.940 | 27.669 | **0.894×** / 0.916× | 0.958× | 28.589 | 29.541 | 1.033× / 1.033× | 1.098× |
| **LRAT** | 1 | 4.565 | 4.781 | 1.047× / 1.022× | 1.055× | 6.492 | 6.609 | 1.018× / 1.018× | 0.897× |
| **UnionFind** | 2 | 109.280 | 111.382 | 1.019× / 1.022× | 0.495× | 91.954 | 83.902 | **0.912×** / 0.913× | 0.594× |
| **BigNum** | 4 | 1.933 | 1.297 | **0.705×** / 0.698× | 0.564× | 2.160 | 1.754 | **0.821×** / 0.824× | 0.706× |
| **Arisca** | 1 | 7.688 | 7.802 | 1.015× / 1.012× | 0.977× | 10.771 | 11.250 | 1.044× / 1.043× | 0.914× |
| **Bitblast** | 1 | 96.688 | 96.633 | **0.999×** / 0.996× | 0.760× | 90.202 | 94.013 | 1.042× / 1.043× | 0.902× |
| **Cec** | 1 | 100.957 | 101.402 | 1.004× / 1.003× | 0.854× | 93.834 | 99.032 | 1.055× / 1.057× | 0.979× |
| **Kissat** | 18 | 63.372 | 64.374 | 1.006× / 1.011× | 1.026× | 60.837 | 63.834 | 1.046× / 1.047× | 1.116× |
| **8-Suite Geomean** | **29** | **415.423** | **415.342** | **0.955×** / **0.954×** | **0.809×** | **384.839** | **389.933** | **0.993×** / **0.994×** | **0.884×** |
| **SundanceCheck** *(9th)* | 2 | 77.209 | 68.309 | **0.870×** / 0.954× | 0.924× | 89.157 | 76.286 | **0.886×** / 0.890× | 0.974× |
| **9-Suite Geomean** | **31** | **492.632** | **483.651** | **0.945×** / **0.954×** | **0.821×** | **473.996** | **466.219** | **0.981×** / **0.982×** | **0.893×** |

- **Static Active-Instruction Ratio Geomean (`LeanQbe / clang -O3`):** `0.834×` (`8`-suite) / `0.844×` (`9`-suite) on x86-64; `0.867×` (`8`-suite) / `0.877×` (`9`-suite) on AArch64 (`0` `FallNOP` bytes across all `9` AArch64 suites).
- **AArch64 8-Suite Trajectory:** `1.055×` (`cac46ae1d`) -> `1.015×` (`77804a573`) -> `1.006×` (`644fdcc59`) -> **`0.993×`** (`05e693bb3`, crossing `< 1.000×` `aarch64-clang -O3` parity, led by `Arisca` `1.142× -> 1.044×` and `BigNum` `0.839× -> 0.821×`).

---

## 2. Kissat 4.0.4 SAT Survival — Suite A Reconciled (`N = 1,120 @ 30.0 s`, `512 MiB` Adaptive Workspace)

| Architecture | Pipeline | Solved / 1,120 (`%`) | SAT / UNSAT | `PAR-2` | vs. `C1` (`W-GM / W-AM`) | vs. `C0-direct` (`W-GM / W-AM`) | Solver `.text` |
|---|---|---:|---:|---:|---:|---:|---:|
| **AMD EPYC Zen 5** (`x86_64`) | `C1` (upstream 4.0.4 `clang -O3`) | `1,075` (`95.98%`) | `525 / 550` | `4.037 s` | `1.0000× / 1.0000×` | `0.9977× / 0.9564×` | `1,008,161 B` *(bin)* |
| | `C0-direct` (`clang -O3`) | `1,070` (`95.54%`) | `522 / 548` | `4.259 s` | `1.0024× / 1.0456×` | `1.0000× / 1.0000×` | `297,376 B` |
| | `C4 obj-certified` (`loopAlign=false`) | `1,069` (`95.45%`) | `522 / 547` | `4.311 s` | `1.0195× / 1.0582×` | `1.0174× / 1.0157×` | `293,903 B` |
| | **`C4 obj-certified` (`loopAlign=true`)** | **`1,070`** (`95.54%`) | `522 / 548` | **`4.258 s`** | **`1.0062× / 1.0446×`** | **`1.0038× / 0.9991×`** | **`305,169 B`** |
| **Arm Neoverse-V2** (`aarch64`) | `C1` (upstream 4.0.4 `clang -O3`) | `1,068` (`95.36%`) | `521 / 547` | `4.794 s` | `1.0000× / 1.0000×` | `1.1228× / 1.1177×` | `712,536 B` *(bin)* |
| | `C0-direct` (`clang -O3`) | `1,069` (`95.45%`) | `522 / 547` | `4.540 s` | `0.8908× / 0.8947×` | `1.0000× / 1.0000×` | `239,192 B` |
| | `C4 obj-certified` (`loopAlign=false`) | `1,069` (`95.45%`) | `522 / 547` | `4.634 s` | `0.9364× / 0.9417×` | `1.0513× / 1.0518×` | `264,356 B` |
| | **`C4 obj-certified` (`loopAlign=true`)** | **`1,069`** (`95.45%`) | `522 / 547` | **`4.631 s`** | **`0.9349× / 0.9393×`** | **`1.0498× / 1.0503×`** | **`267,044 B`** |

### Per-Bucket Survival Breakdown vs. Upstream Kissat 4.0.4 (`C1`)

| Architecture | Difficulty Bucket | `C1` Solved | `C1`-Only vs `C0` / `C4` | `C0 / C1` (`W-GM / W-AM / p90`) | `C4 / C1` (`W-GM / W-AM / p90`) |
|---|---|---:|---:|---:|---:|
| **AMD EPYC Zen 5** (`x86_64`) | `<0.5s` | `605` | `0 / 0` | `0.9808× / 0.9935× / 1.0564×` | **`0.9882× / 0.9964× / 1.0690×`** |
| | `0.5–2s` | `211` | `0 / 0` | `1.0465× / 1.0640× / 1.1663×` | **`1.0463× / 1.0636× / 1.1941×`** |
| | `2–5s` | `159` | `0 / 0` | `1.0279× / 1.0722× / 1.3006×` | **`1.0258× / 1.0708× / 1.3102×`** |
| | `5–15s` | `84` | `2 / 2` | `1.0006× / 1.0297× / 1.1506×` | **`0.9983× / 1.0281× / 1.1412×`** |
| | `15–30s` | `16` | `5 / 5` | `1.0306× / 1.0245× / 1.2034×` | **`1.0305× / 1.0250× / 1.2088×`** |
| **Arm Neoverse-V2** (`aarch64`) | `<0.5s` | `560` | `0 / 0` | `0.9057× / 0.9086× / 1.0000×` | **`0.9511× / 0.9563× / 1.0000×`** |
| | `0.5–2s` | `207` | `0 / 0` | `0.8861× / 0.9206× / 0.9991×` | **`0.9279× / 0.9664× / 1.0684×`** |
| | `2–5s` | `151` | `0 / 0` | `0.8892× / 0.9380× / 1.0786×` | **`0.9367× / 0.9815× / 1.0968×`** |
| | `5–15s` | `132` | `2 / 2` | `0.8432× / 0.8764× / 1.0684×` | **`0.8826× / 0.9222× / 1.1383×`** |
| | `15–30s` | `18` | `2 / 2` | `0.8463× / 0.8670× / 0.9846×` | **`0.8868× / 0.9080× / 1.0730×`** |

- **Hard-Instance Fidelity Cure (`DevRez 5 -> DevRez 6`):** Landing `FID-FIX-1..7` cured **`+26` hard solves on AMD EPYC Zen 5** (`1,044 -> 1,070`, `PAR-2` `6.098 s -> 4.258 s`, `C1-only` `32 -> 7`, `0` losses across all `975` `<5 s` CNFs, `0` `<5s -> TO` historical ratchet regressions) and **`+29` hard solves on Arm Neoverse-V2** (`1,040 -> 1,069`, `PAR-2` `6.375 s -> 4.631 s`, surpassing upstream Kissat 4.0.4 `C1 = 1,068` and passing `5/5` Tier-3 buckets).

### Certified `.text` SHA-256 Digests (`relocs = []`, Verbatim ELF64 Containment Verified)
- `x86_64` `loopAlign=true` (`305,169 B`, `-4.7%` vs `644fdcc59`): `81ef8211d0185aacc00f24ddbeafab966de0917faaac1c83c3f2efe70a39189b`
- `x86_64` `loopAlign=false` (`293,903 B`, `-4.7%` vs `644fdcc59`): `57f1a33d96254e54908ea1ef79e66511aba5f8a5e23378fef6c1817c37306231`
- `aarch64` `loopAlign=true` (`267,044 B`, `-8.1%` vs `644fdcc59`): `f45e4fff38902536c32a30bd9a2f763e6852682710621403bc6bdff4b3422930`
- `aarch64` `loopAlign=false` (`264,356 B`, `-4.8%` vs `644fdcc59`): `b5949e3216b0703734f486acc9549d5319ebfe2d6b2a1dc427c82732878f2590`

---

## 3. Kissat `107`-CNF Landing Suite (`3×` Median @ `30.0 s`, `102/102` 48-Key Telemetry Parity)

| Architecture | Solver | Solved / 107 (`%`) | SAT / UNSAT | `PAR-2` | vs. `C1` (`W-GM / W-AM`) | vs. `C0direct_cli` (`W-GM / W-AM`) |
|---|---|---:|---:|---:|---:|---:|
| **AMD EPYC Zen 5** (`x86_64`) | `C1_kissat404` | `102` (`95.33%`) | `49 / 53` | `3.469 s` | `1.0000× / 1.0000×` | `0.9995× / 1.0038×` |
| | `C0direct_cli` | `102` (`95.33%`) | `49 / 53` | `3.467 s` | `1.0005× / 0.9962×` | `1.0000× / 1.0000×` |
| | **`C4_obj_cli`** (`loopAlign=true`) | **`102`** (`95.33%`) | `49 / 53` | **`3.458 s`** | **`1.0014× / 0.9830×`** | **`1.0009× / 0.9867×`** |
| | `C0direct_bm` | `102` (`95.33%`) | `49 / 53` | `3.472 s` | `1.0031× / 1.0050×` | `1.0026× / 1.0088×` |
| | **`C4_obj_bm`** (`512 MiB` adaptive) | **`103`** (`96.26%`) | `49 / 54` | **`3.173 s`** | **`1.0010× / 0.9775×`** | **`1.0005× / 0.9812×`** |
| **Arm Neoverse-V2** (`aarch64`) | `C1_kissat404` | `101` (`94.39%`) | `49 / 52` | `3.832 s` | `1.0000× / 1.0000×` | `1.0379× / 1.1429×` |
| | `C0direct_cli` | `102` (`95.33%`) | `49 / 53` | `3.463 s` | `0.9635× / 0.8749×` | `1.0000× / 1.0000×` |
| | **`C4_obj_cli`** (`loopAlign=true`) | **`102`** (`95.33%`) | `49 / 53` | **`3.481 s`** | **`0.9791× / 0.9056×`** | **`1.0161× / 1.0262×`** |
| | `C0direct_bm` | `102` (`95.33%`) | `49 / 53` | `3.460 s` | `0.9634× / 0.8754×` | `0.9997× / 0.9942×` |
| | `C4_obj_bm` (`512 MiB` adaptive) | `102` (`95.33%`) | `49 / 53` | `3.485 s` | `0.9803× / 0.9136×` | `1.0174× / 1.0333×` |

---

## 4. Sundance `dev` Dual-Arch 4-Stage Self-Certifying SMT Proof Overhead (`320` SMT2 + `4` CPC1)

Both `sun_qbe` (`LeanQbe`) and `sun_c0` (`clang -O3`) solve **`162 / 320` (`50.6%`: `106` SAT, `56` UNSAT)** identically across both ISAs with `0` contradictions, `100%` validated SAT models, and `56/56` (`100%`) UNSAT CPCP certificates accepted by both `sun_chk_qbe` and `sun_chk_c0`:

| Architecture | Theory | Cert UNSAT | `solve_only_ms` (sum / med) | `solve_emit_ms` (sum / `emit_ovh%`) | `sun_chk_qbe` `check_ms` (sum / med) | `check%` of `total_certified` | `total_certified_ms` (sum / `cert/solve`) |
|---|---|---:|---:|---:|---:|---:|---:|
| **AMD EPYC Zen 5** (`x86_64`) | `Prop` | `5` | `0.750 / 0.154` | `1.102 (+46.9%)` | `2.216 / 0.354` | `66.8%` | `3.318 (4.424×)` |
| | `QF_UF` | `14` | `2.091 / 0.149` | `2.158 (+3.2%)` | `0.207 / 0.014` | `8.8%` | `2.365 (1.131×)` |
| | `QF_LRA` | `14` | `2.610 / 0.180` | `2.709 (+3.8%)` | `0.295 / 0.019` | `9.8%` | `3.004 (1.151×)` |
| | `QF_LIA` | `22` | `3.735 / 0.165` | `4.431 (+18.6%)` | `1.029 / 0.025` | `18.9%` | `5.460 (1.462×)` |
| | `QF_BV` | `1` | `0.322 / 0.322` | `0.267 (-17.1%)` | `0.168 / 0.168` | `38.6%` | `0.435 (1.351×)` |
| | **ALL (`sun_chk_qbe`)** | **`56`** | **`9.508 / 0.155`** | **`10.667 (+12.2%)`** | **`3.915 / 0.021`** *(32.69 MB/s)* | **`26.9%`** *(med `9.8%`)* | **`14.582 (1.534×, gm 1.369×)`** |
| | *ALL (`sun_chk_c0`)* | *`56`* | *`9.508 / 0.155`* | *`10.667 (+12.2%)`* | *`3.298 / 0.017`* *(38.81 MB/s)* | *`23.6%`* *(med `8.1%`)* | *`13.965 (1.469×, gm 1.334×)`* |
| **Arm Neoverse-V2** (`aarch64`) | `Prop` | `5` | `0.841 / 0.170` | `1.218 (+44.8%)` | `2.272 / 0.362` | `65.1%` | `3.490 (4.150×)` |
| | `QF_UF` | `14` | `2.213 / 0.161` | `2.615 (+18.2%)` | `0.216 / 0.015` | `7.6%` | `2.831 (1.279×)` |
| | `QF_LRA` | `14` | `2.831 / 0.205` | `3.111 (+9.9%)` | `0.334 / 0.018` | `9.7%` | `3.445 (1.217×)` |
| | `QF_LIA` | `22` | `4.443 / 0.192` | `4.983 (+12.2%)` | `1.092 / 0.022` | `18.0%` | `6.075 (1.367×)` |
| | `QF_BV` | `1` | `0.254 / 0.254` | `0.328 (+29.1%)` | `0.146 / 0.146` | `30.8%` | `0.474 (1.866×)` |
| | **ALL (`sun_chk_qbe`)** | **`56`** | **`10.582 / 0.185`** | **`12.255 (+15.8%)`** | **`4.060 / 0.018`** *(31.52 MB/s)* | **`24.9%`** *(med `8.5%`)* | **`16.315 (1.542×, gm 1.394×)`** |
| | *ALL (`sun_chk_c0`)* | *`56`* | *`10.582 / 0.185`* | *`12.255 (+15.8%)`* | *`3.611 / 0.016`* *(35.45 MB/s)* | *`22.8%`* *(med `7.9%`)* | *`15.866 (1.499×, gm 1.370×)`* |
