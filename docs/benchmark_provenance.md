# Benchmark Provenance & Micro-Telemetry

Raw commit pins, methodology notes, and per-pair timings moved from
[LeanQbe-README.md](../LeanQbe-README.md) so the main README stays concise and durable.

---

## Recent Landed Milestones: Self-Hosting, Sundance, & `.olean` Diets (`2026-12-10`)

Concise provenance for verified benchmark and elaboration-speedup milestones landed in the recent
`git log --first-parent -n 40` window on `HEAD` (numbers quoted directly from commit messages):

### Self-Hosting `LeanLCNF` Native Parity & Standalone IO (`SH-1`, `SH-3`)

- **`SH-1` Wave A1 Native Parity (`9b5e9e3f8` / PR `8b26aa875`, `2026-12-10`):**
  - Added kernel-reducible `O(N log N)` `Lower1Fast` (`Trie`-backed `StrTrie`/`NatMap`),
    `>37`-param `extra_hi` spilling (`LcnfC0Rt.sizeof = 33672`, `LcnfC0FullRt.sizeof = 33688`, up to
    `293` params), topological `lowerModuleHo` split, table-aware `Driver.compileTFlatFns*`, and
    Wave A1 native x86-64 pure-C0 suite (`SelfHostWaveA1Kernels`, `SelfHostWaveA1Test`).
  - **Benchmarks & Checks:** `6/6 PASS` native parity + `LEAKCHECK ok`, **`0.72x` `cec` / `0.85x`
    `rega` vs `leanc -O3`**, `99/99 <= std3`, `0` `Claims` diff, `0/17` firewall, `preflight OK`.
- **`SH-3` Wave A3 Standalone IO ELF64 Binaries (`1cbe62323` / PR `fe5ced7a4`, `2026-12-10`):**
  - Added table-driven `runExtPrim` `Init`/`Std` + POSIX IO lowering (`Lower.lean`), `123`-fn
    pure-C0 `rtC0IoMod` dynamic heap (`Runtime/Io/Program.lean`, `LcnfC0Io.lean`,
    `c0/lcnf_c0_{r0_dyn,sh3_ext,io_prim}.c`), POSIX host shim (`test/lcnf/lcnf_io_shim.c`), and
    `SelfHostWaveA3IoKernels` / `SelfHostWaveA3IoTest`.
  - **Benchmarks & Checks:** `6/6` formerly-blocked lowering targets `PASS`, **`3/3` standalone IO
    ELF64 binaries with bit-exact CLI parity + `0` leaks vs `leanc -O3`** (`lrat_check_lean`,
    `aiger_cec_lean`, `sh3_stress_lean`), `LowerSound2c`/`LowerSound2d` diets preserved (`66K` /
    `84K`), `90/90 <= std3`, `0` `Claims` diff, `0/17` firewall, `preflight OK`.

### Sundance Certified Solver Speedups & Sweeps (`strat10k` Ratchet, `SUN-FID-1c/1d/1e/1f`)

- **Post-Landing `strat10k` DevRez Certified Sweep (`9cc1c2e37`, `2026-12-11`):**
  - Full `10,000`-instance (`41` SMT-LIB2 logics, `@ 10.0 s`) 6-lane `--full-4stage --dual-check`
    sweep (`60,000` tasks, `1,067.5 s`) on DevRez **AMD EPYC 9B45** (`Zen 5`,
    `tjbp32.prod.google.com`, `clang 23.1.3 -O3`) post `SUN-FID-1d`, Audit R64 `PROB.ASSERTS`
    lockdown, `SUN-FID-1e-simplex`, Audit R66 `FarkasEmit` bounds, `SUN-FID-1f` (`cc7a48183`),
    `SUN-FID-1c` (`07b3a9225`), and `fix/r72-sundance-oom-cleanup` (`35fbdcb30`), plus a full
    `10,000`-instance `--mode certified` (`sundance_solve_and_check`) + `--mode solve-only` parity
    audit; full per-logic tables and next-target ranking in
    [sundance_deviation_ledger.md](sundance_deviation_ledger.md).
  - **Headline Results & Integrity:** **`sun_qbe_x64` solved `3,383 / 10,000`** (`1,704` SAT +
    `1,679` certified UNSAT, **`+422`** vs `2,961` at `cfdae29e3`, **2.22×** `sundance_upstream`'s
    `1,527`, beating upstream on `+2,275` instances; `sun_c0_x64`: `3,387 / 10,000`, `QBE/C0`
    `W-GM(20ms) = 1.0128x`). **`0` cert failures, `0` standalone checker failures (`1,679/1,679`
    accepted by both `sun_chk_qbe` and `sun_chk_c0`), `0` accepted FALSE-SAT (`53` raw-SAT models
    caught and fail-closed by `check-model`), `0` cross-lane contradictions, `0` OOMs/errors**.
  - **Upstream-Parity Ratchet & 4-Stage Overhead:** Remaining upstream-solved gap **`511 -> 419`**
    (`1,108/1,527` common solved; strictly post-R64 `PROB.ASSERTS`-clean; `QF_UF` slashed
    `106 -> 36`, `QF_BOOL` `26 -> 12`, `QF_IDL` `43 -> 29`, `UFLIA` `18 -> 8`, `UFDTLIA` `99 -> 64`,
    while `177` UNSATs in `419` — and `426` globally — already solve in `solve-only` and now
    honestly fail closed pending verified `CheckCoreExt` trichotomy/`ITE`/`DISTINCT`/`arity > 2`
    rules). Certified overhead `(se+chk)/so`: **`1.3717x`** on `1,679` UNSAT (`sun_chk_qbe`, gm
    `1.362x`; `1.3395x` on `sun_chk_c0`; **`1.2740x`** across all `3,383` solved; `1.2480x` UNSAT
    excluding `2` `QF_UFBV` `bv_pouring.2` `subArt` and `1` `QF_BV` `soft_float` outliers).
- **`SUN-FID-1c` (`07b3a9225` / PR `32273841f`, `2026-12-10`):**
  - Reconciled `QF_UF` binary VSIDS max-heap + Luby restarts, verified `STEP_SUB_ART`/`STEP_SUB_CC`
    / `PUSH` / `POP` certification for Bool constants & binary `distinct`, and fail-closed
    `PROB.ASSERTS`-clean gating (`QF_UF` upstream-missed slashed `106 -> 36`, `SD-006` `7 -> 0`
    closed).
- **`SUN-FID-1f` (`cc7a48183` / PR `3702c175b`, `2026-12-10`):**
  - Incremental two-pointer `lira_row_set_sorted` (`3.19s -> 0.04s` on `RwMutex`), hash-indexed
    `lira_intern_slack`, and binary max-heap `ws_pick_decision` + blocking-literal watch lists
    (`+17` certified solves `212 -> 229`, `1.84x` total / `1.79x` geomean, `6.28x` `RwMutex`,
    `4.07x` `vlsat3`).
- **`SUN-FID-1e-simplex` (`96dbfb5bd` / PR `20e76caf5`, `2026-12-10`):**
  - Lazy LRA model materialization (`lra_simplex_check` feasibility-only, materializing only on
    integral SAT in `LiraBb`), sparsest-column simplex pivots (first `n_rows` pivots, then Bland's
    min index), and nearest-side-first B&B.
  - **Benchmarks & Checks (slow `QF_LIA`/`QF_IDL`/`QF_UFIDL` cohort, `365` instances, C0 x86-64,
    `10 s`):** **`+12` certified solves (`265 -> 277`)**, `0 cert_check_failed`, `0` model failures,
    `0` contradictions; interleaved solve-only A/B on `121` mutual instances: **`1.17x` total,
    `1.24x` geomean speedup**; `ASan+UBSan 10/10` clean, `--wfail`, `0/17` firewall, `preflight OK`.
- **`SUN-FID-1d` (`aad4e38b0` / PR `a18fb8c9c`, `2026-12-10`):**
  - Closed `LiraSmt2` `cpcp_mode` emitter gaps (`ite`/`abs`/`to_int`/`is_int`/`distinct`, `usort`
    `ite`, arity `> 2` UF, `>= 2^52` bignum Farkas conflicts, dynamic `sundance_lira_close_cpcp_lrat`,
    `ORD1`/B&B caps): **`65/67` certified (`68/70` `512 MB` cohort, `100%` `QF_IDL`/`QF_UFIDL`/
    `QF_UFLIA`)**, `0 cert_check_failed`, `0` contradictions, `17/17` `ASan+UBSan`, `preflight OK`.
- **Audit R64 `PROB.ASSERTS` Boundary Sweep (`8eb42fb15` / PR `c5c40f027`, `2026-12-10`):**
  - Strict orig-vs-emitted `PROB.ASSERTS` parity gate (`drv_prob_matches_orig` / `prob_matches_orig`)
    and removal of solver `arena_add_assert` injection: **`739`-instance `ASan+UBSan` sweep
    `225/225` UNSAT ok, `0` errors**, `--wfail`, `0/17` firewall, `preflight OK`.

### `.olean` Diet & Cold-Elaboration Speedups

| Commit (Merge / PR, Date) | Modules | Public `.olean` Change | Bombs / `congr_eq` | Cold-Elab Speedup / Time | Checks (`<= std3`, `--wfail`) |
|---|---|---|---|---|---|
| `f5bafefeb` / `5e9225e06` (`2026-12-10`) | `Arm64.{Regs,IselLemmas3a,IselLemmas3}` | `7.96 -> 0.27 MB` (`-7.69 MB`, `-96.56%`; `RlzMB -99.41%`) | `10 -> 0` bombs, `40 -> 0` `congr_eq` | `31.35s -> 12.79s` (**`2.45x` faster**; `Regs` `6.79s -> 0.77s`, **`8.82x`**) | `48/48 <= std3`, `1088/1088 --wfail` |
| `a2a489bce` / `8e4f2b98c` (`2026-12-10`) | `CondThreadOptLemmas{1..3}`, `OptFlat{PathCond,Cfg}Lemmas` | `18.67 -> 0.44 MB` (`-18.23 MB`, `-97.65%`; `RlzPubMB -99.83%`) | `46 -> 0` `congr_eq` | `38.40s -> 25.24s` (**`1.52x` faster**) | `89/89 <= std3`, `1632/1632 --wfail` |
| `36025088d` / `0cf704e52` (`2026-12-10`) | FastInterp `SlotAllocLemmas`, `SlotAllocSpecLemmas`, `CallBankLiveLemmas`, `RelLemmas`, `CleanJmpLemmas` | `32.43 -> 1.33 MiB` (`-31.10 MiB`, `-95.90%`; `.ir -97.46%`) | `430 -> 6` `congr_eq` (`-98.60%`) | `72.11s -> 42.04s` (`-41.7%`, **`1.72x` faster**) | `78/78 <= std3`, `1584/1584 --wfail` |
| `db0fff18f` / `b8166cc43` (`2026-12-10`) | 7 FastInterp fused-kernel modules (`IndirectScanKernel*`, `LimbAdd*`, `SortShift*`, `Scan*`) | `49.10 -> 6.20 MB` (`-42.90 MB`, `-87.4%`; `RlzMB -97.5%`, pub objs `-87.6%`) | `0` split/simp bombs | *(total `.olean*` `170.19 -> 125.16 MB`)* | `85/85 <= std3`, `1246/1246 --wfail` |
| `4a0e0d406` / `54fdb6043` (`2026-12-10`) | `Frontend/Hare/Wf`, `Frontend/MiniRust/Examples` | `10.85 -> 4.94 MB` (`-54.4%`; `MiniRust -97.2%`, total `-67.8%`) | `3 -> 0` split-bombs, `18 -> 0` `congr_eq` | `34.25s -> 11.42s` (**`3.0x` faster**) | `135/135 + 52/52 <= std3`, `--wfail` |
| `0b1d35ddc` / `61d65a098` (`2026-12-10`) | `OptFlatBranchLemmas{,0}`, `LegalWpBaseLemmas`, `OptFlatLoopLemmas2` | `24.99 -> 0.45 MB` (`-24.54 MB`, `-98.21%`; total `-73.67%`) | `12 -> 0` opwp/split-bombs, `82 -> 0` `congr_eq` | `38.91s -> 7.30s` (**`5.33x` faster**) | `45/45 <= std3`, `471/471 --wfail` |
| `ac402e425` / `4dfbfa8b2` (`2026-12-10`) | `LegalCheck2`, `LegalCheck3b` | `12.20 -> 0.26 MB` (`-11.94 MB`, `-97.88%`; `RlzMB -98.97%`) | `121 -> 0` split-bombs, `136 -> 0` `congr_eq` | `32.11s -> 7.85s` (**`4.09x` faster**) | `17/17 <= std3`, `408/408 --wfail` |
| `b489e8d15` / `3b4ad310a` (`2026-12-10`) | `Cpc/Wire/Opcodes`, `Kissat/Proofs/Lib/ArrSetAuto` meta-split | `Opcodes` `4,273,560 -> 3,828,920 B` (`priv -52.98%`, `.ir -34.14%`); `ArrSetAuto` facade `1,424,600 -> 2,248 B` (`-99.84%`, closure `-88.39%` pub) | `0` `congr_eq` | `Opcodes` `3.12s -> 2.78s` wall (`-10.9%`); `ArrSetAuto` facade `8.49s -> 0.93s` wall (`-89.0%`) / `9.85s -> 0.38s` user (`-96.1%`) | `60/60 <= std3`, `1085/1085 --wfail` |
| `d5597156b` / `8c4c01cca` (`2026-12-10`) | `LeanLCNF/Sem/LowerSound2{b,c,d,e}` | `10.07 -> 0.25 MB` (`-97.5%`; `RlzPubMB 9.31 -> 0.00 MB`) | `85 -> 0` split-bombs, `38 -> 0` `congr_eq` | `70.86s -> 56.09s` (**`-20.8%`**) | `99/99 <= std3`, `1589/1589 --wfail` |
| `9563fa758` / `ea374b65a` (`2026-12-10`) | `LegalCheck1`, `LegalCheck3a` | `15.45 -> 0.18 MB` (`-15.27 MB`, `-98.81%`) | `119 -> 0` split-bombs, `136 -> 0` `congr_eq` | `(6.83s + 16.91s) -> (1.56s + 3.77s)` (**`4.45x` faster**) | `35/35 <= std3`, `381/381 --wfail` |
| `6fba077c6` / `0c08cfb33` (`2026-12-10`) | `CopyWidenLemmas{,2}`, `PlainPropLemmas` | `7.30 -> 0.48 MB` (`-93.5%`, `-96.1%` vs R65; `RlzMB -99.7%`) | `52 -> 0` opwp/split-bombs, `72 -> 0` `congr_eq` | `50.28s -> 34.52s` (**`-31.3%`**) | `56/56 <= std3` |
| `f4e53f711` / `eaca1af54` (`2026-12-10`) | `WnfTactics`, `C0Grind`, `TailrecLoop`, `FrameCalc.Std.Bytes` meta-split (`330` rdeps) | 4 facades `6.37 MB -> 8.46 KB` (`-99.87%`, `.ir -99.85%`); non-meta closure `-5.68 MB` (`-89.20%`) pub / `-8.02 MB` (`-95.71%`) `.c` | `0` downstream edits | *(non-meta `.ir` `5.77 -> 0.23 MB`, `-95.98%`)* | `384/384 <= std3`, `1116/1116 --wfail` |
| `262bbbb83` / `a36bf4f71` (`2026-12-10`) | `LeanLCNF/Sem/{Perceus1,H,ValRep,ClosuresAux,PerceusLet,ClosuresPrim}` (`LP-4`) | `-46.4 MB` pub `.olean` (`Perceus1` `35.49 -> 3.53 MB`, `H` `9.40 -> 1.86 MB`, `ValRep` `3.72 -> 1.80 MB`, `ClosuresAux` `3.38 -> 0.35 MB`, `PerceusLet` `3.03 -> 1.47 MB`) | `0/61` split-bombs | *(preserved with HO `callTable` closures)* | `86/86 <= std3`, `1619/1619 --wfail` |
| `de416cea2` / `4e30a45d3` (`2026-12-10`) | `Wasm/{BulkSafety,SafetyCalls}`, `Det/{RelocOpLemmas,RelocArithLemmas}` | `19.01 -> 0.55 MB` (`-18.45 MB`, `-97.08%`; `RlzMB -99.72%`) | `1` opwp / `12` split-bombs `-> 0`, `176 -> 0` `congr_eq` | `41.12s -> 18.41s` (`-55.23%`, **`2.23x` faster**) | `100/100 <= std3`, `771/771 --wfail` |
| `f4f0ab635` / `890aac630` (`2026-12-10`) | `Session`, `StateLens`, `SubExpr`, `LoopTactic` meta-split | 4 facades `9.81 MB -> 8.67 KB` (`-99.91%`, `.ir -99.89%`); non-meta closure `-8.65 MB` (`-88.10%`) pub / `-94.16%` `.ir` | `0` `congr_eq` (`StateLens 2 -> 0`), `0` downstream edits | *(facades `.olean.private` `21,948,568 B -> 384 B`)* | `214/214 <= std3`, `1950/1950 --wfail` |
| `3173d7b34` / `4a45fcc83` (`2026-12-10`) | `Amd64.{IselLemmas5,IselZeroLemmas}` | `20.38 -> 0.53 MB` (`-19.85 MB`, `-97.41%`; `RlzMB -99.41%`) | `9 -> 0` split-bombs, `38 -> 0` `congr_eq` | `71.63s -> 48.52s` (**`-32.3%`**) | `18/18 X64.Compiler + 55/55 <= std3` |

---

## Full-Archive Dual-Architecture Native Kissat Benchmark (`43629c2d1`, `2026-12-09`)

- **Base Commit & Date:** `43629c2d1` (`2026-12-09`, `418` Kissat functions compiled directly from
  `Src.Full.kissatModule` + `Src.InlPolicy.kissatInlPolicy` via `AsmV2` ELF64 `.o` with `0`
  relocations and `loopAlign = true`; static ELF64 verified `0 PT_INTERP` / `0 PT_DYNAMIC`, `22/22`
  fast Tier-1 fidelity sentinels passing)
- **Protocol:** `76,239` CNFs (LPT-ordered, `.cnf.xz` streamed in-memory via static `liblzma`,
  SATLIB `%`-trimmed), `@ 15.0 s` per-CNF timeout, `512 MiB` adaptive workspace (`MADV_NOHUGEPAGE <
  64 MiB`), paired round-robin interleaved on pinned physical cores using multi-process
  `posix_spawn()` workers
- **Architectures Tested:**
  - **AMD EPYC Zen 5** (`x86_64`, `AMD EPYC 9B45`, `128` cores/socket, `clang 23.1.3 -O3`)
  - **Arm Neoverse-V2** (`aarch64`, `Neoverse-V2`, `80` cores/socket, `aarch64-clang -O3`)
- **Emitted `C4` Solver `.text` Digests (`AsmV2`, `418` fns, `0` relocations, `loopAlign = true`):**
  - `x86-64`: `292,049 B`, `sha256=b2dfd63af8ffdda3de20ac56521aa4f44276961bd9ab1e2aae7d87e8cc3ff4fe`
    *(cf. `C0-direct` `41` solver `.o` `.text`: `298,858 B`, static CLI bin `.text`: `791,869 B`; `C1` static bin `.text`: `1,008,161 B`)*
  - `AArch64`: `253,428 B`, `sha256=ca77294f023374ed0af4237aa52d086e94114030310e48a15f125d543efdbcf2`
    *(cf. `C0-direct` `41` solver `.o` `.text`: `239,880 B`, static CLI bin `.text`: `560,120 B`; `C1` static bin `.text`: `712,536 B`)*
- **Soundness & Bit-Exact Search Parity (`457,434` Total Executions):**
  - `0` solver-vs-solver disagreements (`C4` vs. `C1 = 0`, `C0-direct` vs. `C1 = 0`, `C4` vs.
    `C0-direct = 0`), `0` I/O errors (`2` `smt_hw_sv` archive metadata hint mismatches where all
    three solvers agree identically on both architectures).
  - **Zen 5 (`x86-64`):** `C4` vs. `C0-direct` exact conflicts `63,130 / 63,130` (`100.000%`),
    exact decisions `63,130 / 63,130`, exact search ticks `63,130 / 63,130`; `C4` vs. `C1` exact
    conflicts `61,832 / 63,012` (conflicts GM `1.0013×`, median `1.0000×`, decisions GM `1.0013×`).
  - **Neoverse-V2 (`AArch64`):** `C4` vs. `C0-direct` exact conflicts `62,445 / 62,445`
    (`100.000%`), exact decisions `62,445 / 62,445`, exact search ticks `62,445 / 62,445`; `C4` vs.
    `C1` exact conflicts `61,374 / 62,217` (conflicts GM `1.0011×`, median `1.0000×`, decisions GM
    `1.0010×`).
- **Live Survival SVG:** Regenerated
  [kissat_dual_arch_survival.svg](../img/kissat_dual_arch_survival.svg) (`24,303 B < 40 KB`,
  `6` curves, `289–322` vertices/curve) via
  [plot_dual_arch_survival.py](../bench/kissat/plot_dual_arch_survival.py).

| Architecture (`N = 76,239`, `@ 15.0 s`) | Pipeline | Solved (`%`) | SAT / UNSAT / TO / UNK | `PAR-2` | vs. `C1` (`W-GM / W-AM / W–L`) | vs. `C0-direct` (`W-GM / W-AM / W–L`) | Solver `.text` |
|---|---|---:|---:|---:|---:|---:|---:|
| **AMD EPYC Zen 5 (`x86-64`)** | `C1` (upstream 4.0.4) | `63,239` (`82.95%`) | `55,897 / 7,342 / 12,992 / 0` | `5.388 s` | `1.0000× / 1.0000× / 0–0` | `1.0038× / 0.9874× / 234–132` | `1,008,161 B` *(bin)* |
| | `C0-direct` (`clang -O3`) | `63,137` (`82.81%`) | `55,870 / 7,267 / 12,961 / 141` | `5.424 s` | `0.9962× / 1.0127× / 132–234` | `1.0000× / 1.0000× / 0–0` | `791,869 B` *(bin)* |
| | **`C4` (`LeanQbe` native)** | **`63,159`** (`82.84%`) | `55,892 / 7,267 / 12,933 / 147` | **`5.418 s`** | **`0.9992× / 1.0075× / 147–227`** | **`1.0030× / 0.9940× / 29–7`** | **`292,049 B`** |
| **Arm Neoverse-V2 (`AArch64`)** | `C1` (upstream 4.0.4) | `62,390` (`81.83%`) | `55,327 / 7,063 / 13,841 / 0` | `5.708 s` | `1.0000× / 1.0000× / 0–0` | `1.0350× / 1.1415× / 143–243` | `712,536 B` *(bin)* |
| | `C0-direct` (`clang -O3`) | `62,490` (`81.97%`) | `55,432 / 7,058 / 13,697 / 52` | `5.663 s` | `0.9662× / 0.8761× / 243–143` | `1.0000× / 1.0000× / 0–0` | `560,120 B` *(bin)* |
| | **`C4` (`LeanQbe` native)** | **`62,493`** (`81.97%`) | `55,423 / 7,070 / 13,699 / 47` | **`5.668 s`** | **`0.9761× / 0.8800× / 276–173`** | **`1.0109× / 1.0146× / 48–45`** | **`253,428 B`** |

#### Difficulty-Bucketed Ratios (`W-GM / W-AM`, `20 ms` `W-GM` Floor)

| Bucket (`C1` Time) | Zen 5 `N` (`C1/C0/C4`) | Zen 5 `C4/C1` (`W-GM / W-AM`) | Zen 5 `C4/C0` (`W-GM / W-AM`) | Arm64 `N` (`C1/C0/C4`) | Arm64 `C4/C1` (`W-GM / W-AM`) | Arm64 `C4/C0` (`W-GM / W-AM`) |
|---|---:|---:|---:|---:|---:|---:|
| `<0.05 s` | `53,970` (`53,970/53,970/53,970`) | `1.0014× / 1.0167×` | `1.0028× / 1.0315×` | `52,985` (`52,985/52,985/52,985`) | `0.9883× / 0.9315×` | `1.0058× / 1.0369×` |
| `0.05–0.2 s` | `1,291` (`1,291/1,291/1,291`) | `0.9729× / 0.9738×` | `1.0014× / 1.0007×` | `1,960` (`1,960/1,960/1,960`) | `0.9124× / 0.9108×` | `1.0375× / 1.0365×` |
| `0.2–1 s` | `4,660` (`4,660/4,660/4,660`) | `0.9826× / 1.0765×` | `1.0152× / 1.0204×` | `3,720` (`3,720/3,720/3,720`) | `0.9287× / 0.9428×` | `1.0629× / 1.0707×` |
| `1–5 s` | `1,973` (`1,973/1,889/1,887`) | `1.0118× / 1.0336×` | `0.9909× / 0.9911×` | `2,524` (`2,524/2,465/2,438`) | `0.9184× / 0.9439×` | `1.0377× / 1.0502×` |
| `5–15 s` | `1,345` (`1,345/1,195/1,204`) | **`0.9742× / 0.9824×`** | **`0.9870× / 0.9878×`** | `1,201` (`1,201/1,117/1,114`) | **`0.8218× / 0.8287×`** | **`0.9911× / 0.9913×`** |
| **All `C1`-Solved** | `63,239` (`63,239/63,005/63,012`) | `0.9992× / 1.0075×` | `1.0030× / 0.9946×` | `62,390` (`62,390/62,247/62,217`) | `0.9761× / 0.8800×` | `1.0111× / 1.0207×` |
| `C1`-TO/UNK | `13,000` (`0/132/147`) | n/a | `0.9847× / 0.9861×` | `13,849` (`0/243/276`) | n/a | `0.9803× / 0.9805×` |

#### Corpus Super-Group Breakdown (`N = 76,239`)

| Corpus Group | `N` | Zen 5 `C1 / C0 / C4` Solved | Zen 5 `C4/C1` (`W-GM / W-AM`) | Arm64 `C1 / C0 / C4` Solved | Arm64 `C4/C1` (`W-GM / W-AM`) |
|---|---:|---:|---:|---:|---:|
| `SATLIB` | `50,304` | `50,280 / 50,280 / 50,280` | `1.0024× / 1.0132×` | `50,280 / 50,280 / 50,280` | `0.9881× / 0.9055×` |
| `GBD (SAT Comp 2002–2026 + Untracked)` | `25,080` | `12,134 / 12,032 / 12,054` | `0.9866× / 1.0077×` | `11,297 / 11,390 / 11,392` | `0.9251× / 0.8793×` |
| `SMT/HW/SV` | `855` | `825 / 825 / 825` | `0.9888× / 0.9719×` | `813 / 820 / 821` | `0.9517× / 0.7898×` |

---

## Paired AArch64 Neoverse-V2 `76,239`-CNF `Pack64VM` Sweep & Clang Tail-Dup DevRez A/B (`549d3bf57`, `2026-12-11`)

- **Base Commit & Date:** `549d3bf57f40609dd2364a7ee6f1a4974957a59b` (`549d3bf57`, `2026-12-11`),
  identical `Pack64VM` semantics & `kissat.p64` payload to `21f77d55a` / `2735a082a`
  (`508,066 B`, `sha256=789ba61ebc2b2c3d47eda0f8ca91ada8a4acf5a0bfc5f41a8f3da5f53f76367a`,
  `vm_ir=fi`, `fns=419`, `insns=57,898`, `words_bytes=463,184`, `consts_bytes=728`,
  `std_kernels=357`), with `0` `.lean` edits (`Pack64VM.c
  sha256=b48c2fe2920a9a01dc023fa62d4aa215c187e5c34076783d9892d3c60e8f75eb`, `unmodified_leanc_c=true`,
  `opt_pack64_c_invoked=false`).
- **`Pack64VM` & Worker Binary Verification (`scripts/check_pack64_vm.py` + `objdump` / `llvm-objdump`):**
  - Source & built `.o.export` (`Pack64VMStep + Pack64VM + Pack64SuperChain`): `dispatch=flat_packop`,
    `flat_arms=162`, `wildcards=1`, `runtime_args=6<=6`, `hot_funcs=140`,
    `opcode_jmp*=[stepPacked:1, redArg:1, loop:1]`, `header_mod64=0..46 (47 B)`, `STRADDLE_64B=NO`.
  - **`x86_64` Stock `-O3 -flto=thin` Baseline ELF64:** `1,474,088 B`,
    `sha256=f29f9887ae7c252bd0e0fbb13f98f4832bb76f0421e844c2e73b1e41f8010ba9`,
    `opcode_jmp_tables=1`, `total_jmp*=1`, `ofbyte_calls=0`, `header=0x2c6ed0 (mod64=16..43, 28B)`,
    `STRADDLE_64B=NO`; `runPackedLoop___redArg`: `0x2c6e50..0x2cc6e7` (`5,445` insns, `1` `jmp *`
    at `0x2c6ee5`, `410` uncond `jmp`, `192` `call`).
  - **`x86_64` Tail-Dup Variant (`-mllvm -tail-dup-placement-threshold=12 -mllvm -tail-dup-indirect-size=20` compile & `-Wl,-mllvm,...` ThinLTO):**
    `1,479,880 B`, `sha256=ef454c5ccc108c489440d4807a28df67066ab08e3126f624bf3b8ad1caf5bbbb`,
    `opcode_jmp_tables=1`, `total_jmp*=1`, `ofbyte_calls=0`, `header=0x2c8f00 (mod64=0..27, 28B)`,
    `STRADDLE_64B=NO`; `runPackedLoop___redArg`: `0x2c8e90..0x2ce8b8` (`5,546` insns [`+101`], `1`
    `jmp *` at `0x2c8f15`, `404` uncond `jmp` [`-6`], `192` `call`).
  - **`aarch64` Stock `-O3 -flto=thin` ELF64 (deployed for Lease #2):** `2,591,856 B`,
    `sha256=1c7eb89b37e39d563dc7899fa4318ed13c9016feffc53f76aaa722078798e548`,
    `check_pack64_vm: elf OK` (`ofbyte_calls=0`, `STRADDLE_64B=NO`); `llvm-objdump`
    `runPackedLoop___redArg`: `0x28b5a0..0x2905dc` (`5,136` insns / `20,544 B`, `1` `br x9` at
    `0x28b64c`, `347` uncond `b`, `158` calls). *(Local `aarch64` tail-dup check ELF:
    `2,602,608 B`, `sha256=40f8fa9da6076295de5a26e5ff713bd13020ad0085996ca49d462016beb1e479`,
    `5,251` insns [`+115`] / `21,004 B`, `1` `br x9` at `0x28da4c`, `341` uncond `b` [`-6`].)*
- **Zen 5 Paired `ABBA` Tail-Dup A/B (Lease #1, `tjbp16.prod.google.com`, Decision Gate = Retain Stock `-O3 -flto=thin`):**
  - Host & lease: AMD EPYC Zen 5 `tjbp16.prod.google.com` (`AMD EPYC 9B45 128-Core Processor`,
    CPU family `26`, `512` CPUs across `2` sockets, `160` concurrent workers,
    `memory.limit_in_bytes = 419,430,400,000`, `POST_BENCH_MEM_FAILCNT=0` on all `4` rounds,
    lease `2026-12-10_22:34:25-andreser-2809309039558652051`, cleanly released `matched=0`).
  - Workload: `500` stratified `5–15 s` hard competition CNFs (`480` `C1`-solved + `20` fastest `C1`-TO,
    `@ 150 s`) + `18` `std18` (`518` tasks/round × `4` rounds = `2,072` executions; `0`
    disagreements, `1,213 / 1,213` SAT models ok, `0` OOM retries):
    - `R1 base`: `wall_s = 247.051 s` (`481` hard solved, `sum_wall_s = 36,143.45 s`),
      `R2 taildup`: `wall_s = 249.278 s` (`479` hard solved, `sum_wall_s = 36,573.81 s`),
      `R3 taildup`: `wall_s = 248.390 s` (`479` hard solved, `sum_wall_s = 36,145.51 s`),
      `R4 base`: `wall_s = 247.611 s` (`482` hard solved, `sum_wall_s = 36,267.52 s`).
    - On `5–15 s` (`475` mutual across all `4` rounds, `483` base-solved / `483` taildup-solved):
      tail-dup vs. baseline **`GM_mean = 1.0011×`** (`GM_min = 0.9987×`), **`W-AM_mean = 1.0027×`**
      (`32,568.77 s` vs. `32,656.47 s`), `Med_mean = 0.9996×`. On `std18` (`18/18`): **`GM_mean =
      1.0123×`**, `W-AM_mean = 1.0142×` (`0.614 s` vs. `0.623 s`), `W–L = 5–12`.
  - Conclusion: Unlike pre-flat-dispatch non-LTO `85e13ad97` ([fi_clang_dispatch_sweep.md](reports/fi_clang_dispatch_sweep.md)),
    flat 256-way dispatch + `-flto=thin` + `IC-3`/`SA-3` already lowers `runPackedLoop___redArg`
    with `1` `jmp *` (`STRADDLE_64B=NO`); tail-dup eliminates only `6/410` unconditional jumps while
    adding `+101` instructions (`+401 B`) and fails the `>= 1.5%` speedup gate (`1.0011×` `GM_mean`).
    Stock `-O3 -flto=thin` was retained (retaining the `21f77d55a` / `2735a082a` `5.7658×` Zen 5
    full `76,239`-CNF baseline below without a redundant Zen 5 rerun).
- **Full `76,239`-CNF `AArch64` Neoverse-V2 Mode `B2` Sweep (Lease #2, `yscxt9-n1.prod.google.com`):**
  - Host & lease: Arm `yscxt9-n1.prod.google.com` (`Neoverse-V2` `athena/maple`, `80` physical
    cores in `1` socket @ `3.0 GHz`, `160 MiB L2`, `80 MiB L3`, `78` concurrent workers,
    `memory.limit_in_bytes = 419,430,400,000`, `worker wall_s = 4,234.519 s`, `330,256.7 s` total
    task wall time = `328,472.6 s` solver + `1,700.1 s` xz decode, lease
    `2026-12-10_22:53:28-andreser-6307498103146303220`, cleanly released `matched=0`). Paired against
    the `43629c2d1` Arm64 native `C1`/`C0-direct`/`C4` dataset.
  - **Soundness & Stability (`N = 76,239`):** `0` SAT/UNSAT disagreements (`0` vs. archive, `C1`,
    `C0-direct`, and `C4`), `55,279 / 55,279` (`100.000%`) SAT witness models verified, `0` crashes,
    `0` I/O errors (`io_err=0`), `0` OOM retries (`oom_retries=0`, `POST_BENCH_MEM_FAILCNT=9,744,553`
    cgroup v1 page-cache reclaim hits without OOM kill/retry), `26` `UNKNOWN` (`rc=0`) exits (`18` at
    the `512 MiB` workspace cap on `>= 98 MB` inputs [`1` in `C1`-solved + `17` in `C1`-TO] + `8`
    `16 MiB` `SATLIB` DIMACS parse edge cases; the other `15` `512 MiB` `UNK`s seen on Zen 5 hit
    wall timeout first on `Neoverse-V2`).
  - **Cross-Arch `Pack64VM` Scaling Note (`N = 62,260` mutual solved):** Arm64 Neoverse-V2
    `Pack64VM` matched Zen 5 overall (`W-GM = 0.9958×`, `raw-GM = 1.0075×`) and ran faster per wall
    second on `>= 500 ms` tasks (`8,946` mutual: `run_ms` `GM = 0.9111×`, `AM = 0.9054×`; `9,001`
    mutual `wall_ms`: `GM = 0.9094×`, `W-AM = 0.9053×`), narrowing the `Pack64VM / C1` slowdown gap
    vs. native (`4.9369×` `W-GM` / `5.5638×` `W-AM` on Neoverse-V2 vs. `5.7658×` / `9.5278×` on Zen 5).

| Mode (`N = 76,239`, Arm64 Neoverse-V2) | Solved (`%`) | SAT / UNSAT / TO / UNK | `PAR-2` | vs. `C1` (`W-GM / W-AM / Med / p90`, W–L) | vs. `C0-direct` (`W-GM / W-AM / Med / p90`, W–L) | vs. `C4` (`W-GM / W-AM / Med / p90`, W–L) |
|---|---:|---:|---:|---:|---:|---:|
| **Mode `B2`** (`@150s` `C1`-solved / `@15s` `C1`-TO) | **`62,266`** (`81.67%`, `99.80%` of `C1`) | `55,279 / 6,987 / 13,947 / 26` | **`7.3079 s`** | `4.9369× / 5.5638× / 8.5926× / 9.4404×` (`+1 / -125`, `mut=62,265`) | `5.1079× / 6.2959× / 9.6873× / 10.7806×` (`+33 / -257`, `mut=62,233`) | `5.0526× / 6.2099× / 9.3103× / 10.3707×` (`+61 / -288`, `mut=62,205`) |
| **Mode `A` projection** (`@15.0s` flat) | **`60,482`** (`79.33%`) | `54,288 / 6,194 / 15,731 / 26` | **`6.6792 s`** | `4.9113× / 5.4784× / 8.5998× / 9.4331×` (`+1 / -1,909`, `mut=60,481`) | `5.0723× / 6.3156× / 9.6968× / 10.7877×` (`+2 / -2,010`, `mut=60,480`) | `5.0164× / 6.0602× / 9.3185× / 10.3778×` (`+0 / -2,011`, `mut=60,482`) |

- *(Reference Arm64 `43629c2d1` `@15s` native `PAR-2`: `C1 = 5.7080 s`, `C0-direct = 5.6634 s`, `C4 = 5.6677 s`. On the `N = 62,390` `C1`-solved `@150s` Mode `B1` subset, `Pack64VM` solves `62,265 / 62,390` [`99.80%`] with `PAR-2 = 2.2711 s` vs. `C1 = 0.3158 s`. Raw unfloored `GM` vs. `C1` in Mode `B2`: `6.7742×`; Mode `A` `@15s`: `6.8023×`. Unique `Pack64VM` Mode `B2` & `@15s` win over Arm64 `C1` and `C0-direct`: `2012-2016_2013_scheduling_09519`, `SAT` in `14.125 s`, `model_ok=1`.)*

#### `run_fi_76k_devrez.sh` Difficulty Buckets (`549d3bf57`, `AArch64` Mode `B2` vs. Arm64 `C1`)

| Native `C1` Bucket | Tasks | `C1` Solved | `Pack64VM` Solved (`SAT / UNSAT`) | Mutual | `W-GM` (`20ms`) | `W-AM` | `Median` | `p90` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `<50ms` | `52,985` | `52,985` | `52,985` (`48,747 / 4,238`) | `52,985` | `4.79×` | `7.51×` | `8.63×` | `9.46×` |
| `50-200ms` | `1,960` | `1,960` | `1,960` (`1,116 / 844`) | `1,960` | `6.27×` | `7.17×` | `7.08×` | `10.78×` |
| `0.2-0.5s` | `1,259` | `1,259` | `1,259` (`867 / 392`) | `1,259` | `7.44×` | `7.84×` | `7.37×` | `10.64×` |
| `0.5-1.5s` | `3,530` | `3,530` | `3,530` (`3,064 / 466`) | `3,530` | `5.92×` | `6.29×` | `6.75×` | `7.82×` |
| `1.5-5s` | `1,455` | `1,455` | `1,402` (`844 / 558`) | `1,402` | `5.22×` | `5.85×` | `5.90×` | `8.70×` |
| `5-15s` | `1,201` | `1,201` | `1,129` (`640 / 489`) | `1,129` | `4.55×` | `4.94×` | `5.36×` | `7.11×` |
| `unpaired/C1-TO` | `13,849` | `0` | `1` (`1 / 0`) | `0` | `—` | `—` | `—` | `—` |
| **ALL `C1`-Solved** | `62,390` | `62,390` | `62,265` (`55,278 / 6,987`) | `62,265` | **`4.94×`** | **`5.56×`** | **`8.59×`** | **`9.44×`** |

#### Corpus Super-Group Breakdown (`549d3bf57`, `AArch64` Mode `B2` & `@15s`, `N = 76,239`)

| Corpus Group | `N` | `Pack64VM` Mode `B2` (`SAT / UNSAT / TO / UNK`) | `@15s` Mode `A` | vs. `C1` (`W-GM / W-AM / Med`) | vs. `C0-direct` (`W-GM / W-AM`) | vs. `C4` (`W-GM / W-AM`) |
|---|---:|---:|---:|---:|---:|---:|
| `SATLIB` | `50,304` | `50,280` (`47,485 / 2,795 / 16 / 8`) | `50,198` | `4.840× / 6.793× / 8.627×` | `4.922× / 7.729×` | `4.898× / 7.502×` |
| `GBD (SAT Comp 2002–2026 + Untracked)` | `25,080` | `11,173` (`7,429 / 3,744 / 13,889 / 18`) | `9,505` | `5.739× / 5.457× / 6.871×` | `6.408× / 6.160×` | `6.174× / 6.080×` |
| `SMT/HW/SV` | `855` | `813` (`365 / 448 / 42 / 0`) | `779` | `2.132× / 5.595× / 3.980×` | `2.254× / 6.914×` | `2.241× / 7.084×` |

> *Automated tooling disclosure (`CONTRIBUTING.md`):* Section prose, tables, and DevRez analysis compiled by Jetski from the Zen 5 `ABBA` tail-duplication DevRez A/B run (`tjbp16`), the `AArch64` `run_fi_76k_devrez.sh` Mode `B2` DevRez run (`yscxt9-n1`), `check_pack64_vm.py` / disassembly checks, and paired `results_arm64.jsonl.xz` native baselines.

---

## Full-Archive Pure-Lean `Pack64VM` Kissat Benchmark (`21f77d55a`, `2026-12-11`, Post-`IC-3` & Post-`SA-3`)

- **Base Commit & Date:** `21f77d55afbb7ae461d8c0b44c5c8141b7821fef` (`21f77d55a`, `2026-12-11`),
  post-`IC-3` (`4c51c6062`, `callTable` opcode `131` -> `.doCallTable`), post-`SA-3` (`92ebfad0f`,
  `stackAddr` opcode `132` / `packArm132` + `CallBank.sp`), and post-`c68737518`
  (`Mem*Kernel` inline & standalone `List.reverse` C99 shim fixes).
- **`Pack64VM` Invariants (`scripts/check_pack64_vm.py`):**
  - Source: `dispatch=flat_packop`, `flat_arms=162` (including opcodes `131` and `132`),
    `wildcards=1`, `runtime_args=6<=6`.
  - Compiled objects (`Pack64VMStep.c.o.export + Pack64VM.c.o.export + Pack64SuperChain.c.o.export`,
    `source=local`): `hot_funcs=140`, `opcode_jmp*=[stepPacked:1, redArg:1, loop:1]`,
    `rodata={'stepPacked': '0x2b8', 'stepPacked___redArg': '0x2b8', 'runPackedLoop___redArg': '0x400'}`,
    `header_mod64=0..46 (47 B)`, `STRADDLE_64B=NO`.
  - Static worker ELF64 (`kissat_fi_archive_worker_x86_64`, `1,473,816 B`,
    `sha256=005704ce258a3d98ea21e445d1f291214d0e11d6afdc6a36471839376401cd56`, `0 PT_INTERP`,
    `0 PT_DYNAMIC`, `unmodified_leanc_c=true`, `opt_pack64_c_invoked=false`,
    `Pack64VM.c sha256=ca1146e3f1788695e6223e7526ed26d56a90e67cff6a18382782539a1325216a`,
    `liblzma=built_source`): `opcode_jmp_tables=1`, `total_jmp*=1`, `ofbyte_calls=0`,
    `header=0x2c6ed0 (mod64=16..43, 28 B)`, `STRADDLE_64B=NO`.
  - Emitted `kissat.p64` (`508,066 B`, `sha256=789ba61ebc2b2c3d47eda0f8ca91ada8a4acf5a0bfc5f41a8f3da5f53f76367a`):
    `vm_ir=fi`, `fns=419`, `insns=57,898`, `words_bytes=463,184`, `consts_bytes=728`,
    `std_kernels=357`, `inputs_sha256=97e1e7cf0a9414a70eb02515db6c37b93bc3bcd3b3b1f7779b1bb7057d70dd3a`.
- **Protocol & Hardware:**
  - Canonical runner [`bench/kissat/run_fi_76k_devrez.sh`](../bench/kissat/run_fi_76k_devrez.sh)
    in Mode `B2` (`@ 150.0 s` on the `63,239` `C1`-solved CNFs and `@ 15.0 s` on the `13,000` `C1`
    timeouts/unknowns; `--max-work-mb 512`, LPT-ordered `76,239`-CNF archive streamed in-memory via
    static `liblzma`). Paired against the Zen 5 `43629c2d1` native `C1`/`C0-direct`/`C4` dataset.
  - Host: AMD EPYC Zen 5 (`tjbp32.prod.google.com`, `AMD EPYC 9B45 128-Core Processor`, CPU
    family `26`, `512` CPUs across `2` sockets, `160` concurrent workers, cgroup
    `memory.limit_in_bytes = 419,430,400,000`, `POST_BENCH_MEM_FAILCNT=0`, `worker wall_s=2,594.137 s`,
    `409,508.9 s` total task wall time = `407,615.1 s` solver + `1,805.5 s` xz decode).
  - Scope: Zen 5 (`x86_64`) only; AArch64 Mode `B2` was not run (`64` workers would exceed the `2 h`
    DevRez lease window). `LeanQbe.T.Native.InterpVM` (`interpFlatCallBA`, the legacy fuel-bounded AST
    interpreter) was not run over the `76,239`-CNF archive; its recorded speedup comparison against
    `Pack64VM` is `61×`–`82×` on `LratBytes` (`e9ec84936`,
    [LeanQbe/T/Examples/GrindCheckers/README.md](../LeanQbe/T/Examples/GrindCheckers/README.md#L167)).
- **Soundness & Stability (`N = 76,239`):**
  - `0` SAT/UNSAT disagreements (`disagreements=0` against archive expectations, `C1`, `C0-direct`,
    and `C4`).
  - `55,758 / 55,758` (`100.000%`) SAT witness models verified (`0` model verification failures).
  - `0` crashes, `0` I/O errors (`io_err=0`), `0` OOM retries (`oom_retries=0`), `0` cgroup OOM
    events (`POST_BENCH_MEM_FAILCNT=0`), clean lease release (`matched=0`).
  - `41` `UNKNOWN` (`rc=0`) exits: `33` at the bounded `512 MiB` workspace cap (`15` in `C1`-solved,
    `18` in `C1`-TO) plus `8` `16 MiB` `SATLIB` DIMACS parse edge cases.

| Mode (`N = 76,239`, Zen 5 `x86_64`) | Solved (`%`) | SAT / UNSAT / TO / UNK | `PAR-2` | vs. `C1` (`W-GM / W-AM / Med / p90`, W–L) | vs. `C0-direct` (`W-GM / W-AM / Med / p90`, W–L) | vs. `C4` (`W-GM / W-AM / Med / p90`, W–L) |
|---|---:|---:|---:|---:|---:|---:|
| **Mode `B2`** (`@150s` `C1`-solved / `@15s` `C1`-TO) | **`62,988`** (`82.62%`, `99.60%` of `C1`) | `55,758 / 7,230 / 13,210 / 41` | **`8.4386 s`** | `5.7658× / 9.5278× / 8.9182× / 11.2027×` (`+1 / -252`, `mut=62,987`) | `5.7853× / 9.3999× / 9.0208× / 11.6240×` (`+45 / -194`, `mut=62,943`) | `5.7678× / 9.4247× / 8.8412× / 11.5235×` (`+40 / -211`, `mut=62,948`) |
| **Mode `A` projection** (`@15.0s` flat) | **`60,332`** (`79.14%`) | `54,215 / 6,117 / 15,866 / 41` | **`6.7315 s`** | `5.6242× / 9.5959× / 8.9053× / 10.8569×` (`+1 / -2,908`, `mut=60,331`) | `5.6572× / 9.9316× / 9.0100× / 11.2218×` (`+1 / -2,806`, `mut=60,331`) | `5.6373× / 9.8178× / 8.8260× / 11.0735×` (`+1 / -2,828`, `mut=60,331`) |
| *(Pre-`IC-3`/`SA-3` `Pack64VM`, `d78a3c3b0`, Mode `B2`)* | `62,954` (`99.55%` of `C1`; `@15s`: `60,262`) | `55,732 / 7,222 / 13,249 / 36` | `8.6309 s` (`@15s`: `6.7667 s`) | `5.9851× / 9.9873× / 9.0666× / 14.1236×` (`mut=62,953`) | — | — |

- *(Reference Zen 5 `43629c2d1` `@15s` native `PAR-2`: `C1 = 5.3883 s`, `C0-direct = 5.4237 s`, `C4 = 5.4177 s`. On the `N = 63,239` `C1`-solved `@150s` Mode `B1` subset, `Pack64VM` solves `62,987 / 63,239` with `PAR-2 = 4.0066 s` vs. `C1 = 0.3288 s`. Raw unfloored `GM` vs. `C1` in Mode `B2`: `7.9553×`; Mode `A` `@15s`: `7.8708×`. Unique `Pack64VM` Mode `B2` win over `@15s` `C1`/`C0-direct`/`C4`: `2017-2021_2020_influence-maximization_14069`, `SAT` in `10.220 s`, `model_ok=1`.)*

#### `run_fi_76k_devrez.sh` Difficulty Buckets (`21f77d55a`, Mode `B2` vs. Zen 5 `C1`)

| Native `C1` Bucket | Tasks | `C1` Solved | `Pack64VM` Solved | Mutual | `W-GM` (`20ms`) | `W-AM` | `Median` | `p90` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `<50ms` | `53,970` | `53,970` | `53,970` (`49,275 / 4,695`) | `53,970` | `5.24×` | `9.09×` | `8.85×` | `9.99×` |
| `50-200ms` | `1,291` | `1,291` | `1,291` (`747 / 544`) | `1,291` | `12.62×` | `13.25×` | `11.24×` | `18.54×` |
| `0.2-0.5s` | `3,111` | `3,111` | `3,111` (`2,716 / 395`) | `3,111` | `9.93×` | `10.03×` | `9.77×` | `14.20×` |
| `0.5-1.5s` | `2,117` | `2,117` | `2,113` (`1,590 / 523`) | `2,113` | `10.33×` | `11.48×` | `9.74×` | `14.66×` |
| `1.5-5s` | `1,405` | `1,405` | `1,324` (`673 / 651`) | `1,324` | `10.01×` | `10.52×` | `9.71×` | `14.20×` |
| `5-15s` | `1,345` | `1,345` | `1,178` (`756 / 422`) | `1,178` | `8.58×` | `8.78×` | `8.97×` | `11.38×` |
| `unpaired/C1-TO` | `13,000` | `0` | `1` (`1 / 0`) | `0` | `—` | `—` | `—` | `—` |
| **ALL `C1`-Solved** | `63,239` | `63,239` | `62,987` (`55,757 / 7,230`) | `62,987` | **`5.77×`** | **`9.53×`** | **`8.92×`** | **`11.20×`** |

#### Corpus Super-Group Breakdown (`21f77d55a`, Mode `B2` & `@15s`, `N = 76,239`)

| Corpus Group | `N` | `Pack64VM` Mode `B2` (`SAT / UNSAT / TO / UNK`) | `@15s` Mode `A` | vs. `C1` (`W-GM / W-AM / Med`) | vs. `C0-direct` (`W-GM / W-AM`) | vs. `C4` (`W-GM / W-AM`) |
|---|---:|---:|---:|---:|---:|---:|
| `SATLIB` | `50,304` | `50,280` (`47,485 / 2,795 / 16 / 8`) | `50,184` | `5.205× / 8.995× / 8.809×` | `5.204× / 9.064×` | `5.193× / 8.877×` |
| `GBD (SAT Comp 2002–2026 + Untracked)` | `25,080` | `11,884` (`7,907 / 3,977 / 13,163 / 33`) | `9,374` | `9.368× / 9.550× / 10.434×` | `9.558× / 9.405×` | `9.489× / 9.443×` |
| `SMT/HW/SV` | `855` | `824` (`366 / 458 / 31 / 0`) | `774` | `2.702× / 10.433× / 6.491×` | `2.730× / 10.535×` | `2.732× / 10.714×` |

> *Automated tooling disclosure (`CONTRIBUTING.md`):* Section prose and tables compiled by Jetski from the `run_fi_76k_devrez.sh` Mode `B2` DevRez run on `21f77d55a`, `check_pack64_vm.py` checks, and paired `results_x64.jsonl.xz` native baselines.

---

## Dual-Arch Certified, 8+1-Suite C0, & Sundance Benchmark (`05e693bb3`, `2026-12-09`)

- **Base Commit & Date:** `05e693bb3` + full dual-arch certificate refresh (`2026-12-09`; `segs=41`,
  `fns=418`, `heavy=171`, `cross_shards=78`, `fidelity_obj=20`, `detreloc=OK`); full tables and
  per-bucket breakdowns in [reports/devrez6_dual_arch.md](reports/devrez6_dual_arch.md)
- **Architectures Tested:**
  - **AMD EPYC Zen 5** (`x86_64`, `AMD EPYC 9B45`, `128` cores/socket, `clang 23.1.3 -O3`)
  - **Arm Neoverse-V2** (`aarch64`, `Neoverse-V2`, `80` cores/socket, `aarch64-clang -O3`, `0`
    Arm64 `FallNOP` bytes across all `9` suites)
- **Certified `.text` Containment & Verification (`FEmitData` + `AsmV2`, `418` fns, `relocs = []`):**
  - `x86-64` `loopAlign=true` (`fid_x64_obj_sound_aligned`): `305,169 B` (`-4.7%` vs. `644fdcc59`),
    `sha256=81ef8211d0185aacc00f24ddbeafab966de0917faaac1c83c3f2efe70a39189b`
  - `x86-64` `loopAlign=false` (`fid_x64_obj_sound`): `293,903 B` (`-4.7%` vs. `644fdcc59`),
    `sha256=57f1a33d96254e54908ea1ef79e66511aba5f8a5e23378fef6c1817c37306231`
  - `AArch64` `loopAlign=true` (`fid_arm64_obj_sound_aligned`): `267,044 B` (`-8.1%` vs. `644fdcc59`),
    `sha256=f45e4fff38902536c32a30bd9a2f763e6852682710621403bc6bdff4b3422930`
  - `AArch64` `loopAlign=false` (`fid_arm64_obj_sound`): `264,356 B` (`-4.8%` vs. `644fdcc59`),
    `sha256=b5949e3216b0703734f486acc9549d5319ebfe2d6b2a1dc427c82732878f2590`
- **Correctness & Parity:** `0` cross-solver or cross-ISA disagreements across all `1,120` Suite A
  Reconciled CNFs (`512 MiB` adaptive workspace) and `107` landing CNFs (`3×` reps), `100%` 48-key
  telemetry parity (`102/102` on both ISAs), `31/31` (`620/620` runs per ISA) 8-suite + 9th
  `SundanceCheck` C0 parity, and `162/320` identical Sundance `dev` solves (`56/56` verified UNSAT
  CPCP certificates, `0` contradictions).
- **Historical Survival SVG (superseded by `43629c2d1` above):** Generated a `30,106 B < 40 KB`
  SVG (`8` curves, `319–321` vertices/curve) for Suite A Reconciled (`N = 1,120 @ 30.0 s`) via
  [plot_dual_arch_survival.py](../bench/kissat/plot_dual_arch_survival.py) (superseded by the
  live `24,303 B` `43629c2d1` full-archive `76,239`-CNF SVG in
  [kissat_dual_arch_survival.svg](../img/kissat_dual_arch_survival.svg)).

| Suite (`8+1-Suite C0`, `5×` ABBA) | Workloads | x86-64 Ratio (Med) | x86-64 `.text` Ratio | AArch64 Ratio (Med) | AArch64 `.text` Ratio |
|---|---:|---:|---:|---:|---:|
| **Collatz** | 1 | `0.894×` | `0.958×` | `1.033×` | `1.098×` |
| **LRAT** | 1 | `1.047×` | `1.055×` | `1.018×` | `0.897×` |
| **UnionFind** | 2 | `1.019×` | `0.495×` | `0.912×` | `0.594×` |
| **BigNum** | 4 | `0.705×` | `0.564×` | `0.821×` | `0.706×` |
| **Arisca** | 1 | `1.015×` | `0.977×` | `1.044×` | `0.914×` |
| **Bitblast** | 1 | `0.999×` | `0.760×` | `1.042×` | `0.902×` |
| **Cec** | 1 | `1.004×` | `0.854×` | `1.055×` | `0.979×` |
| **Kissat** | 18 | `1.006×` | `1.026×` | `1.046×` | `1.116×` |
| **8-Suite Geomean** | **29** | **`0.955×`** | **`0.809×`** | **`0.993×`** | **`0.884×`** |
| **SundanceCheck** *(9th)* | 2 | `0.870×` | `0.924×` | `0.886×` | `0.974×` |
| **9-Suite Geomean** | **31** | **`0.945×`** | **`0.821×`** | **`0.981×`** | **`0.893×`** |

- **Sundance `dev` 4-Stage Self-Certifying Proof Overhead (`320` SMT2 + `4` CPC1, `56` certified UNSAT):**
  - **AMD EPYC Zen 5:** `sun_chk_qbe` median check time `0.021 ms` (`32.69 MB/s`, `9.8%` median
    share, `1.369×` geomean `total_certified / solve_only`, total `14.582 ms` vs. `9.508 ms`
    solve-only).
  - **Arm Neoverse-V2:** `sun_chk_qbe` median check time `0.018 ms` (`31.52 MB/s`, `8.5%` median
    share, `1.394×` geomean `total_certified / solve_only`, total `16.315 ms` vs. `10.582 ms`
    solve-only).

---

## Dual-Arch DevRez #5 Post-Wave-7 Benchmark (`644fdcc59`, `2026-12-08`)

- **Base Commit & Date:** `644fdcc59` + refreshed dual-arch certs (`2026-12-08`, post-Wave-6 &
  Wave-7 native codegen merges)
- **Architectures Tested:**
  - **AMD EPYC Zen 5** (`x86_64`, `AMD EPYC 9B45`, `128` cores/socket, `clang 23.1.3 -O3`)
  - **Arm Neoverse-V2** (`aarch64`, `Neoverse-V2`, `80` cores/socket, `aarch64-clang -O3`)
- **Certified `.text` Containment & Verification (`FEmitData` + `AsmV2`, `418` fns, `relocs = []`):**
  - `x86-64` `loopAlign=true` (`fid_x64_obj_sound_aligned`): `320,065 B`,
    `sha256=fb5332c52a904aaf988a6b101d121442f469650f9858a3612fe2272647de26b7`
  - `x86-64` `loopAlign=false` (`fid_x64_obj_sound`): `308,540 B`,
    `sha256=9d869b20284b3307c0ac12f35cabde156174bf95bbc28d0e6ab0ef40cfc3cbd8`
  - `AArch64` `loopAlign=true` (`fid_arm64_obj_sound_aligned`): `290,628 B`,
    `sha256=ef1313eea39f0c34e006f01d0371544d8a7922a8e7475ee8bc53b779a33ed55f`
  - `AArch64` `loopAlign=false` (`fid_arm64_obj_sound`): `277,592 B`,
    `sha256=dcc9baeab49585f3cb4d6b1fb6c98b4b8b6b96705e5b2783ddc0e5d23c3d004e`
- **Correctness & Parity:** `0` cross-solver or cross-ISA disagreements across all `1,120` Suite A
  Reconciled CNFs and `107` landing CNFs, `100%` 36-key telemetry parity (`102/102` on both ISAs),
  and `29/29` (`580/580` runs) 8-suite C0 parity on both ISAs.
- **Historical Survival Dataset & SVG (superseded by `05e693bb3` and `43629c2d1` above):** Exported compact
  `.csv.xz` (`31,132 B`, `1,120` rows, `sha256=4d5ea8eae073`) and generated a `30,130 B` SVG
  (`8` curves, `318–321` vertices/curve) via
  [plot_dual_arch_survival.py](../bench/kissat/plot_dual_arch_survival.py) (superseded by the
  live `24,303 B` `43629c2d1` full-archive SVG in
  [kissat_dual_arch_survival.svg](../img/kissat_dual_arch_survival.svg)).

| Suite (`8-Suite C0`, `5×` ABBA) | Workloads | x86-64 Ratio (Med) | x86-64 `.text` Ratio | AArch64 Ratio (Med) | AArch64 `.text` Ratio |
|---|---:|---:|---:|---:|---:|
| **Collatz** | 1 | `0.917×` | `0.958×` | `1.032×` | `1.098×` |
| **LRAT** | 1 | `1.022×` | `1.061×` | `1.003×` | `0.909×` |
| **UnionFind** | 2 | `1.021×` | `0.495×` | `0.917×` | `0.606×` |
| **BigNum** | 4 | `0.732×` | `0.618×` | `0.839×` | `0.795×` |
| **Arisca** | 1 | `1.024×` | `0.993×` | `1.142×` | `0.944×` |
| **Bitblast** | 1 | `1.010×` | `0.849×` | `1.045×` | `1.018×` |
| **Cec** | 1 | `0.990×` | `0.867×` | `1.061×` | `0.994×` |
| **Kissat** | 18 | `1.006×` | `1.081×` | `1.037×` | `1.179×` |
| **8-Suite Geomean** | **29** | **`0.960×`** | **`0.839×`** | **`1.006×`** | **`0.926×`** |

---

## Kissat 4.0.4 B7 Dual-Arch DevRez Benchmark (`obj-certified` vs. `.s` & `C1`, `N = 1,207 @ 30.0 s`)

- **Base Commit & Date:** `4f358198b0e6794fc3174a94d147a17e4bd3d731` (`2026-12-04`)
- **Architectures Tested:**
  - **AMD EPYC Zen 5** (`x86_64`, `AMD EPYC 9B45`, `jobs=64`)
  - **Arm Neoverse-V2** (`aarch64`, `Neoverse-V2`, `jobs=48`)
- **Suite & Methodology:** Suite A (`N = 1,207 @ 30.0 s`: Stage 1 `140 × 3` medians + Stage 3
  `1,067 × 1`) plus Gate-0 Stage-1 PMU profiling (`133` common CNFs, `3×`). Pairwise geomeans
  (`W-GM`, `I-GM`, `cfl_GM`) use the common solved intersection with a `20.0 ms` floor.
- **Correctness, Instruction & `.text` Containment Verification:**
  - `0` cross-solver or cross-ISA disagreements, `0` model/soundness errors, `0` unflagged OOMs,
    `0` unexpected `status=0` exits.
  - `100%` 36-key algorithmic parity (`0` diffs) across `C0-direct`, `LeanQbe.T .s`, and
    `LeanQbe.T obj-certified` (`1,149/1,149` on AMD EPYC Zen 5, `1,146/1,146` on Arm Neoverse-V2,
    plus `39/39` on the 40-canary suite).
  - `objdump -d` confirms `0` non-NOP instruction differences between `.s` and `obj-certified` on
    both ISAs (`92,541` non-NOP instructions on x86-64; `82,976` on AArch64), and both ELF64 static
    binaries embed the exact certified `.text` array verbatim matching `fid_{x64,arm64}_emit_eq`
    and conditional `fid_{x64,arm64}_obj_sound` (`loopAlign = false`, `relocs = []`).

| Target Hardware | Solver | Solved / N (%) | PAR-2 (s) | vs. `C1` `W-GM` | `obj / asm` `W-GM` | Solver `.text` |
|---|---|---:|---:|---:|---:|---:|
| **AMD EPYC Zen 5** (`x86_64`) | `C1` (upstream 4.0.4 `clang -O3`) | `1,161 / 1,207` (`96.19%`) | `3.899` | `1.0000×` | `—` | `1,006,845 B` *(bin)* |
| **AMD EPYC Zen 5** (`x86_64`) | `C0-direct` (`clang -O3`) | `1,149 / 1,207` (`95.19%`) | `4.561` | `1.0279×` | `—` | `327,272 B` |
| **AMD EPYC Zen 5** (`x86_64`) | `LeanQbe.T .s` (`--emit asm`, `loopAlign=true`) | `1,149 / 1,207` (`95.19%`) | `4.608` | `1.0706×` | `1.0000×` | `377,745 B` |
| **AMD EPYC Zen 5** (`x86_64`) | `LeanQbe.T obj-certified` (`--emit obj-certified`, `loopAlign=false`) | `1,149 / 1,207` (`95.19%`) | `4.638` | `1.0805×` | `1.0092×` (`+0.92%`) | `370,368 B` |
| **Arm Neoverse-V2** (`aarch64`) | `C1` (upstream 4.0.4 `clang -O3`) | `1,154 / 1,207` (`95.61%`) | `4.466` | `1.0000×` | `—` | `769,128 B` *(bin)* |
| **Arm Neoverse-V2** (`aarch64`) | `C0-direct` (`clang -O3`) | `1,148 / 1,207` (`95.11%`) | `4.802` | `0.9364×` | `—` | `325,984 B` |
| **Arm Neoverse-V2** (`aarch64`) | `LeanQbe.T .s` (`--emit asm`, `loopAlign=true`) | `1,147 / 1,207` (`95.03%`) | `4.956` | `1.0223×` | `1.0000×` | `342,808 B` |
| **Arm Neoverse-V2** (`aarch64`) | `LeanQbe.T obj-certified` (`--emit obj-certified`, `loopAlign=false`) | `1,146 / 1,207` (`94.95%`) | `4.975` | `1.0190×` | `0.9980×` (`-0.20%`) | `332,096 B` |

- **B7 Gate Verdict (`<= 1.00%` `W-GM` loss vs. `.s`):** **PASS** on both architectures (`+0.92%`
  on AMD EPYC Zen 5; `-0.20%` faster on Arm Neoverse-V2, with `-7,377 B` x86-64 and `-10,712 B`
  AArch64 `.text` reduction).

---

## Kissat 4.0.4 Dual-Architecture Benchmark (`76,239`-CNF Archive, `@ 15 s`)

Verbatim run provenance from the `e618f7d0` archive:

To compare `LeanQbe.T`'s verified optimizing backend against Clang 21 (`-O3`), we benchmarked four
statically linked Kissat 4.0.4 pipelines on `76,239` CNFs (`15 s` timeout, commit `e618f7d0`, zero
within- or cross-ISA disagreements, zero search-conflict differences across the three C0-derived
builds). Standalone CLI benchmark binaries were built with `--allow-uncertified` via `.s` emission
and do not yet carry a standalone emission-equality proof tying them to `fullCert`.

Note on `e618f7d0` figures: Zen 5 Extracted C0 vs. Upstream C is `0.9968× W-GM` in the archived
`survival.csv.xz` (`0.9967× W-GM` in the run summary); the SVG legend prints `62973/76239` for Arm
Extracted C0 (matching `survival.csv.xz`) vs. `62,974` above.

- Harnesses & figure:
  - [run_4way_stage1.py](../bench/kissat/run_4way_stage1.py)
  - [plot_dual_arch_survival.py](../bench/kissat/plot_dual_arch_survival.py)
  - [kissat_dual_arch_survival_76239.svg](../img/kissat_dual_arch_survival_76239.svg)

---

## Experimental `bv_decide_qbe` Tactic

Verbatim measurement provenance from
[BvDecideQbePlugin.lean](../bv_decide_qbe/BvDecideQbePlugin.lean):

- Passes **`59/59`** applicable upstream Lean 4 `bv_decide` tests
  ([run_upstream_suite.py](../bv_decide_qbe/scripts/run_upstream_suite.py); measured at `ae853589`
  with default `arisca := false`) in both `upstream` (`0.881× W-GM / 0.914× W-AM`) and `enhanced`
  (`0.894× W-GM / 0.882× W-AM`, lower is faster) presets vs. upstream `bv_decide`, using pure-Lean
  ELF64 `.o` + `.a` emission (no host `cc`/`as`/`ar`) and optionally dispatching algebraic miters
  (`bv_decide_qbe.arisca`, landed in `20d6703f`) to bundled **`libarisca_qbe.so`** (`baCert` host +
  `T/Wasm`-lowered `arisca_wasm_solve_aig` guest, now routed via `runExec` in
  [AriscaRunExec.lean](../bv_decide_qbe/BvDecideQbe/AriscaRunExec.lean), audited live via
  [so_layout_audit.sh](../bv_decide_qbe/scripts/so_layout_audit.sh) `--arisca` and
  [AriscaTest.lean](../bv_decide_qbe/BvDecideQbeTest/AriscaTest.lean)).

---

## Combinational Equivalence Checking (`CEC v2`) & Yosys Fuzzing

Verbatim parametric adder scaling and Yosys/ABC fuzzing telemetry:

- *Parametric adder scaling (`bv_decide_qbe.cec`, `8..4096` bits):* Across `13` verified
  `BitVec w` hardware adder families (`<= std3`), the compiled CEC checker (`libcec_qbe.so`)
  solved `9/9` adder pairs cleanly through `w = 512` (`0 ms–11.90 s`), `6/9` at `w = 1024`,
  and `3` pairs (`RCA==BK` `8.95 s`, `CLA==CSel` `9.74 s`, `BKSkip==CLA` `10.34 s`) up to
  `w = 4096` (`8,192` PIs, up to `89,022` AIG gates), and caught `15/15` mutated carry and
  rare-Trojan bugs up to `w = 2048` (`0 ms–3.88 s`, `0–2 ms` checker verification; used as a
  non-minting pre-filter that delegates `UNSAT` theorem certification to `Kissat`/`ARiSCA`).
- *Yosys / ABC logic-optimizer fuzzing:* Differential CEC fuzzing caught `2` real soundness
  bugs in Yosys `0.65` (`opt_muxtree` and `wreduce; arith_tree`), both confirmed fixed upstream
  on Yosys `0.71+` (`3ee14134a`), followed by `5,956` Wave-2 evaluations (`120/120` bug
  calibration, `230` local smoke, `46` hybrid ARiSCA runs, and `5,500` de-aliased circuits on
  compute nodes yielding `4,836` `EQUIV` checks) with `0` upstream soundness bugs,
  `0/1,603` `yosys-abc cec` disagreements, and `0/712` LeanQbe C vs. x86-64 QBE mismatches.

---

## Verified NumOpt (`BWEN` / `Elitist` / `Group-SGL` / `L0` / `L0Card` Best-`M` Path) Benchmark Provenance

Co-located sources, proofs, tests, and reproducible benchmark scripts live under
[LeanQbe/T/Examples/NumOpt/](../LeanQbe/T/Examples/NumOpt/README.md), with one-command
reproduction via [reproduce_all.sh](../LeanQbe/T/Examples/NumOpt/bench/reproduce_all.sh) (`--quick`
and `--full`, caching datasets into gitignored `bench/.cache/`) and full spectral dataset metadata
in [SPECTRAL_CATALOG.md](../LeanQbe/T/Examples/NumOpt/bench/SPECTRAL_CATALOG.md).

- **Verified Convex Suite (`BWEN` / `Elitist L_{1,2}` / `Group-SGL`, `65` datasets + `14` synthetic
  multi-tier cases):**
  - Dual-compiled C0++/C++17 Stage-1 (`bwen_solver.h` Celer working sets + Anderson acceleration +
    lazy Gram + `c0_f64_fma`) paired with closed host-free x86-64 verified Stage-2 checkers and
    safeguarded monotone solver (`bwenCheckerImg`, `39` fns; `bwenVerifiedSolverImg`, `55` fns;
    `bwenCscCheckerImg`, `33` fns) certifying Fenchel duality gaps (`gap_hi <= tol`) on dense
    `BWN1` and sparse CSC `BWN2` instances, with `100%` Stage-2 rollback recovery on adversarial
    `NaN` / `±1e200` / box-violating warm-starts (`warm_start = 1u` & `2u`).
- **Exact `ℓ₀`-Cardinality, Path & Best-`M` Rashomon Spectral Benchmark (`288` tasks, `1,080` rows,
  `10.0 s` timeout, `tol_rel = 1e-4`):**
  - **`core_16bands`:** `Ext 1` (`M = 1`): **`63/64 (98.4%)` OPT**, median **`1.128 ms`** (`11.3×`
    vs `El0ps_card` `12.748 ms`, `29.5×` vs `L0BnB` `33.233 ms`); `Ext 2` (`q = 1..10` path):
    **`625/640 (97.7%)` OPT**, median **`6.390 ms`** (`+30.0 pts` OPT and `27.5×–39.3×` faster than
    `El0ps_card` `433/640` / `L0BnB` `423/640`); `Ext 3` (`M = 10` / `M = 20` Rashomon):
    **`63/64 (98.4%)`** / **`16/16 (100.0%)` OPT**, median **`4.800 ms`** / **`8.348 ms`**
    (`25.8×` median / `70.5×` P90 faster than `SeqNoGood_BnB`, raising mean F1 from `0.9052`
    top-1 to **`0.9417`** pool-best).
  - **`merged_core`:** `Ext 1`: **`9/9 (100.0%)` OPT** (`28.227 ms` vs `El0ps_card` `6/9` at
    `1,719.95 ms`, `60.9×`); `Ext 2`: **`82/90 (91.1%)` OPT** (vs `37/90` `El0ps_card` / `30/90`
    `L0BnB`); `Ext 3` (`M = 10` / `20`): **`9/9`** / **`3/3 (100.0%)` OPT** (`167.3 ms` / `72.9 ms`
    vs `SeqNoGood_BnB` `3/9` at `10,001 ms`).
  - **`scaled_wide` (`p = 734..6,095`):** certified **`4/15`** (`Ext 1`), **`26/150`** (`Ext 2`),
    **`4/15`** (`Ext 3, M = 10`), and **`2/5`** (`Ext 3, M = 20`) OPT (`0/15` for
    `El0ps_card` / `L0BnB` / `SeqNoGood_BnB` on `Ext 1` & `Ext 3`).
- **Realistic Multi-Noise EM Spectral Suite (`270` instances: `9` bands `p = 25..6,095`, `k* ∈
  {2, 3, 5, 8, 10}`, `6` SNRs `10–40 dB`, `3` physical noise mechanisms `poisson_shot` /
  `thermal_drift` / `calib_mismatch`, `5.0 s` budget):**
  - `bwen_l0_card_M1` (`M = 1`) leads both `OPT%` and median runtime at every SNR (`64.4%` at
    `10 dB` [`327.7 ms`] through `77.8%` at `40 dB` [`45.0 ms`], **`6.2×–74.6×`** faster than
    `El0ps_card` / `SeqNoGood_BnB`).
  - Cluster-Max `bwen_l0_card_pool_comp` (`M <= 20`) leads compound-acceptable recall (`Acc@20`) at
    every SNR (`0.667` at `10 dB`, `0.800` at `15 dB`, `0.867` at `20 dB`, `0.911` at `25 dB`,
    `0.978` at `30 dB`, `0.956` at `40 dB`), including `+30.0 pts` on `ECOSTRESS` (`0.700` vs
    `0.400`) and `+23.3 pts` on `FPbase` (`0.600` vs `0.367`).
- **Live LeanQbe W^X JIT vs `g++ -O3 -march=native` (`bwenStage1L0CardImg`, `196 KB` VEX/AVX2/FMA
  code, `0` legacy non-VEX SSE float insns, `65` `vfmadd231pd`, `46` `vfmadd231sd`):**
  - Pre-allocated pure solver A/B (`22` OPT runs across `11` EM bands, `M = 1` & `M = 10`):
    **`1.207×`** geomean vs `g++ -O3 -march=native` (`1.02×` on `scaled_mw_thz_jpl_cdms` `2000×924`,
    `1.05×` on `merged_mid_ir` & `merged_vis`).
  - End-to-end `l0_card_bench` (`52` tasks via zero-copy `RoBuf.withLoaded` + `Code.runWithRo`):
    **`1.263×`** overall geomean (`1.125×` `Ext 2`, `1.161×` `Ext 3 M = 10`, **`0.971×`** on
    `scaled_wide` bounded tasks, **`0.82×`** on `comp_distinct` `scaled_mw_thz_jpl_cdms`).

---

## DevRez Genoa (`astoria:genoa`, EPYC 9B14 192-Core, `8994f3810`) Shootout & `EL0PS-1+2+4` Verified Provenance (`cb57f4e1d`)

- **DevRez Host & Commit:** `8994f3810` (`2026-12-13`, `0` git edits during shootout) on
  `ddcfr3.prod.google.com` (`astoria:genoa`, dual-socket **AMD EPYC 9B14** Zen 4 — `192` physical
  cores / `384` threads, `768 MiB` L3 cache, `755 GiB` DDR5 RAM, NUMA distances `10/32`, Linux
  `6.18.39-smp`, `avx512f/dq/bw/vl/ifma/vbmi/vnni/bf16` confirmed, idle `loadavg = 0.05 0.01 0.00`;
  single-core runs pinned via `taskset -c 2` inside `gcontain /bench`; `51` static ELF64 binaries
  verified `0 PT_INTERP`; single lease cleanly released `POST_AUDIT matched=0`).
- **Live Real-Silicon EVEX-512 & `vcvtps2pd` Hardware Verification:**
  - `test_evex512_static`: all **13 formally verified LeanQbe EVEX-512 `zmm` opcodes** (`9`
    kernels) matched BOTH the C `<math.h> fma()` reference (`0 B` diff) AND Intel XED `ByteSem`
    (`0 B` diff) across **`92/92` lanes bit-for-bit**.
  - `test_vcvtps2pd_static`: **`VCVTPS2PD_PASS`** (`widen_lanes=68`, `dot_cases=31`,
    `axpy_lanes=1132`).
  - All `13` LeanQbe W^X JIT `CodeImage`s (including `bwenStage1Avx512Img` [`1,340` ZMM],
    `bwenDualShardAvx512Img` [`113` ZMM], `bwenL0CardCheckerAvx512Img` [`81` ZMM],
    `bwenStage1F32Img` [`92` `vcvtps2pd`], `bwenStage1L0CardF32Img` [`19` `vcvtps2pd`]) executed
    natively on physical Genoa silicon.
- **LeanQbe W^X JIT vs GCC 15.2 & Clang 21.1 `-O3 -march=x86-64-v4` (Post-Track-D `fcmp+jcc`):**
  - **65-dataset convex portfolio:** `bwenStage1Img` achieved **`1.075×`** geomean (`1.051×`
    median) vs GCC 15.2 `-v4` and **`1.042×`** geomean (`1.037×` median) vs Clang 21.1 `-v4`
    (`65/65` Stage-2 certified).
  - **Full real `gisette` (`6,000 × 4,955`, `227 MB`):** `bwenStage1Avx512Img` (EVEX-512 W^X JIT)
    beat GCC 15.2 `-v4`: `895.4 ms vs 897.1 ms` (`r=0.01`) and **`2,206.2 ms vs 2,295.3 ms`**
    (`1.040×` faster at `r=0.005`, `cert=1`).
  - **Verified Stage-2 Checkers:** `bwenCscCheckerImg` ran **`0.934×`** (`7.1%` faster than GCC
    15.2 `-v4`, `4/4` bit-exact); `bwenL0CardCheckerImg` / `bwenL0CardCheckerAvx512Img` ran
    **`1.03×–1.16×` faster than GCC 15.2 `-v4`** on `9/9` emitted `L0C1` proof trees (`9/9`
    bit-exact AVX2 vs GCC `-v4`); `bwenStage1CscImg` on `20k×100k` (`20M` nnz) ran within `0.2%` of
    GCC 15.2 (`7.59 s vs 7.57 s`).
  - **Hardware PMU & NUMA Scaling:** W^X JIT sustained **`3.16 IPC`** (`bwenCheckerImg`), **`3.01
    IPC`** (`bwenDualShard{,Avx512}Img`), and **`2.62 IPC`** (`bwenL0CardChecker{,Avx512}Img`) with
    `0.14%–0.47%` branch miss rates; `E2006-tfidf` CSC sustained `2.78 IPC` while dense `gisette`
    (`0.87 IPC`, `34.7%` L1 miss) and `OpenSpecy` (`0.91 IPC`, `29.0%` L1 miss) are L2/L3/DRAM
    bandwidth-bound. `WireShard` EVEX-512 JIT scaled to **`79.4 GB/s`** (`2.79 ms` @ `8T` Socket-0)
    on `gisette 228 MB` and **`130.0 GB/s`** (`5.75 ms`, `4.67×` @ `64T`) on out-of-L3 `C2 764 MB`;
    `Batched L0C1 GEMM` reached **`6,940 leaves/s` (`84.6 GFLOP/s`, `32.8×`)** on `OpenSpecy` at
    `64T`; `MultiCore L0Card` reached **`29.00×` (`90.6%` efficiency)** on `32` tasks at `32T` with
    `0.0%` NUMA drop through `192T`.

### Convex Shootout Summary (`8994f3810`, Single-Core Pinned `taskset -c 2`)

| Benchmark Cohort (`tol = 1e-10` / scale-norm on CSC) | **`ours` (`gcc_v4` / `clang_v4`)** | **`skglm v0.5`** | **`celer v0.7.4`** | **`adelie` (`gcc_v4`)** | Key Speedup / Outcome |
|---|---:|---:|---:|---:|---|
| **65-Dataset Portfolio** (`65/65` cert) | **`2.236 ms`** GM (`+0.347 ms` S2) | `12.37 ms` (`55/65`) | `8.81 ms` (`52/65`) | `8.61 ms` (`57/65`) | **`4.87×` vs `adelie`, `5.06×` vs `celer`, `6.51×` vs `skglm`, `521×` vs `HiGHS QP`, `624×` vs `OSQP`** |
| **`gisette_full` `r=0.01 / 0.005`** (`6k×4955`, `227 MB`) | **`0.783 s`** / **`2.309 s`** (JIT A5 **`2.206 s`**) | `1.794 s` / `6.824 s` | `2.279 s` / `11.247 s` | `21.55 s` / `45.02 s` | **`2.29×–3.09×` vs `skglm`, `2.91×–5.10×` vs `celer`, `20.4×–27.5×` vs `adelie`** |
| **`rcv1_full` `r=0.01 / 0.005`** (`20.2k×44.5k`, `1.5M` nnz) | **`1.254 s`** / **`3.648 s`** (`cert=1`) | `16.46 s` / `5.78 s` | `16.04 s` / `5.17 s` | `73.30 s` / `25.20 s` | **`12.8×–13.1×`** at `r=0.01`, **`1.42×–1.58×`** at `r=0.005` |
| **`E2006-tfidf` `r=0.10 / 0.01`** (`16.1k×150.3k`, `20M` nnz) | **`0.650 s`** / **`24.97 s`** (`cert=1`) | `8.53 s` / `TO (>180s)` | `7.11 s` / `TO (>180s)` | `44.14 s` / `TO (>90s)` | **`10.9×–67.9×`** at `r=0.10`; **ONLY solver to converge & certify at `r=0.01` & `path50`** |
| **Out-of-L3 `C2` (`764 MB`) & `C3` (`3.82 GB`)** | **`0.873 s`** / **`33.37 s`** | `38.29 s` / `55.06 s` | `94.12 s` / `105.09 s` | `TO (>60s)` | **`43.8×–107.8×`** on `C2`, **`1.65×–3.15×`** on `4 GB` `C3` |
| **`20k×100k` CSC `S1 / S2 / S3`** (`2M–20M` nnz) | **`0.232 s` / `7.336 s` / `2.698 s`** (`3/3` cert) | `0.606 s` / `18.63 s` / `9.04 s` | `0.713 s` / `34.13 s` / `15.41 s` | `5.57 s` / `TO` / `TO` | **`2.54×–3.35×` vs `skglm`, `3.07×–5.71×` vs `celer`** |

### Exact `ℓ₀` / `L0Card` / Rashomon Shootout & `A8` Appendix (`8994f3810`)

- **288 Spectral Portfolio (`8s` cap):** `238/288 (82.6%)` global OPT in `7.61 ms` median (`17.89 ms`
  geomean); on the 10-task Stage-2 suite, `ours` (`0.34–1.02 ms` + `0.025–0.094 ms` `L0C1` check)
  outperformed `El0ps v0.0.4` by **`83×–3,340×`**, `L0BnB v1.0.0` by **`61×–14,700×`**, and
  `HiGHS OA MIP` by **`290×–27,000×`**.
- **4-Pillar Evaluation (`182` raw tasks across `well_spec_gaussian`, `misspec_corruption`,
  `adversarial`, `heldout_mismatch`, `real_y`):** Dolan–Moré $\Delta_{\text{primal}} \le 1\%$:
  **`bwen_l0_fast = 100.0%` (`86.6%` fastest)** vs `L0Learn CDPSI 43.3%`, `HiGHS OA 36.5%`,
  `L0BnB 7.7%`, `El0ps 5.8%`, `abess 0.0%`. Certified gap $\le 10^{-4}$: **`33.6%` (`75/182`,
  `ttg_cert = 823.4 ms`)** vs **`0.0%`** for all 5 upstream solvers. On hard correlated synthetic
  `H1..H5` (`p` up to `16,384, K = 12`), `ours` hit **`F1 = 1.000` (`5/5`)** vs `El0ps 0/5`. On
  12 real held-out mixtures, Rashomon Top-20 lifted true-compound recall **`72.9% → 90.6%`**
  (`91.7%` at `ρ = 0`), while `64T` batched `L0C1` cut proof-check time `36.58 ms → 1.96 ms`
  (`18.7×`).
- **Separately Reported `A8` Conditioned-Input Appendix (`16` paired wide tasks × `6` solvers):**
  Applying `AR(8)/Exact GLS + 2.5×-capped D_σ + Adaptive Schmid MS + Blind Spike Mask` lifted
  planted-truth $\mathcal{R}_{5\%}$ coverage **`11/16 (68.8%) → 15/16 (93.8%, +25.0 pts)`** and
  `ours_comp` `Acc@1` on `Etalon_Drift` (**`65% → 90%`**) and `Colored_1f2` (**`65% → 75%`**),
  while accelerating `L0Learn CDPSI` by **`2.85×`** (`483.7 → 169.7 ms`, `+25.0 pts` Best-Obj
  Win%); post-whitening residual floor slightly reduced 10s-cap exact dual certification
  (`50% → 25%`).

### Verified `EL0PS-1+2+4` Integration & Headlines (`83e8a7970` + `cb57f4e1d`)

- **Formally Verified Mechanisms (`489` registered NumOpt headlines in
  [scripts/headlines.d/numopt.txt](../scripts/headlines.d/numopt.txt), all `<= std3`, `0` `sorry`):**
  - `38/38` pure Tier-0 soundness theorems in `Spec.L0.{L0El0psScreen,L0El0psTricks}` (`83e8a7970`)
    covering `EL0PS-1` (`FIX1`, `COMP_DISTINCT` `MP_COMP` / `MP_DOM0`), `EL0PS-2` (outward-rounded
    $\mu$ re-opt & zero-rescan `OP_RESCREEN_MU` cascade), `EL0PS-3` (inner sphere screening), and
    `EL0PS-4` (Kelley perspective multi-cut dual + exact $2^{48}$ dyadic simplex weights).
  - Closed `42`-fn AVX2 (`bwenL0CardCheckerImg`, `50,594 B`) and `44`-fn EVEX-512
    (`bwenL0CardCheckerAvx512Img`) Stage-2 checkers + regenerated `bwenStage1L0CardImg`
    (`314,023 B`, `0` legacy SSE, `1,763` Track-D fused `vucomisd+jcc`) with unfolded universal
    `Eventually (byteStep1 ...)` `Wp` theorems over `[ArchimedeanField R]` (`cb57f4e1d`, `21/21`
    hostile tampering attacks rejected on both AVX2 & EVEX-512, `12/12` `run_tests.sh --quick`
    ASan+UBSan PASS).
- **Controlled `EL0PS-1+2+4` Empirical Impact (`101` tasks = `69` Hard/Wide Stress + `32` Frontier,
  `222/222` emitted `L0C1` certs verified `rc = 1`; `EL0PS-3` skipped per ablation):**
  - **`EL0PS-4` Kelley multi-cut dual:** Collapsed open final optimality gaps across all `69` hard
    tasks by **`15.7×`** (`253.1% → 16.1%`): `H1..H5` **`17.2×`** (`222.5% → 12.9%`), `Real-y`
    `housing_poly3` **`104.1×`** (`749.2% → 7.20%`), `gisette` **`359.3×`** (`4,779.2% → 13.30%`),
    and Wide Spectral Pure BSS (`ρ = 0`) **`+25.2%`** root `D_lo` lift (`23.7% → 9.8%` gap).
  - **Combined `EL0PS` synergy on certified Frontier (`32` tasks) & Hard Spectral:** **`-19.2%`**
    BnB nodes (`170.5 → 137.8`), **`-7.6%`** GM solve time (**`-26.2%`** on `Top-M=10 +
    COMP_DISTINCT` `626.5 → 462.3 ms`; up to **`4.48×`** faster on `FPbase M=10 CD` `765.7 →
    170.8 ms`), **`-38.0%`** smaller `L0C1` proof trees (`1,623 → 1,007 KB`), and **`-27.0%`**
    faster Stage-2 `L0C1` check time on `Top-M=10 CD` (`25.66 → 18.74 ms`).

### Measurement & Numerical Provenance Caveats (Honest Accounting)

1. **`f32` (`vcvtps2pd`) Stage-1 Comparator Caveat:** The `1.12×–2.93×` Genoa `s3a_jit_stage1`
   `f32` numbers (`housing_poly2` `2.93×`, `bodyfat_poly2` `1.46×`, `L11` `1.27×`, `L13` `1.12×`)
   used the `m = 1` non-`PROPOSAL_ONLY` comparator where Stage-1 `f64` ran extra polish/check work
   on small problems; on tightly correlated ElasticNet/SGL (`L12`, `L15`, `gisette`) standalone
   `f32` needed extra active-set polish (`0.10×–0.52×`). The representative production `f32` win
   is **`1.38×`** hybrid `f32 → f64` on out-of-L3 (`> 512 MB`) dense matrices where memory
   bandwidth dominates. Similarly, `bwenStage1L0CardF32Img` is currently `3–5×` slower than `f64`
   pending SOS1/cached-dot/residual-CD porting into `bwen_l0_card_fast_f32.h`.
2. **Dense Challenge `C1..C6` Tolerance Floor & `L15_sgl_overlap`:** The Genoa `8994f3810` dense
   challenge suite `C1..C6` ran with raw unnormalized `tol = 1e-10`, which lies below the IEEE-754
   binary64 Rump interval floor `n · u · P` on high-energy Tier-2 problems (`C4`, `C5` — later
   diagnosed and fixed via scale-normalized `eff_tol = tol · max(1, 0.5‖y‖²)` in Track `C-T2`,
   mirroring the `106×` speedup already observed on `S2` CSC). On `L15_sgl_overlap` (`500×4000`,
   `400` overlapping groups), all four builds (`GCC -v4`, AVX2 JIT, EVEX-512 JIT, `f32`) hit the
   iteration cap without certifying at raw `tol = 1e-10` (`cert=(0,0,0,0)`), while EVEX-512 JIT
   still ran `1.07×` faster than AVX2 JIT (`367.4 ms vs 394.8 ms`).
3. **AVX-512 vs AVX2 Horizontal Reduction `1`-ULP Parity:** On Zen 4 Genoa, `bwenL0CardCheckerImg`
   (AVX2) matched GCC 15.2 `-v4` bit-for-bit on `9/9` `L0C1` proof trees, whereas 8-wide EVEX-512
   ZMM (`bwenL0CardCheckerAvx512Img` and `bwenDualShardAvx512Img`) exhibited expected `1`-ULP
   (`~1e-16`) horizontal FMA-tree summation-order differences vs 4-wide AVX2 on `4/9` `L0C1` proof
   trees and `7` `DualShard` cases — every instance certified identically (`cert = 1`) under the
   formally verified outward-rounded interval bounds.
4. **Offline In-Repo Spectral Cache:** [fetch_spectral_datasets.py](../LeanQbe/T/Examples/NumOpt/bench/fetch_spectral_datasets.py)
   is a deterministic offline **Voigt synthetic-catalog benchmark generator** mirroring the band
   dimensions and noise regimes of [SPECTRAL_CATALOG.md](../LeanQbe/T/Examples/NumOpt/bench/SPECTRAL_CATALOG.md);
   it does not download or parse raw JPL/HITRAN/NIST/ECOSTRESS files.
