# Round 8d (`8d_revk`, Rev K) — Independent Confirmation of the `P1_3` Sleep Pull-Down Fix
## Reviewer `R2` (`fable-5.2-max`) — XTEink X4 Pro retrofit mainboards, firmware, co-simulation, Lean proofs

Package: `baochip_ttihp27a_ereader_pcb` (957 files hashed at 2026-12-26T00:36Z; 66 changed since my Round-8c snapshot, 0 removed; the 10 added files are the five reviewers' Round-8c reports).
Audit window: 2026-12-26T00:34Z – 2026-12-26T01:27Z.

---

## 1. Verdict

| Scope | Verdict | CRIT | HIGH | MED | LOW |
| :--- | :---: | :---: | :---: | :---: | :---: |
| Board 1 `BAOINK-X4P REV K` (`pcb_bao1x_c5/`) | **PASS** | 0 | 0 | 0 | (shared) |
| Board 2 `TTINK-X4P REV K` (`pcb_tt27a_c5/`) | **PASS** | 0 | 0 | 0 | (shared) |
| Drivers, bootloaders, co-simulation, proofs, testing plan | **PASS** | 0 | 0 | 0 | (shared) |
| **Overall** | **PASS** | **0** | **0** | **0** | **5** |

Rule used, unchanged since Round 8b:
- **FAIL**: an open CRITICAL or HIGH finding.
- **CONDITIONAL_PASS**: no CRITICAL or HIGH, but an open MEDIUM that has to be fixed or accepted in writing before release.
- **PASS**: only LOW findings and the standing pre-fabrication and bring-up checkpoints (§6) remain.

A PASS here is a desk result. Nothing in this package has been measured on hardware, and the checkpoints in §6 stand between this result and a product.

**R2K8c-M1 is closed.** The firmware no longer disconnects the pull resistor on `P1_3` (`SD_CD_N`). In sleep it selects the expander's pull-down for that pin and masks its interrupt; after wake it selects the pull-up again, waits 16 µs, reads the input register and only then unmasks. The pin has a defined level and no DC current in both card states, and it cannot wake the unit. I checked this in the source of both firmware files, against `PCAL6416A.pdf`, in the rebuilt binaries, and in all four co-simulation runs on my own simulator builds.

The testbench now models the switch and the pull resistor: with a card inserted, `P1_3` follows the selected pull, and becomes `x` with an error count if the pull is disconnected. To see whether that model would have caught the Round-8c defect, I ran the Round-8c production firmware against the Round-8d testbench: it fails, with 62,915 float errors (§5.3). The new model would have caught the defect.

**No new finding of MEDIUM or higher.** Five LOW findings remain (§4). They are the Round-8c LOW findings, carried: four are unchanged in substance, and the evidence-limits item is updated.

**What I re-verified independently in this round** (§5): the delta against my Round-8c snapshot (both board directories, the shared PCB code, the Baochip and ESP32-C5 firmware trees and the publication PDFs are byte-identical); all three firmware trees rebuilt byte-identically; all four co-simulation runs rebuilt and re-run on my own Verilator and Icarus builds, each one line for line equal to the delivered log; a mutation run with the Round-8c firmware; the two re-sealed proof suites and the top-level tally; the four checkers, which wrote nothing.

---

## 2. How the audit was run

- **No sub-agents.** Every check was run directly.
- **Read-only on the package.** I wrote only this report and its JSON. Everything that builds or writes ran inside `bwrap` with the whole filesystem read-only and a private copy bind-mounted over the package path; Python ran with `-B`. Heavy commands ran under `systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 -p CPUQuota=400%`.
- **Delta first.** I hashed the package, compared it with my Round-8c snapshot, and read the diff of every changed source file against my Round-8c copy.
- **Primary source.** `docs/datasheets/PCAL6416A.pdf` §7.4.6 to §7.4.9 for the latch, pull-enable, pull-select and interrupt-mask registers.
- **Other reviewers' findings.** I did not read the other reviewers' reports. The brief equates four finding IDs with mine; I verified the change against my own finding R2K8c-M1.
- **Package state.** The package did not change during the audit. I hashed the same 957 files at 00:36Z and again at 01:26Z: 0 changed, added or removed, and no file's mtime or size changed. Only the `reviews/` directory entry changed, as reviewers added their Round-8d files, which I excluded from the hash and did not read.
- **Limits.** As before: `kicad-cli` is not installed; two Lean suites need 12 GB and were not re-run (their files are unchanged); nothing was measured on hardware.

---

## 3. Closure of Round-8c findings

### 3.1 R2K8c-M1 (MEDIUM): closed

What the firmware does now, identically in `ttink_x4p_reve_prod_fw.c` and `ttink_x4p_reve_fw.c`:

| Step | Code | Effect on `P1_3` |
| :-- | :-- | :-- |
| Start-up | `PULL_SEL1 = 0x0F`, `PULL_EN1 = 0x0F`, `INT_MASK1 = 0x00` | pull-up, interrupt enabled |
| Sleep entry, after the rail switch write | `INT_MASK1 = 0x88` (Wi-Fi off) or `0x08` (Wi-Fi on) | interrupt masked first |
| | `PULL_SEL1 = 0x07` | pull-down selected; the resistor stays connected |
| | read `INT_STATUS1`, read `IN1` | the 1 → 0 change is cleared before the wake latch is armed |
| Wake | read `INT_STATUS1`, read `IN1` | wake cause captured |
| | `PULL_SEL1 = 0x0F`, `delay_cycles(768)` | pull-up back; 16.0 µs on the hardware cycle counter |
| | read `IN1`, then `INT_MASK1 = 0x00` | the 0 → 1 change is cleared before unmasking |

Why this is correct:
- `PULL_EN1` is written in one place only, the start-up value `0x0F`. No `0x07` write remains in either file.
- `PCAL6416A.pdf` §7.4.8: a 0 in the selection register selects the 100 kΩ pull-down (50 to 150 kΩ). With a card inserted the switch is open and the pin sits at 0 V through that resistor; with an empty slot the switch grounds it. Either way the level is defined and no current flows.
- §7.4.9: a change that happens while masked asserts `INT#` when the bit is unmasked. §7.4.6: reading the input register clears it. The firmware reads the register after the pin has settled and before it unmasks, at sleep entry and at wake.
- Order at sleep entry: the mask is written after `pcal_set_out0()`, which itself writes `0x80` when it turns the Wi-Fi rail off, so the helper cannot undo it.
- Settling: at most 150 kΩ × about 15 pF = 2.3 µs; the wait is 16 µs and the following register read takes longer still.
- The value returned to the callers (`wake_in1`) is read while the pull-down is still selected, so its bit 3 is 0; the callers use only the button and charger bits. The card state is read again, with the pull-up restored, before any SD access.

Evidence:
- **Binaries.** Production firmware 20,244 B `3af49a41…`, ELF `69145500…`; my rebuild is byte-identical. `.text.hot` is the same 310 bytes as before (`02af3923…`); static RAM 176 B.
- **Testbench.** `pcal_sd_cd_n` is now `0` for an empty slot, `pcal_pull_sel1[3]` when the pull is connected, and `1'bx` otherwise, with `p13_float_err` counting every cycle in that state after start-up. During sleep it requires mask bit 3 set, `PULL_EN1 == 0x0F`, `PULL_SEL1 == 0x07` and no float error; after wake `PULL_SEL1 == 0x0F` and `INT_MASK1 == 0x00`. Verilator (Runs A and D) has no `x` value, so there the counter is the check; in the four-state runs (B and C) an `x` would also reach the wake line through a `===` comparison. With the fixed firmware no `x` arises after start-up.
- **Runs.** All four runs report `slp_pd_p13=1 wake_pu_p13=1 p13_float_err=0 silent_c5_sleep_ok=1`, and my own runs reproduce the delivered logs byte for byte (§5.3).
- **Mutation.** The Round-8c production firmware (`e0b3f6aa…`) on the Round-8d testbench, my Verilator build: `RESULT … FAIL`, `p13_float_err=62915`, `slp_pd_p13=0 wake_pu_p13=0 silent_c5_sleep_ok=0`.

One observation, not a finding: after wake the mask is written as `0x00` whatever the Wi-Fi state. After a Wi-Fi-off sleep, `P1_7` is therefore unmasked while the rail is off, until the next sleep masks it again. The helper `pcal_set_out0()` states the opposite rule. No interrupt results: the pin is held low by the isolator's pull-down, the wake path has just read the register, and nothing acts on `INT#` while the unit is awake. Writing `0x80` there when the rail is off would keep the two places consistent.

### 3.2 Round-8c LOW findings

| Round-8c ID | Status | Note |
| :-- | :-- | :-- |
| **R2K8c-L1** | Open, unchanged | `fw/esp32c5_boot/` is byte-identical; the transfer flag in the TTIHP27a firmware still has no timeout. Carried as R2K8d-L1. |
| **R2K8c-L2** | Open, unchanged | `PCAL_P0_WIFI_EN` is still set only at start-up; the plan and TTInk sheet 1 still list the Wi-Fi standby. Carried as R2K8d-L2. |
| **R2K8c-L3** | Open, unchanged | `docs/datasheets/` and both board directories are byte-identical. The plan now states that the pin draws no current in either card state; it still does not name the card state for the `G10` measurement. Carried as R2K8d-L3. |
| **R2K8c-L4** | Partly closed | The parity item no longer claims equality with a Lean file for the idle timer; it now says "C-source". The testbench now models the undriven pin. The rest is carried as R2K8d-L4. |
| **R2K8c-L5** | Open, unchanged | Carried as R2K8d-L5. |

---

## 4. Findings

No CRITICAL, HIGH or MEDIUM finding is open.

### LOW (all carried from Round 8c)

#### R2K8d-L1 — Power-down logic: no timeout on the transfer flag, and a single attempt on the ESP32-C5 side
Unchanged from R2K8c-L1. `g_wifi_sync_active` is cleared only by the last chunk, the commit, `PREPARE_OFF`, the low-battery guard and a Wi-Fi-off sleep; a transfer that stops part-way leaves every later sleep with the Wi-Fi rail on until a reset. On the ESP32-C5, a failed power-down attempt leaves `sync_state` at `C5_SYNC_POWERING_OFF` and its pins parked, and the idle timer never runs again (shown with my harness in Round 8c; the sources are byte-identical). Suggested fix: time out the flag; restore the state when the frame fails.

#### R2K8d-L2 — After the first sleep the ESP32-C5 stays off until a reset; the documents still describe a Wi-Fi standby
Unchanged from R2K8c-L2. `PCAL_P0_WIFI_EN` is set only by the start-up value. A USB host has about 5 s after a reset to start talking to the ESP32-C5. TTInk sheet 1 and the plan still list "Wi-Fi 6 iTWT Standby … 730.3 uA" and waking by `C5_WAKE_TT_N` "during iTWT", states the delivered firmware cannot enter outside a transfer. A radio-capable build needs a defined way to turn the rail on again. The observation on `P1_7` in §3.1 belongs to the same area.

#### R2K8d-L3 — Card-detect: the archived document, the Board 1 pull-up current, the gate condition
Unchanged from R2K8c-L3. Only the one-page series flyer is archived for `J_SD`; it gives the switch type and no pad table. Board 1 draws 3.32 V / 47 kΩ = 70.6 µA through `R_SD_CD_PU` with an empty slot in every state, which the 519.75 µA budget does not contain. Gate `G10` does not say with which card state the current is measured.

#### R2K8d-L4 — Limits of the evidence
- **Proofs.** No Lean file mentions the card-detect pin, the pull registers, `PREPARE_OFF` or the idle timer; in this round two Lean data files changed, in recorded hashes only. The parity items for this behaviour are text checks on the C source (presence of the `PULL_SEL1` writes, absence of a `PULL_EN1 = 0x07` write). Re-checked from source in this round: the two re-sealed suites (6 + 11 theorems); across Rounds 8b to 8d, 229 of 266; the two 12 GB suites (37 theorems) are still not re-run.
- **Two-state RTL runs.** Runs A and D use Verilator, which has no unknown value and starts from a defined state. I tried to repeat the mutation at RTL in the four-state simulator. That build, which the package script compiles and never runs, does not boot in my hands even with the fixed firmware: `boot_aa=0` and unknown pad values in every cycle of the control run. The attempt therefore says nothing about the fix. It suggests that the RTL runs rely on the two-state simulator's initial state; I did not investigate further. The gate-level runs B and C are four-state and pass.
- **Co-simulation.** The card is always inserted (`sd_card_inserted` is a constant), so the empty-slot state and a card change during sleep are never simulated; by the model both give the same level as the pull-down. The model is logical: no settling time, no leakage. No run exercises the `C5_CMD_PREPARE_OFF` handler. One testbench comment (line 2013) still describes the Round-8c `PULL_EN1=0x07` behaviour. The other limits of R2K8b-L5 stand: functional gate-level runs without SDF, a single clock-stop case, and an ESP32-C5 that is a testbench model.

#### R2K8d-L5 — Carried from Round 8b
Unchanged from R2K8c-L5: typical values against the 250 µA gate and `RTC_FOUT_32K` without a pull resistor; Board 1's 32.768 kHz crystal at 90 kΩ against the ESP32-C5 limit of 70 kΩ; Board 1 `J_DBG.7` and the default image name; hand-drawn connectivity in the schematic PDFs and 36 scripts with absolute paths; no radio in any ESP32-C5 build, IPC-D-356A `A02` convention, KiCad native ERC/DRC not run, no primary document for the Baochip-1x ball map.

---

## 5. Independent verification results

### 5.1 Package delta

| Check | Result |
| :-- | :-- |
| Files | 957 hashed; 66 changed since Round 8c (`docs` 5, `fw/ttihp27a` 14, `proofs` 9, `sim/ttihp27a` 38); 0 removed; 10 added, all Round-8c review files |
| `pcb_bao1x_c5/` (195 files), `pcb_tt27a_c5/` (184), `pcb_common/` (12), `pcb/` (16), `fw/baochip1x/` (61), `fw/esp32c5_boot/` (35), `docs/publication/` (6), `fw/ttihp27a/build/x4pro_companion_fw.*` (4) | 0 changed |
| Lean sources | 2 of 21 changed (`TopSpecProvenanceData.lean`, `Ttihp27aProdElfHotData.lean`), hashes only |
| My Round-8c report and JSON | byte-identical to what I wrote |

### 5.2 Firmware

| Check | Result |
| :-- | :-- |
| Rebuild of all three trees in my sandbox | every artefact byte-identical to the delivered file |
| TTIHP27a production firmware | 20,244 B `3af49a41…`, ELF 37,256 B `69145500…`; `.text.hot` 310 B `02af3923…`, unchanged; static RAM 176 B |
| TTIHP27a test firmware | 9,384 B `572d0220…` |
| ESP32-C5 and Baochip | unchanged; 21/21 and 23/23 host suites in my rebuild |
| Source diffs read in full | production +28/−15 lines, test +20/−9, testbench +35/−19 |

### 5.3 Co-simulation

| Check | Result |
| :-- | :-- |
| Inputs | 17/17 recorded hashes match the files on disk; external RTL `56c7342b…` and netlist `3f89089d…` unchanged since Round 8 |
| Run A, Run D (my Verilator build, my rebuilt firmware) | both PASS and byte-identical to the delivered logs: 1,836,377 and 18,595,155 cycles; `wifi_off=1 axc_0v=1 slp_fout_off=1 slp_pd_p13=1 wake_pu_p13=1 p13_float_err=0 silent_c5_sleep_ok=1` |
| Run B, Run C (my Icarus build of the netlist) | both PASS, 1,836,377 cycles, byte-identical to the delivered logs after the script's own filter (Run C with 19 ns round-trip delay, 6 ns chip-select skew and 2 ns output delay); my Run A log equals my Run B log; the same flags as Runs A and D |
| Mutation: Round-8c production firmware on the Round-8d testbench (my Verilator build) | `RESULT … FAIL` at 20,130,305 cycles; `p13_float_err=62915`, `slp_pd_p13=0 wake_pu_p13=0 silent_c5_sleep_ok=0 axc_leak_err=241` |
| Icarus RTL (my build, four-state): control with the Round-8d test firmware, mutation with the Round-8c test firmware | not usable: the control run does not boot (`boot_aa=0`, unknown pad values in all 2,200,017 cycles), and neither does the mutation run. The package script compiles this build but never runs it. No conclusion drawn (R2K8d-L4) |

### 5.4 Proofs and checkers

| Check | Result |
| :-- | :-- |
| `check_tt_prod_elf_hot.sh` (re-extracts the data file from the ELF) | 6/6 theorems, exit 0 |
| `run_all_proofs.sh` | top-level spec 11/11, exit 0; prints the 266 total, which is 11 plus the 255 it reads from the suite logs |
| Other 15 suites | Lean files byte-identical to Round 8c |
| `verify_c_to_lean_parity.py --strict` | 33/33 |
| `check_rev_e_contract_parity.py` | 8/8 |
| `ate_runner.py --self-test` | 24/24 |
| `pcb_common/test_pcb_common.py` | all self-tests and 31 mutation tests pass |
| Files written by those four | 0 files, 0 changed mtimes |
| Documents | testing plan, pin contract and ATE runner describe and require the new sequence; no `PULL_EN1 = 0x07` requirement remains |

---

## 6. Remaining checkpoints

1. **SLEEP-CURRENT** (includes the Round-8c CARD-DETECT-SLEEP item, now closed in firmware): measure cell current in sleep on both boards, on several boards, for at least an hour, with a card inserted and with an empty slot, and count wake events; re-issue the budgets and gate `G10` with maximum values and the card state.
2. **J_SD-DRAWING**: archive the `DM3NW-SF-PEJ` product drawing; confirm switch pads and state table on first boards with the plan's DMM step.
3. **WIFI-REENABLE**: define how the Wi-Fi rail is turned on again without a reset, before a radio-capable build.
4. **C5-COLD-BOOT**: cold boot, restart after `SW_RST`, blank-chip flashing with `SW_PROG`, and the 5 s idle power-down, on a board.
5. **YTT-GATE**: characterise `SG-210STF` stop and restart edges at the `U_TT` clock pad; at least 10⁵ sleep/wake cycles on first silicon.
6. **BOOT-CHAIN** (Board 1): factory `boot1` accepts the developer-signed Stage-A; staged RRAM writes; `PC13` and power-down pad behaviour; UF2 packaging.
7. **PROD-KEY**: OEM route for hop 1 and a key ceremony for `x4p1`.
8. **C5-IDF**: boot both images on an ESP32-C5; a radio-capable build.
9. **XTAL-32K**: a ≤ 70 kΩ crystal on the BOM or evidence for the fitted one; start-up measured on Board 1.
10. **HDI-DFM** (Board 1): written fab confirmation for stacked `0.10/0.20` microvias, 0.050 mm rings and 12 three-high stacks.
11. **FAB-DFM** (both): written confirmation of 0.0956 / 0.0981 mm spacing and 0.100 mm traces and rings at each named fab.
12. **U1**: primary document for the Baochip-1x ball map, pad reset state and oscillator limits.
13. **FPC-ORIENT**, **LAY-22**, **ENCLOSURE**: connector orientation, 1:1 print against donor parts, switch plunger direction and reach.
14. **KICAD-NATIVE**: load both boards in KiCad, refill zones, run native ERC/DRC.
15. **RF-VNA-TUNE**: tune the C–L–C networks on the real outline.
16. **E-TEST**: confirm the `A01`/`A02` convention with the test house.
17. **GLS-SDF**: timing-annotated gate-level simulation, including the clock stop, and the production firmware on the gate-level netlist.
18. **PROOF-12G**: re-run the two 12 GB suites and record the result.
19. **HW-IN-LOOP**: no hardware measurement exists for any driver.

---

## 7. Reproduction notes

- Sandbox: `bwrap --ro-bind / / --dev /dev --proc /proc --bind /tmp /tmp --bind <copy> <package path>`; a shim replaces the scripts' inner `systemd-run`, the outer call carries the limits.
- Firmware: `build_and_verify.py --dev-sim-keys`, `build_and_verify_c5.py`, and `build_ttihp27a_fw.py` with the arguments from the co-simulation script.
- Simulators: `verilator` and `iverilog` / `vvp` from the EDA AppImage, run outside `bwrap` with every output path under `/tmp`; logs compared after the script's own filter.
- Mutation runs: my Verilator build of the delivered Round-8d testbench with `+PROD_MODE=1 +PROD_FW=1` and the Round-8c production firmware image (`e0b3f6aa…`) as `+HEX_FILE`; an Icarus RTL build of the same testbench with the Round-8c and Round-8d test firmware images.
- Proof runners are started from `proofs/`.
