# `tt_um_tv0bio_harvard` — TV0Bio-Harvard Lean-Verified `4×2` RISC-V SoC (`TTIHP27a` / `ihp-sg13cmos5l`, Config `S` / Variant A4)

Formally verified (Lean 4.38 Zero-Gap, `0` `sorry`/`axiom`) `RV32EMC + Zcb + Zba/Zbb/Zbs/Zbkb/Zbkc + Zicond + Zifencei` Harvard microcontroller SoC targeting Tiny Tapeout IHP 27a (`ihp-sg13cmos5l`, `4×2` tiles, `50 MHz` nominal) with integrated `1 KiB` (`256×32`) IHP SRAM macro.

## Key Features (`Config S` / `Variant A4` — `A4_SPLIT686`)

- **ISA & Compute:** 2-stage overlapped IF/EX core, 8-cycle hardware `MUL`/`DIV`/`REM`/`CLMUL` (`FastMulDiv8Slim`), full `Zcb`/`Zba`/`Zbb`/`Zbs`/`Zbkb`/`Zbkc`/`Zicond`/`Zifencei`, vectored M-mode IRQs, `BIO-Light` (`x21..x25`) + `BIO-9..11`, and `EXTI_PEND[7:0]`.
- **Word-0 Non-Aborting Early-Restart Toggle (`QSPI_CFG[13]` = `earlyRestartEn`):**
  - **Mode 0 (`QSPI_CFG[13] = 0`, cold & WDT warm-reset default):** Deterministic blocking Word-0 fill (`565` cyc Quad `0xEB` miss), 100% compatible with unmodified firmware (`0` `epd_dc_errs`, `2,044,232` cyc total on e-reader benchmark).
  - **Mode 1 (`QSPI_CFG[13] = 1`, software opt-in):** **`70` cyc** Quad `0xEB` miss-to-resume (**`8.07×` faster**) while non-abortingly committing the full `128 B` line (`words 0..31`) so backward jumps, RVC straddles, and D-side `.rodata` loads never thrash Flash.
- **Unified Fast-Memory Subsystem:**
  - **Continuous Prefetch-on-Prefetch-Hit** across sequential `128 B` line crossings.
  - **Byte-Accurate QSPI `STREAM_HOLD` + Posted PSRAM Stores** (`8.06×` `LBU`, `5.39×` `LHU`, `3.18×` `LW`) with hardware **APS6404L 1 KB page-wrap auto-exit**, **`t_CEM <= 8 µs` auto-release**, and `WFI` stream drain.
- **Stock Tiny Tapeout UART Out-of-the-Box:** Hardware reset defaults to **`UART_RX = ui_in[3]` (`IO_CFG.uartRxSel = 3`)** and **`UART_TX = uo_out[4]`**, eliminating boot-strap collision with `ui_in[1]` / `ui_in[7:6]` (alternate `ui_in[4]` RX selectable via `IO_CFG.uartRxSel = 4`).
- **Compact Verified Latch Architecture (`A4_SPLIT686`):** `1,268` architectural FFs lowered to `686` `dlhrq_1` latches + `658` DFFs + `56` ICGs (`31/31` reset-gated latch ICGs, `0` inverted latches), `1,403/1,403`-PO `ABC cec -n` formally equivalent to Lean 4.38 RTL.

## Repository Layout

- `info.yaml` & `docs/info.md` — Tiny Tapeout shuttle metadata and datasheet
- `docs/bringup_self_test.md` — First-silicon bench bring-up checklist, QSPI sanitization prelude, and shmoo plan
- `src/tt_um_tv0bio_harvard.v` — Lean 4.38 emitted Variant A4 (`Config S`) reference RTL
- `gds/tt_um_tv0bio_harvard.oas`, `lef/tt_um_tv0bio_harvard.lef`, `verilog/gl/tt_um_tv0bio_harvard.v`, `stats/` — Sealed custom-GDS shuttle artifacts (OASIS is converted to GDSII + `gds_render.png` in CI)
- `test/` — Official Cocotb `2.0.1` RTL & `GATES=yes` gate-level testbench (`Makefile`, `tb.v`, `test.py` testing BOTH Mode 0 default & Mode 1 `QSPI_CFG[13]=1` toggle, behavioral IHP `256×32` SRAM model)
- `demos/sdk/` — Bare-metal RV32EMC SDK (`crt0.S`, `tv0bio.h` with `QSPI_EARLY_RESTART`, `compiler_rt.c`, `tv0bio.ld`)
- `demos/hello_ttihp27a/` & `demos/bringup_self_test/` — Standalone bare-metal firmware & bring-up self-test ROMs

## Running Official Cocotb `2.0.1` Tests

```bash
# RTL simulation:
make -C test -B
python3 -m cocotb_tools.check_results test/results.xml

# Gate-level simulation:
cp verilog/gl/tt_um_tv0bio_harvard.v test/gate_level_netlist.v
PDK_ROOT=/path/to/pdks PDK=ihp-sg13cmos5l make -C test -B GATES=yes
python3 -m cocotb_tools.check_results test/results.xml
```

See `docs/info.md` and `docs/bringup_self_test.md` for full pinout, QSPI Pmod sanitization, decoupling (`100 nF + 1 nF` MLCC), and bench verification details.
