# `hello_ttihp27a` — Standalone Bare-Metal Firmware Example

Minimal, self-contained C firmware example for the `TTIHP27a` (`ihp-sg13cmos5l`) `4×2` `tt_um_tv0bio_harvard` RISC-V SoC using the repository SDK (`../sdk/{tv0bio.h,crt0.S,compiler_rt.c,tv0bio.ld}`).

## What It Demonstrates

1. **Opt 9 C1 2 MB XIP & 512 B Data-TCM Linker Guards (`../sdk/tv0bio.ld`):**
   Links with `ASSERT(__xip_code_end <= 0x200000)` and `ASSERT(__flash_end <= 0x200000)` matching the hardware 20-bit `pcHi` QSPI XIP address window, plus `ASSERT(_dtcm_used <= 512)` for the 512 B Data-TCM (`u_sram`).
2. **HW UART Configuration (`UART_CTRL`, `IO_CFG` — Out-of-Box `ui_in[3]`):**
   Programs `115200` baud @ `50 MHz` (`baudDiv = 434`) on `uo_out[4]` (`uoFunc = 1`) with hardware default `IO_CFG.uartRxSel = 3` (`ui_in[3]`, matching the stock Tiny Tapeout demo-board USB-UART bridge out of the box with zero override). Includes a commented 1-line `io_cfg_with_uart_rx(io_cfg, 4u)` option for `BIO-Bus8` / `TTInk-X4P` carriers using `ui_in[4]`. Pass `OPT=-Os EXTRA_CFLAGS=-DTV0BIO_UART_BAUD_DIV=8` for fast RTL/GLS simulation.
3. **ISA Self-Check (`RV32EMC + Zcb + Zba/Zbb/Zbs/Zbkb/Zbkc/Zicond/Zifencei`):**
   Exercises 8-cycle hardware multiply (`c.mul`), `rev8`, `zip`/`unzip`, `brev8`, `clmul`/`clmulh` (IEEE 802.3 CRC-32 `"123456789" == 0xCBF43926`), and conditional select.
4. **512 B Data-TCM Byte/Halfword/Word Verification:**
   Verifies `.data` initialization by `crt0.S` and exercises `SB`/`SH`/`SW` byte-lane writes (`u_sram/A_BM[31:0]`).
5. **Single-Cycle BIO-Light & 10-Bit PWM/ΣΔ-DAC:**
   Toggles `uo_out[0]` via `x21..x25` BIO-Light instructions and sets `DAC_PWM_CFG` (`uo_out[7]`) to 50% duty (`512 / 1024`, `DAC_MODE_PWM1`).

## Build Instructions

Requires LLVM/Clang with RISC-V target support (`clang`, `ld.lld`, `llvm-objcopy`, `llvm-size`, `llvm-objdump`):

```bash
# Default out-of-tree build into /tmp (keeps git tree spotless):
make BUILD_DIR=/tmp/hello_ttihp27a_build

# Or specify LLVM tool binaries explicitly if not on PATH:
make BUILD_DIR=/tmp/hello_ttihp27a_build \
  CLANG=clang \
  LLD=ld.lld \
  OBJCOPY=llvm-objcopy \
  SIZE=llvm-size \
  OBJDUMP=llvm-objdump

# Optional: conservative /4 QSPI clock divider for first-silicon bring-up:
make BUILD_DIR=/tmp/hello_ttihp27a_build TV0BIO_SLOW_SPI=1
```

## Live-Verified Build Output (`clang 21.1.8` + `ld.lld`)

Verified clean build (`rc = 0`, `0` warnings under `-Wall -Wextra`):

| Section | Size (bytes) | VMA |
|---|---:|---|
| `.text.boot` | `276` | `0x00000000` (QSPI Flash) |
| `.text.hot` | `0` | `0x00000180` (4-line I-Cache slot) |
| `.text` | `666` | `0x00000180` (QSPI Flash) |
| `.rodata` | `112` | `0x0000041C` (QSPI Flash) |
| `.data` | `16` | `0x20000000` (512 B Data-TCM) |
| `.bss` | `0` | `0x20000010` (512 B Data-TCM) |
| **Total (`llvm-size -A`)** | **`1,070`** | Raw flash image: **`1,180` bytes** (`hello_ttihp27a.bin`) |

Emitted ISA instructions verified in `hello_ttihp27a.dis`: `c.mul`, `c.lbu`, `rev8`, `brev8`, `zip`, `unzip`, `clmul`, `clmulh`.

## Flashing to QSPI Pmod

Program `hello_ttihp27a.bin` at offset `0x000000` of the QSPI Flash Pmod (e.g. via `flashrom` or RP2040 Tiny Tapeout Commander QSPI programmer — see `../../tools/bringup/bringup_self_test.md` Stage 0.0 for Pmod pull-up / bus-sanitization notes before power-on).

## Performance Best Practice (Single Active-Line Early-Restart I-Cache)

Because the compact `Patch 09` I-Cache tracks one active early-restart line at a time, align performance-critical hot leaf functions in Flash on `128`-byte boundaries (`.balign 128` / `__attribute__((aligned(128)))`) to prevent cache-spill line-switch penalties on multi-helper loops (benchmarked live on X25519).
