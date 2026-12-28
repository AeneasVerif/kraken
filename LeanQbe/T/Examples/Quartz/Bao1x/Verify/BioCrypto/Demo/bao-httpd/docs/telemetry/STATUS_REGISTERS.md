# Baochip-1x (`bao1x` / Dabao) Safe Performance Counters & Hardware Status Register Audit

> **Audit Scope & Provenance (`W3-4A`)**
> Every address, bitfield, clock formula, and absence claim below is verified directly from upstream RTL, generated netlists, silicon-tested HALs, and official Baochip documentation inspected on 2026-12-26:
> - **VexRiscv CPU Netlist & Config**: `/tmp/bao-bsp-recon/baochip-1x/VexRiscv/{GenCramSoC.scala, VexRiscv_CramSoC.v, VexRiscv_CramSoC.yaml}`
> - **SoC & Peripheral RTL**: `/tmp/bao-bsp-recon/baochip-1x/rtl/modules/{sysctrl/rtl/{sysctrl.sv, freqmeter.sv}, amba/rtl/apb_sfr.sv, bio_bdma/rtl/bio_bdma.sv, ao/rtl/ao_sysctrl.sv, sec/rtl/sensorc.sv}`
> - **Official Docs**: `/tmp/bao-bsp-recon/baochip-1x/docs/src/{riscv.md, clock-generation.md, ch04-00-adc.md, pmu.md, system-control.md, ch02-00-bio-overview.md, ch05-00-usb.md, qfc.md, ticktimer.md, timer0.md, safety.md}`
> - **HALs & Bootchain**: `/tmp/bao-bsp-recon/xous-core/{utralib/src/generated/bao1x.rs, libs/bao1x-hal/src/{clocks.rs, wdt.rs, udma/adc.rs, usb/utra.rs}, bao1x-boot/boot1/src/{audit.rs, repl.rs, secboot.rs}}` and `/tmp/bao-bsp-recon/dabao-sdk/src/{common/bao_base/include/bao/bao_forbidden.h, bao1x/{hardware_adc/adc.c, hardware_pke/pke.c, hardware_regs/include/hardware/regs/udma.h}}`
> - **Mandatory Errata Gate**: ``BAO1X_ERRATA_AND_ISSUES.md``
>
> **Notation**: Verified facts cite exact file/line provenance. Items requiring empirical confirmation on live Dabao silicon (`ravenna.andres.systems`) are explicitly marked **`[OPEN CHECK]`**.

---

## 0. Hard Safety Rules & Forbidden Address Blacklist (NON-NEGOTIABLE)

`bao1x-telemetry` enforces a **strict read-only whitelist** in ``crates/bao1x-telemetry/`` and verifies **zero forbidden accesses** in automated host tests.

| Forbidden Region / Register | Address Range | Reason / Erratum | Provenance |
| :--- | :--- | :--- | :--- |
| **RRC (RRAM Controller)** | `0x4000_0000..=0x4000_FFFF` | **BRICKS BOARD**: Reading `RRC_CR` (`0x4000_0000`) trips irreversible tamper state; `+0xF0` erases all RRAM (`boot0`/`boot1`). Aliases every 4 KiB. | `bao_forbidden.h:24-29`, `BAO1X_ERRATA_AND_ISSUES.md` P0-1 |
| **EVC (Event Controller)** | `0x4004_4000..=0x4004_4FFF` | Routes UDMA/peripheral events directly to RRC tamper / OWC triggers. | `evc.md:11,49-53`, `BAO1X_ERRATA_AND_ISSUES.md` P0-4 |
| **QFC (Quad/Octal Flash)** | `0x4001_0000..=0x4001_0FFF` | Unbonded on Dabao WLCSP-71 (`pmu.md:81`) and **clock-gated OFF** (`SFR_ACLKGR[4] = 0`, `clocks.rs:125`). Reading a gated APB/AXI peripheral risks bus hang. | `pmu.md:81`, `clocks.rs:125` |
| **BIO `BLEP-003` Write-Only SFRs** | `0x5012_4084`, `0x5012_4088`, `0x5012_40A0`, `0x5012_40A4`, `0x5012_40E0..=0x5012_40FC` | `SFR_DBG_PADOUT`, `SFR_DBG_PADOE`, `SFR_MEM_GUTTER`, `SFR_PERI_GUTTER`, `SFR_FILTER_{BASE,BOUNDS}_{0..3}` lack readback mux wiring (`bio_bdma.sv:465-500`) → garbage/UB. | `bio_bdma.sv:465-500,553-563,620`, `BLEP-003` |
| **BIO Destructive FIFO Reads** | `0x5012_4020..=0x5012_402C`, `0x5012_9000..=0x5012_CFFF` | Reading `SFR_RXF0..3` pops entries out of active BIO FIFOs (`bio_bdma.sv:517-520`). | `bio_bdma.sv:517-520` |
| **RRAM `boot0` / `boot1`** | `0x6000_0000..=0x6005_FFFF` | Bootchain partition; blacklisted by `bao_forbidden.h:47-48` & `audit_addresses.py:38`. | `bao_forbidden.h:47-48` |
| **RRAM OWC / ACL / Slots / IFR** | `0x603D_A000..=0x6040_03FF` | Security-critical monotonic counters, ACLs, sealed slots (`COREUSER` locked by `boot1`), and factory IFR. Never read from public telemetry. | `bao_forbidden.h:39-44`, `boot1/src/secboot.rs:142` |
| **AORAM Erratum Words** | `0x5030_0000..=0x5030_001F`, `0x5030_2000..=0x5030_201F` | Hardware soft-reset corruption erratum. | `system-control.md:35-39` |
| **SCE Crypto & TRNG** | `0x4002_0000..=0x4003_FFFF` | Never expose raw TRNG entropy, SCE keys, or SCERAM state on `/status`. | Hard Safety Rule #3 |
| **Sensitive CPU / DMA Pointers** | CSRs `satp`, `mtvec`, `mepc`, `stvec`, `mscratch`, `sscratch`, `mtval`, `stval`; USB `DCBAPLO/HI`, `ERSTBALO/HI`, `ERDPLO/HI` | Would leak memory layout / stack / heap / IFRAM DMA pointers to untrusted HTTP clients. | Hard Safety Rule #3 |

---

## 1. Executive Summary: Verified Availability Matrix

| Subsystem | Available in Silicon? | Read-Only / Side-Effect Free? | Key Metrics Exposed | Critical Caveat |
| :--- | :---: | :---: | :--- | :--- |
| **VexRiscv `mcycle` / `minstret`** | **YES (64-bit HW)** | **YES** | Live CPU cycles, retired instructions, **exact milli-IPC**, CPU active/idle duty cycle | Use atomic `hi-lo-hi` 32-bit CSR read loop |
| **VexRiscv `mhpmcounter3..31`** | **NO (0 HPMs)** | N/A | **None** (do not read!) | Reading `0xB03..0xB1F` traps with **Illegal Instruction (`mcause=2`)** |
| **VexRiscv ID & Cache CSRs** | **YES** | **YES** | `mvendorid=1`, `marchid=2`, `mimpid=3`, `mhartid=0`, `misa`, `0xCC0` D-cache info (`16 KiB / 32 B`) | `riscv.md:26` erroneously says "4k"; RTL proves **16 KiB** |
| **CGU Frequency Meters** | **YES (8× 16-bit HW)** | **YES** | Live measured **FCLK, CLKPKE, CLKAO, CLKAORAM, OSC32M, XTAL48M, PLL0, PLL1** (MHz) + `FSVLD[7:0]` | `clock-generation.md:357` says `0x0F`, RTL proves 8-bit `fsvld[7:0]` |
| **CGU Bus Dividers & Gates** | **YES** | **YES** | Derived **ACLK, HCLK, ICLK, PCLK, PERCLK** MHz + peripheral gate mask (`UDC`/`BIO`/`QFC`) | Check `CGUICLKGR[4]` (`UDC`) and `[7]` (`BIO`) before reading those peripherals |
| **QFC Status** | **NO on Dabao** | **NO (clock-gated)** | None | Unbonded on WLCSP-71 Dabao & `CGUACLKGR[4]=0` |
| **On-Die ADC Temp Sensor** | **YES (10-bit SARADC)** | **NO (active uDMA)** | Die junction temperature **-40°C..+125°C** (`0.1°C` fixed-point, `0.6°C` res, `±4°C` acc) | Requires `UDMA_CG_ADC` + 120 µs power-on + dummy read + IFRAM DMA buffer (opt-in sampler, NOT in passive RO poll) |
| **Internal Voltage ADC (`VDD85`/`VDD33`)** | **NO** | N/A | External `PA04..PA07` only (`0.3..1.0 V`) | No internal supply rail mux into SARADC |
| **PMU Regulators & Trim** | **YES** | **YES** | `PMU_SR[4:0]` rail-ready, `PMU_FR[4:0]` brownout flags, nominal `VDD85D`/`VDD85A` LDO target mV | Exact match to `pmu.md:538-573` trim table in integer math |
| **Watchdog (`WDT`)** | **YES** | **YES** | `WDT_LOAD`, `WDT_VALUE` remaining ms, `WDT_CONTROL` enabled/reset-en, `WDT_RAWINTSTAT` 1st-timeout flag, `WDT_LOCK` | Clocked at `PCLK = ACLK / 8 = 43.75 MHz`; 2× expiry for hard reset |
| **Reset Reason (`RCU`)** | **YES** | **YES** | `RCUSRCFR[8:0]` (POR/chip, VD, sec, SW chip, XRST pad, sys, CMS, WDT, SW core) | Ignore reserved bits `[15:9]` |
| **`TickTimer` & `RTC`** | **YES** | **YES** | 64-bit 1 ms uptime (`TICKTIMER_TIME1/0`) + 32-bit 1 Hz `RTC_DR` & `RTC_CR[0]` | Never write `RTC_CR[0]` while running (resets counter!) |
| **BIO-BDMA Safe Status** | **YES** | **YES** | `SFR_CFGINFO` (`0x1000_0408`), `SFR_CTRL` running cores, `SFR_CONFIG` filter-enabled audit, `SFR_FLEVEL` 4× FIFO depths, `SFR_EVENT_STATUS`, `SFR_DBG0..3` PCs & trap bits | Strict blacklist on `BLEP-003` WO SFRs and destructive `SFR_RXF0..3` |
| **Corigine USB-HS Status** | **YES** (when clocked) | **YES** | `DEVCAP`, `USBSTS` (halted/syserr/eint/idle), `PORTSC` (connected, VBUS, link state, **480 Mbps HS vs 12 Mbps FS**), `EPENABLE`, `EPRUNNING` | Guard reads with `CGUICLKGR[4] != 0` |
| **Silicon Stepping (`A0` vs `A1`)** | **NO safe RO reg** | **NO (touches `RRC`!)** | Must be supplied as build/config metadata from `boot1 audit` | `boot1/src/audit.rs:46-64` probes `RRC_CR` — **FORBIDDEN** at runtime! |

---

## 2. VexRiscv CPU CSRs (Verified Against `VexRiscv_CramSoC.v`)

Audited directly from `/tmp/bao-bsp-recon/baochip-1x/VexRiscv/GenCramSoC.scala:85-195` (`CsrPluginConfig.linuxFull`, `DBusCachedPlugin(csrInfo = true)`, `ExternalInterruptArrayPlugin`) and the synthesized netlist `/tmp/bao-bsp-recon/baochip-1x/VexRiscv/VexRiscv_CramSoC.v:7170-9050`.

### 2.1 Complete Verified Hardware CSR Inventory (Exactly 37 Decoded CSRs)

| CSR Address | Name | Access | RTL Value / Semantics | Safe for Telemetry? |
| :---: | :--- | :---: | :--- | :---: |
| `0xB00` / `0xB80` | `mcycle` / `mcycleh` | M-RW | 64-bit `CsrPlugin_mcycle` (`VexRiscv_CramSoC.v:7833`): unconditionally `+1` every `ACLK` cycle | **YES** (primary cycle counter) |
| `0xB02` / `0xB82` | `minstret` / `minstreth` | M-RW | 64-bit `CsrPlugin_minstret` (`VexRiscv_CramSoC.v:7835`): `+1` whenever `writeBack_arbitration_isFiring` | **YES** (primary retired-insn counter → **live IPC**) |
| `0xC00` / `0xC80` | `cycle` / `cycleh` | U/S/M-RO | Read-only user/supervisor mirror of `CsrPlugin_mcycle[63:0]` | **YES** (safe in U/S-mode too) |
| `0xC02` / `0xC82` | `instret` / `instreth` | U/S/M-RO | Read-only user/supervisor mirror of `CsrPlugin_minstret[63:0]` | **YES** (safe in U/S-mode too) |
| `0xF11` | `mvendorid` | M-RO | Hardwired `0x0000_0001` (`VexRiscv_CramSoC.v`: `csr_3857`) | **YES** |
| `0xF12` | `marchid` | M-RO | Hardwired `0x0000_0002` (`VexRiscv_CramSoC.v`: `csr_3858`) | **YES** |
| `0xF13` | `mimpid` | M-RO | Hardwired `0x0000_0003` (`VexRiscv_CramSoC.v`: `csr_3859`) | **YES** |
| `0xF14` | `mhartid` | M-RO | Hardwired `0x0000_0000` (`VexRiscv_CramSoC.v`: `csr_3860`) | **YES** |
| `0x301` | `misa` | M-RW | Reset `0x4000_0000` (`base=2'b01` RV32, `extensions=26'h0`, `VexRiscv_CramSoC.v:7651-7652`) | **YES** |
| `0xCC0` | `dcache_info` *(custom)* | U/S/M-RO | Hardwired `0x0200_1000` (`bits[12:0]=0x1000` = 4096 B/way, `bits[25:20]=0x20` = 32 B/line; 4 ways = **16 KiB D$**; `GenCramSoC.scala:114,131`) | **YES** (proves 16 KiB D$, correcting `riscv.md:26`) |
| `0xBC0` / `0xFC0` | `ext_irq_mask` / `ext_irq_pending` | M-RW / M-RO | `ExternalInterruptArrayPlugin` 32-bit machine IRQ mask & pending (`GenCramSoC.scala:184-189`) | Optional (internal diag) |
| `0x9C0` / `0xDC0` | `sext_irq_mask` / `sext_irq_pending` | S-RW / S-RO | Supervisor external IRQ mask & pending | Optional (internal diag) |
| `0x300,302..305,340..344,100,104,105,140..144,180` | `mstatus`, `medeleg`, `mideleg`, `mie`, `mtvec`, `mscratch`, `mepc`, `mcause`, `mtval`, `mip`, `sstatus`, `sie`, `stvec`, `sscratch`, `sepc`, `scause`, `stval`, `sip`, `satp` | M/S-RW | Trap/MMU state | **DO NOT EXPOSE** on `/status` (leaks addresses/MMU layout) |

### 2.2 Verified ABSENCE of HPM Counters & PMP
- **`mhpmcounter3..31` (`0xB03..0xB1F`, `0xB83..0xB9F`), `mhpmevent3..31` (`0x323..0x33F`), `hpmcounter3..31` (`0xC03..0xC1F`), `mcountinhibit` (`0x320`), `mcounteren` (`0x306`), `scounteren` (`0x106`)**: **DO NOT EXIST** in `VexRiscv_CramSoC.v` (0 hits). Attempting `csrr` raises an **Illegal Instruction exception (`mcause = 2`)**.
- **Atomic 64-bit Read Loop**: Because RV32 reads `mcycleh`/`mcycle` in two instructions, always read `hi1 = mcycleh; lo = mcycle; hi2 = mcycleh; if hi1 != hi2 { retry }` (bounded retry cap e.g. 4 iterations for host mock safety). Same for `minstreth`/`minstret`.

---

## 3. CGU Hardware Frequency Meters, Bus Dividers & QFC (`0x4004_0000`)

Audited directly from `sysctrl.sv:643-653, 819-887`, `freqmeter.sv:18-63`, `apb_sfr.sv:336-358`, `clock-generation.md:67-413`, and silicon-tested `dabao-sdk/src/bao1x/hardware_pke/pke.c:166-182`.

### 3.1 Verified Frequency Meter RTL Wiring (`sysctrl.sv:643-653, 849-851`)

```systemverilog
freqmeter #(.FSCNT(8)) cgufs (
    .clk      (clksys),
    .interval (fsintv), // CGU_FSCR @ 0x4004_0054 (set to 48 for 48 MHz XTAL)
    .clkin    ({fclk, clkpke, aoclk, clkaoram, clkosc, clk32m, clkpll0, clkpll1}),
    .fsvld    (fsvld),  // bit[7:0] @ 0x4004_0050
    .fsfreq   (fsfreq)  // bit[7:0][15:0] @ 0x4004_0040..0x4004_004C
);
```

- **Clock signal naming nuance (`sysctrl.sv:255-261`)**: `clkosc` is internal `OSC_32M` (32 MHz RC oscillator), while `clk32m` is buffered external **`clkxtl` (48 MHz XTAL)**!
- **`PRECNT = 4` (`freqmeter.sv:21, 58`)**: The hardware counts over `4 × interval` cycles of `clksys` and divides by `4`, so:
  $$\text{freq}_{\text{MHz}} = \left\lfloor \frac{\text{raw}_{16} \times \text{clksys}_{\text{MHz}}}{\text{CGU\_FSCR}} \right\rfloor$$
  When `CGUSEL1[0] == 1` (XTAL 48 MHz) and `CGU_FSCR == 48` (set by `init_clock_asic()` in `clocks.rs:134` and `bao1x-boot-rt/src/clocks.rs`), `clksys_mhz / fscr == 1`, so every 16-bit `FSFREQ` halfword reads **directly in integer MHz**!
- **Doc vs RTL correction (`CGU_FSVLD`)**: `clock-generation.md:357` states `0x0F = valid`, but `sysctrl.sv:850` instantiates `apb_sr #(.A('h50), .DW(8))` matching all 8 clocks in `clkin[7:0]`:
  - bit 7 = `FCLK`, bit 6 = `CLKPKE`, bit 5 = `CLKAO`, bit 4 = `CLKAORAM`, bit 3 = `OSC_32M`, bit 2 = `XTAL_48M`, bit 1 = `PLL0`, bit 0 = `PLL1`.

### 3.2 Safe Read-Only CGU Register Map (`HW_SYSCTRL_BASE = 0x4004_0000`)

| Register | Physical Address | Bits | Access | Description & Units |
| :--- | :---: | :--- | :---: | :--- |
| `CGUSEL0` | `0x4004_0010` | `[0]` `nm` | R/W (RO read) | `0` = `clksys`, `1` = `clkpll0` drives `clktop` |
| `CGUFD_FCLK` | `0x4004_0014` | `[7:0]` `fd` | R/W (RO read) | `FCLK` normal divider (`(fd + 1) / 256` of `clktop`) |
| `CGUFD_ACLK` | `0x4004_0018` | `[7:0]` `fd` | R/W (RO read) | `ACLK` (CPU) normal divider (`0x7F` = `/2` → 350 MHz @ 700 MHz `clktop`) |
| `CGUFD_HCLK` | `0x4004_001C` | `[7:0]` `fd` | R/W (RO read) | `HCLK` (AHB) normal divider (`0x3F` = `/4` → 175 MHz) |
| `CGUFD_ICLK` | `0x4004_0020` | `[7:0]` `fd` | R/W (RO read) | `ICLK` (IFRAM/UDC/BIO) normal divider (`0x1F` = `/8` → 87.5 MHz) |
| `CGUFD_PCLK` | `0x4004_0024` | `[7:0]` `fd` | R/W (RO read) | `PCLK` (SYSCTRL/WDT/DUART) normal divider (`0x0F` = `/16` → 43.75 MHz) |
| `CGUSEL1` | `0x4004_0030` | `[0]` `sel` | R/W (RO read) | `clksys` source: `0` = internal 32 MHz OSC, `1` = 48 MHz XTAL |
| `CGUFD_PKECLK` | `0x4004_0034` | `[7:0]` `fd` | R/W (RO read) | `PKECLK` divider off `PLL1` |
| `CGUFD_PER` | `0x4004_003C` | `[7:0]` `fd2`, `[23:16]` `fd0` | R/W (RO read) | `PERCLK = (clktop / 2) * (fd2 + 1) / ((fd0 + 1) * 256)` |
| `CGU_FSFREQ0` | `0x4004_0040` | `[31:16]` `FCLK`, `[15:0]` `CLKPKE` | **RO** | Hardware frequency meter word 0 |
| `CGU_FSFREQ1` | `0x4004_0044` | `[31:16]` `CLKAO`, `[15:0]` `CLKAORAM` | **RO** | Hardware frequency meter word 1 |
| `CGU_FSFREQ2` | `0x4004_0048` | `[31:16]` `OSC_32M`, `[15:0]` `XTAL_48M` | **RO** | Hardware frequency meter word 2 |
| `CGU_FSFREQ3` | `0x4004_004C` | `[31:16]` `PLL0`, `[15:0]` `PLL1` | **RO** | Hardware frequency meter word 3 |
| `CGU_FSVLD` | `0x4004_0050` | `[7:0]` valid bitmask | **RO** | Per-channel frequency meter valid bits |
| `CGU_FSCR` | `0x4004_0054` | `[15:0]` reference interval | R/W (RO read) | Reference ticks in MHz (`48` when on XTAL) |
| `CGUACLKGR` | `0x4004_0060` | `[4]` QFC, `[5]` Mbox | R/W (RO read) | ACLK peripheral sub-gates |
| `CGUHCLKGR` | `0x4004_0064` | `[0]` SCE, `[4]` MDMA | R/W (RO read) | HCLK peripheral sub-gates |
| `CGUICLKGR` | `0x4004_0068` | `[4]` UDC, `[7]` BIO_BDMA | R/W (RO read) | ICLK peripheral sub-gates (**MUST check before reading USB/BIO!**) |
| `CGUPCLKGR` | `0x4004_006C` | `[7]` Mesh | R/W (RO read) | PCLK peripheral sub-gates |

> **Important `bao_forbidden.h` Note**: `dabao-sdk` blocks application code from touching `0x4004_0000..0x4007_FFFF` directly and exposes whitelisted driver exceptions (`BAO_EXCEPTIONS`, including `0x4004_0040..0x4004_0050` frequency sensors, `0x4004_1000..0x4004_1014` WDT, `0x4006_1000..0x4006_101C` RTC). In `bao-httpd`, `bao1x-telemetry` operates as a privileged HAL/driver crate (same trust level as `bao1x-boot-rt`) and strictly excludes `RRC` (`0x4000_0000..0x4000_FFFF`) and `EVC` (`0x4004_4000..0x4004_4FFF`).

### 3.3 QFC (`0x4001_0000`) Disposition
- **Not bonded on Dabao WLCSP-71** (`pmu.md:81`: `QFC | VDDIO | (unavailable)`) and explicitly **clock-gated OFF** by `init_clock_asic()` (`CGUACLKGR = 0x00`, `clocks.rs:125`).
- **Recommendation**: Expose only the single clock-gate status bit `CGUACLKGR[4]` (`qfc_clock_enabled`). **Never** read `0x4001_0000..0x4001_0FFF` in telemetry.

---

## 4. On-Die ADC Temperature Sensor, Voltage Monitors & PMU (`0x5011_4000`, `0x4006_0000`, `0x4005_3000`)

### 4.1 Internal Temperature Sensor vs. Supply Voltage Channels
1. **Die Junction Temperature Sensor — EXISTS!** (`ch04-00-adc.md:9-19, 75-113`, `bao1x-hal/src/udma/adc.rs:1-493`, `dabao-sdk/src/bao1x/hardware_adc/adc.c:136-175`):
   - 10-bit SARADC (`0..=1023`), range **-40°C to +125°C**, typical resolution **0.6°C**, accuracy **±4°C**, bandgap reference `VBG = 1.208 V`.
   - **Active uDMA peripheral (NOT passive read-only)**: Requires enabling `UDMA_CTRL_CG[19]` (`0x5010_0000 |= 1 << 19`), executing the analog power-on sequence with settling delays (`t1 >= 10 µs`, `t2 >= 0 µs`, `t3 >= 90 µs`), and enqueueing a 32-bit uDMA RX transfer into an uncached IFRAM buffer (`0x5000_0000..0x5003_FFFF`).
   - **Channel-switch dummy read (`boot1/src/repl.rs:1175`)**: Discard the first conversion after enabling/switching mux source; average `N = 8` samples for stability.
   - **Clock divider note (doc vs silicon)**: `ch04-00-adc.md:176` documents a 16 MHz base, whereas BOTH silicon-tested drivers (`bao1x-hal/src/udma/adc.rs:254-258` and `dabao-sdk/adc.c:49-63`) divide **`perclk` (`~100 MHz`)** via `adc_clk = perclk / (2 * fd)` targeting `1 MHz` (`fd = 50` @ 100 MHz `perclk`, safely within `0.2..1.6 MHz`). **`[OPEN CHECK]`** verify live Dabao temperature reading at `fd = 50` matches room-temp + self-heating (~30–50°C).
   - **Exact Zero-Float Calibration Formula** (`bao1x-hal/src/udma/adc.rs:483-488`, verified against all 34 rows of `ch04-00-adc.md:79-112`, max residual `0.6°C`):
     ```rust
     // Returns temperature in tenths of °C (e.g., 253 => 25.3 °C)
     let temp_tenths_c: i16 = 3287 - ((raw as i32 * 587_745 + 50_000) / 100_000) as i16;
     ```
     Sanity bounds: `raw ∈ 340..=640` corresponds to `+128.9°C..-47.5°C`; values `0` or `1023` indicate uninitialized/saturated ADC.
2. **Internal Supply Voltage ADC (`VDD85` / `VDD33` / Bandgap) — DOES NOT EXIST**:
   - `ADC_CR_CFG.adc_sel[25:24]` supports ONLY `00` (internal temperature sensor) and `01` (external analog pins `PA04..PA07`, `0.3–1.0 V` input range). There is no internal ADC mux channel for `VDD85`, `VDD25`, or `VDD33`.

### 4.2 Safe Read-Only Power & Voltage Telemetry (`PMU @ 0x4006_0000`)

Even without an internal supply ADC, Baochip-1x provides **zero-side-effect read-only power-rail status & nominal LDO target registers** (`pmu.md:254-573`, `ao_sysctrl.sv:388-400`):

| Register | Physical Address | Bits | Access | Description |
| :--- | :---: | :--- | :---: | :--- |
| `PMU_CR` | `0x4006_0010` | `[0]` `VR85D_HI` (`0`=0.80V, `1`=0.95V), `[1]` `VR85A_HI`, `[4]` `VR85D_EN`, `[5]` `VR85A_EN`, `[6]` `VR25_EN` | RO read | Active-mode regulator range & enable state |
| `PMU_TRM0` | `0x4006_0020` | `[2:0]` `VDDAO_TRIM`, `[7:3]` `VR85D_TRIM` (5-bit), `[12:8]` `VR85A_TRIM` (5-bit) | RO read | Active-mode LDO trim settings (`init_clock_asic()` writes `0x0842_1290` → ~810 mV at 700 MHz) |
| `PMU_SR` | `0x4006_0038` | `[0]` `POR_RDY` (>1.3V), `[1]` `VR85D_RDY`, `[2]` `VR85A_RDY`, `[3]` `VR25_RDY`, `[4]` `BG_RDY` | **RO** | Real-time supply regulator & bandgap ready status (`0x1F` = all rails OK) |
| `PMU_FR` | `0x4006_003C` | `[4:0]` sticky brownout/under-voltage flags (`POR`, `VR85D`, `VR85A`, `VR25`, `BG`) | RO read (W1C) | Any bit = `1` means that rail dipped below threshold since POR |

**Exact Integer Nominal `VDD85` Target Formula** (matches all 32 rows of `pmu.md:540-573` to `0 mV` error):
```rust
let voutp60_mv: u32 = 520 + 5 * (trim5 as u32);
let vdd85_mv: u16 = if hi_mode { (voutp60_mv * 950 / 600) as u16 } else { (voutp60_mv * 800 / 600) as u16 };
// Example: trim5 = 16 (0b10000) => voutp60 = 600 mV => 800 mV (lo) / 950 mV (hi)
// Example: boot1/clocks.rs 700 MHz (0x0842_1290): VR85D trim = (0x90 >> 3) & 0x1F = 18 => 610 mV => 813 mV
```

### 4.3 Safety Environment Sensors (`SENSORC @ 0x4005_3000`) — Optional
- `SENSORC.CR_VDSR` (`0x4005_3008`, `[5:0]`, `apb_sr` RO): Real-time 6-channel voltage detector alarms (`VDD09L` <0.66V, `VDD09H` >1.08V, `VDD25L` <2.2V, `VDD25H` >2.82V, `VDD33L` <2.5V, `VDD33H` >4.0V).
- `SENSORC.CR_LDSR` (`0x4005_3014`, `[1:0]`, `apb_sr` RO): Dual corner light detectors.
- **`[OPEN CHECK]`**: `sensorc.sv:69,73` are pure `apb_sr` read-only registers with zero side effects in RTL, but `dabao-sdk` does not include `0x4005_3000` in `BAO_EXCEPTIONS`. `bao1x-telemetry` therefore keeps `SENSORC` reads **disabled by default** (behind opt-in config) until verified on live Dabao silicon.

---

## 5. Watchdog (`WDT`), Reset Reason (`RCU`), `TickTimer` & `RTC`

### 5.1 ARM CMSDK APB Watchdog (`HW_WDT_BASE = 0x4004_1000`)
Verified in `bao1x-hal/src/wdt.rs:10-120`, `system-control.md:509-590`, and `bao1x-boot-rt/src/wdt.rs`:
- **Clock**: `PCLK = ACLK / 8 = 43.75 MHz` (default 700 MHz `FCLK` / 350 MHz `ACLK`).
- **Two-timeout behavior**: 1st expiry latches `WDT_RAWINTSTAT[0] = 1`; 2nd expiry asserts `WDOGRES` hard hardware reset.

| Register | Physical Address | Bits | Access | Description |
| :--- | :---: | :--- | :---: | :--- |
| `WDT_LOAD` | `0x4004_1000` | `[31:0]` | R/W (RO read) | Configured reload ticks (`timeout_ms = load * 1000 / pclk_hz`) |
| `WDT_VALUE` | `0x4004_1004` | `[31:0]` | **RO** | Current down-counter ticks remaining until next expiry |
| `WDT_CONTROL` | `0x4004_1008` | `[0]` `INTEN`, `[1]` `RESEN` | R/W (RO read) | `0b11` = counter running + hardware reset armed |
| `WDT_RAWINTSTAT` | `0x4004_1010` | `[0]` `RIS` | **RO** | `1` = first timeout expired (warning: half budget gone!) |
| `WDT_MASKINTSTAT` | `0x4004_1014` | `[0]` `MIS` | **RO** | Masked interrupt status (`RIS & INTEN`) |
| `WDT_LOCK` | `0x4004_1C00` | `[0]` `LOCKED` | R/W (RO read) | `0` = unlocked, `1` = write-protected |

### 5.2 Reset Source Flag Register (`RCUSRCFR @ 0x4004_0088`)
Verified in `sysctrl.sv:788-805, 873` and `system-control.md:465-491`:
- **Valid bits `[8:0]` only** (mask with `0x01FF`; ignore reserved bits `[15:9]`):
  - `[0]` `corereset_sw` (`RCURST1`), `[1]` `wdtresetn` (**Watchdog reset!**), `[2]` `cmsresetn`, `[3]` `sysresetn`, `[4]` `padresetn` (`XRSTn`), `[5]` `sysreset_sw` (`RCURST0`), `[6]` `secresetn` (security warning), `[7]` `vdresetn` (voltage detector), `[8]` `chipresetn` (POR/chip reset).

### 5.3 `TickTimer` (`0xE001_B000`) & `RTC` (`0x4006_1000`)
- **`TICKTIMER_TIME1` (`0xE001_B004`) / `TICKTIMER_TIME0` (`0xE001_B008`)**: 64-bit monotonic ms counter (`ticktimer.md:23-61`). Read with atomic `hi-lo-hi` loop (`TIME1`, `TIME0`, `TIME1`).
- **`TICKTIMER_CLOCKS_PER_TICK` (`0xE001_B020`)**: Configured `ACLK` ticks per `TickTimer` increment (`aclk_hz / 1000` for 1 ms ticks).
- **`RTC_DR` (`0x4006_1000`, RO)** & **`RTC_CR` (`0x4006_100C`, `[0]` = enabled)**: 32-bit 1 Hz AO counter (`system-control.md:75-124`). Strictly read-only — **NEVER write `RTC_CR[0]` while running**, as hardware resets the counter to 0!

---

## 6. BIO-BDMA Safe Read-Only Status (`HW_BIO_BDMA_BASE = 0x5012_4000`)

Verified directly against `bio_bdma.sv:465-563` and `ch02-00-bio-overview.md:690-1273`.
**Precondition**: Only read BIO registers if `CGUICLKGR[7]` (`Bio_bdma` clock gate, `0x4004_0068`) is `1`.

| Register | Physical Address | Bits | Access | Telemetry Meaning |
| :--- | :---: | :--- | :---: | :--- |
| `SFR_CTRL` | `0x5012_4000` | `[3:0]` `EN` | R/W (RO read) | Bitmask of currently enabled/running BIO cores (`0..3`) |
| `SFR_CFGINFO` | `0x5012_4004` | `[7:0]` rev (`8`), `[15:8]` cores (`4`), `[31:16]` IMEM bytes (`4096`) | **RO** | Hardware sanity fingerprint (`0x1000_0408`) |
| `SFR_CONFIG` | `0x5012_4008` | `[7]` `DISABLE_FILTER_MEM`, `[6]` `DISABLE_FILTER_PERI`, `[9:8]` CDC mode | R/W (RO read) | **Security invariant check**: bit 7 MUST be `0` (`BLEP-002` — bit 7 disables BOTH DMA filters!) |
| `SFR_FLEVEL` | `0x5012_400C` | `[3:0]` FIFO0, `[7:4]` FIFO1, `[11:8]` FIFO2, `[15:12]` FIFO3 | **RO** | Live queue depth (`0..=8`) of each 32-bit HW FIFO |
| `SFR_EVENT_STATUS` | `0x5012_4040` | `[31:24]` FIFO level flags, `[23:0]` SW/DMA events | **RO** | Current 32-bit shared BIO event bitmap |
| `SFR_DBG0..3` | `0x5012_4090..=0x5012_409C` | `[11:0]` `DBG_PC` (approx PC), `[12]` **`TRAP`** | **RO** | Per-core PC & fault/trap latch (note `TRAP` is **bit 12**, `bio_bdma.sv:556-559`) |

**Explicitly Blacklisted BIO Offsets (NEVER read)**:
- `0x5012_4020..0x5012_402C` (`SFR_RXF0..3`): Destructive FIFO pop.
- `0x5012_4084`, `0x5012_4088`, `0x5012_40A0`, `0x5012_40A4`, `0x5012_40E0..0x5012_40FC`: `BLEP-003` write-only registers (not wired to `apb.prdata` in `bio_bdma.sv:465-500`).

---

## 7. Corigine USB 2.0 HS UDC Safe Read-Only Status (`0x5020_2400`)

Verified against `ch05-00-usb.md:375-534`, `xous-core/libs/bao1x-hal/src/usb/utra.rs:3-102`, and `crates/bao1x-usb-hs/src/regs.rs:28-64`.
**Precondition**: Only read USB registers if `CGUICLKGR[4]` (`UDC` clock gate, `0x4004_0068`) is `1`.

| Register | Physical Address | Bits | Access | Telemetry Meaning |
| :--- | :---: | :--- | :---: | :--- |
| `DEVCAP` | `0x5020_2400` | `[7:0]` version, `[11:8]` EP IN count, `[15:12]` EP OUT count | **RO** | Controller interface version & EP count |
| `USBSTS` | `0x5020_2424` | `[0]` `HALTED`, `[2]` `SYS_ERR`, `[3]` `EINT`, `[12]` `IDLE` | RO read | Controller liveness, error, and IRQ-wedge (`EINT=1`) visibility |
| `PORTSC` | `0x5020_2430` | `[0]` `CCS` (connected), `[3]` `PP` (VBUS), `[4]` `PR` (reset), `[8:5]` `PLS` (link state, `0=U0`), `[13:10]` `SPEED` (`0=none`, `1=FS 12 Mbps`, `3=HS 480 Mbps`) | RO read | Live USB link status & negotiated speed (480 Mbps vs 12 Mbps) |
| `EPENABLE` | `0x5020_2460` | `[31:2]` configured PEI bitmap | RO read (RW1C) | Enabled physical endpoints |
| `EPRUNNING` | `0x5020_2464` | `[31:2]` running PEI bitmap | **RO** | Active (non-halted, non-stopped) physical endpoints |

*Privacy exclusion*: `DCBAPLO/HI` (`0x28/0x2C`), `ERSTBALO/HI` (`0x110/0x114`), and `ERDPLO/HI` (`0x118/0x11C`) hold IFRAM DMA physical pointers and are **never** read or exported by telemetry.

---

## 8. Silicon Stepping (`A0` vs `A1`) & Board / Bootchain Identity

1. **Silicon Stepping (`A0` vs `A1`) CANNOT Be Probed Safely at Runtime**:
   - Audited in `/tmp/bao-bsp-recon/xous-core/bao1x-boot/boot1/src/audit.rs:44-64`: Baochip-1x has **no dedicated read-only silicon revision register**. `boot1`'s `detect_stepping()` writes and reads back `RRC_CR` (`0x4000_0000`) to test whether bit 12 is one-way (`A1`) or clearable (`A0`).
   - Touching `0x4000_0000..0x4000_FFFF` violates **Hard Safety Rule #1** (`bao_forbidden.h:8`).
   - **Design**: `ChipTelemetrySnapshot` carries an operator/build-configured `SiliconStepping` enum (`Unknown` / `A0` / `A1`) populated from the Phase-1 `boot1 audit` log on `ravenna.andres.systems` — **zero runtime `RRC` reads**.
2. **`boot1` Semver & Board Type**:
   - `boot1` semver is compiled into `boot1`'s `.rodata` (`0x6002_0000..0x6005_FFFF`), and `BoardTypeCoding` lives in RRAM OWC (`0x603D_A000..0x603D_BFFF`). Both regions are explicitly blacklisted for application code by `bao_forbidden.h:39-48` and `audit_addresses.py:38-39`.
   - **Design**: Do **not** read RRAM `< 0x6006_0000` or `>= 0x603D_A000` at runtime. Safe silicon identity comes strictly from VexRiscv CSRs (`mvendorid`/`marchid`/`mimpid`/`mhartid`/`dcache_info`), `BIO_BDMA_SFR_CFGINFO`, and `USB DEVCAP`, supplemented by compile-time firmware version & board metadata.

---

## 9. Open Checks for Live Dabao Silicon (`ravenna.andres.systems`)

- **`[OPEN CHECK 1]`**: Verify live `CGU_FSVLD` bitmask and `CGU_FSFREQ0..3` readings after `bao1x-boot-rt::early_init(true)` (expect `FCLK = 700 MHz`, `PLL0 = 700 MHz`, `XTAL = 48 MHz`, `OSC ≈ 32 MHz`, `FSVLD` bits set).
- **`[OPEN CHECK 2]`**: Verify `AdcTempSampler` with `fd = 50` (`perclk = 100 MHz`) and 8-sample average yields realistic die temperature (expected ~30–55°C in room ambient).
- **`[OPEN CHECK 3]`**: Verify `mcycle` / `minstret` delta over a known 1-second `TickTimer` window yields `d_cycle ≈ 350_000_000` (at 350 MHz `ACLK`) and realistic VexRiscv scalar IPC (`~400–850` milli-IPC).
- **`[OPEN CHECK 4]`**: Record `boot1 audit` output (`Stepping: A0` vs `A1`, `Semver`, `BoardType: Dabao`) during Phase-1 reconnaissance and wire into firmware build metadata.
