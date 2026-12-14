# Baochip-1x BIO Subsystem: RTL-vs-Documentation and RTL-vs-RISC-V Errata

This catalog records every place where the fabricated Baochip-1x BIO RTL
(`bio_bdma.sv`, `picorv32.v`, `regfifo.v`, `pio_divider.v`, and `lib/axil_*.v` in
`baochip-1x` @ `86d5293` / `tapeout-a1`, silicon configuration `REGISTER_RAM`,
`PIPELINE_AXI_RD`, `ENABLE_MUL` defined; `USE_OSS_BRIDGE`, `PIPELINE_AXI_WR`,
`FPGA`, `SIM` undefined) diverges from the BIO documentation
(`docs/src/ch02-00-bio-overview.md`, `bio-sim/sw/README.md`), from `bio-sim`'s
errata checker (`sw/bio_errata_check.py`), or from stock RV32I / `Kraken.RISCV`.

Line numbers refer to the public RTL files at `baochip-1x` @ `86d5293`.
The `BioMachine` specification follows the RTL truth recorded here.

---

## E1. Phantom `rs1` on 32-bit `LUI`, `AUIPC`, and `JAL` (`BUG 1` + undocumented `x20`/`x30` cases)

- **RTL:** `picorv32.v:938` (`decoded_rs1 <= mem_rdata_latched[19:15]` for every 32-bit
  instruction), `picorv32.v:1461` (`ren1 = resetn && (cpu_state == cpu_state_ld_rs1)`),
  `picorv32.v:1655-1663`, `bio_bdma.sv:2128-2129,2181-2200`.
- **Behaviour:**
  1. **`LUI` and `AUIPC`** enter `cpu_state_ld_rs1`, where `ren1 = 1` and
     `raddr1 = word[19:15]` (bits `[7:3]` of the 20-bit immediate):
     - `word[19:15] ∈ {16..19}`: asserts `regfifo_rd[word[16:15]] = 1`, performing a
       spurious FIFO dequeue (and stalling if that FIFO is empty) — unless clobbered
       by **E3** (`word[24:20] == word[19:15]`).
     - `word[19:15] == 20`: asserts `quanta_rd = 1` → `quanta_halt = 1` (spurious
       quantum halt). **Missed by `bio_errata_check.py:44`**, which checks only
       `range(16, 20)` for `BUG1`.
     - `word[19:15] == 30`: asserts `stalling_for_event` whenever `event_mask != 0`
       and `(event_mask & aggregated_events) == 0`. **Missed by
       `bio_errata_check.py:44`**.
  2. **`JAL`** stays in `cpu_state_fetch` (`picorv32.v:1655-1658`) and never enters
     `cpu_state_ld_rs1`, so `ren1 = 0` throughout `JAL`. Consequently `word[19:15] ∈
     {16..19, 30}` does **not** pop a FIFO or stall on events during `JAL` (the check
     in `bio_errata_check.py:44` is conservatively strict for `JAL`). However,
     `word[19:15] == 20` **does** assert `quanta_rd = 1` → `quanta_halt = 1` because
     `quanta_rd` is not gated by `ren1` (**E2**).
- **`BioMachine`:** Models `raddr1`, `ren1` directly from the raw instruction word for
  `LUI`/`AUIPC`/`JAL`, matching the RTL.

---

## E2. Ungated `quanta_rd` / Phantom `rs2 = 20` — including 16-bit compressed shifts (`BUG 2`)

- **RTL:** `picorv32.v:939` (`decoded_rs2 <= mem_rdata_latched[24:20]`),
  `picorv32.v:1011,1047` (`C.SRLI`, `C.SRAI`, `C.SLLI` set
  `decoded_rs2 <= {mem_rdata_latched[12], mem_rdata_latched[6:2]}`),
  `bio_bdma.sv:2106,2197-2200,2240-2243`.
- **Behaviour:**
  1. In `picorv32_regs_bio`, `raddr1 == 20` or `raddr2 == 20` sets `quanta_rd = 1`
     **unconditionally** (not gated by `ren1`, `ren2`, or `cpu_state`).
  2. Therefore **every** 32-bit instruction with `word[24:20] == 20` (non-R/S/B
     immediates/offsets/shifts as well as R/S/B reading `x20`) or `word[19:15] == 20`
     asserts `quanta_halt = 1`.
  3. **Undocumented compressed-ISA instance:** `C.SLLI rd, 20`, `C.SRLI rd', 20`, and
     `C.SRAI rd', 20` load `decoded_rs2 <= 5'd20`, triggering `quanta_rd = 1` →
     `quanta_halt = 1`. **`bio_errata_check.py:27-29` skips all 16-bit compressed
     instructions and misses this case.**
  4. **Multi-quantum stall on `x20` read vs single-quantum stall on `x20` write:**
     Because `decoded_rs1`/`decoded_rs2` remain latched across every FSM cycle of the
     instruction until the next instruction completes `mem_do_rinst && mem_done`, a
     `quanta_rd` trigger stalls on *every* `core_clk` edge of that instruction
     (multiple quantums), whereas a write to `x20` (`quanta_wr`, gated by `wen` in the
     single `cpu_state_fetch` writeback cycle) stalls for **exactly one** quantum.
- **`BioMachine`:** Models `quanta_rd` as a quantum blocking condition on any
  instruction with `raddr1 == x20 ∨ raddr2 == x20` (including `C.SLLI/SRLI/SRAI` with
  `shamt = 20`), and exposes `bioNoPhantomHazard` for programs free of multi-quantum
  `quanta_rd` stalls. (Confirmed independently by S3 via Yosys equivalence against
  `picorv32_regs_bio`.)

---

## E3. `raddr2` clobbers `regfifo_rd` when `decoded_rs2 == decoded_rs1 ∈ 16..19` and `ren2 == 0`

- **RTL:** `bio_bdma.sv:2171-2262`, specifically lines `2181-2196` (`casez (raddr1)`)
  followed by lines `2224-2239` (`casez (raddr2)`).
- **Behaviour:** In `picorv32_regs_bio`, `casez (raddr1)` assigns
  `regfifo_rd[k] = ren1`, and then `casez (raddr2)` assigns `regfifo_rd[k] = ren2`
  (an overwrite, not `|=`). When an I-type instruction (where `ren2 == 0`: `LOAD`,
  `JALR`, `ADDI`/`SLTI`/`SLTIU`/`XORI`/`ORI`/`ANDI`, `SLLI`/`SRLI`/`SRAI`, `C.SLLI`,
  or phantom-`rs1` `LUI`/`AUIPC`) has `decoded_rs1 == 16 + k` and
  `decoded_rs2 == 16 + k` (i.e., `imm[4:0] == 16 + k` or `shamt == 16 + k`, e.g.
  `lw a0, 16(x16)`, `addi a0, x16, 16`, `c.slli x16, 16`), `regfifo_rd[k]` is
  overwritten to `0`.
- **Consequence:** The FIFO read neither stalls when empty nor pops when non-empty; it
  becomes a non-blocking peek of `regfifo_rdata[k]` (`storage_dat1`).
- **`BioMachine`:** `bioFifoRdMask` implements the exact two-stage RTL assignment.
  (Confirmed independently by S3 via Yosys equivalence against `picorv32_regs_bio`.)

---

## E4. `FENCE` reads `rs1`/`rs2` with `ren2 = 1` and writes `rd`; `FENCE.I` traps

- **RTL:** `picorv32.v:739,1143,1461-1465,1812-1843,1909-1914`.
- **Behaviour:**
  1. `FENCE` (`opcode = 0x0F, funct3 = 0`) is accepted by the decoder, falls through
     `cpu_state_ld_rs1` `default:` into `cpu_state_exec` with `ren1 = 1` and
     `ren2 = 1`, and sets `latched_store <= 1; latched_stalu <= 1`.
  2. Because `word[24:20] = {pred[0], succ[3:0]}`, any `FENCE` with `pred[0] = 1` (the
     `W` bit set) places `decoded_rs2 ∈ 16..31`:
     - `word[24:20] ∈ 16..19` (e.g. `fence rw, w` = `0x0310000f`, `decoded_rs2 = 17`):
       spurious FIFO pop.
     - `word[24:20] == 20` (e.g. `fence w, o` = `0x0140000f`): spurious quantum halt.
     - `word[24:20] == 30` (e.g. `fence w, ior` = `0x01e0000f`): spurious event stall.
     (`fence iorw, iorw` = `0x0ff0000f` has `word[24:20] = 31 = x31` and `rd = rs1 = x0`,
     so it is a safe NOP.)
  3. If `rd ≠ x0` (non-canonical `FENCE`), `latched_store = 1` writes the undefined
     `alu_out_q` (`32'bx` in RTL, `picorv32.v:1322`) to `rd`.
  4. `FENCE.I` (`opcode = 0x0F, funct3 = 1`) is **not** decoded and traps (whereas
     `Kraken.RISCV` executes `FENCE_I` as a NOP).
- **`BioMachine`:** Models `FENCE` read-port side effects (`ren1 = ren2 = true`) and
  traps `FENCE.I`; non-canonical `FENCE` with `rd ≠ x0` is flagged in
  `bioNoPhantomHazard`.

---

## E5. `MUL*` and illegal instructions keep `ren1`/`ren2` high across multiple `cpu_state_ld_rs1` cycles

- **RTL:** `picorv32.v:1461-1465,1511-1518,1673-1701,2750-2818`.
- **Behaviour:**
  1. `MUL`, `MULH`, `MULHSU`, `MULHU` execute via `picorv32_pcpi_fast_mul` while the
     core remains in `cpu_state_ld_rs1` for **4 `core_clk` cycles** (`pcpi_valid`
     asserted on cycle 1; `active[0]` latches `rs1`/`rs2` on cycle 2; `rd` computed on
     cycle 3; `pcpi_ready` asserted on cycle 4). Because `ren1 = ren2 = 1` in every
     `cpu_state_ld_rs1` cycle, a `MUL*` whose `rs1` or `rs2` is a FIFO (`x16..x19`)
     asserts `regfifo_rd` for **4 cycles** (computing the product on entry 0 while
     popping up to 3 additional entries, stalling if the FIFO runs empty). Similarly,
     a `MUL*` reading `x30` (`event_wait`) holds `ren1`/`ren2` high across all 4
     `ld_rs1` cycles, so an event bit cleared mid-multiply re-asserts
     `stalling_for_event` on cycles 2–4.
  2. Non-`ECALL`/`EBREAK` illegal instructions (including `DIV`/`DIVU`/`REM`/`REMU`,
     `CSR*`, `FENCE.I`, `AMO*`) wait **17 `core_clk` cycles** in `cpu_state_ld_rs1`
     for `pcpi_timeout` before entering `cpu_state_trap`, with `ren1 = 1` (and
     `ren2 = 1` whenever none of `is_slli_*`/`is_jalr_*`/`is_lui_*`/`is_lb_*` are set).
     If `decoded_rs1` or `decoded_rs2` lands in `{16..20, 30}`, an illegal instruction
     can pop FIFOs repeatedly or hang in a stall before trapping.
- **`BioMachine`:** Models `MUL*` with single-step operand reads and illegal
  instructions as immediate traps; Tier-1 `bioRefinableInstr` excludes `MUL*` with
  blocking FIFO (`x16..x19`) or event (`x30`) source operands (in addition to `x20`
  via `!bioQuantaRd`), and single-core refinement (`CoreRefinesRel.StepPrecond`) excludes illegal
  instructions with blocking phantom operands via explicit preconditions (`DeviceSafeIllegal`; see
  E16 and the Design Note in `BioMachine.lean`).

---

## E6. `CATCH_MISALIGN = 0`: Misaligned `LH`/`LHU`/`LW`/`SH`/`SW` do not trap

- **RTL:** `bio_bdma.sv:1881`, `picorv32.v:433,459-484,2010-2025,2053-2061`.
- **Behaviour:** Stock RV32I / `Kraken.RISCV` traps (`.gp_unaligned`) on misaligned
  loads/stores. In BIO, `CATCH_MISALIGN = 0`:
  - `LW` / `SW` silently ignore `addr[1:0]` (accessing word `addr & ~3`).
  - `LH` / `LHU` / `SH` silently ignore `addr[0]` (accessing halfword `addr & ~1`).
  - `reg_pc[0]` and `reg_next_pc[0]` are forced to `0` (`COMPRESSED_ISA = 1`).
- **`BioMachine`:** Follows RTL address truncation for misaligned loads/stores; aligned
  loads/stores pass straight through `Kraken.RISCV.Operation.interp`.

---

## E7. `x27` (`event_mask`) is readable; `x30` does not block when `event_mask == 0`

- **RTL:** `bio_bdma.sv:2128-2129,2208-2210,2251-2253`.
- **Docs:** `ch02-00-bio-overview.md:47,50` lists `x27` as write-only (`-/w`) and `x30`
  as "halt until `((x27 & events) != 0)`".
- **Behaviour:**
  1. Reading `x27` returns `event_mask`.
  2. `stalling_for_event = ((event_mask & aggregated_events) == 0) && (event_mask != 0)
     && ((ren1 && (raddr1 == 30)) || (ren2 && (raddr2 == 30)))`. When `event_mask == 0`,
     reading `x30` does **not** stall and immediately returns `aggregated_events`.
  3. Reading write-only registers `x22..x25, x28..x29` deterministically returns `0`;
     writing read-only registers `x30..x31` is silently ignored.
- **`BioMachine`:** Matches the RTL for all of `x22..x31`.

---

## E8. FIFO capacity is 9 words (not 8), and core `RESTART[k]` also resets FIFO `k`

- **RTL:** `regfifo.v:86-108,115-144` (`storage[0:7]` + 1-word output register
  `storage_dat1`; `level = level0 + readable_1`, `writable = (level0 != 8)`),
  `bio_bdma.sv:1969` (`.reset(reset | ((fifo_to_reset_aclk[k] & do_fifo_clr_aclk |
  a_restart[k]) & ~cmatpg))`).
- **Docs:** `ch02-00-bio-overview.md:23,768` describes "8-deep fifo" and does not note
  that `SFR_CTRL.RESTART[k]` clears FIFO `k`.
- **Behaviour:** In all reachable states from reset, a FIFO blocks writes (`writable = 0`)
  iff it holds **9** words (`level == 9`). Restarting core `k` simultaneously clears
  FIFO `k`. Clearing a FIFO resets pointers/flags (`readable_1 <= 0`, `level0 <= 0`)
  without overwriting `storage_dat1`, so a host read of the now-empty FIFO still returns
  the current head `f.peek` retained in `storage_dat1` (the buffered front word if
  non-empty before clear, or the prior `lastRead` if already empty).
- **`BioMachine`:** Sets `bioFifoDepth := 9`, retains `lastRead := f.peek` in
  `BioFifo.clear`, and clears FIFO `k` on `HostAction.setCoreCtrl` with `restart[k] = 1`.

---

## E9. Contested same-cycle FIFO writes drop lower-priority writes; stall-time `select_rd` drains FIFOs

- **RTL:** `bio_bdma.sv:695-702,714-777`.
- **Docs:** `ch02-00-bio-overview.md:127` claims "Contested writes halt until the core's
  turn comes up."
- **Behaviour:**
  1. **E9.1 (Contested FIFO writes):** `stall[j]` checks only `~regfifo_writable[k]`,
     **not** whether core `j` won `select_wr` (`priority_demux` with order host >
     core 0 > core 1 > core 2 > core 3). If FIFO `k` is writable and two sources write
     FIFO `k` on the exact same `aclk`, the lower-priority core is **not** stalled,
     advances its PC, and its write is **silently dropped**.
  2. **E9.2a (Dual distinct FIFO read stall):** In `select_rd` (`bio_bdma.sv:761-765`),
     `mach_regfifo_rd[j][k]` is gated by `en_sync[j]` but **not** by `~stall[j]`. If a
     single instruction reads two different FIFOs (`raddr1 = 16+a, raddr2 = 16+b, a ≠ b`)
     and FIFO `b` is empty while FIFO `a` is non-empty, core `j` stalls while draining
     FIFO `a` on every `aclk` cycle.
  3. **E9.2b (FIFO read + `x30` event wait stall):** For the same reason (`select_rd`
     ungated by `~stall[j]`), if a single instruction reads BOTH a FIFO (`x16..x19`,
     explicit or phantom) AND `x30` (e.g. `add a0, x16, x30`, `sw x16, 0(x30)`,
     `beq x16, x30, L`), and `x30` stalls (`stalling_for_event = 1`) while the FIFO is
     non-empty, `core_clk[j]` is gated off while `select_rd` asserts `regfifo_re[k] = 1`
     on every `aclk`, draining the FIFO to empty.
  4. **E9.2c (`quanta_rd` + FIFO read/write stall):** Similarly, if `quanta_rd = 1`
     stalls a core while `mach_regfifo_rd` or `mach_regfifo_wr` is high, `select_rd`/
     `select_wr` keep firing every `aclk` cycle while waiting for `quantum[j]`.
  5. Same-cycle reads of the same FIFO by multiple cores pop once and deliver the same
     head word to all readers (documented at `ch02-00-bio-overview.md:131`).
- **`BioMachine`:** Single-core interleaving models atomic sequential FIFO operations;
  `bioRefinableInstr` (Tier 1) explicitly excludes E9.2a, E9.2b (`noFifoAndEvent`), and
  E9.2c (`!bioQuantaRd`), while E9.1 same-cycle multi-core write contention would be a
  precondition of four-core block-level refinement (currently unproved).

---

## E10. Simultaneous GPIO / event set and clear cancel out in `scc_ff`; 5-way `priority_demux` drops concurrent `event_set`/`event_clr` writers even on disjoint bits

- **RTL:** `bio_bdma.sv:834-863,894-964,2001-2032` (`scc_ff`, `priority_demux`);
  Quartz model `Bio/Arch/Glue/FifoEventGlue.lean:216-226,673-697`.
- **Docs:** `ch02-00-bio-overview.md:133` claims a higher-priority core overrides a
  lower-priority core on GPIO contention, and does not warn about same-cycle
  disjoint-bit drops on `x28`/`x29`.
- **Behaviour:**
  1. **GPIO & event hold-on-tie (`scc_ff`):** `gpio_set_aggregator` and
     `gpio_clr_aggregator` are separate per-bit ORs across all 4 cores; in
     `scc_ff:2021-2027`, when `clobber == 0` and both `set[i] == 1` and `clr[i] == 1`
     in the same `aclk` cycle, `q[i]` **holds** its previous value (neither core wins).
     The same hold-on-tie rule applies in `event_aggregator` (`bio_bdma.sv:852-863`)
     when a set and clear hit the same event bit on the same `aclk`. (Confirmed
     independently by S8 netlist reconciliation.)
  2. **24-bit 5-way `priority_demux` drop hazard on `event_set`/`event_clr`:** Unlike
     GPIO's 32 per-bit aggregators, `qEventGlue` routes `event_set` through a single
     **24-bit 5-way `priority_demux`** (`host_p > core 0 > core 1 > core 2 > core 3`)
     and `event_clr` through a second 24-bit 5-way `priority_demux` with the same
     priority order (`bio_bdma.sv:834-851`, `FifoEventGlue.lean:216-226`). If two
     writers among `{host_p, core 0..3}` assert `event_set` (or two assert `event_clr`)
     on the same `aclk` edge — **even when targeting completely disjoint event bits**
     (e.g. Core 0 sets bit 0 while Core 1 sets bit 1, or host `SFR_EVENT_SET`/`dmareq`
     coincides with a core `x28` write) — silicon selects only the highest-priority
     24-bit vector and **silently drops** all lower-priority writers' bits.
- **`BioMachine`:** Models atomic sequential `x28`/`x29`/host event operations; four-core
  whole-block refinement (currently unproved) would therefore require at most one `event_set`
  writer and at most one `event_clr` writer across `{host_p, core 0..3}` per `aclk` edge (see
  Design Note in `BioMachine.lean`).

---

## E11. BDMA filter: `DISABLE_FILTER_PERI` is unconnected; `DISABLE_FILTER_MEM` disables both filters; page `0xFFFFF` unmatchable; gutter redirection

- **RTL:** `bio_bdma.sv:506,1342,1478,2544-2582`.
- **Behaviour:**
  1. `peri_filter` (`bio_bdma.sv:1478`) connects `.disable_filter(disable_filter_mem)`
     instead of `disable_filter_peri`. `SFR_CONFIG[6]` (`DISABLE_FILTER_PERI`) is
     unconnected in silicon; `SFR_CONFIG[7]` (`DISABLE_FILTER_MEM`) disables **both**
     `mem_filter` and `peri_filter`. (Confirmed independently by S8.)
  2. `axil_filter` does **not** drop out-of-range transactions or return `DECERR`/
     `SLVERR`: it combinatorially redirects `m_axi_awaddr`/`m_axi_araddr` to
     `mem_gutter` (for `0x6000_0000..0x7FFF_FFFF`) or `peri_gutter` (for
     `0x4000_0000..0x5FFF_FFFF`) and forwards the transaction unchanged. (Confirmed
     independently by S6b.)
  3. Upper bound `bounds[k] = min(base[k] + length[k], 20'hFFFFF)` uses strict `<`
     (`addr[31:12] < bounds[k]`), so page `20'hFFFFF` (`0xFFFF_F000..0xFFFF_FFFF`)
     can never match a whitelist entry when `disable_filter_mem = 0`. (Confirmed by S6b.)
  4. Addresses outside both crossbar windows (`0x1000_0000..0x3FFF_FFFF` and
     `0x8000_0000..0xFFFF_FFFF`) get `DECERR` from `axil_crossbar`: reads return
     `0x0000_0000` (`axil_crossbar_rd.v:294`), writes are dropped
     (`axil_crossbar_wr.v:338`), and `picorv32_axi_adapter` ignores `rresp`/`bresp`
     (no trap). (Confirmed by S6a.)
- **`BioMachine`:** `Memory.lean` implements the exact `axil_demux` + `axil_filter`
  gutter-redirection, `disableFilterMem`-only disable, and unmapped `DECERR` semantics.

---

## E12. Host SFR readback omissions, IRQ edge-detect bug, `axil_register_rd` ECO #13, and pipelined crossbar errata

- **RTL:** `bio_bdma.sv:461-500` (`apbx.prdata`), `bio_bdma.sv:1067` (`irq[i]`),
  `lib/axil_register_rd.v:312-338`, `lib/axil_crossbar_{rd,wr}.v:299,339,357`.
- **Behaviour:**
  1. `sfr_dbg_padout`, `sfr_dbg_padoe`, `sfr_mem_gutter`, `sfr_peri_gutter`, and
     `sfr_filter_{base,bounds}_{0..3}` are omitted from the `apbx.prdata` OR chain
     (`bio_bdma.sv:461-500`), so host APB reads of all 12 registers return `0`.
     (`ch02-00-bio-overview.md:1214-1220,1460` notes `DBG_PADOUT/PADOE` and `FILTER_*`,
     but omits `MEM_GUTTER` and `PERI_GUTTER`.)
  2. `bio_bdma.sv:1067`: `irq[i] <= irq_agg[i] & ~irq_agg_q;` is missing `[i]` on
     `irq_agg_q`, so edge-triggered `irq[1..3]` gate against `~irq_agg_q[0]` rather
     than `~irq_agg_q[i]`. (Confirmed by S8 netlist reconciliation: `irq_agg_q[3:1]`
     were pruned by synthesis.)
  3. `lib/axil_register_rd.v:312-338` (silicon ECO #13, confirmed by S6a): on
     `s_ifaces[0].reg_inst` in `axil_crossbar_rd`, backpressure (`m_axil_rready = 1`,
     `s_axil_rvalid = 1`, `s_axil_rready = 0`) zeroes `s_axil_rdata_reg` and overwrites
     `s_axil_rvalid_reg` with `m_axil_rvalid`. Under normal single-outstanding
     `picorv32_axi_adapter` reads while the owning core stays enabled,
     `s_axil_rready = mem_valid && !mem_wstrb` stays `1` throughout the read, avoiding this
     backpressure state; disabling a core mid-BDMA-read could expose it.
  4. `lib/axil_crossbar_{rd,wr}.v:299,339,357` (pipelined `DECERR` errata, confirmed
     by S6a): `int_axil_{r,b}ready` omits `!{r,b}_decerr` gating (so a pipelined mapped +
     unmapped `DECERR` pair can spuriously pop a mapped master's R/B response), and
     `int_s_axil_wready` omits `w_select_valid_reg` gating (so an unmapped `AW1` +
     pipelined mapped `AW2` can spuriously assert `s_axil_wready`). Because
     `picorv32_axi_adapter` issues at most one outstanding AXI-Lite transaction at a time,
     neither crossbar erratum is reachable in Baochip-1x BIO (single-outstanding immunity,
     so `BioMachine`'s atomic BDMA memory semantics remain exact).

---

## E13. `reg_pc` width (32-bit, not 12-bit), `STACKADDR` reset (`0xFFF`), `clk_count` reset, and GPIO snap clock

- **RTL:** `picorv32.v:227,1496,1566-1570`, `bio_bdma.sv:966-1041,1770,1850-1856,1901`.
- **Behaviour:**
  1. `reg_pc` and `reg_next_pc` are **32-bit** registers (bit 0 forced to `0`, 31 FFs);
     only `dbg_pc` (`SFR_DBG0..3[11:0]`) is 12-bit (`PC_SIZE_BITS = 12`). Addresses
     `< 0x1000_0000` wrap modulo 4 KiB into private RAM (`mem_addr[11:2]`); addresses
     `>= 0x1000_0000` route to BDMA for **both** data accesses and instruction fetches
     (`ext_addr_la` does not check `!mem_instr`).
  2. Reset initializes `x2` (`sp`) to `STACKADDR = 0x0000_0FFF` (unaligned) via
     `latched_store`, while `x1, x3..x15` have no reset (`bio_bdma.sv:2099`). Inside
     `picorv32_regs_bio`, `regs[0:14]` is indexed by `~addr[3:0]` so `x0` addresses
     out-of-bounds index `15` (reads `0`, write is a no-op; confirmed in all 4 netlist
     instances by S3). `gpio_mask` (`x26`) resets to `0xFFFF_FFFF`; `event_mask` (`x27`)
     resets to `0x0000_0000`.
  3. `core_clk_count[j]` (`x31[29:0]`) increments every `aclk` while `en_sync[j] == 1`
     (including while stalled) and resets to `0` only when `en_sync[j] == 0` — **not**
     on `a_restart[j]` while `en_sync[j] == 1`.
  4. `snap_output_to_quantum` and `snap_input_to_quantum` (`bio_bdma.sv:966-1041`)
     trigger on `penable[which]` (the internal fractional divider), **not** on
     `quantum[which]`, so external-pin quantum mode (`use_extclk`) does not trigger
     GPIO snapping.

---

## E14. Silicon `pio_divider0..3` differs from public `pio_divider.v`

- **RTL vs silicon (reported by S2 netlist reconciliation):** Public `pio_divider.v`
  registers `div_int_r[15:0]`, `div_frac_r[7:0]`, and `penable` (51 FFs), whereas
  fabricated silicon `pio_divider0..3` has **26 FFs** (`div_counter[23:0]`, `pen`,
  `old_pen`) with unregistered `div_int`/`div_frac`, combinational `penable`, and
  rollover condition `(div_int != 0) && (div_counter >= div - 256)`. Because
  `BioMachine` abstracts quantum generation into `BioEvent.quantumTick` without
  exposing `aclk` cycle counts per divider step, this microarchitectural difference
  is transparently hidden above the quantum-tick abstraction boundary.

---

## E15. `SFR_CTRL.restart[j]` / `reset_n` vs. ICG clock-gated `core_clk[j]` (synchronous `picorv32` reset)

- **RTL:** `bio_bdma.sv:447-449,502,695-702,1842-1868,1930-1931,1969,2086-2098,2360-2376`;
  `picorv32.v` (all `always @(posedge clk)` blocks use synchronous `if (!resetn)`, zero
  asynchronous `negedge resetn` blocks).
- **Behaviour (verified directly against public RTL & `qBioBdma`):**
  1. Each core's clock is gated by `ICG(.CK(aclk), .EN(~stall[j]), .SE(cmatpg), .CKG(core_clk[j]))`
     (`bio_bdma.sv:1867`), where `stall[j]` (`bio_bdma.sv:695-702`) combines `quanta_halt & ~quantum`,
     empty-FIFO read stall, full-FIFO write stall, `stalling_for_event`, and `~en_sync[j]`.
     **Neither `a_restart[j]` nor `~reset_n` clears `stall[j]` or overrides `ICG.EN`.**
  2. Each core's reset pin is `.resetn(reset_n & (~a_restart[j] | cmatpg))` (`bio_bdma.sv:1931`).
     Inside `picorv32_regs_bio` (`bio_bdma.sv:2086-2098`), ONLY `gpio_mask` (`0xFFFF_FFFF`) and
     `event_mask` (`0x0`) use asynchronous `negedge reset_n`; all other `picorv32` and
     `picorv32_pcpi_fast_mul` flops (`reg_pc`, `reg_next_pc`, `cpu_state`, `mem_state`,
     `mem_valid`, `latched_*`, `trap`, `active`) reset **synchronously** on `posedge core_clk[j]`.
  3. Furthermore, `SFR_CTRL.restart[3:0]` lives in `apb_ac2r`'s `self_clear_bits`
     (`bio_bdma.sv:2360-2376`) and auto-clears once `ctl_action_sync_ack` returns, so
     `a_restart[j]` is a **finite-width pulse** synchronized with `en_sync[j] <= en[j]`
     (`bio_bdma.sv:1846-1848`). Consequently (when `cmatpg = 0`):
     - **Chip reset (`reset_n = 0`):** `en_sync[j]` resets to `0` (`bio_bdma.sv:1845`), gating
       `core_clk[j]` off; `picorv32` synchronous flops do NOT reset on `reset_n = 0` alone.
       Host software must assert `SFR_CTRL(en[j]=1, restart[j]=1)` after releasing `reset_n`.
     - **Disabled restart (`en[j] = 0, restart[j] = 1`):** `en_sync[j]` becomes `0`, so
       `core_clk[j]` stays gated off during the `a_restart[j]` pulse; `picorv32` keeps its
       prior `pc`/`cpu_state`/`trap`, while `gpio_mask`, `event_mask`, and `regfifo[j]` reset.
     - **Quantum- or FIFO-stalled restart (`en[j] = 1, restart[j] = 1`):** If core `j` is
       stalled on `x20` (with no `quantum[j]` pulse during the `a_restart[j]` window), an empty
       FIFO, or a full FIFO `k ≠ j`, `stall[j]` stays `1` and `picorv32` silently ignores the
       restart (only `gpio_mask`, `event_mask`, and `regfifo[j]` reset).
     - **Unblocked / self-rescuing restarts (`en[j] = 1, restart[j] = 1`):** An active,
       trapped (under `FetchNoQuantaRd`), `x30`-stalled (async reset of `event_mask <= 0`
       immediately clears `stalling_for_event[j]`), or full-FIFO-`j`-stalled (`a_restart[j]`
       clears `regfifo[j]`, making `writable[j] = 1`) core has `stall[j] = 0` during the pulse,
       receives `posedge core_clk[j]` with `resetn = 0`, and synchronously resets cleanly.
- **`BioMachine`:** `applyHostAction (.setCoreCtrl en restart)` (`System.lean`) models the
  clean un-stalled restart transition (`c.reset`). Whole-block refinement therefore requires
  either restarting only enabled, non-`x20`/FIFO-stalled cores (`stall[j] = 0` during
  `a_restart[j]`), or unblocking the stall (clearing FIFOs / pulsing quantum) while holding
  restart.

---

## E16. Non-`ECALL`/`EBREAK` illegal instructions with phantom `x16..x20`/`x30` operands

- **RTL:** `picorv32.v:1505-1565` (`cpu_state_ld_rs1` PCPI timeout), `bio_bdma.sv:2128-2215`.
- **Behaviour:** Any illegal/unsupported instruction other than `ECALL`/`EBREAK`/`C.EBREAK`
  enters `cpu_state_ld_rs1` with `instr_trap = 1` and waits `16` cycles for
  `pcpi_timeout_counter` (`0xf → 0x0`) before asserting `cpu_state_trap`. Throughout those
  `16` cycles, `ren1 = ren2 = 1` remain asserted with `raddr1 = decoded_rs1` and
  `raddr2 = decoded_rs2` (extracted unconditionally from raw instruction bits `[19:15]` and
  `[24:20]`, or RVC expander fields):
  - If either raw field is in `16..19` and that FIFO is non-empty, the illegal instruction
    drains up to 9 FIFO words from `shared.fifos` before trapping.
  - If either raw field hits an empty FIFO (`16..19`), `x20` (`quanta_halt` with `quantum = 0`),
    or `x30` (`stalling_for_event = 1`), `stall[j] = 1` gates off `core_clk[j]`, so
    `pcpi_timeout_counter` never decrements and the core permanently deadlocks with `trap = 0`
    instead of trapping.
- **`BioMachine`:** `BioIsa.stepCore` (Layer A) immediately traps on `bioDecode = none` with
  zero shared-state mutation. Layer L3 refinement (`CoreRefinesRel.StepPrecond`) therefore
  explicitly scopes illegal instructions to `DeviceSafeIllegal` encodings (`decoded_rs1,
  decoded_rs2 ∉ {16..20, 30}`, which includes `ECALL`, `EBREAK`, `C.EBREAK`, and all-zero
  `0x0000_0000`).
