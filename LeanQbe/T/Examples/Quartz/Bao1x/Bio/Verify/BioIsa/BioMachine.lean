/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.State
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Memory
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Decode
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Step
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.System

/-!
# `BioMachine`: Instruction-Level Specification of the Baochip-1x BIO Subsystem
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.BioMachine`)

Umbrella entry point for the BIO ISA specification ("the K in bio-quartz-kraken").
Re-exports:
- `BioIsa.State` — per-core `BioCoreState`, shared `BioSharedState`, 9-deep `BioFifo`,
  sparse `WordMem` (`Imem`/`ExtMem`), `FilterConfig`, `GpioState`, `BioCoreEnv`, `StepStatus`.
- `BioIsa.Memory` — local 4 KiB RAM + BDMA crossbar (`0x4000_0000/29` AHB, `0x6000_0000/29`
  AXI, unmapped `DECERR`), `axil_filter` gutter redirection (`E11`), `CATCH_MISALIGN = 0` (`E6`).
- `BioIsa.Decode` — `bioDecode` wrapping `Kraken.RISCV.decode32 .RV32` / `decode16 .RV32`
  plus exact RTL register-file port metadata (`E1`–`E5`) and `bioNoPhantomHazard`.
- `BioIsa.Step` — `stepCore` delegating RV32I + Zmmul + C execution directly to
  `Kraken.RISCV.Operation.interp .rv32imc` with two-phase device blocking.
- `BioIsa.System` — `BioSystem`, `HostAction`, `BioEvent`, `stepSystem`, `runTrace`,
  `BioSystemSteps`, and host readback queries.

For all RTL-vs-documentation and RTL-vs-stock-RV32 discrepancies verified against the public
RTL (`baochip-1x` @ `86d5293`), see `Bio/Verify/BioIsa/ERRATA.md`.

---

## Wave-2 Refinement Design Note (Quartz `qBioCore` / `qBioBdma` ⊑ `BioMachine`)

This note sketches the refinement relation and simulation theorem expected between the
Wave-1 cycle-accurate Quartz models (`Bio/Arch/*`, S2–S8) and `BioMachine`, so Wave-2
refinement workstreams can start directly from a stable interface.

### 1. Single-Core Abstraction Function `absCore`

Given a Quartz `picorv32` + `picorv32_regs_bio` state `q`:
- **`pc`**:
  - When `q.cpu_state == cpu_state_fetch` and `q.latched_store = 0 ∧ q.latched_branch = 0`
    (clean instruction boundary): `q.reg_next_pc &&& ~~~1#32` (equals `q.reg_pc` after the
    first fetch cycle).
  - While an instruction is executing (`ld_rs1`, `exec`, `ldmem`, `stmem`) or stalled in
    writeback (`cpu_state_fetch` with `q.latched_store = 1`): `q.reg_pc &&& ~~~1#32` (the
    PC of the in-flight / stalled instruction).
- **`regs`**: `x1..x15` extracted from `picorv32_regs_bio.regs[~i[3:0]]` (`bio_bdma.sv:2102`,
  inverted 4-bit index!); `x0` is structurally `0#32`.
- **`gpioMask`, `eventMask`**: directly from `picorv32_regs_bio.gpio_mask` and `event_mask`.
- **`trapped`**: `q.cpu_state == cpu_state_trap`.
- **`pendingWb`**:
  - `none` whenever `q` is not stalled in writeback, OR when `q` is stalled in
    `cpu_state_fetch` (`q.latched_store = 1`, `q.latched_rd ∈ {16..20}`) on a **pure-read**
    instruction (e.g. `mv x20, x0`, `mv x16, a0`), because no shared/volatile state was read
    or mutated prior to the writeback stall.
  - `some { rd := q.latched_rd, wdata := if q.latched_stalu then q.alu_out_q else q.reg_out,
    nextPc := q.reg_next_pc &&& ~~~1#32 }` when `q` is stalled in `cpu_state_fetch`
    (`q.latched_store = 1`, `q.latched_rd ∈ {16..20}`) after a **side-effecting or volatile**
    read phase (e.g. `mv x17, x16`, `mv x20, x16`, `lw x16, 0(a0)`).

### 2. Shared Block Abstraction Function `absShared`

- **`fifos[k]`**: ordered queue reconstructed from `regfifo[k]`:
  `if readable_1 then storage_dat1 :: [storage[(consume + i) mod 8] | i < level0]
   else [storage[(consume + i) mod 8] | i < level0]`,
  with `lastRead := storage_dat1`. (Note the 1-cycle transient after pushing into an empty
  FIFO where `level0 = 1, readable_1 = 0`: the FIFO has length 1 in `absShared` while
  `regfifo.readable` is `0` for one `aclk` cycle, which manifests as a single stutter cycle
  before a consumer core unblocks.)
- **`gpio`**: `out := gpio_out_aclk`, `dir := gpio_dir_aclk`, `outSnapped := gpio_out`,
  `dirSnapped := gpio_dir`, `inSnapped := gpio_in_snapped`, plus `SFR_IO_*_INV` and
  `SFR_CONFIG[5:0]`.
- **`eventBits`**: `aggregated_events[23:0]` (`event_aggregator.q`).
- **`imems[j]`**: `bioram1kx32[j]` word array (`BitVec 10 → BitVec 32` matching `WordMem 10`).
- **`extMem`**: external bus environment memory behind `axim` / `ahbm` (with `CM7AAB_DW_640`
  bridge as an explicit cut on the AHB side, strategy §3.2).

### 3. Stuttering Simulation Statement (Core & Block)

Because PicoRV32 is unpipelined and multi-cycle (3–5+ `aclk` cycles per retired instruction,
plus arbitrary stall cycles when `stall[j] = 1` gates `core_clk[j]`):
- **Internal FSM / fetch / memory-wait cycles stutter:** when `q` steps by one `aclk` cycle
  without retiring an instruction (nor crossing the read→writeback stall boundary of a
  side-effecting instruction), `absCore q' = absCore q` and `absShared sh' = absShared sh`
  (0 `BioMachine` steps).
- **Blocking shows up as stuttering:**
  - Read-phase stall (`cpu_state_ld_rs1` with `stall[j] = 1`): `core_clk[j]` is gated off;
    `absCore` stutters while `stepCore` returns `.blocked reason` (zero state change).
  - Writeback-phase stall (`cpu_state_fetch` with `latched_store = 1, stall[j] = 1`):
    - Pure-read instruction (`mv x20, x0`): `absCore` stutters with `pendingWb = none` until
      the `aclk` cycle where `quantum[j] = 1` (or `regfifo_writable = 1`), at which point
      one `BioEvent.quantumTick` (or `coreStep`) fires and advances `pc`.
    - Side-effecting/volatile instruction (`mv x17, x16`): the `aclk` cycle leaving
      `cpu_state_ld_rs1` (which pops FIFO 0) aligns with `.blockedWriteback`, latching
      `pendingWb`; subsequent stalled cycles stutter with `pendingWb = some wb` until
      `regfifo_writable[1] = 1` retires `pendingWb` in one `coreStep`.
- **Commit cycle:** the `aclk` cycle where `cpu_state == cpu_state_fetch` executes
  writeback (`cpuregs_write`) or where a store/branch/trap finishes maps to **one**
  `stepCore` (or `quantumTick` release) step.

### 4. Explicit Preconditions Expected in Wave-2 Refinement

To obtain exact simulation without exposing PicoRV32's internal cycle counts or undefined
`32'bx` synthesis values, the Wave-2 core refinement theorem should assume:
1. **`bioRefinableInstr`** (Tier 1) on executed instructions — excludes multi-quantum
   `quanta_rd` stalls (`E2`/`E9.2c`), non-canonical `FENCE rd ≠ x0` (`E4`), `MUL*` 4-cycle
   FIFO (`x16..x19`) or event (`x30`) source operands (`E5`), dual-distinct-FIFO stall
   drains (`E9.2a`), and combined FIFO + `x30` event-wait stall drains (`E9.2b`). (Tier 2
   `bioWellFormedInstr` additionally excludes `E1`/`E3`/`E4` phantom reads for clean
   Layer-B reasoning; Tier 3 `isPureRv32eBioInstr` restricts to `x0..x15` for
   `Kraken.RISCV.byteStep1` lifting.)
2. **Illegal / reserved encodings (`E16`):** `PicoDecodeBridge.picoDecode_legality_iff` proves
   exact agreement between `qPicoRv32`'s decoder (`instrTrapEval` + `decodeMulKind`) and
   `bioDecode` across all `2^32` 32-bit words (including strict RV32I/RV32C legality traps for
   `JALR funct3 ≠ 0`, `C.LUI`/`C.ADDI16SP` with `nzimm = 0`, `C.LWSP x0`, `C.JR x0`). Because
   non-`ECALL`/`EBREAK` illegal encodings wait 16 `pcpi_timeout` cycles in `cpu_state_ld_rs1`
   with `ren1 = ren2 = 1`, `StepPrecond` requires illegal instructions to avoid blocking/
   side-effecting phantom operands `decoded_rs1, decoded_rs2 ∈ {16..20, 30}` (`E16`).
3. **Multi-core contention freedom** (for whole-block interleaving refinement): on any
   single `aclk` edge,
   - no two active writers among `{host, core 0..3}` write the same FIFO (`E9.1`),
   - **at most one `event_set` writer (`x28` / host `SFR_EVENT_SET` / `dmareq`) and at
     most one `event_clr` writer (`x29` / host `SFR_EVENT_CLR`) across `{host_p,
     core 0..3}`** (`E10`: `qEventGlue` uses single 24-bit 5-way `priority_demux` blocks
     that silently drop lower-priority writers even when targeting **disjoint** event bits,
     `FifoEventGlue.lean:216-226`), and
   - no simultaneous set and clear targeting the same GPIO or event bit (`E10` `scc_ff`
     hold-on-tie).
4. **Core enable stability** across in-flight BDMA reads (`E12` ECO #13) and host imem
   accesses only while `en_sync[j] = 0`.
5. **Un-stalled core restart (`E15`):** `picorv32.v` uses strictly synchronous `resetn` clocked
   by `core_clk[j]` (`ICG.EN = ~stall[j]`), while `SFR_CTRL.restart[j]` is a self-clearing
   pulse (`bio_bdma.sv:695-702,1867,1931,2360-2376`). Thus `HostAction.setCoreCtrl` with
   `restart[j] = 1` resets `picorv32` synchronously only when `en[j] = 1` and core `j` is not
   held in a `x20`/FIFO stall throughout the `a_restart[j]` pulse (while `gpio_mask`,
   `event_mask`, and `regfifo[j]` reset unconditionally).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

/-- Alias emphasizing `BioSystem` as the top-level `BioMachine` four-core block state. -/
abbrev BioMachine := BioSystem

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
