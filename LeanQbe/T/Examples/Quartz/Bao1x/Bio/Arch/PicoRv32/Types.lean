/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoFastMul
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x BIO PicoRV32 Core Types & Exact 1,202-FF State Schema
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Types`)

Exact hardware state and port record definitions for the BIO-modified `picorv32` core
(`baochip-1x` @ `86d5293`, `picorv32.v` lines 77-2255, instantiated in `bio_bdma.sv`
lines 1870-1962).

## Fixed Silicon Configuration Parameters
- `ENABLE_COUNTERS = 0`, `ENABLE_COUNTERS64 = 0`
- `ENABLE_REGS_16_31 = 1` (`regindex_bits = 5`), `ENABLE_REGS_DUALPORT = 1`
- `LATCHED_MEM_RDATA = 0`, `TWO_STAGE_SHIFT = 1`, `BARREL_SHIFTER = 1`
- `TWO_CYCLE_COMPARE = 0`, `TWO_CYCLE_ALU = 0`, `COMPRESSED_ISA = 1`
- `CATCH_MISALIGN = 0`, `CATCH_ILLINSN = 1`
- `ENABLE_PCPI = 0`, `ENABLE_MUL = 0`, `ENABLE_FAST_MUL = 1` (`WITH_PCPI = 1`), `ENABLE_DIV = 0`
- `ENABLE_IRQ = 0`, `ENABLE_IRQ_QREGS = 0`, `ENABLE_IRQ_TIMER = 0`, `ENABLE_TRACE = 0`
- `REGS_INIT_ZERO = 0`, `PROGADDR_RESET = 32'h0000_0000`, `STACKADDR = 32'h0000_0fff`
- `PC_SIZE_BITS = 12`, `NUM_MACH = 4`, `NUM_MACH_BITS = 2`

## Fabricated Flip-Flop Partition (`1,202` FF exact, `hasNoPadding = true`)
- `core : PicoLocalState` (`525` FF = `129` `mem` + `133` `dec` + `263` `exec`)
  - Constant-zero LSBs stripped by synthesis match `ff_inventory.txt` 1:1:
    `reg_pc[31:1]` (31), `reg_next_pc[31:1]` (31), `dbg_pc[11:1]` (11),
    `mem_addr[31:2]` (30), `decoded_imm_j[31:1]` (31), and `cpu_state[7,6,5,3,1,0]` (6).
  - `reg_sh` (5 FF) is functionally dead under `BARREL_SHIFTER = 1` but survives synthesis and
    is retained for a bijective register map.
- `cpuregs : PicoRegsBio.PicoRegsBioState` (`544` FF)
- `pcpi_mul : PicoFastMul.PicoFastMulState` (`133` FF)

## Reset Style
- Core (`PicoLocalState`) and `pcpi_mul` (`PicoFastMulState`): **synchronous active-low `resetn`**.
- `cpuregs` (`PicoRegsBioState`): `gpio_mask`/`event_mask` **asynchronous active-low `reset_n`**;
  `regs[0:14]` unreset.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch

public section

/-! ## 1. Silicon Configuration Constants & One-Hot `cpu_state` Encoding -/

/-- Packed 6-bit one-hot `cpu_state` matching surviving RTL bits `{7,6,5,3,1,0}`
(RTL bits 4 = `ld_rs2` and 2 = `shift` are unreachable under `ENABLE_REGS_DUALPORT=1`
and `BARREL_SHIFTER=1` and removed by synthesis). -/
abbrev cpuStateLdmem : BitVec 6 := 0b000001#6
abbrev cpuStateStmem : BitVec 6 := 0b000010#6
abbrev cpuStateExec  : BitVec 6 := 0b000100#6
abbrev cpuStateLdRs1 : BitVec 6 := 0b001000#6
abbrev cpuStateFetch : BitVec 6 := 0b010000#6
abbrev cpuStateTrap  : BitVec 6 := 0b100000#6

/-- Silicon `PROGADDR_RESET = 32'h0000_0000` (upper 31 bits). -/
abbrev progAddrResetHi : BitVec 31 := 0#31

/-- Silicon `STACKADDR = MEM_SIZE_BYTES - 1 = 32'h0000_0fff`. -/
abbrev stackAddr : BitVec 32 := 0x00000fff#32

/-! ## 2. Memory-Interface State (`129` FF exact) -/

-- Memory-interface registers of `picorv32` (`129` FF exact).
quartz_struct! PicoMemState where
  mem_valid                    : BitVec 1
  mem_instr                    : BitVec 1
  mem_addr_hi                  : BitVec 30  -- mem_addr[31:2]; [1:0] = 2'b00
  mem_wdata                    : BitVec 32
  mem_wstrb                    : BitVec 4
  mem_state                    : BitVec 2
  mem_wordsize                 : BitVec 2
  mem_rdata_q                  : BitVec 32
  mem_do_prefetch              : BitVec 1
  mem_do_rinst                 : BitVec 1
  mem_do_rdata                 : BitVec 1
  mem_do_wdata                 : BitVec 1
  mem_la_secondword            : BitVec 1
  mem_la_firstword_reg         : BitVec 1
  last_mem_valid               : BitVec 1
  prefetched_high_word         : BitVec 1
  clear_prefetched_high_word_q : BitVec 1
  mem_16bit_buffer             : BitVec 16

/-! ## 3. Instruction Decoder State (`133` FF exact) -/

-- Control-flow, upper-immediate, and system decoded flags (`12` FF).
quartz_struct! PicoInstrFlow where
  instr_lui          : BitVec 1
  instr_auipc        : BitVec 1
  instr_jal          : BitVec 1
  instr_jalr         : BitVec 1
  instr_beq          : BitVec 1
  instr_bne          : BitVec 1
  instr_blt          : BitVec 1
  instr_bge          : BitVec 1
  instr_bltu         : BitVec 1
  instr_bgeu         : BitVec 1
  instr_ecall_ebreak : BitVec 1
  instr_fence        : BitVec 1

-- Load and store decoded flags (`8` FF).
quartz_struct! PicoInstrMem where
  instr_lb  : BitVec 1
  instr_lh  : BitVec 1
  instr_lw  : BitVec 1
  instr_lbu : BitVec 1
  instr_lhu : BitVec 1
  instr_sb  : BitVec 1
  instr_sh  : BitVec 1
  instr_sw  : BitVec 1

-- Register-immediate ALU decoded flags (`9` FF).
quartz_struct! PicoInstrAluImm where
  instr_addi  : BitVec 1
  instr_slti  : BitVec 1
  instr_sltiu : BitVec 1
  instr_xori  : BitVec 1
  instr_ori   : BitVec 1
  instr_andi  : BitVec 1
  instr_slli  : BitVec 1
  instr_srli  : BitVec 1
  instr_srai  : BitVec 1

-- Register-register ALU decoded flags (`10` FF).
quartz_struct! PicoInstrAluReg where
  instr_add  : BitVec 1
  instr_sub  : BitVec 1
  instr_sll  : BitVec 1
  instr_slt  : BitVec 1
  instr_sltu : BitVec 1
  instr_xor  : BitVec 1
  instr_srl  : BitVec 1
  instr_sra  : BitVec 1
  instr_or   : BitVec 1
  instr_and  : BitVec 1

-- Surviving decoder class flags (`13` FF; `is_sll_srl_sra` removed under BARREL_SHIFTER=1).
quartz_struct! PicoClassFlags where
  is_lui_auipc_jal                      : BitVec 1
  is_lb_lh_lw_lbu_lhu                   : BitVec 1
  is_slli_srli_srai                     : BitVec 1
  is_jalr_addi_slti_sltiu_xori_ori_andi : BitVec 1
  is_sb_sh_sw                           : BitVec 1
  is_lui_auipc_jal_jalr_addi_add_sub    : BitVec 1
  is_slti_blt_slt                       : BitVec 1
  is_sltiu_bltu_sltu                    : BitVec 1
  is_beq_bne_blt_bge_bltu_bgeu          : BitVec 1
  is_lbu_lhu_lw                         : BitVec 1
  is_alu_reg_imm                        : BitVec 1
  is_alu_reg_reg                        : BitVec 1
  is_compare                            : BitVec 1

-- Complete instruction-decoder register state (`133` FF exact).
quartz_struct! PicoDecState where
  decoded_rd             : BitVec 5
  decoded_rs1            : BitVec 5
  decoded_rs2            : BitVec 5
  decoded_imm            : BitVec 32
  decoded_imm_j_hi       : BitVec 31  -- decoded_imm_j[31:1]; bit 0 = 0
  decoder_trigger        : BitVec 1
  decoder_pseudo_trigger : BitVec 1
  compressed_instr       : BitVec 1
  flow                   : PicoInstrFlow
  mem                    : PicoInstrMem
  aluImm                 : PicoInstrAluImm
  aluReg                 : PicoInstrAluReg
  cls                    : PicoClassFlags

/-! ## 4. Main FSM, Datapath, PC & PCPI State (`263` FF exact) -/

-- Execution, PC, ALU-output, PCPI, and latched writeback registers (`263` FF exact).
quartz_struct! PicoExecState where
  reg_pc_hi            : BitVec 31  -- reg_pc[31:1]; bit 0 = 0 (!CATCH_MISALIGN && COMPRESSED_ISA)
  reg_next_pc_hi       : BitVec 31  -- reg_next_pc[31:1]; bit 0 = 0
  reg_op1              : BitVec 32
  reg_op2              : BitVec 32
  reg_out              : BitVec 32
  reg_sh               : BitVec 5   -- dead functionally under BARREL_SHIFTER=1, kept for 1:1 FFs
  alu_out_q            : BitVec 32
  dbg_pc_hi            : BitVec 11  -- dbg_pc[11:1]; bit 0 = 0 (PC_SIZE_BITS = 12)
  pcpi_insn            : BitVec 32
  pcpi_valid           : BitVec 1
  pcpi_timeout_counter : BitVec 4
  pcpi_timeout         : BitVec 1
  trap                 : BitVec 1
  cpu_state            : BitVec 6   -- one-hot {trap, fetch, ld_rs1, exec, stmem, ldmem}
  latched_store        : BitVec 1
  latched_stalu        : BitVec 1
  latched_branch       : BitVec 1
  latched_compr        : BitVec 1
  latched_is_lu        : BitVec 1
  latched_is_lh        : BitVec 1
  latched_is_lb        : BitVec 1
  latched_rd           : BitVec 5

/-! ## 5. Complete Local (`525` FF) and Composed (`1,202` FF) State & Port Records -/

-- Core-local flip-flop state excluding `cpuregs` and `pcpi_mul` (`129 + 133 + 263 = 525` FF).
quartz_struct! PicoLocalState where
  mem  : PicoMemState
  dec  : PicoDecState
  exec : PicoExecState

-- Complete `picorv32` flip-flop state in BIO silicon (`525 + 544 + 133 = 1,202` FF exact).
quartz_struct! PicoRv32State where
  core     : PicoLocalState
  cpuregs  : PicoRegsBio.PicoRegsBioState
  pcpi_mul : PicoFastMul.PicoFastMulState

-- Active non-clock RTL input ports of `picorv32` in the BIO silicon configuration (`258` bits).
-- Disabled/tied-off inputs omitted: `irq` (`ENABLE_IRQ=0`), external `pcpi_{wr,rd,wait,ready}`
-- (`ENABLE_PCPI=0`).
quartz_struct! PicoRv32In where
  resetn            : BitVec 1
  mem_ready         : BitVec 1
  mem_rdata         : BitVec 32
  regfifo_rdata_0   : BitVec 32
  regfifo_rdata_1   : BitVec 32
  regfifo_rdata_2   : BitVec 32
  regfifo_rdata_3   : BitVec 32
  gpio_pins         : BitVec 32
  aggregated_events : BitVec 32
  core_id           : BitVec 2
  clk_count         : BitVec 30

-- Active RTL output ports of `picorv32` in the BIO silicon configuration (`377` bits).
-- Disabled/unconnected outputs omitted: `eoi` (`ENABLE_IRQ=0`), `trace_{valid,data}`
-- (`ENABLE_TRACE=0`), and external `pcpi_{valid,insn,rs1,rs2}` (unused in `bio_bdma.sv`).
quartz_struct! PicoRv32Out where
  trap               : BitVec 1
  mem_valid          : BitVec 1
  mem_instr          : BitVec 1
  mem_addr           : BitVec 32
  mem_wdata          : BitVec 32
  mem_wstrb          : BitVec 4
  mem_la_read        : BitVec 1
  mem_la_write       : BitVec 1
  mem_la_addr        : BitVec 32
  mem_la_wdata       : BitVec 32
  mem_la_wstrb       : BitVec 4
  regfifo_rd         : BitVec 4
  regfifo_wdata      : BitVec 32
  regfifo_wr         : BitVec 4
  quanta_halt        : BitVec 1
  gpio_set           : BitVec 32
  gpio_clr           : BitVec 32
  gpdir_set          : BitVec 32
  gpdir_clr          : BitVec 32
  gpio_set_valid     : BitVec 1
  gpio_clr_valid     : BitVec 1
  gpdir_set_valid    : BitVec 1
  gpdir_clr_valid    : BitVec 1
  stalling_for_event : BitVec 1
  event_set          : BitVec 24
  event_set_valid    : BitVec 1
  event_clr          : BitVec 24
  event_clr_valid    : BitVec 1
  dbg_pc             : BitVec 12

/-! ## 6. Exact State-Size & Zero-Padding Theorems (`<= std3`) -/

/-- Exact flip-flop count of `PicoMemState` (`129` FF). -/
theorem picoMemState_size : PicoMemState.qtype.size = 129 := by decide

/-- Exact flip-flop count of `PicoDecState` (`133` FF). -/
theorem picoDecState_size : PicoDecState.qtype.size = 133 := by decide

/-- Exact flip-flop count of `PicoExecState` (`263` FF). -/
theorem picoExecState_size : PicoExecState.qtype.size = 263 := by decide

/-- Exact flip-flop count of `PicoLocalState` (`129 + 133 + 263 = 525` FF). -/
theorem picoLocalState_size : PicoLocalState.qtype.size = 525 := by decide

/-- Exact flip-flop count of `PicoRv32State` (`525 + 544 + 133 = 1,202` FF). -/
theorem picoRv32State_size : PicoRv32State.qtype.size = 1202 := by decide

/-- Complete layout, well-formedness, and zero-padding check for all core types. -/
theorem picoRv32_layout_checks :
    PicoMemState.qtype.size = 129 ∧
    PicoDecState.qtype.size = 133 ∧
    PicoExecState.qtype.size = 263 ∧
    PicoLocalState.qtype.size = 525 ∧
    PicoRv32State.qtype.size = 1202 ∧
    PicoRv32In.qtype.size = 258 ∧
    PicoRv32Out.qtype.size = 377 ∧
    PicoLocalState.qtype.wf = true ∧ PicoLocalState.qtype.hasNoPadding = true ∧
    PicoRv32State.qtype.wf = true ∧ PicoRv32State.qtype.hasNoPadding = true ∧
    PicoRv32In.qtype.wf = true ∧ PicoRv32In.qtype.hasNoPadding = true ∧
    PicoRv32Out.qtype.wf = true ∧ PicoRv32Out.qtype.hasNoPadding = true := by
  decide

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
