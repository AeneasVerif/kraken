/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.AmbaBus
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Asm

/-!
# Baochip-1x 5-Core End-to-End Verification Specification
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreSpec`)

Strictly Tier-0 (`<= std3`, zero `sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`)
foundation module for the Baochip-1x 5-Core (`VexRiscv` + all `4` BIO `PicoRV32` cores)
end-to-end verification demo over the 5-model-reviewed conservative AMBA bus (`AmbaBus.lean`):

1. **Pure 5-Core Mathematical Spec:**
   - `bioCore0Spec x = 3 * x + 1`
   - `bioCore1Spec y = y ^^^ 0x4A`
   - `bioCore2Spec y = 5 * y + 7`
   - `bioCore3Spec y = y + 3` (`3` = hardware `core_id` from `x31[31:30]`)
   - `fiveCoreSpec x = bioCore3Spec (bioCore2Spec (bioCore1Spec (bioCore0Spec x)))`
     (`fiveCoreSpec 10#32 = 435#32`).
2. **Main SRAM Mailbox Addresses:**
   `FIVE_CORE_SEED_ADDR = 0x6101_0000`, `FIVE_CORE_RESULT_ADDR = 0x6101_0004` (inside
   `[SRAM_BASE, SRAM_TOP)`, disjoint from `boot0`'s `.data` and stack).
3. **All 4 BIO Core Firmware Programs (`25` Words Total, Tier-2 Errata-Free + `NoExt`):**
   Computable `BitVec 32` literals (`bioProg0Words..3Words`, `allBioProgWords`) proved
   bit-identical to `BioIsa.bioAssembleWords!`, passing `checkBioWords`,
   `checkBioRefinableWords`, and `isBioNoQuantaAndNoExt` (zero E1–E16 errata, zero `x20`
   quanta reads, zero external BDMA accesses).
4. **VexRiscv Stage-1 BIO Loader & Readback Binary (`vexStage1Words`, `vexStage1Bytes`
   at `BOOT1_START = 0x6002_0000`):**
   - `46` RV32IM instructions + `25` `.rodata` words (`allBioProgWords`) = `71` words
     (`284` bytes), strictly inside `[BOOT1_START, LOADER_START)` and disjoint from `boot0`.
   - Implements the conservative AMBA sound startup protocol:
     1. `SW SFR_CTRL, 0` (same address as later `SFR_CTRL := 0x0FF`, so per-address FIFO
        orders disable strictly before enable with zero dangling un-drainable scrub writes!),
     2. `VEX_SCRUB_POLL_PC`: poll `(SFR_EVENT_STATUS & 3) == 0` (defeats arbitrary unreset
        `pclkSnap`!),
     3. `VEX_LOAD_VERIFY_PC`: for all `25` BIO IMEM words, double-read to defeat arbitrary
        unreset `imemLatch`, write at most once when `RAM ≠ target`, and double-read-verify
        until `== target` (proves `RAM = target` and zero pending writes to that word!),
     4. `SW SFR_CTRL, 0x0FF` (`en = 0xF, restart = 0xF`) + `VEX_READY_POLL_PC` polling
        `event[1]` (Core 0 `READY`, causally proving `finishRestart` closed!),
     5. Seed push (`SRAM[0x6101_0000] → SFR_TXF0`), `VEX_DONE_POLL_PC` polling `event[0]`
        (Core 3 `DONE`), single `LW a0, SFR_RXF0`, store `a0 → SRAM[0x6101_0004]`, park at
        `VEX_DONE_PC`.
5. **Coupled 5-Core State Machine (`FiveCoreState`, `FiveCoreStep`, `FiveCoreSteps`):**
   Connects `Kraken.RISCV.MmioByteStep` (`boot0` and `vexStage1Bytes`) directly to
   `AmbaBusStep` (routing `IsBioM0Addr` accesses through `AmbaBusStep.store`/`load`, and
   non-BIO M0/M1 accesses through `env : MmioEnv 32`), arbitrarily interleaved with
   `.busTau` (`commitOp`, `finishRestart`, `refreshPclkSnap`, `bioStep`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

@[expose] public section

/-! ## 1. Pure End-to-End 5-Core Mathematical Specification -/

/-- BIO Core 0 pure transform: `x ↦ 3 * x + 1` (mod `2^32`). -/
def bioCore0Spec (x : BitVec 32) : BitVec 32 := 3#32 * x + 1#32

/-- BIO Core 1 pure transform: `y ↦ y ^^^ 0x4A`. -/
def bioCore1Spec (y : BitVec 32) : BitVec 32 := y ^^^ 0x4A#32

/-- BIO Core 2 pure transform: `y ↦ 5 * y + 7` (mod `2^32`). -/
def bioCore2Spec (y : BitVec 32) : BitVec 32 := 5#32 * y + 7#32

/-- BIO Core 3 pure transform: `y ↦ y + 3` (`3` = Core 3 hardware ID from `x31[31:30]`). -/
def bioCore3Spec (y : BitVec 32) : BitVec 32 := y + 3#32

/-- End-to-end 4-stage BIO cooperative pipeline specification. -/
def fiveCoreSpec (x : BitVec 32) : BitVec 32 :=
  bioCore3Spec (bioCore2Spec (bioCore1Spec (bioCore0Spec x)))

theorem fiveCoreSpec_10 : fiveCoreSpec 10#32 = 435#32 := by decide

/-! ## 2. Main SRAM Mailbox Addresses (Disjoint from `boot0` `.data` & Stack) -/

/-- Main SRAM input seed mailbox (`x : BitVec 32`). -/
def FIVE_CORE_SEED_ADDR   : BitVec 32 := 0x6101_0000#32

/-- Main SRAM output result mailbox (`fiveCoreSpec x : BitVec 32`). -/
def FIVE_CORE_RESULT_ADDR : BitVec 32 := 0x6101_0004#32

/-- Both mailbox words lie in Main SRAM M2, are 4-byte aligned, and are strictly disjoint
from `boot0`'s `.data` `[0x6100_0000, 0x6100_5000)` and stack `[0x611f_0000, 0x6120_0000)`. -/
theorem fiveCoreMailbox_valid :
    SRAM_BASE.toNat ≤ FIVE_CORE_SEED_ADDR.toNat ∧
    FIVE_CORE_RESULT_ADDR.toNat + 4 ≤ SRAM_TOP.toNat ∧
    0x6100_5000 ≤ FIVE_CORE_SEED_ADDR.toNat ∧
    FIVE_CORE_RESULT_ADDR.toNat + 4 ≤ 0x611f_0000 ∧
    (FIVE_CORE_SEED_ADDR &&& 3#32) = 0#32 ∧
    (FIVE_CORE_RESULT_ADDR &&& 3#32) = 0#32 ∧
    Boot0.boot0Aperture FIVE_CORE_SEED_ADDR = .m2 ∧
    Boot0.boot0Aperture FIVE_CORE_RESULT_ADDR = .m2 := by
  decide

/-! ## 3. All 4 BIO Core Firmware Programs (`25` Words Total, Tier-2 Errata-Free + `NoExt`) -/

/-- Readable `Kraken.RISCV.Program` for BIO Core 0 (`7` words):
sets `event[1]` (READY), pops `x` from `x16`, computes `3 * x + 1`, pushes to `x17`, parks. -/
def bioProg0Prog : Kraken.RISCV.Program :=
  [ .instr ⟨.ADDI .x28 .x0  (.int64 2)⟩
  , .instr ⟨.ADDI .x10 .x16 (.int64 0)⟩
  , .instr ⟨.ADDI .x11 .x0  (.int64 3)⟩
  , .instr ⟨.MUL  .x10 .x10 .x11⟩
  , .instr ⟨.ADDI .x10 .x10 (.int64 1)⟩
  , .instr ⟨.ADDI .x17 .x10 (.int64 0)⟩
  , .instr ⟨.BEQ  .x0  .x0  (.int64 0)⟩ ]

/-- Readable `Kraken.RISCV.Program` for BIO Core 1 (`4` words):
pops `y0` from `x17`, computes `y0 ^^^ 0x4A`, pushes to `x18`, parks. -/
def bioProg1Prog : Kraken.RISCV.Program :=
  [ .instr ⟨.ADDI .x10 .x17 (.int64 0)⟩
  , .instr ⟨.XORI .x10 .x10 (.int64 0x4A)⟩
  , .instr ⟨.ADDI .x18 .x10 (.int64 0)⟩
  , .instr ⟨.BEQ  .x0  .x0  (.int64 0)⟩ ]

/-- Readable `Kraken.RISCV.Program` for BIO Core 2 (`6` words):
pops `y1` from `x18`, computes `5 * y1 + 7`, pushes to `x19`, parks. -/
def bioProg2Prog : Kraken.RISCV.Program :=
  [ .instr ⟨.ADDI .x10 .x18 (.int64 0)⟩
  , .instr ⟨.ADDI .x11 .x0  (.int64 5)⟩
  , .instr ⟨.MUL  .x10 .x10 .x11⟩
  , .instr ⟨.ADDI .x10 .x10 (.int64 7)⟩
  , .instr ⟨.ADDI .x19 .x10 (.int64 0)⟩
  , .instr ⟨.BEQ  .x0  .x0  (.int64 0)⟩ ]

/-- Readable `Kraken.RISCV.Program` for BIO Core 3 (`8` words):
pops `y2` from `x19`, extracts `cid = 3` from `x31` via two `srli 15` (avoiding E2 `shamt=20`),
adds `3`, pushes `fiveCoreSpec x` to `x16`, sets `event[0]` (DONE) and `gpio[0]`, parks. -/
def bioProg3Prog : Kraken.RISCV.Program :=
  [ .instr ⟨.ADDI .x10 .x19 (.int64 0)⟩
  , .instr ⟨.SRLI .x11 .x31 15⟩
  , .instr ⟨.SRLI .x11 .x11 15⟩
  , .instr ⟨.ADD  .x10 .x10 .x11⟩
  , .instr ⟨.ADDI .x16 .x10 (.int64 0)⟩
  , .instr ⟨.ADDI .x28 .x0  (.int64 1)⟩
  , .instr ⟨.ADDI .x22 .x0  (.int64 1)⟩
  , .instr ⟨.BEQ  .x0  .x0  (.int64 0)⟩ ]

/-- Pure computable 32-bit instruction words for BIO Core 0 (`7` words). -/
def bioProg0Words : List (BitVec 32) :=
  [ 0x00200e13#32  -- addi x28, x0, 2
  , 0x00080513#32  -- addi x10, x16, 0
  , 0x00300593#32  -- addi x11, x0, 3
  , 0x02b50533#32  -- mul  x10, x10, x11
  , 0x00150513#32  -- addi x10, x10, 1
  , 0x00050893#32  -- addi x17, x10, 0
  , 0x00000063#32  -- beq  x0, x0, 0
  ]

/-- Pure computable 32-bit instruction words for BIO Core 1 (`4` words). -/
def bioProg1Words : List (BitVec 32) :=
  [ 0x00088513#32  -- addi x10, x17, 0
  , 0x04a54513#32  -- xori x10, x10, 0x4A
  , 0x00050913#32  -- addi x18, x10, 0
  , 0x00000063#32  -- beq  x0, x0, 0
  ]

/-- Pure computable 32-bit instruction words for BIO Core 2 (`6` words). -/
def bioProg2Words : List (BitVec 32) :=
  [ 0x00090513#32  -- addi x10, x18, 0
  , 0x00500593#32  -- addi x11, x0, 5
  , 0x02b50533#32  -- mul  x10, x10, x11
  , 0x00750513#32  -- addi x10, x10, 7
  , 0x00050993#32  -- addi x19, x10, 0
  , 0x00000063#32  -- beq  x0, x0, 0
  ]

/-- Pure computable 32-bit instruction words for BIO Core 3 (`8` words). -/
def bioProg3Words : List (BitVec 32) :=
  [ 0x00098513#32  -- addi x10, x19, 0
  , 0x00ffd593#32  -- srli x11, x31, 15
  , 0x00f5d593#32  -- srli x11, x11, 15
  , 0x00b50533#32  -- add  x10, x10, x11
  , 0x00050813#32  -- addi x16, x10, 0
  , 0x00100e13#32  -- addi x28, x0, 1
  , 0x00100b13#32  -- addi x22, x0, 1
  , 0x00000063#32  -- beq  x0, x0, 0
  ]

/-- Lookup BIO firmware word list by `cid : CoreId`. -/
def bioProgWords (cid : CoreId) : List (BitVec 32) :=
  match cid.val with
  | 0 => bioProg0Words
  | 1 => bioProg1Words
  | 2 => bioProg2Words
  | _ => bioProg3Words

/-- Contiguous `25`-word concatenation embedded in `vexStage1Bytes` `.rodata`. -/
def allBioProgWords : List (BitVec 32) :=
  bioProg0Words ++ bioProg1Words ++ bioProg2Words ++ bioProg3Words

theorem allBioProgWords_length : allBioProgWords.length = 25 := rfl

/-- True iff `op` emits zero memory load/store transactions and zero indirect `JALR` jumps
(static `NoExt` guarantee: BIO core emits zero external BDMA accesses!). -/
def isBioNoMemOp (op : Operation) : Bool :=
  match op with
  | .LB _ _ | .LH _ _ | .LW _ _ | .LBU _ _ | .LHU _ _
  | .SB _ _ | .SH _ _ | .SW _ _ | .JALR _ _ _ => false
  | _ => true

/-- Combined static discipline check: Tier-2 errata-free (`bioWellFormedInstr`), zero `x20`
quanta reads (`!bioQuantaRd`), and zero external BDMA memory accesses (`isBioNoMemOp`). -/
def isBioNoQuantaAndNoExt (d : DecodedBioInstr) : Bool :=
  bioWellFormedInstr d && !bioQuantaRd d && isBioNoMemOp d.instr.op

/-- Exact kernel agreement between readable `Kraken.RISCV.Program` defs and computable
`BitVec 32` literals for all 4 BIO cores (`bioAssembleWords` and `bioAssembleWords!`). -/
theorem bioProgs_assemble_exact :
    bioAssembleWords bioProg0Prog = some bioProg0Words ∧
    bioAssembleWords bioProg1Prog = some bioProg1Words ∧
    bioAssembleWords bioProg2Prog = some bioProg2Words ∧
    bioAssembleWords bioProg3Prog = some bioProg3Words ∧
    bioAssembleWords! bioProg0Prog = bioProg0Words ∧
    bioAssembleWords! bioProg1Prog = bioProg1Words ∧
    bioAssembleWords! bioProg2Prog = bioProg2Words ∧
    bioAssembleWords! bioProg3Prog = bioProg3Words :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Static Errata-Freedom, Decode, & `NoExt` Certificate (`bioProgs_errata_free`):**
All 4 BIO programs (`25` words total) pass Tier-2 `checkBioWords`, Tier-1
`checkBioRefinableWords`, and `isBioNoQuantaAndNoExt` (zero E1–E16 errata, zero `none`
decodes, zero `x20` quanta reads, zero external BDMA memory ops). -/
theorem bioProgs_errata_free :
    (∀ cid : CoreId, checkBioWords (bioProgWords cid) = true) ∧
    (∀ cid : CoreId, checkBioRefinableWords (bioProgWords cid) = true) ∧
    (∀ cid : CoreId, checkBioWordsWith isBioNoQuantaAndNoExt (bioProgWords cid) = true) ∧
    allBioProgWords.all (fun w =>
      match bioDecode (w.extractLsb' 0 16) w with
      | some d => !bioQuantaRd d && isBioNoMemOp d.instr.op
      | none   => false) = true := by
  decide

/-! ## 4. VexRiscv Stage-1 BIO Loader & Readback Binary (`BOOT1_START = 0x6002_0000`) -/

-- Named Stage-1 PCs (relative to `BOOT1_START = 0x6002_0000#32`)
def VEX_STAGE1_ENTRY_PC : BitVec 32 := 0x6002_0000#32  -- +0x00: entry
def VEX_SCRUB_POLL_PC   : BitVec 32 := 0x6002_0008#32  -- +0x08: sync unreset `pclkSnap`
def VEX_READY_POLL_PC   : BitVec 32 := 0x6002_0054#32  -- +0x54: poll Core 0 `event[1]` READY
def VEX_DONE_POLL_PC    : BitVec 32 := 0x6002_006C#32  -- +0x6C: poll Core 3 `event[0]` DONE
def VEX_READBACK_PC     : BitVec 32 := 0x6002_0078#32  -- +0x78: single `LW a0, SFR_RXF0`
def VEX_DONE_PC         : BitVec 32 := 0x6002_0080#32  -- +0x80: clean park (`beq x0, x0, 0`)
def VEX_LOAD_VERIFY_PC  : BitVec 32 := 0x6002_0084#32  -- +0x84: `load_verify(a0, a1, a2)`
def VEX_WAIT_WR_PC      : BitVec 32 := 0x6002_0098#32  -- +0x98: double-read verify wait loop
def VEX_SKIP_WR_PC      : BitVec 32 := 0x6002_00A4#32  -- +0xA4: advance pointers & loop
def VEX_RODATA_OFF      : Nat       := 0xB8            -- 184 bytes = 46 * 4
def VEX_RODATA_PC       : BitVec 32 := 0x6002_00B8#32  -- +0xB8: 25-word `allBioProgWords`

/-- Readable `Kraken.RISCV.Program` for VexRiscv Stage-1 (`46` RV32IM instructions at
`BOOT1_START = 0x6002_0000`).
Note on `AmbaBusStep` soundness: starting from `A4 BioResetOK` (`BioSystem.init` with arbitrary
`imems`, arbitrary `pclkSnap`, arbitrary `imemLatch`), we issue `SW SFR_CTRL, 0` (same address
as later `SW SFR_CTRL, 0x0FF`, so per-address FIFO orders them strictly) and poll
`SFR_EVENT_STATUS & 3 == 0` to sync `pclkSnap`, avoiding any un-drainable dangling writes to
`SFR_FIFO_CLR`/`SFR_EVENT_CLR` (all 4 FIFOs are already empty at reset and reset again
atomically by `SFR_CTRL := 0x0FF` in `finishRestart`). -/
def vexStage1CodeProg : Kraken.RISCV.Program :=
  [ -- Phase 1: disable BIO & sync unreset `pclkSnap` (`+0x00..+0x10`)
    .instr ⟨.LUI  .s0 (.int64 0x50124)⟩
  , .instr ⟨.SW   .x0 { base := .s0, offset := .int64 0 }⟩
  , .label "scrub_poll"
  , .instr ⟨.LW   .t0 { base := .s0, offset := .int64 0x40 }⟩
  , .instr ⟨.ANDI .t0 .t0 (.int64 3)⟩
  , .instr ⟨.BNE  .t0 .x0 (.label "scrub_poll")⟩
    -- Phase 2: load & double-read verify all 25 BIO IMEM words (`+0x14..+0x48`)
  , .instr ⟨.LUI  .a1 (.int64 0x60020)⟩
  , .instr ⟨.ADDI .a1 .a1 (.int64 0xB8)⟩
  , .instr ⟨.LUI  .a0 (.int64 0x50125)⟩
  , .instr ⟨.ADDI .a2 .x0 (.int64 7)⟩
  , .instr ⟨.JAL  .ra (.label "load_verify")⟩
  , .instr ⟨.LUI  .a0 (.int64 0x50126)⟩
  , .instr ⟨.ADDI .a2 .x0 (.int64 4)⟩
  , .instr ⟨.JAL  .ra (.label "load_verify")⟩
  , .instr ⟨.LUI  .a0 (.int64 0x50127)⟩
  , .instr ⟨.ADDI .a2 .x0 (.int64 6)⟩
  , .instr ⟨.JAL  .ra (.label "load_verify")⟩
  , .instr ⟨.LUI  .a0 (.int64 0x50128)⟩
  , .instr ⟨.ADDI .a2 .x0 (.int64 8)⟩
  , .instr ⟨.JAL  .ra (.label "load_verify")⟩
    -- Phase 3: atomic launch, READY poll, seed push, DONE poll, readback, park (`+0x4C..+0x80`)
  , .instr ⟨.ADDI .t0 .x0 (.int64 0xFF)⟩
  , .instr ⟨.SW   .t0 { base := .s0, offset := .int64 0 }⟩
  , .label "ready_poll"
  , .instr ⟨.LW   .t0 { base := .s0, offset := .int64 0x40 }⟩
  , .instr ⟨.ANDI .t0 .t0 (.int64 2)⟩
  , .instr ⟨.BEQ  .t0 .x0 (.label "ready_poll")⟩
  , .instr ⟨.LUI  .s1 (.int64 0x61010)⟩
  , .instr ⟨.LW   .t0 { base := .s1, offset := .int64 0 }⟩
  , .instr ⟨.SW   .t0 { base := .s0, offset := .int64 0x10 }⟩
  , .label "done_poll"
  , .instr ⟨.LW   .t0 { base := .s0, offset := .int64 0x40 }⟩
  , .instr ⟨.ANDI .t0 .t0 (.int64 1)⟩
  , .instr ⟨.BEQ  .t0 .x0 (.label "done_poll")⟩
  , .instr ⟨.LW   .a0 { base := .s0, offset := .int64 0x20 }⟩
  , .instr ⟨.SW   .a0 { base := .s1, offset := .int64 4 }⟩
  , .label "done"
  , .instr ⟨.BEQ  .x0 .x0 (.label "done")⟩
    -- Subroutine `load_verify(dst=a0, src=a1, cnt=a2)` (`+0x84..+0xB4`)
  , .label "load_verify"
  , .instr ⟨.LW   .t1 { base := .a1, offset := .int64 0 }⟩
  , .instr ⟨.LW   .t0 { base := .a0, offset := .int64 0 }⟩
  , .instr ⟨.LW   .t0 { base := .a0, offset := .int64 0 }⟩
  , .instr ⟨.BEQ  .t0 .t1 (.label "skip_wr")⟩
  , .instr ⟨.SW   .t1 { base := .a0, offset := .int64 0 }⟩
  , .label "wait_wr"
  , .instr ⟨.LW   .t0 { base := .a0, offset := .int64 0 }⟩
  , .instr ⟨.LW   .t0 { base := .a0, offset := .int64 0 }⟩
  , .instr ⟨.BNE  .t0 .t1 (.label "wait_wr")⟩
  , .label "skip_wr"
  , .instr ⟨.ADDI .a1 .a1 (.int64 4)⟩
  , .instr ⟨.ADDI .a0 .a0 (.int64 4)⟩
  , .instr ⟨.ADDI .a2 .a2 (.int64 (-1))⟩
  , .instr ⟨.BNE  .a2 .x0 (.label "load_verify")⟩
  , .instr ⟨.JALR .x0 .ra (.int64 0)⟩ ]

/-- Exact resolved `Kraken.RISCV.Instr` sequence expected from `decode32 .RV32` on all `46`
code words of `vexStage1CodeWords`. -/
def vexStage1ExpectedInstrs : List Instr :=
  [ ⟨.LUI  .s0 (.int64 0x50124)⟩
  , ⟨.SW   .x0 { base := .s0, offset := .int64 0 }⟩
  , ⟨.LW   .t0 { base := .s0, offset := .int64 0x40 }⟩
  , ⟨.ANDI .t0 .t0 (.int64 3)⟩
  , ⟨.BNE  .t0 .x0 (.int64 (-8))⟩
  , ⟨.LUI  .a1 (.int64 0x60020)⟩
  , ⟨.ADDI .a1 .a1 (.int64 0xB8)⟩
  , ⟨.LUI  .a0 (.int64 0x50125)⟩
  , ⟨.ADDI .a2 .x0 (.int64 7)⟩
  , ⟨.JAL  .ra (.int64 96)⟩
  , ⟨.LUI  .a0 (.int64 0x50126)⟩
  , ⟨.ADDI .a2 .x0 (.int64 4)⟩
  , ⟨.JAL  .ra (.int64 84)⟩
  , ⟨.LUI  .a0 (.int64 0x50127)⟩
  , ⟨.ADDI .a2 .x0 (.int64 6)⟩
  , ⟨.JAL  .ra (.int64 72)⟩
  , ⟨.LUI  .a0 (.int64 0x50128)⟩
  , ⟨.ADDI .a2 .x0 (.int64 8)⟩
  , ⟨.JAL  .ra (.int64 60)⟩
  , ⟨.ADDI .t0 .x0 (.int64 0xFF)⟩
  , ⟨.SW   .t0 { base := .s0, offset := .int64 0 }⟩
  , ⟨.LW   .t0 { base := .s0, offset := .int64 0x40 }⟩
  , ⟨.ANDI .t0 .t0 (.int64 2)⟩
  , ⟨.BEQ  .t0 .x0 (.int64 (-8))⟩
  , ⟨.LUI  .s1 (.int64 0x61010)⟩
  , ⟨.LW   .t0 { base := .s1, offset := .int64 0 }⟩
  , ⟨.SW   .t0 { base := .s0, offset := .int64 0x10 }⟩
  , ⟨.LW   .t0 { base := .s0, offset := .int64 0x40 }⟩
  , ⟨.ANDI .t0 .t0 (.int64 1)⟩
  , ⟨.BEQ  .t0 .x0 (.int64 (-8))⟩
  , ⟨.LW   .a0 { base := .s0, offset := .int64 0x20 }⟩
  , ⟨.SW   .a0 { base := .s1, offset := .int64 4 }⟩
  , ⟨.BEQ  .x0 .x0 (.int64 0)⟩
  , ⟨.LW   .t1 { base := .a1, offset := .int64 0 }⟩
  , ⟨.LW   .t0 { base := .a0, offset := .int64 0 }⟩
  , ⟨.LW   .t0 { base := .a0, offset := .int64 0 }⟩
  , ⟨.BEQ  .t0 .t1 (.int64 20)⟩
  , ⟨.SW   .t1 { base := .a0, offset := .int64 0 }⟩
  , ⟨.LW   .t0 { base := .a0, offset := .int64 0 }⟩
  , ⟨.LW   .t0 { base := .a0, offset := .int64 0 }⟩
  , ⟨.BNE  .t0 .t1 (.int64 (-8))⟩
  , ⟨.ADDI .a1 .a1 (.int64 4)⟩
  , ⟨.ADDI .a0 .a0 (.int64 4)⟩
  , ⟨.ADDI .a2 .a2 (.int64 (-1))⟩
  , ⟨.BNE  .a2 .x0 (.int64 (-44))⟩
  , ⟨.JALR .x0 .ra (.int64 0)⟩ ]

/-- Pure computable 32-bit machine-code words for VexRiscv Stage-1 (`46` code words). -/
def vexStage1CodeWords : List (BitVec 32) :=
  [ 0x50124437#32, 0x00042023#32, 0x04042283#32, 0x0032f293#32, 0xfe029ce3#32
  , 0x600205b7#32, 0x0b858593#32, 0x50125537#32, 0x00700613#32, 0x060000ef#32
  , 0x50126537#32, 0x00400613#32, 0x054000ef#32, 0x50127537#32, 0x00600613#32
  , 0x048000ef#32, 0x50128537#32, 0x00800613#32, 0x03c000ef#32, 0x0ff00293#32
  , 0x00542023#32, 0x04042283#32, 0x0022f293#32, 0xfe028ce3#32, 0x610104b7#32
  , 0x0004a283#32, 0x00542823#32, 0x04042283#32, 0x0012f293#32, 0xfe028ce3#32
  , 0x02042503#32, 0x00a4a223#32, 0x00000063#32, 0x0005a303#32, 0x00052283#32
  , 0x00052283#32, 0x00628a63#32, 0x00652023#32, 0x00052283#32, 0x00052283#32
  , 0xfe629ce3#32, 0x00458593#32, 0x00450513#32, 0xfff60613#32, 0xfc061ae3#32
  , 0x00008067#32 ]

/-- Complete contiguous Stage-1 RRAM image words (`46` code + `25` `.rodata` = `71` words). -/
def vexStage1Words : List (BitVec 32) :=
  vexStage1CodeWords ++ allBioProgWords

/-- Complete contiguous Stage-1 RRAM byte image (`284` bytes, loaded at `BOOT1_START`). -/
def vexStage1Bytes : ByteArray :=
  bioWordsToBytes vexStage1Words

/-- Read a little-endian 32-bit word from `ba` at byte offset `off` (`0` out of bounds). -/
def readU32LE (ba : ByteArray) (off : Nat) : BitVec 32 :=
  let b (k : Nat) : BitVec 8 :=
    if h : off + k < ba.size then (ba.get (off + k) h).toBitVec else 0#8
  b 3 ++ (b 2 ++ (b 1 ++ b 0))

/-- Exact kernel assembly proof: `vexStage1CodeWords` equals `bioAssembleWords!` of
`vexStage1CodeProg` at `BOOT1_START = 0x6002_0000`. -/
theorem vexStage1Code_assemble_exact :
    bioAssembleWords vexStage1CodeProg BOOT1_START = some vexStage1CodeWords ∧
    bioAssembleWords! vexStage1CodeProg BOOT1_START = vexStage1CodeWords :=
  ⟨rfl, rfl⟩

/-- Every one of the `46` Stage-1 code words decodes via `Kraken.RISCV.decode32 .RV32` to the
exact expected `Kraken.RISCV.Instr`, and all `11` branch/jump targets land on named PCs. -/
theorem vexStage1Code_decode_exact :
    vexStage1CodeWords.length = 46 ∧
    vexStage1ExpectedInstrs.length = 46 ∧
    (List.range 46).all (fun i =>
      decode32 .RV32 (vexStage1CodeWords.getD i 0#32) ==
        some (vexStage1ExpectedInstrs.getD i ⟨.ADDI .x0 .x0 (.int64 0)⟩)) = true ∧
    (BOOT1_START + 0x10#32 + BitVec.ofInt 32 (-8) = VEX_SCRUB_POLL_PC) ∧
    (BOOT1_START + 0x24#32 + 96#32 = VEX_LOAD_VERIFY_PC) ∧
    (BOOT1_START + 0x30#32 + 84#32 = VEX_LOAD_VERIFY_PC) ∧
    (BOOT1_START + 0x3C#32 + 72#32 = VEX_LOAD_VERIFY_PC) ∧
    (BOOT1_START + 0x48#32 + 60#32 = VEX_LOAD_VERIFY_PC) ∧
    (BOOT1_START + 0x5C#32 + BitVec.ofInt 32 (-8) = VEX_READY_POLL_PC) ∧
    (BOOT1_START + 0x74#32 + BitVec.ofInt 32 (-8) = VEX_DONE_POLL_PC) ∧
    (BOOT1_START + 0x90#32 + 20#32 = VEX_SKIP_WR_PC) ∧
    (BOOT1_START + 0xA0#32 + BitVec.ofInt 32 (-8) = VEX_WAIT_WR_PC) ∧
    (BOOT1_START + 0xB0#32 + BitVec.ofInt 32 (-44) = VEX_LOAD_VERIFY_PC) ∧
    (BOOT1_START + BitVec.ofNat 32 VEX_RODATA_OFF = VEX_RODATA_PC) := by
  decide

private theorem byteArray_get_push_lt (ba : ByteArray) (b : UInt8) (i : Nat) (hi : i < ba.size) :
    (ba.push b).get i (by simp [ByteArray.size_push]; omega) = ba.get i hi := by
  exact Array.getElem_push_lt hi

private theorem byteArray_get_push_eq (ba : ByteArray) (b : UInt8) :
    (ba.push b).get ba.size (by simp [ByteArray.size_push]) = b := by
  exact Array.getElem_push_eq

private theorem pushWordLE_size (ba : ByteArray) (w : BitVec 32) :
    (pushWordLE ba w).size = ba.size + 4 := by
  unfold pushWordLE
  simp [ByteArray.size_push]

private theorem pushWordLE_get_lt (ba : ByteArray) (w : BitVec 32) (i : Nat) (hi : i < ba.size) :
    (pushWordLE ba w).get i (by rw [pushWordLE_size]; omega) = ba.get i hi := by
  unfold pushWordLE
  let b0 := UInt8.ofBitVec (w.extractLsb' 0 8)
  let b1 := UInt8.ofBitVec (w.extractLsb' 8 8)
  let b2 := UInt8.ofBitVec (w.extractLsb' 16 8)
  let b3 := UInt8.ofBitVec (w.extractLsb' 24 8)
  have h1 : i < (ba.push b0).size := by simp [ByteArray.size_push]; omega
  have h2 : i < ((ba.push b0).push b1).size := by simp [ByteArray.size_push]; omega
  have h3 : i < (((ba.push b0).push b1).push b2).size := by simp [ByteArray.size_push]; omega
  change ((((ba.push b0).push b1).push b2).push b3).get i _ = ba.get i hi
  rw [byteArray_get_push_lt _ b3 i h3, byteArray_get_push_lt _ b2 i h2,
      byteArray_get_push_lt _ b1 i h1, byteArray_get_push_lt _ b0 i hi]

private theorem bv32_repack_bytes (w : BitVec 32) :
    w.extractLsb' 24 8 ++ (w.extractLsb' 16 8 ++ (w.extractLsb' 8 8 ++ w.extractLsb' 0 8)) = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_append]
  by_cases h24 : i < 24
  · simp only [h24, ↓reduceIte, BitVec.getLsbD_append]
    by_cases h16 : i < 16
    · simp only [h16, ↓reduceIte]
      by_cases h8 : i < 8
      · simp [h8]
      · have hsub : 8 + (i - 8) = i := by omega
        simp [h8, show i - 8 < 8 by omega, hsub]
    · have hsub : 16 + (i - 16) = i := by omega
      simp [h16, show i - 16 < 8 by omega, hsub]
  · have hsub : 24 + (i - 24) = i := by omega
    simp [h24, show i - 24 < 8 by omega, hsub]

private theorem readU32LE_pushWordLE_lt (ba : ByteArray) (w : BitVec 32) (off : Nat)
    (hoff : off + 4 ≤ ba.size) :
    readU32LE (pushWordLE ba w) off = readU32LE ba off := by
  unfold readU32LE
  have hs := pushWordLE_size ba w
  have h0 : off + 0 < ba.size := by omega
  have h1 : off + 1 < ba.size := by omega
  have h2 : off + 2 < ba.size := by omega
  have h3 : off + 3 < ba.size := by omega
  have hp0 : off + 0 < (pushWordLE ba w).size := by omega
  have hp1 : off + 1 < (pushWordLE ba w).size := by omega
  have hp2 : off + 2 < (pushWordLE ba w).size := by omega
  have hp3 : off + 3 < (pushWordLE ba w).size := by omega
  simp only [h0, h1, h2, h3, hp0, hp1, hp2, hp3, ↓reduceDIte]
  rw [pushWordLE_get_lt ba w (off + 3) h3, pushWordLE_get_lt ba w (off + 2) h2,
      pushWordLE_get_lt ba w (off + 1) h1, pushWordLE_get_lt ba w (off + 0) h0]

private theorem readU32LE_pushWordLE_end (ba : ByteArray) (w : BitVec 32) :
    readU32LE (pushWordLE ba w) ba.size = w := by
  unfold readU32LE
  have hs := pushWordLE_size ba w
  have hp0 : ba.size + 0 < (pushWordLE ba w).size := by omega
  have hp1 : ba.size + 1 < (pushWordLE ba w).size := by omega
  have hp2 : ba.size + 2 < (pushWordLE ba w).size := by omega
  have hp3 : ba.size + 3 < (pushWordLE ba w).size := by omega
  simp only [hp0, hp1, hp2, hp3, ↓reduceDIte]
  unfold pushWordLE
  let b0 := UInt8.ofBitVec (w.extractLsb' 0 8)
  let b1 := UInt8.ofBitVec (w.extractLsb' 8 8)
  let b2 := UInt8.ofBitVec (w.extractLsb' 16 8)
  let b3 := UInt8.ofBitVec (w.extractLsb' 24 8)
  let a1 := ba.push b0
  let a2 := a1.push b1
  let a3 := a2.push b2
  have ha1 : a1.size = ba.size + 1 := ByteArray.size_push
  have ha2 : a2.size = ba.size + 2 := by rw [ByteArray.size_push, ha1]
  have ha3 : a3.size = ba.size + 3 := by rw [ByteArray.size_push, ha2]
  have g0 : (a3.push b3).get (ba.size + 0) (by rw [ByteArray.size_push, ha3]; omega) = b0 := by
    rw [byteArray_get_push_lt a3 b3 _ (by rw [ha3]; omega),
        byteArray_get_push_lt a2 b2 _ (by rw [ha2]; omega),
        byteArray_get_push_lt a1 b1 _ (by rw [ha1]; omega)]
    exact byteArray_get_push_eq ba b0
  have g1 : (a3.push b3).get (ba.size + 1) (by rw [ByteArray.size_push, ha3]; omega) = b1 := by
    rw [byteArray_get_push_lt a3 b3 _ (by rw [ha3]; omega),
        byteArray_get_push_lt a2 b2 _ (by rw [ha2]; omega)]
    simpa [ha1] using byteArray_get_push_eq a1 b1
  have g2 : (a3.push b3).get (ba.size + 2) (by rw [ByteArray.size_push, ha3]; omega) = b2 := by
    rw [byteArray_get_push_lt a3 b3 _ (by rw [ha3]; omega)]
    simpa [ha2] using byteArray_get_push_eq a2 b2
  have g3 : (a3.push b3).get (ba.size + 3) (by rw [ByteArray.size_push, ha3]; omega) = b3 := by
    simpa [ha3] using byteArray_get_push_eq a3 b3
  change ((a3.push b3).get (ba.size + 3) _).toBitVec ++
    (((a3.push b3).get (ba.size + 2) _).toBitVec ++
      (((a3.push b3).get (ba.size + 1) _).toBitVec ++
        ((a3.push b3).get (ba.size + 0) _).toBitVec)) = w
  rw [g0, g1, g2, g3]
  exact bv32_repack_bytes w

private theorem foldl_pushWordLE_size (ws : List (BitVec 32)) (ba : ByteArray) :
    (ws.foldl pushWordLE ba).size = ba.size + 4 * ws.length := by
  induction ws generalizing ba with
  | nil => simp
  | cons w rest ih =>
    simp only [List.foldl_cons, List.length_cons, ih, pushWordLE_size]; omega

private theorem foldl_pushWordLE_readU32LE_lt (ws : List (BitVec 32)) (ba : ByteArray)
    (off : Nat) (hoff : off + 4 ≤ ba.size) :
    readU32LE (ws.foldl pushWordLE ba) off = readU32LE ba off := by
  induction ws generalizing ba with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.foldl_cons]
    rw [ih (pushWordLE ba w) (by rw [pushWordLE_size]; omega),
        readU32LE_pushWordLE_lt ba w off hoff]

private theorem foldl_pushWordLE_readU32LE_new (ws : List (BitVec 32)) (ba : ByteArray)
    (i : Nat) (hi : i < ws.length) :
    readU32LE (ws.foldl pushWordLE ba) (ba.size + 4 * i) = ws[i] := by
  induction ws generalizing ba i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons w rest ih =>
    cases i with
    | zero =>
      simp only [List.foldl_cons, Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero]
      rw [foldl_pushWordLE_readU32LE_lt rest (pushWordLE ba w) ba.size
            (by rw [pushWordLE_size]; omega),
          readU32LE_pushWordLE_end ba w]
    | succ k =>
      have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
      simp only [List.foldl_cons, List.getElem_cons_succ]
      have hOff : ba.size + 4 * (k + 1) = (pushWordLE ba w).size + 4 * k := by
        rw [pushWordLE_size]; omega
      rw [hOff]
      exact ih (pushWordLE ba w) k hk

theorem bioWordsToBytes_size (ws : List (BitVec 32)) :
    (bioWordsToBytes ws).size = 4 * ws.length := by
  unfold bioWordsToBytes
  rw [foldl_pushWordLE_size]
  simp

theorem readU32LE_bioWordsToBytes (ws : List (BitVec 32)) (i : Nat) (hi : i < ws.length) :
    readU32LE (bioWordsToBytes ws) (4 * i) = ws[i] := by
  unfold bioWordsToBytes
  simpa using foldl_pushWordLE_readU32LE_new ws ByteArray.empty i hi

/-- Partition bounds & `.rodata` word-for-word certificate: `vexStage1Bytes` (`284` B) fits
strictly inside `[BOOT1_START, LOADER_START)`, disjoint from `boot0`, and every code/rodata
word in `vexStage1Bytes` matches `vexStage1Words` / `allBioProgWords` bit-for-bit. -/
theorem vexStage1_partition_and_rodata_exact :
    BOOT0_START.toNat + bao1xBoot0Size < BOOT1_START.toNat ∧
    BOOT1_START.toNat + vexStage1Bytes.size ≤ LOADER_START.toNat ∧
    vexStage1Words.length = 71 ∧
    vexStage1Bytes.size = 284 ∧
    (∀ (i : Nat) (hi : i < vexStage1Words.length),
      readU32LE vexStage1Bytes (4 * i) = vexStage1Words[i]) ∧
    (∀ (i : Nat) (hi : i < allBioProgWords.length),
      readU32LE vexStage1Bytes (VEX_RODATA_OFF + 4 * i) = allBioProgWords[i]) := by
  have hLen : vexStage1Words.length = 71 := rfl
  have hSize : vexStage1Bytes.size = 284 := by
    unfold vexStage1Bytes; rw [bioWordsToBytes_size, hLen]
  refine ⟨by decide, by rw [hSize]; decide, hLen, hSize, ?_, ?_⟩
  · intro i hi
    exact readU32LE_bioWordsToBytes vexStage1Words i hi
  · intro i hi
    have hOff : VEX_RODATA_OFF + 4 * i = 4 * (46 + i) := by
      unfold VEX_RODATA_OFF; omega
    have h46 : 46 + i < (vexStage1CodeWords ++ allBioProgWords).length := by
      rw [List.length_append]; have hc : vexStage1CodeWords.length = 46 := rfl; omega
    unfold vexStage1Bytes vexStage1Words
    rw [hOff, readU32LE_bioWordsToBytes (vexStage1CodeWords ++ allBioProgWords) (46 + i) h46]
    have hCodeLen : vexStage1CodeWords.length = 46 := rfl
    rw [List.getElem_append_right (by omega)]
    simp [hCodeLen]

/-! ## 5. Coupled 5-Core State Machine (`FiveCoreState`, `FiveCoreStep`, `FiveCoreSteps`) -/

/-- Complete coupled 5-core Baochip-1x architectural state:
VexRiscv M-mode (`MmioState 32`) × Conservative AMBA bus (`AmbaBusState`) ×
4-Core BIO PicoRV32 subsystem (`BioSystem`). -/
abbrev FiveCoreState := MmioState 32 × AmbaBusState × BioSystem

/-- Byte-enable strobe `WSTRB` implied by a VexRiscv store of width `bits` at `addr`.
Aligned 32-bit `SW` produces `0xF#4`; sub-word or unaligned stores produce `≠ 0xF#4`
(triggering total havoc in `AmbaBusStep.commitOp`). -/
def strbOfBits (addr : BitVec 32) (bits : Nat) : BitVec 4 :=
  if bits == 32 && (addr &&& 3#32 == 0#32) then 0xF#4
  else if bits == 16 then if addr.getLsbD 1 then 0b1100#4 else 0b0011#4
  else if bits == 8 then 1#4 <<< (addr.extractLsb' 0 2).toNat
  else 0#4

/-- Extract the physical 32-bit target address of a `Kraken.RISCV.MmioEvent 32`. -/
def mmioEventAddr : MmioEvent 32 → BitVec 32
  | .read  addr _ _ => addr
  | .write addr _ _ => addr

/-- Synchronize a chronological list of `MmioEvent 32` emitted by one VexRiscv instruction onto
`(AmbaBusState × BioSystem)`:
- BIO M0 events (`IsBioM0Addr`) execute `AmbaBusStep.store` / `AmbaBusStep.load` (`ok = true`),
- Non-BIO M0/M1 events (`SYSCTRL`, `RRC`, `COMBOHASH`, `CoreUser`, `Timer0`, `IrqArray13`)
  pass through `env : MmioEnv 32` without disturbing the BIO bus. -/
inductive SyncMmioEventsToBus :
    List (MmioEvent 32) → (AmbaBusState × BioSystem) → (AmbaBusState × BioSystem) → Prop where
  | nil (s : AmbaBusState × BioSystem) :
      SyncMmioEventsToBus [] s s
  | nonBio {ev : MmioEvent 32} {rest : List (MmioEvent 32)} {s s' : AmbaBusState × BioSystem}
      (hNotBio : ¬ IsBioM0Addr (mmioEventAddr ev))
      (hRest   : SyncMmioEventsToBus rest s s') :
      SyncMmioEventsToBus (ev :: rest) s s'
  | bioWrite {addr val : BitVec 32} {bits : Nat} {rest : List (MmioEvent 32)}
      {s s1 s2 : AmbaBusState × BioSystem}
      (hBio  : IsBioM0Addr addr)
      (hStep : AmbaBusStep s
        (.store { addr := addr, data := val, strb := strbOfBits addr bits }) s1)
      (hRest : SyncMmioEventsToBus rest s1 s2) :
      SyncMmioEventsToBus (.write addr val bits :: rest) s s2
  | bioRead {addr val : BitVec 32} {bits : Nat} {rest : List (MmioEvent 32)}
      {s s1 s2 : AmbaBusState × BioSystem}
      (hBio  : IsBioM0Addr addr)
      (hStep : AmbaBusStep s (.load addr bits val true) s1)
      (hRest : SyncMmioEventsToBus rest s1 s2) :
      SyncMmioEventsToBus (.read addr val bits :: rest) s s2

/-- Agreement between ambient non-BIO MMIO environment `env` and per-step `envStep`:
identical on all non-BIO addresses and `extMip`, while BIO M0 read responses are supplied
nondeterministically by `AmbaBusStep.load` via `SyncMmioEventsToBus`. -/
def EnvAgreesNonBio (env envStep : MmioEnv 32) : Prop :=
  (∀ t a b, ¬ IsBioM0Addr a → envStep.mmioRead t a b = env.mmioRead t a b) ∧
  envStep.extMip = env.extMip

/-- Memory layout predicate for 5-core execution: `Boot0`'s M0/M1 unmapped + `bao1x-boot0.img`
layout, plus `vexStage1Bytes` mapped at `[BOOT1_START, BOOT1_START + 284)` and Main SRAM
mailbox words `FIVE_CORE_SEED_ADDR` (`= x`) and `FIVE_CORE_RESULT_ADDR` mapped & writable. -/
def FiveCoreMemLayout (dmem : Mem 32) (x : BitVec 32) : Prop :=
  Boot0.Bao1xMmioMemLayout dmem ∧
  (∀ off, off + 4 ≤ vexStage1Bytes.size →
    Mem.loadInt dmem (BOOT1_START + BitVec.ofNat 32 off) 4 =
      some ((readU32LE vexStage1Bytes off).toNat : Int)) ∧
  Mem.loadInt dmem FIVE_CORE_SEED_ADDR 4 = some (x.toNat : Int) ∧
  (∃ r0 : Int, Mem.loadInt dmem FIVE_CORE_RESULT_ADDR 4 = some r0)

/-- Post-`boot0` / Stage-1 entry state predicate under `A4 BioResetOK` with arbitrary power-on
BIO `initRams : Vec4 Imem`, arbitrary unreset `bus.pclkSnap`, arbitrary `bus.imemLatch`, and
symbolic seed `x : BitVec 32` in Main SRAM `0x6101_0000`. -/
def FiveCoreStage1Init (initRams : Vec4 Imem) (x : BitVec 32) (st : FiveCoreState) : Prop :=
  let (vex, bus, bio) := st
  Boot0.JumpedToBoot1 vex BOOT1_START ∧
  FiveCoreMemLayout vex.mach.data.dmem x ∧
  AmbaBusState.Init bus ∧
  bio = { BioSystem.init with shared := { BioSystem.init.shared with imems := initRams } }

/-- Single transition of the coupled 5-core Baochip-1x system:
- `.vexBoot0`: VexRiscv retires one instruction from `bao1x-boot0.img`, routing any BIO M0
  events through `AmbaBusStep` and non-BIO M0/M1 events through `env`,
- `.vexStage1`: VexRiscv retires one instruction from `vexStage1Bytes` (`BOOT1_START`), routing
  any BIO M0 events through `AmbaBusStep` and non-BIO M0/M1 events through `env`,
- `.busTau`: any silent AMBA bus or 4-core BIO transition (`commitOp`, `finishRestart`,
  `refreshPclkSnap`, `bioStep`) interleaved arbitrarily with VexRiscv. -/
inductive FiveCoreStep (env : MmioEnv 32) : FiveCoreState → FiveCoreState → Prop where
  | vexBoot0 {vex vex' : MmioState 32} {bus bus' : AmbaBusState} {bio bio' : BioSystem}
      {envStep : MmioEnv 32} {pfx : List (MmioEvent 32)}
      (hEnv  : EnvAgreesNonBio env envStep)
      (hStep : MmioByteStep bao1xCfg bao1xBoot0Bytes BOOT0_START envStep vex vex')
      (hLog  : vex'.mmioLog = pfx ++ vex.mmioLog)
      (hSync : SyncMmioEventsToBus pfx.reverse (bus, bio) (bus', bio')) :
      FiveCoreStep env (vex, bus, bio) (vex', bus', bio')
  | vexStage1 {vex vex' : MmioState 32} {bus bus' : AmbaBusState} {bio bio' : BioSystem}
      {envStep : MmioEnv 32} {pfx : List (MmioEvent 32)}
      (hEnv  : EnvAgreesNonBio env envStep)
      (hStep : MmioByteStep bao1xCfg vexStage1Bytes BOOT1_START envStep vex vex')
      (hLog  : vex'.mmioLog = pfx ++ vex.mmioLog)
      (hSync : SyncMmioEventsToBus pfx.reverse (bus, bio) (bus', bio')) :
      FiveCoreStep env (vex, bus, bio) (vex', bus', bio')
  | busTau {vex : MmioState 32} {bus bus' : AmbaBusState} {bio bio' : BioSystem}
      (hBus : AmbaBusStep (bus, bio) .tau (bus', bio')) :
      FiveCoreStep env (vex, bus, bio) (vex, bus', bio')

/-- Reflexive-transitive multi-step execution of `FiveCoreStep`. -/
inductive FiveCoreSteps (env : MmioEnv 32) : FiveCoreState → FiveCoreState → Prop where
  | refl (st : FiveCoreState) : FiveCoreSteps env st st
  | step {s0 s1 s2 : FiveCoreState} :
      FiveCoreStep env s0 s1 → FiveCoreSteps env s1 s2 → FiveCoreSteps env s0 s2

theorem FiveCoreSteps.single {env : MmioEnv 32} {s0 s1 : FiveCoreState}
    (h : FiveCoreStep env s0 s1) : FiveCoreSteps env s0 s1 :=
  .step h (.refl s1)

theorem FiveCoreSteps.trans {env : MmioEnv 32} {s0 s1 s2 : FiveCoreState}
    (h1 : FiveCoreSteps env s0 s1) (h2 : FiveCoreSteps env s1 s2) :
    FiveCoreSteps env s0 s2 := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact .step hs (ih h2)

/-- Lift any silent `AmbaBusTauSteps` derivation directly into `FiveCoreSteps`. -/
theorem fiveCoreSteps_of_busTauSteps {env : MmioEnv 32} {vex : MmioState 32}
    {bus bus' : AmbaBusState} {bio bio' : BioSystem}
    (h : AmbaBusTauSteps (bus, bio) (bus', bio')) :
    FiveCoreSteps env (vex, bus, bio) (vex, bus', bio') := by
  suffices ∀ s0 s1, AmbaBusTauSteps s0 s1 →
      FiveCoreSteps env (vex, s0.1, s0.2) (vex, s1.1, s1.2) from
    this (bus, bio) (bus', bio') h
  intro s0 s1 hT
  induction hT with
  | refl _ => exact .refl _
  | step hOne _ ih => exact .step (.busTau hOne) ih

private theorem syncMmioEventsToBus_nonBio_all (evs : List (MmioEvent 32))
    (s : AmbaBusState × BioSystem)
    (hAll : ∀ ev ∈ evs, ¬ IsBioM0Addr (mmioEventAddr ev)) :
    SyncMmioEventsToBus evs s s := by
  induction evs with
  | nil => exact .nil s
  | cons ev rest ih =>
    exact .nonBio (hAll ev (List.mem_cons_self ..))
      (ih fun e he => hAll e (List.mem_cons_of_mem ev he))

private theorem fiveCoreSteps_of_boot0Steps_aux {env : MmioEnv bao1xCfg.bits} {n : Nat}
    {vex vex' : MmioState bao1xCfg.bits} {bus : AmbaBusState} {bio : BioSystem}
    (hBoot0 : MmioByteSteps bao1xCfg bao1xBoot0Bytes BOOT0_START env n vex vex')
    (hNoBio : ∀ pfx, vex'.mmioLog = pfx ++ vex.mmioLog →
      ∀ ev ∈ pfx, ¬ IsBioM0Addr (mmioEventAddr ev)) :
    FiveCoreSteps env (vex, bus, bio) (vex', bus, bio) := by
  induction hBoot0 with
  | refl _ => exact .refl _
  | @step m s0 s1 s2 hOne hRest ih =>
    obtain ⟨p1, hp1⟩ := hOne.log_extends
    obtain ⟨p2, hp2⟩ := hRest.log_extends
    have hAll : ∀ ev ∈ p2 ++ p1, ¬ IsBioM0Addr (mmioEventAddr ev) :=
      hNoBio (p2 ++ p1) (by rw [hp2, hp1, List.append_assoc])
    have hP1 : ∀ ev ∈ p1.reverse, ¬ IsBioM0Addr (mmioEventAddr ev) := by
      intro ev hev
      have hMem : ev ∈ p1 := List.mem_reverse.mp hev
      exact hAll ev (List.mem_append_right p2 hMem)
    have hStep0 : FiveCoreStep env (s0, bus, bio) (s1, bus, bio) :=
      .vexBoot0 ⟨fun _ _ _ _ => rfl, rfl⟩ hOne hp1
        (syncMmioEventsToBus_nonBio_all p1.reverse (bus, bio) hP1)
    have hRestNoBio : ∀ pfx, s2.mmioLog = pfx ++ s1.mmioLog →
        ∀ ev ∈ pfx, ¬ IsBioM0Addr (mmioEventAddr ev) := by
      intro pfx hpfx ev hev
      have hCat : s2.mmioLog = (pfx ++ p1) ++ s0.mmioLog := by
        rw [hpfx, hp1, List.append_assoc]
      exact hNoBio (pfx ++ p1) hCat ev (List.mem_append_left p1 hev)
    exact .step hStep0 (ih hRestNoBio)

/-- Lift any `Boot0Steps` trace whose emitted MMIO events never touch BIO M0 addresses
(`0x5012_4000..0x5012_CFFF`) directly into `FiveCoreSteps` without disturbing `(bus, bio)`. -/
theorem fiveCoreSteps_of_boot0Steps {env : MmioEnv 32} {n : Nat}
    {vex vex' : MmioState 32} {bus : AmbaBusState} {bio : BioSystem}
    (hBoot0 : Boot0Steps env n vex vex')
    (hNoBio : ∀ pfx, vex'.mmioLog = pfx ++ vex.mmioLog →
      ∀ ev ∈ pfx, ¬ IsBioM0Addr (mmioEventAddr ev)) :
    FiveCoreSteps env (vex, bus, bio) (vex', bus, bio) :=
  fiveCoreSteps_of_boot0Steps_aux hBoot0 hNoBio

end

/-! ## 6. Tier-0 Axiom Hygiene Certificates (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.bioProgs_assemble_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.bioProgs_assemble_exact

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.bioProgs_errata_free' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.bioProgs_errata_free

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.vexStage1Code_assemble_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.vexStage1Code_assemble_exact

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.vexStage1Code_decode_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.vexStage1Code_decode_exact

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.vexStage1_partition_and_rodata_exact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.vexStage1_partition_and_rodata_exact

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCoreSteps_of_boot0Steps' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCoreSteps_of_boot0Steps

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
