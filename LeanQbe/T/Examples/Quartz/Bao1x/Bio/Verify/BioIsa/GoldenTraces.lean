/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.System
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Asm
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import Kraken.RISCV.Parser
import LeanQbe.T.OpsLemmas
import Kraken.RISCV.Regs

/-!
# Kernel-Checked End-to-End Golden Execution Traces (`BioIsa.GoldenTraces`)

Exercises the complete executable `BioMachine` (`stepCore`, `stepSystem`, `runTrace`)
across 8 end-to-end scenarios assembled directly from `Kraken.RISCV.Parser` (`⸨prog| ...⸩`)
via `BioIsa.Asm` and verified purely in the Lean kernel (`rfl`, zero `native_decide`,
zero `sorry`, strictly `<= std3`):

1. **Trace 1 (`trace_gpio_quantum_bitbang`):** Quantum-paced GPIO bit-banging (`x26` mask,
   `x24` dir, `x21`/`x22`/`x23` clear-on-0, `x20` quantum waits, `snapOut` continuity).
2. **Trace 2 (`trace_two_core_fifo_and_pendingWb`):** Two-core FIFO producer/consumer,
   empty-FIFO blocking, 9-word fill, and `mv x17, x16` two-phase `PendingWb` stall/resume.
3. **Trace 3 (`trace_cross_core_events_and_fifo_level`):** Cross-core event wakeup
   (`x27`/`x28`/`x29`/`x30`), non-blocking `x30` with `eventMask = 0` (E7), and dynamic
   FIFO-level event bit 24 (`SFR_ELEVEL`/`SFR_ETYPE`).
4. **Trace 4 (`trace_zmmul_all_four_ops`):** All four `Zmmul` instructions (`MUL`, `MULH`,
   `MULHSU`, `MULHU`) on signed/unsigned edge values.
5. **Trace 5 (`trace_rvc_mixed_and_misaligned_E6`):** Mixed 16-bit RV32C + straddling
   32-bit halfword stream (`checkBioHalfwords`) plus misaligned `LW`/`LH` (`E6`).
6. **Trace 6 (`trace_illegal_traps_and_frozen_pc`):** Illegal instruction traps (`DIV`,
   `FENCE.I`, `C.EBREAK`, `0x0000_0000`), `SFR_DBG` trap bit, and frozen PC.
7. **Trace 7 (`trace_bdma_filter_gutter_and_decerr`):** BDMA whitelist hit, denied memory
   gutter redirect, denied peripheral gutter redirect ignoring `disableFilterPeri` (E11),
   and unmapped `0x2000_0000` `DECERR` (reads `0`, writes dropped, no trap).
8. **Trace 8 (`trace_errata_regressions_E1_E2_E3_E4_E9`):** End-to-end runtime and static
   regression tests for silicon errata E1, E2, E3, E4, and E9.2b.
9. **Trace 9 (`trace_quantumTick_blockedWb_fifo`):** End-to-end R95 `P1-7`
   regression verifying `mv x20, x16` (pop FIFO 0 + write quantum `x20`) wakes cleanly on
   direct `BioEvent.quantumTick`, via `PendingWb` after `coreStep`, and stays blocked on empty FIFO.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

open Kraken.RISCV
open Kraken.RISCV.Parser

/-! ## Trace 1: Quantum-Paced GPIO Bit-Banging with `snapOut` -/

/-- Core 0 program: configures lower 4 GPIO pins (`x26`/`x24`), drives `0x5` (`x21`), waits
for quantum (`x20`), sets `0xA` (`x22` → `0xF`), waits for quantum, clears-on-0 with `0x3`
(`x23` → `0x3`), and waits for a third quantum. -/
@[expose] def progGpioBitbang : Kraken.RISCV.Program := ⸨prog|
  li t0, 15
  mv x26, t0
  mv x24, t0
  li a0, 5
  mv x21, a0
  mv x20, zero
  li a1, 10
  mv x22, a1
  mv x20, zero
  li a2, 3
  mv x23, a2
  mv x20, zero
⸩

/-- Assembled words for `progGpioBitbang`. -/
@[expose] noncomputable def wordsGpioBitbang : List (BitVec 32) :=
  bioAssembleWords! progGpioBitbang

/-- Trace 1 verifies:
- `bioAssembleWords` succeeds and passes `checkBioWords` (zero silicon errata).
- Unmasked pin bit 8 (`0x100`) set before core 0 starts is preserved across all GPIO writes.
- With `snapOut = true` on core 0, `padOut` holds `0x100` while core 0 blocks on `x20`, then
  advances cleanly through `0x105 → 0x10F → 0x103` across 3 `quantumTick` pulses. -/
theorem trace_gpio_quantum_bitbang :
    let words := wordsGpioBitbang
    let s0 := runTrace BioSystem.init
      [ .host (.loadImem 0 0#10 words)
      , .host (.setCoreCtrl 0b0001#4 0b0001#4)
      , .host (.configGpio 0#32 0#32 0#32 true 0 false 0) ]
    -- Seed an unmasked pin bit 8 (`0x100`) to verify mask isolation
    let s0' := { s0 with shared := { s0.shared with
      gpio := { s0.shared.gpio with out := 0x100#32, outSnapped := 0x100#32 } } }
    -- Run 5 steps up to first `mv x20, zero` (pc = 20)
    let s1 := runTrace s0' (List.replicate 5 (.coreStep 0))
    let (s1b, stBlk) := stepSystem s1 (.coreStep 0)
    -- Quantum tick 1: latches `0x105` onto `padOut` and releases core 0 past `x20`
    let s2 := runTrace s1b [.quantumTick 0b0001#4]
    -- Run 2 steps (`li a1, 10; mv x22, a1`) up to second `x20`
    let s3 := runTrace s2 (List.replicate 2 (.coreStep 0))
    -- Quantum tick 2: latches `0x10F` and releases core 0
    let s4 := runTrace s3 [.quantumTick 0b0001#4]
    -- Run 2 steps (`li a2, 3; mv x23, a2` — clear-on-0!) up to third `x20`
    let s5 := runTrace s4 (List.replicate 2 (.coreStep 0))
    -- Quantum tick 3: latches `0x103` and releases core 0
    let s6 := runTrace s5 [.quantumTick 0b0001#4]
    (bioAssembleWords progGpioBitbang).isSome = true ∧
    checkBioWords words = true ∧
    stBlk = some (.blocked .quantum) ∧
    s1b.shared.gpio.padOut = 0x100#32 ∧
    s2.shared.gpio.padOut = 0x105#32 ∧ s2.quantumEpoch.get 0 = 1 ∧
    s4.shared.gpio.padOut = 0x10F#32 ∧ s4.quantumEpoch.get 0 = 2 ∧
    s6.shared.gpio.padOut = 0x103#32 ∧ s6.quantumEpoch.get 0 = 3 ∧
    s6.shared.gpio.padOe = 0x00F#32 ∧ (s6.cores.get 0).pc = 48#32 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Trace 2: Two-Core FIFO Producer/Consumer + 9-Word Full Stall + `PendingWb` -/

/-- Core 0 (worker): pops two words from FIFO 0, adds them, pushes sum to FIFO 1, then
performs a single-instruction FIFO-0-to-FIFO-1 transfer `mv x17, x16`. -/
@[expose] def progFifoWorker : Kraken.RISCV.Program := ⸨prog|
  mv a0, x16
  mv a1, x16
  add a2, a0, a1
  mv x17, a2
  mv x17, x16
⸩

/-- Core 1 (producer/verifier): pushes `17` and `25` to FIFO 0, then pops result from FIFO 1. -/
@[expose] def progFifoPeer : Kraken.RISCV.Program := ⸨prog|
  li a0, 17
  mv x16, a0
  li a1, 25
  mv x16, a1
  mv a2, x17
⸩

/-- Trace 2 verifies:
- Both programs assemble cleanly and pass `checkBioWords`.
- Core 0 blocks with `.fifoEmpty 0` before Core 1 pushes.
- Core 1 pushes `17, 25`, blocks with `.fifoEmpty 1`, Core 0 computes `42` and pushes to FIFO 1,
  and Core 1 pops `42` into `a2`.
- When FIFO 1 is filled to capacity 9 and FIFO 0 holds `0xBEEF`, Core 0's `mv x17, x16` pops
  FIFO 0 once (`level = 0`), returns `.blockedWriteback (.fifoFull 1)`, latches `PendingWb`,
  and completes cleanly once the host pops one word from FIFO 1 (without re-popping FIFO 0!). -/
theorem trace_two_core_fifo_and_pendingWb :
    let w0 := bioAssembleWords! progFifoWorker
    let w1 := bioAssembleWords! progFifoPeer
    let s0 := runTrace BioSystem.init
      [ .host (.loadImem 0 0#10 w0)
      , .host (.loadImem 1 0#10 w1)
      , .host (.setCoreCtrl 0b0011#4 0b0011#4) ]
    let (_, stEmpty0) := stepSystem s0 (.coreStep 0)
    -- Core 1 pushes 17, 25 and blocks trying to read FIFO 1
    let s1 := runTrace s0 (List.replicate 4 (.coreStep 1))
    let (_, stEmpty1) := stepSystem s1 (.coreStep 1)
    -- Core 0 pops 17 & 25, adds -> 42, pushes 42 to FIFO 1 (4 steps)
    let s2 := runTrace s1 (List.replicate 4 (.coreStep 0))
    -- Core 1 now pops 42 into a2
    let s3 := runTrace s2 [.coreStep 1]
    -- Host fills FIFO 1 to capacity 9 and pushes 0xBEEF to FIFO 0
    let fillEvs : List BioEvent :=
      (List.range 9).map (fun i => .host (.pushFifo 1 (BitVec.ofNat 32 (0x100 + i)))) ++
      [.host (.pushFifo 0 0xBEEF#32)]
    let s4 := runTrace s3 fillEvs
    -- Core 0 executes `mv x17, x16` -> pops FIFO 0, stalls writeback on full FIFO 1!
    let (s5, stBw) := stepSystem s4 (.coreStep 0)
    -- Host pops 1 word from FIFO 1; Core 0 resumes and completes the latched writeback!
    let s6 := runTrace s5 [.host (.popFifo 1)]
    let (s7, stDone) := stepSystem s6 (.coreStep 0)
    checkBioWords w0 = true ∧ checkBioWords w1 = true ∧
    stEmpty0 = some (.blocked (.fifoEmpty 0)) ∧
    stEmpty1 = some (.blocked (.fifoEmpty 1)) ∧
    (s3.cores.get 1).regs.X12 = 42#32 ∧
    stBw = some (.blockedWriteback (.fifoFull 1)) ∧
    (s5.shared.fifos.get 0).level = 0#4 ∧
    (s5.cores.get 0).pendingWb = some { rd := .x17, wdata := 0xBEEF#32, nextPc := 20#32 } ∧
    stDone = some .stepped ∧
    (s7.cores.get 0).pendingWb = none ∧
    (s7.cores.get 0).pc = 20#32 ∧
    (s7.shared.fifos.get 1).level = 9#4 ∧
    (s7.shared.fifos.get 1).entries.getLast? = some 0xBEEF#32 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Trace 3: Cross-Core Events, Non-Blocking `x30` (`E7`), and FIFO-Level Events -/

/-- Core 0 (event waiter): reads `x30` with `eventMask = 0` (non-blocking E7), masks event
bit 0 (`x27`), blocks on `x30` until Core 1 sets bit 0, clears bit 0 (`x29`), then masks
dynamic FIFO-0 level event bit 24 (`1 << 24`) and waits on `x30` until FIFO 0 reaches level 2. -/
@[expose] def progEventWaiter : Kraken.RISCV.Program := ⸨prog|
  mv a0, x30
  li t0, 1
  mv x27, t0
  mv a1, x30
  mv x29, t0
  slli t1, t0, 24
  mv x27, t1
  mv a2, x30
⸩

/-- Core 1 (event signaller): sets event bit 0 (`x28`), then pushes two words to FIFO 0 so
dynamic FIFO-level event bit 24 asserts automatically. -/
@[expose] def progEventSignaller : Kraken.RISCV.Program := ⸨prog|
  li t0, 1
  mv x28, t0
  li t1, 85
  mv x16, t1
  mv x16, t1
⸩

/-- Trace 3 verifies E7 (`eventMask = 0` non-blocking), cross-core `x28`/`x29`/`x30`, and
dynamic `SFR_ELEVEL`/`SFR_ETYPE` bit-24 FIFO-level wakeup (`level ≥ 2`). -/
theorem trace_cross_core_events_and_fifo_level :
    let w0 := bioAssembleWords! progEventWaiter
    let w1 := bioAssembleWords! progEventSignaller
    let feCfg : FifoEventConfig := { level0 := 2#4, eqMask := 1#8, gtMask := 1#8 }
    let s0 := runTrace BioSystem.init
      [ .host (.loadImem 0 0#10 w0)
      , .host (.loadImem 1 0#10 w1)
      , .host (.configFifoEvents feCfg)
      , .host (.setCoreCtrl 0b0011#4 0b0011#4) ]
    -- Core 0: step 1 (`mv a0, x30` with mask=0 succeeds!), step 2-3 (`li t0, 1; mv x27, t0`)
    let s1 := runTrace s0 (List.replicate 3 (.coreStep 0))
    -- Step 4 blocks on `mv a1, x30` (bit 0 not yet set)
    let (_, stBlkEv0) := stepSystem s1 (.coreStep 0)
    -- Core 1 sets bit 0 via `x28`
    let s2 := runTrace s1 (List.replicate 2 (.coreStep 1))
    -- Core 0 wakes up (`mv a1, x30`), clears bit 0 (`x29`), sets mask to bit 24 (4 steps)
    let s3 := runTrace s2 (List.replicate 4 (.coreStep 0))
    -- Core 0 blocks on `mv a2, x30` (FIFO 0 level is 0 < 2)
    let (_, stBlkFifoEv) := stepSystem s3 (.coreStep 0)
    -- Core 1 pushes 2 words to FIFO 0 -> level becomes 2 -> event bit 24 asserts!
    let s4 := runTrace s3 (List.replicate 3 (.coreStep 1))
    -- Core 0 wakes up and reads bit 24 into `a2`
    let (s5, stWake24) := stepSystem s4 (.coreStep 0)
    checkBioWords w0 = true ∧ checkBioWords w1 = true ∧
    (s1.cores.get 0).pc = 12#32 ∧ (s1.cores.get 0).regs.X10 = 0#32 ∧
    stBlkEv0 = some (.blocked .event) ∧
    (s3.cores.get 0).regs.X11 = 0x0000_0001#32 ∧
    s3.shared.eventBits = 0#24 ∧
    stBlkFifoEv = some (.blocked .event) ∧
    stWake24 = some .stepped ∧
    (s5.cores.get 0).regs.X12 = 0x0100_0000#32 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Trace 4: All Four `Zmmul` Instructions (`MUL`, `MULH`, `MULHSU`, `MULHU`) -/

/-- Pure RV32E+Zmmul program exercising `MUL`, `MULH`, `MULHSU`, `MULHU` on `(a0, a1)`. -/
@[expose] def progZmmul : Kraken.RISCV.Program := ⸨prog|
  mul    a2, a0, a1
  mulh   a3, a0, a1
  mulhsu a4, a0, a1
  mulhu  a5, a0, a1
⸩

/-- Trace 4 verifies all four `Zmmul` instructions on `a0 = 0xFFFF_FFFE` (`-2` signed,
`2^32 - 2` unsigned) and `a1 = 0x8000_0003` (`-2^31 + 3` signed, `2^31 + 3` unsigned):
- `MUL`    = `0xFFFF_FFFA` (`-6`)
- `MULH`   = `0x0000_0000` (`(-2) * (-2^31 + 3) = 2^32 - 6`, upper 32 bits = `0`)
- `MULHSU` = `0xFFFF_FFFE` (`(-2) * (2^31 + 3) = -2^32 - 6 = (-2) * 2^32 + (2^32 - 6)`)
- `MULHU`  = `0x8000_0001` (`(2^32 - 2) * (2^31 + 3) = (2^31 + 1) * 2^32 + (2^32 - 6)`). -/
theorem trace_zmmul_all_four_ops :
    let words := bioAssembleWords! progZmmul
    let s0 := runTrace BioSystem.init
      [ .host (.loadImem 0 0#10 words)
      , .host (.setCoreCtrl 0b0001#4 0b0001#4) ]
    let c0 := { s0.cores.get 0 with
      regs := ((s0.cores.get 0).regs.set .a0 0xFFFF_FFFE#32).set .a1 0x8000_0003#32 }
    let s0' := { s0 with cores := s0.cores.set 0 c0 }
    let s1 := runTrace s0' (List.replicate 4 (.coreStep 0))
    let r := (s1.cores.get 0).regs
    checkBioPureRv32eWords words = true ∧
    r.X12 = 0xFFFF_FFFA#32 ∧
    r.X13 = 0x0000_0000#32 ∧
    r.X14 = 0xFFFF_FFFE#32 ∧
    r.X15 = 0x8000_0001#32 ∧
    (s1.cores.get 0).pc = 16#32 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Trace 5: Mixed 16-Bit RV32C + Straddling 32-Bit Stream & Misaligned Loads (`E6`) -/

/-- Mixed halfword stream (16-bit RV32C + a 32-bit `ADDI` straddling `pc = 2..6` + `LW`/`LH`
at misaligned addresses `0x102` and `0x103` demonstrating `CATCH_MISALIGN = 0`, E6):
- `0x00`: `c.li a0, 10`           (2 bytes)
- `0x02`: `addi a1, a0, 5`        (4 bytes — straddles 32-bit word boundary!)
- `0x06`: `c.add a0, a1`          (2 bytes → `a0 = 25`)
- `0x08`: `addi a2, zero, 0x100`  (4 bytes → base `0x100`)
- `0x0C`: `lw a3, 2(a2)`          (4 bytes — misaligned `0x102` → truncates to `0x100`)
- `0x10`: `lh a4, 3(a2)`          (4 bytes — misaligned `0x103` → truncates to `0x102`, hi16) -/
@[expose] def halfwordsRvcMisalign : List (BitVec 16) :=
  [ cLi .a0 10#6 ] ++
  wordToHalfwords (encI 5#12 (Reg.toBitVec5 .a0) 0#3 (Reg.toBitVec5 .a1) opImm) ++
  [ cAdd .a0 .a1 ] ++
  wordToHalfwords (encI 0x100#12 (Reg.toBitVec5 .x0) 0#3 (Reg.toBitVec5 .a2) opImm) ++
  wordToHalfwords (encI 2#12 (Reg.toBitVec5 .a2) 2#3 (Reg.toBitVec5 .a3) opLoad) ++
  wordToHalfwords (encI 3#12 (Reg.toBitVec5 .a2) 1#3 (Reg.toBitVec5 .a4) opLoad)

/-- Trace 5 verifies compressed + straddling 32-bit fetch (`pc = 0, 2, 6, 8, 12, 16, 20`)
and `CATCH_MISALIGN = 0` (E6): misaligned `LW` at `0x102` returns full word `0x1122_3344`,
misaligned `LH` at `0x103` returns sign-extended upper halfword `0x0000_1122`, with zero trap. -/
theorem trace_rvc_mixed_and_misaligned_E6 :
    let words := bioHalfwordsToWords halfwordsRvcMisalign
    let s0 := runTrace BioSystem.init
      [ .host (.loadImem 0 0#10 words)
      , .host (.writeImem 0 0x40#10 0x1122_3344#32) -- byte address `0x100`
      , .host (.setCoreCtrl 0b0001#4 0b0001#4) ]
    let s1 := runTrace s0 (List.replicate 6 (.coreStep 0))
    let c := s1.cores.get 0
    checkBioHalfwords halfwordsRvcMisalign = true ∧
    c.trapped = false ∧
    c.pc = 20#32 ∧
    c.regs.X10 = 25#32 ∧
    c.regs.X11 = 15#32 ∧
    c.regs.X13 = 0x1122_3344#32 ∧
    c.regs.X14 = 0x0000_1122#32 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Trace 6: Illegal Instruction Traps (`DIV`, `FENCE.I`, `C.EBREAK`, `0x0000_0000`) -/

/-- Program containing `DIV` (unsupported: BIO has Zmmul only, no division!). -/
@[expose] def progIllegalDiv : Kraken.RISCV.Program := ⸨prog|
  addi a0, zero, 9
  div  a1, a0, a0
⸩

/-- Program containing `FENCE.I` (traps on PicoRV32, E4). -/
@[expose] def progIllegalFenceI : Kraken.RISCV.Program := ⸨prog|
  fence.i
⸩

/-- Trace 6 verifies:
- `DIV` and `FENCE.I` are rejected statically by `checkBioWords`.
- Executing `DIV` at `pc = 4` traps (`status = .trapped`, `trapped = true`, `pc` frozen at `4`,
  `hostReadDbg` bit 12 = `1`), and subsequent steps return `.blocked .trapped` idempotently.
- Executing `FENCE.I`, `C.EBREAK`, and `0x0000_0000` all trap immediately at `pc = 0`. -/
theorem trace_illegal_traps_and_frozen_pc :
    let wDiv := bioAssembleWords! progIllegalDiv
    let wFenceI := bioAssembleWords! progIllegalFenceI
    let sDiv0 := runTrace BioSystem.init
      [ .host (.loadImem 0 0#10 wDiv)
      , .host (.setCoreCtrl 0b0001#4 0b0001#4) ]
    let sDiv1 := runTrace sDiv0 [.coreStep 0]
    let (sDiv2, stDivTrap) := stepSystem sDiv1 (.coreStep 0)
    let (sDiv3, stDivAgain) := stepSystem sDiv2 (.coreStep 0)
    let sFi0 := runTrace BioSystem.init
      [ .host (.loadImem 0 0#10 wFenceI)
      , .host (.setCoreCtrl 0b0001#4 0b0001#4) ]
    let (sFi1, stFiTrap) := stepSystem sFi0 (.coreStep 0)
    let sEb0 := runTrace BioSystem.init
      [ .host (.writeImem 0 0#10 (0x0000#16 ++ cEbreak))
      , .host (.setCoreCtrl 0b0001#4 0b0001#4) ]
    let (_, stEbTrap) := stepSystem sEb0 (.coreStep 0)
    let sZero0 := runTrace BioSystem.init
      [ .host (.writeImem 0 0#10 0#32)
      , .host (.setCoreCtrl 0b0001#4 0b0001#4) ]
    let (_, stZeroTrap) := stepSystem sZero0 (.coreStep 0)
    checkBioWords wDiv = false ∧
    checkBioWords wFenceI = false ∧
    stDivTrap = some .trapped ∧
    (sDiv2.cores.get 0).trapped = true ∧
    (sDiv2.cores.get 0).pc = 4#32 ∧
    hostReadDbg sDiv2 0 = (1#1 ++ 4#12) ∧
    stDivAgain = some (.blocked .trapped) ∧
    (sDiv3.cores.get 0).pc = 4#32 ∧
    stFiTrap = some .trapped ∧ (sFi1.cores.get 0).trapped = true ∧
    stEbTrap = some .trapped ∧
    stZeroTrap = some .trapped :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Trace 7: BDMA Address Filter, Gutter Redirect, `disableFilterPeri` Bug (E11), `DECERR` -/

/-- BDMA test program (all constants chosen errata-free — verified by `checkBioPureRv32eWords`):
1. Store `0x1234_5001` to allowed BDMA mem `0x6001_0000`
2. Store `0x2245_6002` to denied BDMA mem `0x6002_0000` (redirects to `memGutter = 0x6000_0F00`)
3. Store `0x3456_7003` to denied BDMA peri `0x4002_0000` (redirects to `periGutter = 0x4000_0F00`
   even with `disableFilterPeri = true`!)
4. Store `0x1234_5001` to unmapped `0x2000_0000` (`DECERR`: dropped) & load back (`0`)
5. Load back denied `0x6002_0000` (reads `memGutter`) and `0x4002_0000` (reads `periGutter`). -/
@[expose] def progBdmaFilter : Kraken.RISCV.Program := ⸨prog|
  lui  t0, 0x60010
  lui  t1, 0x12345
  addi t1, t1, 1
  sw   t1, 0(t0)
  lui  t0, 0x60020
  lui  t2, 0x22456
  addi t2, t2, 2
  sw   t2, 0(t0)
  lui  a0, 0x40020
  lui  a1, 0x34567
  addi a1, a1, 3
  sw   a1, 0(a0)
  lui  a2, 0x20000
  sw   t1, 0(a2)
  lw   a3, 0(a2)
  lw   a4, 0(t0)
  lw   a5, 0(a0)
⸩

private theorem mem_loadInt_empty_none_4 (addr : BitVec 32) :
    Mem.loadInt (∅ : Mem 32) addr 4 = none := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  simp [List.range, List.range.loop, Std.ExtHashMap.get?_eq_getElem?]

private theorem stepCoreCleanOp_sw_aligned (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (rs2 base : Reg) (sz : Nat)
    (h1 : base.toNat < 16) (h2 : rs2.toNat < 16)
    (hal : isAligned .W32 (core.regs.get base) = true) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid core shared env (.SW rs2 { base := base, offset := .int64 0 }) sz =
      ({ core with pc := nextPc },
       bioWriteWord32 cid shared (core.regs.get base) (core.regs.get rs2), .stepped) := by
  have hm1 : fifoMaskOfReg base = 0#4 := by cases base <;> first | rfl | exact absurd h1 (by decide)
  have hm2 : fifoMaskOfReg rs2 = 0#4 := by cases rs2 <;> first | rfl | exact absurd h2 (by decide)
  have he1 : (some base == some .x30) = false := by
    cases base <;> first | rfl | exact absurd h1 (by decide)
  have he2 : (some rs2 == some .x30) = false := by
    cases rs2 <;> first | rfl | exact absurd h2 (by decide)
  have hrb :
      checkArchReadBlock core shared (.SW rs2 { base := base, offset := .int64 0 }) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]; simp only [hm1, hm2, he1, he2]; rfl
  have hmask : archFifoRdMask (.SW rs2 { base := base, offset := .int64 0 }) = 0#4 := by
    unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm1, hm2]; rfl
  have heval : archEvalRegs cid core shared env (.SW rs2 { base := base, offset := .int64 0 }) =
      core.regs.toRegFile := by
    unfold archEvalRegs; dsimp only [opSrcRegs]
    simp only [show ¬(base.toNat ≥ 16) by omega, show ¬(rs2.toNat ≥ 16) by omega, ↓reduceIte]
  unfold stepCoreCleanOp
  rw [hrb, hmask, show popMaskedFifos shared 0#4 = shared from rfl, heval]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.store, MemExpr.eval, ConstExpr.interp!,
    MemWidth.bytes, MemWidth.bits, opArchRd, bioDestReg, Config.bits, Xlen.bits]
  simp only [BioRegs.toRegFile_get_lt16 _ h1, BioRegs.toRegFile_get_lt16 _ h2,
      show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero, hal,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hreq : ∀ (a b : BitVec 32) (ok : Unit → Kraken.RISCV.Effects 32),
      evalBioEffects cid shared (Kraken.require_access .require_write_access a b ok) =
        evalBioEffects cid shared (ok ()) := fun _ _ _ => by
    dsimp only [Kraken.require_access]; split <;> rfl
  rw [hreq, mem_loadInt_empty_none_4]
  dsimp only [evalBioEffects]
  rw [Int.toBytes_length]
  simp only [show (4 == 1) = false from rfl, show (4 == 2) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, ofBytes_toBytes_32, BitVec.setWidth_eq]
  have hpc :
      (Int64.ofBitVec ((((core.pc &&& ~~~1#32) +
        BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 &&& ~~~1#32 =
      ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]
  rw [hpc]

private theorem stepCoreCleanOp_lw_aligned (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (rd base : Reg) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (h1 : base.toNat < 16)
    (hal : isAligned .W32 (core.regs.get base) = true) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid core shared env (.LW rd { base := base, offset := .int64 0 }) sz =
      ({ core with
          pc := nextPc
          regs := core.regs.set rd (bioReadWord32 cid shared (core.regs.get base)) },
       shared, .stepped) := by
  have hm1 : fifoMaskOfReg base = 0#4 := by cases base <;> first | rfl | exact absurd h1 (by decide)
  have he1 : (some base == some .x30) = false := by
    cases base <;> first | rfl | exact absurd h1 (by decide)
  have hrdne : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl hrd0 | rfl
  have hcw : checkWriteBlock shared env rd = none := by
    cases rd <;> first | rfl | exact absurd hrd16 (by decide)
  have hdw : ∀ w, applyDeviceWrite core shared rd w =
      ({ core with regs := core.regs.set rd w }, shared) := fun w => by
    cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide)
  have hrb :
      checkArchReadBlock core shared (.LW rd { base := base, offset := .int64 0 }) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]; simp only [hm1, he1]; rfl
  have hmask : archFifoRdMask (.LW rd { base := base, offset := .int64 0 }) = 0#4 := by
    unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm1]; rfl
  have heval : archEvalRegs cid core shared env (.LW rd { base := base, offset := .int64 0 }) =
      core.regs.toRegFile := by
    unfold archEvalRegs; dsimp only [opSrcRegs]
    simp only [show ¬(base.toNat ≥ 16) by omega, ↓reduceIte]
  unfold stepCoreCleanOp
  rw [hrb, hmask, show popMaskedFifos shared 0#4 = shared from rfl, heval]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.load, MemExpr.eval, ConstExpr.interp!,
    MachineData.setReg, MemWidth.bytes, MemWidth.bits, opArchRd, bioDestReg,
    Config.bits, Xlen.bits]
  simp only [BioRegs.toRegFile_get_lt16 _ h1,
      show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero, hal,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hreq : ∀ (a b : BitVec 32) (ok : Unit → Kraken.RISCV.Effects 32),
      evalBioEffects cid shared (Kraken.require_access .require_read_access a b ok) =
        evalBioEffects cid shared (ok ()) := fun _ _ _ => by
    dsimp only [Kraken.require_access]; split <;> rfl
  rw [hreq, mem_loadInt_empty_none_4]
  dsimp only [evalBioEffects]
  simp only [show (4 == 1) = false from rfl, show (4 == 2) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, BitVec.setWidth_eq, ofBytes_toBytes_32, hrdne, Option.map_some,
    show isFenceOp (.LW rd { base := base, offset := .int64 0 }) = false from rfl,
    RegFile.get_set_same _ hrd0 _, hcw, hdw]
  have hpc :
      (Int64.ofBitVec ((((core.pc &&& ~~~1#32) +
        BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 &&& ~~~1#32 =
      ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]
  rw [hpc, show ∀ x : BitVec 32, x.signExtend 32 = x from fun x => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]]

private def bdmaWordsLit : List (BitVec 32) :=
  [ 0x600102b7#32, 0x12345337#32, 0x00130313#32, 0x0062a023#32
  , 0x600202b7#32, 0x224563b7#32, 0x00238393#32, 0x0072a023#32
  , 0x40020537#32, 0x345675b7#32, 0x00358593#32, 0x00b52023#32
  , 0x20000637#32, 0x00662023#32, 0x00062683#32, 0x0002a703#32
  , 0x00052783#32 ]

private theorem bdmaWords_eq : bioAssembleWords! progBdmaFilter = bdmaWordsLit := rfl

private def bdmaFlt : FilterConfig :=
  { r0 := { base := 0x60010#20, length := 2#20 }
    memGutter := 0x6000_0F00#32
    periGutter := 0x4000_0F00#32
    disableFilterMem := false
    disableFilterPeri := true }

private def bdmaS0 : BioSystem :=
  runTrace BioSystem.init
    [ .host (.loadImem 0 0#10 bdmaWordsLit)
    , .host (.configFilter bdmaFlt)
    , .host (.setCoreCtrl 0b0001#4 0b0001#4) ]

private def bdmaT3 : BioSystem := runTrace bdmaS0 (List.replicate 3 (.coreStep 0))

private def bdmaT4 : BioSystem :=
  { bdmaT3 with
    cores := bdmaT3.cores.set 0 { bdmaT3.cores.get 0 with pc := 16#32 }
    shared := bioWriteWord32 0 bdmaT3.shared 0x6001_0000#32 0x1234_5001#32 }

private def bdmaT7 : BioSystem := runTrace bdmaT4 (List.replicate 3 (.coreStep 0))

private def bdmaT8 : BioSystem :=
  { bdmaT7 with
    cores := bdmaT7.cores.set 0 { bdmaT7.cores.get 0 with pc := 32#32 }
    shared := bioWriteWord32 0 bdmaT7.shared 0x6002_0000#32 0x2245_6002#32 }

private def bdmaT11 : BioSystem := runTrace bdmaT8 (List.replicate 3 (.coreStep 0))

private def bdmaT12 : BioSystem :=
  { bdmaT11 with
    cores := bdmaT11.cores.set 0 { bdmaT11.cores.get 0 with pc := 48#32 }
    shared := bioWriteWord32 0 bdmaT11.shared 0x4002_0000#32 0x3456_7003#32 }

private def bdmaT13 : BioSystem := (stepSystem bdmaT12 (.coreStep 0)).1

private def bdmaT14 : BioSystem :=
  { bdmaT13 with
    cores := bdmaT13.cores.set 0 { bdmaT13.cores.get 0 with pc := 56#32 }
    shared := bioWriteWord32 0 bdmaT13.shared 0x2000_0000#32 0x1234_5001#32 }

private def bdmaT15 : BioSystem :=
  { bdmaT14 with
    cores := bdmaT14.cores.set 0
      { bdmaT14.cores.get 0 with
        pc := 60#32
        regs := (bdmaT14.cores.get 0).regs.set .a3
          (bioReadWord32 0 bdmaT14.shared 0x2000_0000#32) } }

private def bdmaT16 : BioSystem :=
  { bdmaT15 with
    cores := bdmaT15.cores.set 0
      { bdmaT15.cores.get 0 with
        pc := 64#32
        regs := (bdmaT15.cores.get 0).regs.set .a4
          (bioReadWord32 0 bdmaT15.shared 0x6002_0000#32) } }

private def bdmaT17 : BioSystem :=
  { bdmaT16 with
    cores := bdmaT16.cores.set 0
      { bdmaT16.cores.get 0 with
        pc := 68#32
        regs := (bdmaT16.cores.get 0).regs.set .a5
          (bioReadWord32 0 bdmaT16.shared 0x4002_0000#32) } }

private theorem stepSystem_sw_core0 (s : BioSystem) (rs2 base : Reg) (w : BitVec 32)
    (d : DecodedBioInstr)
    (hen : s.coreEnabled.get 0 = true) (hnt : (s.cores.get 0).trapped = false)
    (hnp : (s.cores.get 0).pendingWb = none)
    (hfh : bioFetchHalf 0 s.shared ((s.cores.get 0).pc &&& ~~~1#32) = w.extractLsb' 0 16)
    (hfw : bioFetchWord32 0 s.shared ((s.cores.get 0).pc &&& ~~~1#32) = w)
    (hdec : bioDecode (w.extractLsb' 0 16) w = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .SW rs2 { base := base, offset := .int64 0 })
    (h1 : base.toNat < 16) (h2 : rs2.toNat < 16)
    (hal : isAligned .W32 ((s.cores.get 0).regs.get base) = true) :
    (stepSystem s (.coreStep 0)).1 =
      let c := s.cores.get 0
      let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
      { s with
        cores := s.cores.set 0 { c with pc := nextPc }
        shared := bioWriteWord32 0 s.shared (c.regs.get base) (c.regs.get rs2) } := by
  unfold stepSystem
  simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hdec' : bioDecode (bioFetchHalf 0 s.shared ((s.cores.get 0).pc &&& ~~~1#32))
      (bioFetchWord32 0 s.shared ((s.cores.get 0).pc &&& ~~~1#32)) = some d := by
    rw [hfh, hfw]; exact hdec
  rw [stepCore_eq_clean_of_wellFormed 0 _ _ _ hnt hnp hdec' hwf, hop,
      stepCoreCleanOp_sw_aligned 0 _ _ _ rs2 base d.size h1 h2 hal]

private theorem stepSystem_lw_core0 (s : BioSystem) (rd base : Reg) (w : BitVec 32)
    (d : DecodedBioInstr)
    (hen : s.coreEnabled.get 0 = true) (hnt : (s.cores.get 0).trapped = false)
    (hnp : (s.cores.get 0).pendingWb = none)
    (hfh : bioFetchHalf 0 s.shared ((s.cores.get 0).pc &&& ~~~1#32) = w.extractLsb' 0 16)
    (hfw : bioFetchWord32 0 s.shared ((s.cores.get 0).pc &&& ~~~1#32) = w)
    (hdec : bioDecode (w.extractLsb' 0 16) w = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .LW rd { base := base, offset := .int64 0 })
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (h1 : base.toNat < 16)
    (hal : isAligned .W32 ((s.cores.get 0).regs.get base) = true) :
    (stepSystem s (.coreStep 0)).1 =
      let c := s.cores.get 0
      let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
      { s with
        cores := s.cores.set 0
          { c with
            pc := nextPc
            regs := c.regs.set rd (bioReadWord32 0 s.shared (c.regs.get base)) } } := by
  unfold stepSystem
  simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hdec' : bioDecode (bioFetchHalf 0 s.shared ((s.cores.get 0).pc &&& ~~~1#32))
      (bioFetchWord32 0 s.shared ((s.cores.get 0).pc &&& ~~~1#32)) = some d := by
    rw [hfh, hfw]; exact hdec
  rw [stepCore_eq_clean_of_wellFormed 0 _ _ _ hnt hnp hdec' hwf, hop,
      stepCoreCleanOp_lw_aligned 0 _ _ _ rd base d.size hrd0 hrd16 h1 hal]

private theorem bdma_hs4 : (stepSystem bdmaT3 (.coreStep 0)).1 = bdmaT4 := by
  rw [stepSystem_sw_core0 bdmaT3 .t1 .t0 0x0062a023#32
    ⟨⟨.SW .t1 { base := .t0, offset := .int64 0 }⟩, 4, .t0, .t1, true, true, none⟩
    (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) (by decide)]
  have hpc : ((bdmaT3.cores.get 0).pc &&& ~~~1#32) + BitVec.ofNat 32 4 &&& ~~~1#32 = 16#32 := by
    decide
  have hb : (bdmaT3.cores.get 0).regs.get .t0 = 0x6001_0000#32 := by decide
  have hv : (bdmaT3.cores.get 0).regs.get .t1 = 0x1234_5001#32 := by decide
  dsimp only; rw [hpc, hb, hv]; rfl

private theorem bdma_hs8 : (stepSystem bdmaT7 (.coreStep 0)).1 = bdmaT8 := by
  rw [stepSystem_sw_core0 bdmaT7 .t2 .t0 0x0072a023#32
    ⟨⟨.SW .t2 { base := .t0, offset := .int64 0 }⟩, 4, .t0, .t2, true, true, none⟩
    (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) (by decide)]
  have hpc : ((bdmaT7.cores.get 0).pc &&& ~~~1#32) + BitVec.ofNat 32 4 &&& ~~~1#32 = 32#32 := by
    decide
  have hb : (bdmaT7.cores.get 0).regs.get .t0 = 0x6002_0000#32 := by decide
  have hv : (bdmaT7.cores.get 0).regs.get .t2 = 0x2245_6002#32 := by decide
  dsimp only; rw [hpc, hb, hv]; rfl

private theorem bdma_hs12 : (stepSystem bdmaT11 (.coreStep 0)).1 = bdmaT12 := by
  rw [stepSystem_sw_core0 bdmaT11 .a1 .a0 0x00b52023#32
    ⟨⟨.SW .a1 { base := .a0, offset := .int64 0 }⟩, 4, .a0, .a1, true, true, none⟩
    (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) (by decide)]
  have hpc : ((bdmaT11.cores.get 0).pc &&& ~~~1#32) + BitVec.ofNat 32 4 &&& ~~~1#32 = 48#32 := by
    decide
  have hb : (bdmaT11.cores.get 0).regs.get .a0 = 0x4002_0000#32 := by decide
  have hv : (bdmaT11.cores.get 0).regs.get .a1 = 0x3456_7003#32 := by decide
  dsimp only; rw [hpc, hb, hv]; rfl

private theorem bdma_hs14 : (stepSystem bdmaT13 (.coreStep 0)).1 = bdmaT14 := by
  rw [stepSystem_sw_core0 bdmaT13 .t1 .a2 0x00662023#32
    ⟨⟨.SW .t1 { base := .a2, offset := .int64 0 }⟩, 4, .a2, .t1, true, true, none⟩
    (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) (by decide)]
  have hpc : ((bdmaT13.cores.get 0).pc &&& ~~~1#32) + BitVec.ofNat 32 4 &&& ~~~1#32 = 56#32 := by
    decide
  have hb : (bdmaT13.cores.get 0).regs.get .a2 = 0x2000_0000#32 := by decide
  have hv : (bdmaT13.cores.get 0).regs.get .t1 = 0x1234_5001#32 := by decide
  dsimp only; rw [hpc, hb, hv]; rfl

private theorem bdma_hs15 : (stepSystem bdmaT14 (.coreStep 0)).1 = bdmaT15 := by
  rw [stepSystem_lw_core0 bdmaT14 .a3 .a2 0x00062683#32
    ⟨⟨.LW .a3 { base := .a2, offset := .int64 0 }⟩, 4, .a2, .x0, true, false, some .a3⟩
    (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide)]
  have hpc : ((bdmaT14.cores.get 0).pc &&& ~~~1#32) + BitVec.ofNat 32 4 &&& ~~~1#32 = 60#32 := by
    decide
  have hb : (bdmaT14.cores.get 0).regs.get .a2 = 0x2000_0000#32 := by decide
  dsimp only; rw [hpc, hb]; rfl

private theorem bdma_hs16 : (stepSystem bdmaT15 (.coreStep 0)).1 = bdmaT16 := by
  rw [stepSystem_lw_core0 bdmaT15 .a4 .t0 0x0002a703#32
    ⟨⟨.LW .a4 { base := .t0, offset := .int64 0 }⟩, 4, .t0, .x0, true, false, some .a4⟩
    (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide)]
  have hpc : ((bdmaT15.cores.get 0).pc &&& ~~~1#32) + BitVec.ofNat 32 4 &&& ~~~1#32 = 64#32 := by
    decide
  have hb : (bdmaT15.cores.get 0).regs.get .t0 = 0x6002_0000#32 := by decide
  dsimp only; rw [hpc, hb]; rfl

private theorem bdma_hs17 : (stepSystem bdmaT16 (.coreStep 0)).1 = bdmaT17 := by
  rw [stepSystem_lw_core0 bdmaT16 .a5 .a0 0x00052783#32
    ⟨⟨.LW .a5 { base := .a0, offset := .int64 0 }⟩, 4, .a0, .x0, true, false, some .a5⟩
    (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide)]
  have hpc : ((bdmaT16.cores.get 0).pc &&& ~~~1#32) + BitVec.ofNat 32 4 &&& ~~~1#32 = 68#32 := by
    decide
  have hb : (bdmaT16.cores.get 0).regs.get .a0 = 0x4002_0000#32 := by decide
  dsimp only; rw [hpc, hb]; rfl

/-- Trace 7 verifies E11 end-to-end: allowed writes hit target, denied mem/peri writes
redirect to `memGutter`/`periGutter` (with `disableFilterPeri = true` ignored!), denied
targets remain untouched (`0`), and unmapped `0x2000_0000` returns `0` with no trap. -/
theorem trace_bdma_filter_gutter_and_decerr :
    let words := bioAssembleWords! progBdmaFilter
    let flt : FilterConfig :=
      { r0 := { base := 0x60010#20, length := 2#20 }
        memGutter := 0x6000_0F00#32
        periGutter := 0x4000_0F00#32
        disableFilterMem := false
        disableFilterPeri := true }
    let s0 := runTrace BioSystem.init
      [ .host (.loadImem 0 0#10 words)
      , .host (.configFilter flt)
      , .host (.setCoreCtrl 0b0001#4 0b0001#4) ]
    let s1 := runTrace s0 (List.replicate 17 (.coreStep 0))
    let ext := s1.shared.extMem
    let r := (s1.cores.get 0).regs
    checkBioPureRv32eWords words = true ∧
    (s1.cores.get 0).trapped = false ∧
    ext.readWord (0x6001_0000#32 |>.extractLsb' 2 30) = 0x1234_5001#32 ∧
    ext.readWord (0x6002_0000#32 |>.extractLsb' 2 30) = 0#32 ∧
    ext.readWord (0x6000_0F00#32 |>.extractLsb' 2 30) = 0x2245_6002#32 ∧
    ext.readWord (0x4002_0000#32 |>.extractLsb' 2 30) = 0#32 ∧
    ext.readWord (0x4000_0F00#32 |>.extractLsb' 2 30) = 0x3456_7003#32 ∧
    r.X13 = 0#32 ∧
    r.X14 = 0x2245_6002#32 ∧
    r.X15 = 0x3456_7003#32 := by
  dsimp only
  rw [bdmaWords_eq]
  have hrun : runTrace bdmaS0 (List.replicate 17 (.coreStep 0)) = bdmaT17 := by
    change (stepSystem (stepSystem (stepSystem (stepSystem (stepSystem
      (stepSystem (runTrace (stepSystem (runTrace
        (stepSystem bdmaT3 (.coreStep 0)).1
        (List.replicate 3 (.coreStep 0))) (.coreStep 0)).1
        (List.replicate 3 (.coreStep 0))) (.coreStep 0)).1
      (.coreStep 0)).1 (.coreStep 0)).1 (.coreStep 0)).1 (.coreStep 0)).1 (.coreStep 0)).1 = bdmaT17
    rw [bdma_hs4]
    change (stepSystem (stepSystem (stepSystem (stepSystem (stepSystem
      (stepSystem (runTrace (stepSystem bdmaT7 (.coreStep 0)).1
        (List.replicate 3 (.coreStep 0))) (.coreStep 0)).1
      (.coreStep 0)).1 (.coreStep 0)).1 (.coreStep 0)).1 (.coreStep 0)).1 (.coreStep 0)).1 = bdmaT17
    rw [bdma_hs8]
    change (stepSystem (stepSystem (stepSystem (stepSystem (stepSystem
      (stepSystem bdmaT11 (.coreStep 0)).1
      (.coreStep 0)).1 (.coreStep 0)).1 (.coreStep 0)).1 (.coreStep 0)).1 (.coreStep 0)).1 = bdmaT17
    rw [bdma_hs12]
    change (stepSystem (stepSystem (stepSystem
      (stepSystem bdmaT13 (.coreStep 0)).1
      (.coreStep 0)).1 (.coreStep 0)).1 (.coreStep 0)).1 = bdmaT17
    rw [bdma_hs14, bdma_hs15, bdma_hs16, bdma_hs17]
  change checkBioPureRv32eWords bdmaWordsLit = true ∧
    ((runTrace bdmaS0 (List.replicate 17 (.coreStep 0))).cores.get 0).trapped = false ∧
    (runTrace bdmaS0 (List.replicate 17 (.coreStep 0))).shared.extMem.readWord
      (0x6001_0000#32 |>.extractLsb' 2 30) = 0x1234_5001#32 ∧
    (runTrace bdmaS0 (List.replicate 17 (.coreStep 0))).shared.extMem.readWord
      (0x6002_0000#32 |>.extractLsb' 2 30) = 0#32 ∧
    (runTrace bdmaS0 (List.replicate 17 (.coreStep 0))).shared.extMem.readWord
      (0x6000_0F00#32 |>.extractLsb' 2 30) = 0x2245_6002#32 ∧
    (runTrace bdmaS0 (List.replicate 17 (.coreStep 0))).shared.extMem.readWord
      (0x4002_0000#32 |>.extractLsb' 2 30) = 0#32 ∧
    (runTrace bdmaS0 (List.replicate 17 (.coreStep 0))).shared.extMem.readWord
      (0x4000_0F00#32 |>.extractLsb' 2 30) = 0x3456_7003#32 ∧
    ((runTrace bdmaS0 (List.replicate 17 (.coreStep 0))).cores.get 0).regs.X13 = 0#32 ∧
    ((runTrace bdmaS0 (List.replicate 17 (.coreStep 0))).cores.get 0).regs.X14 = 0x2245_6002#32 ∧
    ((runTrace bdmaS0 (List.replicate 17 (.coreStep 0))).cores.get 0).regs.X15 = 0x3456_7003#32
  rw [hrun]
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

/-! ## Trace 8: Silicon Errata Regression Suite (`E1`, `E2`, `E3`, `E4`, `E9.2b`) -/

/-- Canonical `FENCE` program (`0x0000_000F`, zero phantom hazards). -/
@[expose] def progCanonicalFence : Kraken.RISCV.Program := ⸨prog|
  fence 0, 0
  addi a0, zero, 77
⸩

/-- Trace 8 exercises runtime + static detection of E1, E2, E3, E4, and E9.2b:
- **E1:** `LUI a0, 0x00080` (`word[19:15] = 16 = x16`) blocks on empty FIFO 0 and pops
  FIFO 0 when non-empty; rejected by `checkBioWords`.
- **E2:** `c.slli a0, 20` blocks with `.quantum` on non-quantum step; rejected by
  `checkBioHalfwords`.
- **E3:** `addi a0, x16, 16` (`raddr1 = raddr2 = x16`, `ren2 = false`) peeks FIFO 0
  (`0x100 + 16 = 0x110`) WITHOUT decrementing FIFO 0 level (`level` stays `1`!); rejected
  by `checkBioWords`.
- **E4:** canonical `fence 0, 0` passes `checkBioWords` and executes as a clean no-op.
- **E9.2b:** `add a0, x16, x30` is rejected by both `checkBioRefinableWords` and `checkBioWords`. -/
theorem trace_errata_regressions_E1_E2_E3_E4_E9 :
    -- E1: LUI a0, 0x00080 (phantom rs1 = x16)
    let wE1 := encU 0x00080#20 (Reg.toBitVec5 .a0) opLui
    let sE1_empty := runTrace BioSystem.init
      [ .host (.writeImem 0 0#10 wE1), .host (.setCoreCtrl 0b0001#4 0b0001#4) ]
    let (_, stE1_blk) := stepSystem sE1_empty (.coreStep 0)
    let sE1_full := runTrace sE1_empty [.host (.pushFifo 0 0xABCD#32)]
    let (sE1_pop, stE1_ok) := stepSystem sE1_full (.coreStep 0)
    -- E2: c.slli a0, 20 (compressed shift phantom quanta_rd)
    let hwE2 := cSlli .a0 20#5
    let sE2 := runTrace BioSystem.init
      [ .host (.writeImem 0 0#10 (cNop ++ hwE2)), .host (.setCoreCtrl 0b0001#4 0b0001#4) ]
    let (_, stE2_blk) := stepSystem sE2 (.coreStep 0)
    -- E3: addi a0, x16, 16 (ren2 clobbers regfifo_rd[0] -> non-popping peek!)
    let wE3 := encI 16#12 (Reg.toBitVec5 .x16) 0#3 (Reg.toBitVec5 .a0) opImm
    let sE3 := runTrace BioSystem.init
      [ .host (.writeImem 0 0#10 wE3)
      , .host (.setCoreCtrl 0b0001#4 0b0001#4)
      , .host (.pushFifo 0 0x100#32) ]
    let (sE3', stE3_ok) := stepSystem sE3 (.coreStep 0)
    -- E4: canonical fence 0, 0
    let wE4 := bioAssembleWords! progCanonicalFence
    let sE4 := runTrace BioSystem.init
      [ .host (.loadImem 0 0#10 wE4), .host (.setCoreCtrl 0b0001#4 0b0001#4) ]
    let sE4' := runTrace sE4 (List.replicate 2 (.coreStep 0))
    -- E9.2b: add a0, x16, x30
    let wE9 := encR 0#7 (Reg.toBitVec5 .x30) (Reg.toBitVec5 .x16) 0#3 (Reg.toBitVec5 .a0) opReg
    checkBioWords [wE1] = false ∧
    stE1_blk = some (.blocked (.fifoEmpty 0)) ∧
    stE1_ok = some .stepped ∧
    (sE1_pop.shared.fifos.get 0).level = 0#4 ∧
    (sE1_pop.cores.get 0).regs.X10 = 0x0008_0000#32 ∧
    checkBioHalfwords [hwE2] = false ∧
    stE2_blk = some (.blocked .quantum) ∧
    checkBioWords [wE3] = false ∧
    stE3_ok = some .stepped ∧
    (sE3'.shared.fifos.get 0).level = 1#4 ∧
    (sE3'.cores.get 0).regs.X10 = 0x110#32 ∧
    checkBioWords wE4 = true ∧
    (sE4'.cores.get 0).regs.X10 = 77#32 ∧
    checkBioRefinableWords [wE9] = false ∧
    checkBioWords [wE9] = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Trace 9: R95 `P1-7` Regression — `BioEvent.quantumTick` on `.blockedWriteback .quantum` -/

/-- Core 0 program popping FIFO 0 directly into quantum register `x20` (`mv x20, x16` × 3). -/
@[expose] def progMvQuantumFifo : Kraken.RISCV.Program := ⸨prog|
  mv x20, x16
  mv x20, x16
  mv x20, x16
⸩

/-- Trace 9 verifies R95 `P1-7` across all three cases for `mv x20, x16`:
1. **Direct `quantumTick` (`pendingWb = none`, FIFO 0 readable):** non-quantum `stepCore` returns
   `.blockedWriteback .quantum`, `isWaitingQuantum = true`, and `BioEvent.quantumTick` pops FIFO 0
   once (`level: 2 → 1`), advances `pc: 0 → 4`, keeps `pendingWb = none`, and sets `epoch = 1`.
2. **Stalled via `coreStep` first, then `quantumTick`:** `coreStep 0` pops FIFO 0 (`level: 1 → 0`),
   latches `pendingWb = some { rd := .x20, wdata := 0x2222, nextPc := 8 }`, and returns
   `.blockedWriteback .quantum`; subsequent `BioEvent.quantumTick` retires `pendingWb` cleanly
   (`pc = 8`, `pendingWb = none`, `epoch = 2`, no extra FIFO pop).
3. **FIFO 0 empty:** `isWaitingQuantum = false` (read-phase `.fifoEmpty 0` takes precedence), so a
   third `quantumTick` increments `epoch = 3` without advancing `pc` past `8`. -/
theorem trace_quantumTick_blockedWb_fifo :
    let words := bioAssembleWords! progMvQuantumFifo
    let s0 := runTrace BioSystem.init
      [ .host (.loadImem 0 0#10 words)
      , .host (.setCoreCtrl 0b0001#4 0b0001#4)
      , .host (.pushFifo 0 0x1111#32)
      , .host (.pushFifo 0 0x2222#32) ]
    -- Scenario A: direct quantumTick while pendingWb = none
    let wq0 := isWaitingQuantum 0 (s0.cores.get 0) s0.shared
    let s1 := runTrace s0 [.quantumTick 0b0001#4]
    -- Scenario B: coreStep latches pendingWb (.blockedWriteback .quantum), then quantumTick wakes
    let (s2, stBw) := stepSystem s1 (.coreStep 0)
    let wq2 := isWaitingQuantum 0 (s2.cores.get 0) s2.shared
    let s3 := runTrace s2 [.quantumTick 0b0001#4]
    -- Scenario C: FIFO 0 now empty -> not waiting on quantum
    let wq3 := isWaitingQuantum 0 (s3.cores.get 0) s3.shared
    let s4 := runTrace s3 [.quantumTick 0b0001#4]
    checkBioWords words = true ∧
    wq0 = true ∧
    (s1.cores.get 0).pc = 4#32 ∧
    (s1.cores.get 0).pendingWb = none ∧
    (s1.shared.fifos.get 0).level = 1#4 ∧
    (s1.shared.fifos.get 0).lastRead = 0x1111#32 ∧
    s1.quantumEpoch.get 0 = 1 ∧
    stBw = some (.blockedWriteback .quantum) ∧
    (s2.shared.fifos.get 0).level = 0#4 ∧
    (s2.cores.get 0).pendingWb = some { rd := .x20, wdata := 0x2222#32, nextPc := 8#32 } ∧
    wq2 = true ∧
    (s3.cores.get 0).pc = 8#32 ∧
    (s3.cores.get 0).pendingWb = none ∧
    s3.quantumEpoch.get 0 = 2 ∧
    wq3 = false ∧
    (s4.cores.get 0).pc = 8#32 ∧
    s4.quantumEpoch.get 0 = 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Axiom Hygiene Guards (`<= std3`) -/

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.trace_quantumTick_blockedWb_fifo'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trace_quantumTick_blockedWb_fifo

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.trace_gpio_quantum_bitbang'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trace_gpio_quantum_bitbang

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.trace_two_core_fifo_and_pendingWb'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trace_two_core_fifo_and_pendingWb

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.trace_bdma_filter_gutter_and_decerr'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trace_bdma_filter_gutter_and_decerr

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.trace_errata_regressions_E1_E2_E3_E4_E9'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trace_errata_regressions_E1_E2_E3_E4_E9

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
