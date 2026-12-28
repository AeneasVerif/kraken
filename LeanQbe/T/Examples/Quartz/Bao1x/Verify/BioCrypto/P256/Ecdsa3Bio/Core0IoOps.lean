/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio.Core0IoStep
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 0 (`p256_3core_c0`) Verified Real-Binary BIO I/O & Control Subroutines (`Core0IoOps`)

Zero-Kraken multi-step `CoreIoExec 0` proofs directly over `p256_3core_c0` IMEM (`C0ImemLoaded`):
1. `c0_startup_to_pop16_8` (`0x0000 → 0x07f6 → 0x07a8`, 5 cycles).
2. `c0_clk_read_7fe_exec` (`0x07fe`, 1 cycle hardware clock read).
3. `c0_wait_ev_exec` (`0x07c4..0x07ca`, 4 cycles, reusable for `ev0 = 1` & `ev4 = 16`)
   + `c0_wait_ev_blocked` (stutters safely at `0x07c6`).
4. `c0_signal_ev_exec` (2-cycle event set for all 5 Core 0 sites: `ev4=16`, `ev1=2`×2,
   `ev3=8`, `ev2=4`).
5. `c0_pop16_n_exec` / `c0_pop16_8_exec` (`0x07aa..0x07b4` / `0x07a8`, `4*n + 1` / `34` cycles,
   pops `fifo0` into aligned SRAM `[dst, dst+4n)` preserving `C0ImemLoaded`).
6. `c0_push19_n_exec` / `c0_push19_8_exec` (`0x07b8..0x07c2` / `0x07b6`, `4*n + 1` / `34` cycles,
   pushes aligned SRAM `[src, src+4n)` to `fifo3`, SRAM untouched).
7. `c0_halt_trap_exec` (`0x0a3c`, 1 cycle clean architectural trap).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-- **Core 0 Startup (`0x0000 → 0x07f6 → 0x07a8`, 5 cycles, ZERO Kraken):**
Executes `_start` (`lui sp, 1; j main`) + `main` prologue (`addi sp, sp, -280; mv a0, sp;
jal ra, c0_pop16_8`) directly on `p256_3core_c0` IMEM, arriving at `c0_pop16_8` (`0x07a8`)
with `sp = 0x0ee8#32`, `a0 = 0x0ee8#32`, `ra = 0x07fe#32`, zero IO, and deterministic 5-PC trace. -/
theorem c0_startup_to_pop16_8 {c : BioCoreState} {sh : BioSharedState}
    (clk0 clk1 clk2 clk3 clk4 : BitVec 30)
    (hload : C0ImemLoaded (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0000#32) :
    let regs1 := { c.regs with X2 := 0x0ee8#32, X10 := 0x0ee8#32, X1 := 0x07fe#32 }
    CoreIoExec 0 c sh [clk0, clk1, clk2, clk3, clk4]
      { c with pc := 0x07a8#32, regs := regs1 } sh []
      [0x0000#32, 0x0004#32, 0x07f6#32, 0x07fa#32, 0x07fc#32] := by
  have ⟨hd0, hd2, hd1019, hd1021, hd1022, _⟩ := c0_io_hw_certs
  obtain ⟨d0, hdec0, hsz0, hop0, hwf0, hng0⟩ := c0BioDecode_at_of_checkHw hload hd0
  obtain ⟨d2, hdec2, hsz2, hop2, hwf2, hng2⟩ := c0BioDecode_at_of_checkHw hload hd2
  obtain ⟨d3, hdec3, hsz3, hop3, hwf3, hng3⟩ := c0BioDecode_at_of_checkHw hload hd1019
  obtain ⟨d4, hdec4, hsz4, hop4, hwf4, hng4⟩ := c0BioDecode_at_of_checkHw hload hd1021
  obtain ⟨d5, hdec5, hsz5, hop5, hwf5, hng5⟩ := c0BioDecode_at_of_checkHw hload hd1022
  have hS0 := c0_coreIoExec_lui_step (cid := 0) (c := c) (sh := sh) clk0 hnt hnp
    (by simpa [hpc] using hdec0) hwf0 hng0 hop0 (by decide) (by decide)
  dsimp only at hS0
  rw [hpc, hsz0,
    show ((0#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x0004#32 by decide,
    show ((1 : Int64).toBitVec.setWidth 32) <<< 12 = 0x1000#32 by decide] at hS0
  let c1 : BioCoreState := { c with pc := 0x0004#32, regs := c.regs.set .x2 0x1000#32 }
  have hS1 := c0_coreIoExec_jal_step (cid := 0) (c := c1) (sh := sh) clk1 hnt hnp
    (by simpa [c1] using hdec2) hwf2 hng2 hop2 (by decide)
  dsimp only [c1] at hS1
  rw [ite_eq_left rfl,
    show ((Int64.ofBitVec ((0x0004#32 &&& ~~~1#32).zeroExtend 64) +
      (2034 : Int64)).toBitVec.setWidth 32) &&& ~~~1#32 = 0x07f6#32 by decide] at hS1
  let c2 : BioCoreState := { c with pc := 0x07f6#32, regs := c.regs.set .x2 0x1000#32 }
  have hS2 := c0_coreIoExec_addi_step (cid := 0) (c := c2) (sh := sh) clk2 hnt hnp
    (by simpa [c2] using hdec3) hwf3 hng3 hop3 (by decide) (by decide) (by decide)
  dsimp only [c2] at hS2
  rw [hsz3, show ((0x07f6#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x07fa#32 by decide,
    BioRegs.get_set_same _ (by decide) (by decide),
    show 0x1000#32 + (-280 : Int64).toBitVec.setWidth 32 = 0x0ee8#32 by decide] at hS2
  have hr2 : (c.regs.set .x2 0x1000#32).set .x2 0x0ee8#32 = { c.regs with X2 := 0x0ee8#32 } := by
    cases c.regs
    rfl
  rw [hr2] at hS2
  let c3 : BioCoreState := { c with pc := 0x07fa#32, regs := { c.regs with X2 := 0x0ee8#32 } }
  have hS3 := c0_coreIoExec_add_pure_step (cid := 0) (c := c3) (sh := sh) clk3 hnt hnp
    (by simpa [c3] using hdec4) hwf4 hng4 hop4 (by decide) (by decide) (by decide) (by decide)
  dsimp only [c3] at hS3
  rw [hsz4, show ((0x07fa#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x07fc#32 by decide,
    BioRegs.get_x0, show ({ c.regs with X2 := 0x0ee8#32 } : BioRegs).get .x2 = 0x0ee8#32 from rfl,
    BitVec.zero_add] at hS3
  have hr3 : ({ c.regs with X2 := 0x0ee8#32 } : BioRegs).set .x10 0x0ee8#32 =
      { c.regs with X2 := 0x0ee8#32, X10 := 0x0ee8#32 } := by
    cases c.regs
    rfl
  rw [hr3] at hS3
  let c4 : BioCoreState :=
    { c with pc := 0x07fc#32, regs := { c.regs with X2 := 0x0ee8#32, X10 := 0x0ee8#32 } }
  have hS4 := c0_coreIoExec_jal_step (cid := 0) (c := c4) (sh := sh) clk4 hnt hnp
    (by simpa [c4] using hdec5) hwf5 hng5 hop5 (by decide)
  dsimp only [c4] at hS4
  rw [hsz5, ite_eq_right (by decide : Reg.x1 ≠ .x0),
    show ((0x07fc#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x07fe#32 by decide,
    show ((Int64.ofBitVec ((0x07fc#32 &&& ~~~1#32).zeroExtend 64) +
      (-84 : Int64)).toBitVec.setWidth 32) &&& ~~~1#32 = 0x07a8#32 by decide] at hS4
  have hr4 : ({ c.regs with X2 := 0x0ee8#32, X10 := 0x0ee8#32 } : BioRegs).set .x1 0x07fe#32 =
      { c.regs with X2 := 0x0ee8#32, X10 := 0x0ee8#32, X1 := 0x07fe#32 } := by
    cases c.regs
    rfl
  rw [hr4] at hS4
  exact (((hS0.trans hS1).trans hS2).trans hS3).trans hS4

/-- **Core 0 Clock Read at `0x07fe` (1 cycle, ZERO Kraken):**
Reads hardware clock + core ID (`0#2 ++ clk`) into `x13` (`a3`). -/
theorem c0_clk_read_7fe_exec {c : BioCoreState} {sh : BioSharedState} (clk : BitVec 30)
    (hload : C0ImemLoaded (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x07fe#32) :
    let clkId := (BitVec.ofNat 2 0) ++ clk
    CoreIoExec 0 c sh [clk] { c with pc := 0x0800#32, regs := c.regs.set .x13 clkId } sh
      [.clkRead clkId] [0x07fe#32] := by
  have ⟨_, _, _, _, _, hd, _⟩ := c0_io_hw_certs
  obtain ⟨d, hdec, hsz, hop, hwf, hng⟩ := c0BioDecode_at_of_checkHw hload hd
  have hS := coreIoExec_add_clkRead (cid := 0) (c := c) (sh := sh) clk hnt hnp
    (by simpa [hpc] using hdec) hwf hng hop (by decide) (by decide)
  dsimp only at hS
  rw [hpc, hsz,
    show ((0x07fe#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x0800#32 by decide] at hS
  exact hS

/-- **Core 0 `c0_wait_ev` (`0x07c4..0x07ca`, 4 cycles, reusable for `ev0 = 1` & `ev4 = 16`):**
Sets `eventMask := a3`, waits on `x30` (non-blocking when `(a3 &&& aggregatedEvents) ≠ 0`),
clears `a3[0..23]` from `eventBits`, and returns to `ra &&& ~~~1#32`. -/
theorem c0_wait_ev_exec {c : BioCoreState} {sh : BioSharedState}
    (clk0 clk1 clk2 clk3 : BitVec 30)
    (hload : C0ImemLoaded (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x07c4#32)
    (hready : c.regs.get .x13 = 0#32 ∨ (c.regs.get .x13 &&& sh.aggregatedEvents) ≠ 0#32) :
    let m := c.regs.get .x13
    let m24 := m.extractLsb' 0 24
    let agg := sh.aggregatedEvents
    CoreIoExec 0 c sh [clk0, clk1, clk2, clk3]
      { c with pc := c.regs.get .x1 &&& ~~~1#32,
               regs := c.regs.set .x14 agg,
               eventMask := m }
      { sh with eventBits := sh.eventBits &&& ~~~m24 }
      [.evWait m agg, .evClr m24]
      [0x07c4#32, 0x07c6#32, 0x07c8#32, 0x07ca#32] := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hd0, hd1, hd2, hd3, _⟩ :=
    c0_io_hw_certs
  obtain ⟨d0, hdec0, hsz0, hop0, hwf0, hng0⟩ := c0BioDecode_at_of_checkHw hload hd0
  obtain ⟨d1, hdec1, hsz1, hop1, hwf1, hng1⟩ := c0BioDecode_at_of_checkHw hload hd1
  obtain ⟨d2, hdec2, hsz2, hop2, hwf2, hng2⟩ := c0BioDecode_at_of_checkHw hload hd2
  have hS0 := coreIoExec_add_setEvMask (cid := 0) (c := c) (sh := sh) clk0 hnt hnp
    (by simpa [hpc] using hdec0) hwf0 hng0 hop0 (by decide)
  dsimp only at hS0
  rw [hpc, hsz0,
    show ((0x07c4#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x07c6#32 by decide] at hS0
  let c1 : BioCoreState := { c with pc := 0x07c6#32, eventMask := c.regs.get .x13 }
  have hS1 := coreIoExec_add_evWait (cid := 0) (c := c1) (sh := sh) clk1 hnt hnp
    (by simpa [c1] using hdec1) hwf1 hng1 hop1 (by decide) (by decide) hready
  dsimp only [c1] at hS1
  rw [hsz1,
    show ((0x07c6#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x07c8#32 by decide] at hS1
  let c2 : BioCoreState :=
    { c with pc := 0x07c8#32, regs := c.regs.set .x14 sh.aggregatedEvents,
             eventMask := c.regs.get .x13 }
  have hS2 := coreIoExec_add_evClr (cid := 0) (c := c2) (sh := sh) clk2 hnt hnp
    (by simpa [c2] using hdec2) hwf2 hng2 hop2 (by decide)
  dsimp only [c2] at hS2
  rw [hsz2, BioRegs.get_set_of_ne _ (by decide),
    show ((0x07c8#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x07ca#32 by decide] at hS2
  let sh3 : BioSharedState :=
    { sh with eventBits := sh.eventBits &&& ~~~(c.regs.get .x13).extractLsb' 0 24 }
  have hload3 : C0ImemLoaded (sh3.imems.get 0) := hload
  obtain ⟨d3, hdec3, _, hop3, hwf3, hng3⟩ := c0BioDecode_at_of_checkHw hload3 hd3
  let c3 : BioCoreState :=
    { c with pc := 0x07ca#32, regs := c.regs.set .x14 sh.aggregatedEvents,
             eventMask := c.regs.get .x13 }
  have hS3 := c0_coreIoExec_jalr_ret_step (cid := 0) (c := c3) (sh := sh3) clk3 hnt hnp
    (by simpa [c3] using hdec3) hwf3 hng3 hop3
  dsimp only [c3] at hS3
  rw [BioRegs.get_set_of_ne _ (by decide)] at hS3
  simpa using ((hS0.trans hS1).trans hS2).trans hS3

/-- **Core 0 `c0_wait_ev` Blocking Stutter (`0x07c6`):**
When `eventMask ≠ 0` and `(eventMask &&& aggregatedEvents) = 0`, Core 0 safely blocks on
`.event` at `0x07c6` with zero state change. -/
theorem c0_wait_ev_blocked {c : BioCoreState} {sh : BioSharedState} (env : BioCoreEnv)
    (hload : C0ImemLoaded (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x07c6#32)
    (hm : c.eventMask ≠ 0#32) (he : (c.eventMask &&& sh.aggregatedEvents) = 0#32) :
    stepCore 0 c sh env = (c, sh, .blocked .event) := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hd1, _⟩ := c0_io_hw_certs
  obtain ⟨_, hdec1, _, hop1, hwf1, _⟩ := c0BioDecode_at_of_checkHw hload hd1
  exact c0_stepCore_add_evWait_blocked env hnt hnp (by simpa [hpc] using hdec1) hwf1 hop1 hm he

/-- Helper for 2-cycle Core 0 event signal (`ADDI x13 x0 m; ADD x28 x0 x13`). -/
private theorem c0_signal_ev_aux {c : BioCoreState} {sh : BioSharedState}
    (clk0 clk1 : BitVec 30) {k : Nat} {m : Int64}
    (hload : C0ImemLoaded (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hk : k + 1 < 0x800)
    (hpc : c.pc = BitVec.ofNat 32 (2 * k))
    (hchk0 : c0CheckBioDecodeHw k 2 (.ADDI .x13 .x0 (.int64 m)) = true)
    (hchk1 : c0CheckBioDecodeHw (k + 1) 2 (.ADD .x28 .x0 .x13) = true) :
    let m32 := m.toBitVec.setWidth 32
    let m24 := m32.extractLsb' 0 24
    let pc0 := BitVec.ofNat 32 (2 * k)
    let pc1 := BitVec.ofNat 32 (2 * (k + 1))
    let pc2 := BitVec.ofNat 32 (2 * (k + 2))
    CoreIoExec 0 c sh [clk0, clk1]
      { c with pc := pc2, regs := c.regs.set .x13 m32 }
      { sh with eventBits := sh.eventBits ||| m24 }
      [.evSet m24] [pc0, pc1] := by
  obtain ⟨d0, hdec0, hsz0, hop0, hwf0, hng0⟩ := c0BioDecode_at_of_checkHw hload hchk0
  obtain ⟨d1, hdec1, hsz1, hop1, hwf1, hng1⟩ := c0BioDecode_at_of_checkHw hload hchk1
  have hS0 := c0_coreIoExec_addi_step (cid := 0) (c := c) (sh := sh) clk0 hnt hnp
    (by simpa [hpc] using hdec0) hwf0 hng0 hop0 (by decide) (by decide) (by decide)
  dsimp only at hS0
  rw [hpc, hsz0, BioRegs.get_x0, BitVec.zero_add,
    show ((BitVec.ofNat 32 (2 * k) &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 =
      BitVec.ofNat 32 (2 * (k + 1)) by wnf_omega] at hS0
  let c1 : BioCoreState :=
    { c with pc := BitVec.ofNat 32 (2 * (k + 1)), regs := c.regs.set .x13 (m.toBitVec.setWidth 32) }
  have hS1 := coreIoExec_add_evSet (cid := 0) (c := c1) (sh := sh) clk1 hnt hnp
    (by simpa [c1] using hdec1) hwf1 hng1 hop1 (by decide)
  dsimp only [c1] at hS1
  rw [hsz1, BioRegs.get_set_same _ (by decide) (by decide),
    show ((BitVec.ofNat 32 (2 * (k + 1)) &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 =
      BitVec.ofNat 32 (2 * (k + 2)) by wnf_omega] at hS1
  simpa using hS0.trans hS1

/-- **Core 0 Event Signals (`0x0890`: `ev4=16`, `0x091c`/`0x0934`: `ev1=2`,
`0x09a0`: `ev3=8`, `0x0a0c`: `ev2=4`, 2 cycles each, ZERO Kraken):**
Proves all 5 event-set pairs in `p256_3core_c0` (`ADDI x13 x0 m; ADD x28 x0 x13`). -/
theorem c0_signal_ev_exec {c : BioCoreState} {sh : BioSharedState} (clk0 clk1 : BitVec 30)
    (hload : C0ImemLoaded (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) :
    (c.pc = 0x0890#32 → CoreIoExec 0 c sh [clk0, clk1]
      { c with pc := 0x0894#32, regs := c.regs.set .x13 16#32 }
      { sh with eventBits := sh.eventBits ||| 16#24 } [.evSet 16#24] [0x0890#32, 0x0892#32]) ∧
    (c.pc = 0x091c#32 → CoreIoExec 0 c sh [clk0, clk1]
      { c with pc := 0x0920#32, regs := c.regs.set .x13 2#32 }
      { sh with eventBits := sh.eventBits ||| 2#24 } [.evSet 2#24] [0x091c#32, 0x091e#32]) ∧
    (c.pc = 0x0934#32 → CoreIoExec 0 c sh [clk0, clk1]
      { c with pc := 0x0938#32, regs := c.regs.set .x13 2#32 }
      { sh with eventBits := sh.eventBits ||| 2#24 } [.evSet 2#24] [0x0934#32, 0x0936#32]) ∧
    (c.pc = 0x09a0#32 → CoreIoExec 0 c sh [clk0, clk1]
      { c with pc := 0x09a4#32, regs := c.regs.set .x13 8#32 }
      { sh with eventBits := sh.eventBits ||| 8#24 } [.evSet 8#24] [0x09a0#32, 0x09a2#32]) ∧
    (c.pc = 0x0a0c#32 → CoreIoExec 0 c sh [clk0, clk1]
      { c with pc := 0x0a10#32, regs := c.regs.set .x13 4#32 }
      { sh with eventBits := sh.eventBits ||| 4#24 } [.evSet 4#24] [0x0a0c#32, 0x0a0e#32]) := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    h0a, h0b, h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b, _⟩ := c0_io_hw_certs
  refine ⟨fun hpc => ?_, fun hpc => ?_, fun hpc => ?_, fun hpc => ?_, fun hpc => ?_⟩
  · simpa using c0_signal_ev_aux clk0 clk1 hload hnt hnp (by omega) hpc h0a h0b
  · simpa using c0_signal_ev_aux clk0 clk1 hload hnt hnp (by omega) hpc h1a h1b
  · simpa using c0_signal_ev_aux clk0 clk1 hload hnt hnp (by omega) hpc h2a h2b
  · simpa using c0_signal_ev_aux clk0 clk1 hload hnt hnp (by omega) hpc h3a h3b
  · simpa using c0_signal_ev_aux clk0 clk1 hload hnt hnp (by omega) hpc h4a h4b

/-- Deterministic 4-PC loop body trace for `c0_pop16_n` (`0x07aa..0x07b2`). -/
noncomputable def c0Pop16LoopPcs (n : Nat) : List (BitVec 32) :=
  (List.replicate n [0x07aa#32, 0x07ae#32, 0x07b0#32, 0x07b2#32]).flatten

/-- **Core 0 `c0_pop16_n` Loop (`0x07aa → 0x07b4`, `4*n` cycles, ZERO Kraken):**
Pops `ws` (`ws.length = n ≥ 1`) from `fifo0` (`x16`) into aligned local SRAM `[dst, dst+4n)`
above the code/rodata image (`0x0ec8 ≤ dst`, `dst + 4n ≤ 0x1000`), preserving `C0ImemLoaded`. -/
theorem c0_pop16_loop_exec : ∀ (ws : List (BitVec 32)) {c : BioCoreState} {sh : BioSharedState}
    {rest : List (BitVec 32)} {dst : BitVec 32} (clks : List (BitVec 30)) (hne : ws ≠ []),
    clks.length = 4 * ws.length →
    C0ImemLoaded (sh.imems.get 0) →
    c.trapped = false → c.pendingWb = none → c.pc = 0x07aa#32 →
    c.regs.get .x10 = dst → c.regs.get .x12 = BitVec.ofNat 32 ws.length →
    (sh.fifos.get 0).entries = ws ++ rest →
    0x0ec8 ≤ dst.toNat → dst.toNat % 4 = 0 → dst.toNat + 4 * ws.length ≤ 0x1000 →
    let sh' := { sh with
      fifos := sh.fifos.set 0 { entries := rest, lastRead := ws.getLast hne }
      imems := sh.imems.set 0 (c0WriteWordsImem (sh.imems.get 0) dst ws) }
    CoreIoExec 0 c sh clks
      { c with pc := 0x07b4#32,
               regs := { c.regs with X10 := dst + BitVec.ofNat 32 (4 * ws.length), X12 := 0#32 } }
      sh' (ws.map (.fifoPop 0)) (c0Pop16LoopPcs ws.length)
  | [], _, _, _, _, _, hne, _, _, _, _, _, _, _, _, _, _, _ => absurd rfl hne
  | w :: wsTail, c, sh, rest, dst, clks, _, hcl, hload, hnt, hnp, hpc, h10, h12, hfifo,
      hlo, hal, hhi => by
    rcases clks with _ | ⟨clk0, _ | ⟨clk1, _ | ⟨clk2, _ | ⟨clk3, clkRest⟩⟩⟩⟩
    · simp only [List.length_nil, List.length_cons] at hcl
      omega
    · simp only [List.length_nil, List.length_cons] at hcl
      omega
    · simp only [List.length_nil, List.length_cons] at hcl
      omega
    · simp only [List.length_nil, List.length_cons] at hcl
      omega
    · simp only [List.length_cons] at hcl hhi h12
      have ⟨_, _, _, _, _, _, _, hdSw, hdA10, hdA12, hdBne, _⟩ := c0_io_hw_certs
      obtain ⟨dSw, hdecSw, hszSw, hopSw, hwfSw, hngSw⟩ := c0BioDecode_at_of_checkHw hload hdSw
      have haddr0 : (c.regs.get .x10 + (0 : Int64).toBitVec.setWidth 32).toNat % 4 = 0 ∧
          (c.regs.get .x10 + (0 : Int64).toBitVec.setWidth 32).toNat < 0x1000 := by
        rw [h10, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
        exact ⟨hal, by omega⟩
      have hS0 := coreIoExec_sw_fifoPop (cid := 0) (fid := 0) (c := c) (sh := sh) clk0 hnt hnp
        (by simpa [hpc] using hdecSw) hwfSw hngSw hopSw (by decide) hfifo haddr0
      dsimp only at hS0
      have hpop0 : (sh.fifos.get 0).pop.2 = { entries := wsTail ++ rest, lastRead := w } := by
        cases hf : sh.fifos.get 0 with
        | mk es lr =>
          simp only [hf] at hfifo
          simp [BioFifo.pop, hfifo]
      rw [hpc, hszSw, h10, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
        BitVec.add_zero, hpop0,
        show ((0x07aa#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x07ae#32 by decide] at hS0
      let sh1 : BioSharedState := { sh with
        fifos := sh.fifos.set 0 { entries := wsTail ++ rest, lastRead := w }
        imems := sh.imems.set 0 ((sh.imems.get 0).writeMasked (dst.extractLsb' 2 10) w 0xf#4) }
      have hload1 : C0ImemLoaded (sh1.imems.get 0) := by
        simpa [sh1, Vec4.get_set_same] using c0ImemLoaded_writeMasked_hi hload hlo (by omega) w
      obtain ⟨dA10, hdecA10, hszA10, hopA10, hwfA10, hngA10⟩ :=
        c0BioDecode_at_of_checkHw hload1 hdA10
      obtain ⟨dA12, hdecA12, hszA12, hopA12, hwfA12, hngA12⟩ :=
        c0BioDecode_at_of_checkHw hload1 hdA12
      obtain ⟨dBne, hdecBne, hszBne, hopBne, hwfBne, hngBne⟩ :=
        c0BioDecode_at_of_checkHw hload1 hdBne
      let c1 : BioCoreState := { c with pc := 0x07ae#32 }
      have hS1 := c0_coreIoExec_addi_step (cid := 0) (c := c1) (sh := sh1) clk1 hnt hnp
        (by simpa [c1] using hdecA10) hwfA10 hngA10 hopA10 (by decide) (by decide) (by decide)
      dsimp only [c1] at hS1
      rw [hszA10, h10, show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
        show ((0x07ae#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x07b0#32 by decide] at hS1
      let c2 : BioCoreState := { c with pc := 0x07b0#32, regs := c.regs.set .x10 (dst + 4#32) }
      have hS2 := c0_coreIoExec_addi_step (cid := 0) (c := c2) (sh := sh1) clk2 hnt hnp
        (by simpa [c2] using hdecA12) hwfA12 hngA12 hopA12 (by decide) (by decide) (by decide)
      dsimp only [c2] at hS2
      rw [hszA12, BioRegs.get_set_of_ne c.regs (by decide : Reg.x10 ≠ .x12), h12,
        show BitVec.ofNat 32 (wsTail.length + 1) + (-1 : Int64).toBitVec.setWidth 32 =
          BitVec.ofNat 32 wsTail.length by wnf_omega,
        show ((0x07b0#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x07b2#32 by decide] at hS2
      have hreg2 : (c.regs.set .x10 (dst + 4#32)).set .x12 (BitVec.ofNat 32 wsTail.length) =
          { c.regs with X10 := dst + 4#32, X12 := BitVec.ofNat 32 wsTail.length } := by
        cases c.regs
        rfl
      rw [hreg2] at hS2
      let c3 : BioCoreState :=
        { c with pc := 0x07b2#32,
                 regs := { c.regs with X10 := dst + 4#32, X12 := BitVec.ofNat 32 wsTail.length } }
      have hS3 := c0_coreIoExec_bne_zero_step (cid := 0) (c := c3) (sh := sh1) clk3 hnt hnp
        (by simpa [c3] using hdecBne) hwfBne hngBne hopBne (by decide)
      dsimp only [c3] at hS3
      rw [hszBne,
        show ({ c.regs with X10 := dst + 4#32, X12 := BitVec.ofNat 32 wsTail.length } : BioRegs).get
          .x12 = BitVec.ofNat 32 wsTail.length from rfl,
        show ((Int64.ofBitVec ((0x07b2#32 &&& ~~~1#32).zeroExtend 64) +
          (-8 : Int64)).toBitVec.setWidth 32) &&& ~~~1#32 = 0x07aa#32 by decide,
        show ((0x07b2#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x07b4#32 by decide] at hS3
      have hIter := ((hS0.trans hS1).trans hS2).trans hS3
      cases wsTail with
      | nil =>
        cases clkRest with
        | nil =>
          simpa [c0Pop16LoopPcs, c0WriteWordsImem, sh1] using hIter
        | cons _ _ =>
          simp only [List.length_nil, List.length_cons] at hcl
          omega
      | cons w2 wsTail2 =>
        have hnz : (BitVec.ofNat 32 (w2 :: wsTail2).length != 0#32) = true := by
          simp only [List.length_cons] at hhi ⊢
          simp only [bne_iff_ne, ne_eq]
          intro h0
          have hn := congrArg BitVec.toNat h0
          simp only [BitVec.toNat_ofNat] at hn
          omega
        simp only [hnz, ↓reduceIte] at hIter
        have hadd : (dst + 4#32).toNat = dst.toNat + 4 := by wnf_omega
        let cRec : BioCoreState :=
          { c with pc := 0x07aa#32,
                   regs := { c.regs with X10 := dst + 4#32,
                                         X12 := BitVec.ofNat 32 (w2 :: wsTail2).length } }
        have hRec := c0_pop16_loop_exec (w2 :: wsTail2) (c := cRec) (sh := sh1) (rest := rest)
          (dst := dst + 4#32) clkRest (List.cons_ne_nil _ _)
          (by
            simp only [List.length_cons] at hcl ⊢
            omega)
          hload1 hnt hnp rfl rfl rfl (by simp [sh1, Vec4.get_set_same]) (by omega) (by omega)
          (by
            simp only [List.length_cons] at hhi ⊢
            omega)
        have hAll := hIter.trans hRec
        have hshEq :
            ({ sh1 with
              fifos := sh1.fifos.set 0
                ({ entries := rest,
                   lastRead := (w2 :: wsTail2).getLast (List.cons_ne_nil _ _) } : BioFifo)
              imems := sh1.imems.set 0
                (c0WriteWordsImem (sh1.imems.get 0) (dst + 4#32) (w2 :: wsTail2)) } :
              BioSharedState) =
            { sh with
              fifos := sh.fifos.set 0
                ({ entries := rest,
                   lastRead := (w :: w2 :: wsTail2).getLast (List.cons_ne_nil _ _) } : BioFifo)
              imems := sh.imems.set 0
                (c0WriteWordsImem (sh.imems.get 0) dst (w :: w2 :: wsTail2)) } := by
          dsimp only [sh1]
          rw [Vec4.get_set_same]
          cases sh.fifos
          cases sh.imems
          rfl
        have hregEq :
            ({ ({ c.regs with X10 := dst + 4#32,
                              X12 := BitVec.ofNat 32 (w2 :: wsTail2).length } : BioRegs) with
              X10 := dst + 4#32 + BitVec.ofNat 32 (4 * (w2 :: wsTail2).length),
              X12 := 0#32 } : BioRegs) =
            { c.regs with X10 := dst + BitVec.ofNat 32 (4 * (w :: w2 :: wsTail2).length),
                          X12 := 0#32 } := by
          cases c.regs
          simp only [BioRegs.mk.injEq, true_and, and_true]
          simp only [List.length_cons]
          wnf_omega
        rw [hshEq, hregEq] at hAll
        simpa [c0Pop16LoopPcs, List.replicate_succ] using hAll

/-- **Core 0 `c0_pop16_n` (`0x07aa..0x07b4`, `4*n + 1` cycles, ZERO Kraken):**
Pops `ws` (`ws.length = n ≥ 1`) from `fifo0` into aligned local SRAM `[dst, dst+4n)` and returns
to `ra &&& ~~~1#32`, preserving `C0ImemLoaded`. -/
theorem c0_pop16_n_exec (ws : List (BitVec 32)) {c : BioCoreState} {sh : BioSharedState}
    {rest : List (BitVec 32)} {dst : BitVec 32} (clks : List (BitVec 30)) (clkRet : BitVec 30)
    (hne : ws ≠ []) (hcl : clks.length = 4 * ws.length)
    (hload : C0ImemLoaded (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x07aa#32)
    (h10 : c.regs.get .x10 = dst) (h12 : c.regs.get .x12 = BitVec.ofNat 32 ws.length)
    (hfifo : (sh.fifos.get 0).entries = ws ++ rest)
    (hlo : 0x0ec8 ≤ dst.toNat) (hal : dst.toNat % 4 = 0)
    (hhi : dst.toNat + 4 * ws.length ≤ 0x1000) :
    let sh' := { sh with
      fifos := sh.fifos.set 0 { entries := rest, lastRead := ws.getLast hne }
      imems := sh.imems.set 0 (c0WriteWordsImem (sh.imems.get 0) dst ws) }
    CoreIoExec 0 c sh (clks ++ [clkRet])
      { c with pc := c.regs.get .x1 &&& ~~~1#32,
               regs := { c.regs with X10 := dst + BitVec.ofNat 32 (4 * ws.length), X12 := 0#32 } }
      sh' (ws.map (.fifoPop 0)) (c0Pop16LoopPcs ws.length ++ [0x07b4#32]) := by
  have hLoop := c0_pop16_loop_exec ws clks hne hcl hload hnt hnp hpc h10 h12 hfifo hlo hal hhi
  have ⟨_, _, _, _, _, _, _, _, _, _, _, hdRet, _⟩ := c0_io_hw_certs
  let sh' : BioSharedState := { sh with
    fifos := sh.fifos.set 0 { entries := rest, lastRead := ws.getLast hne }
    imems := sh.imems.set 0 (c0WriteWordsImem (sh.imems.get 0) dst ws) }
  have hload' : C0ImemLoaded (sh'.imems.get 0) := by
    simpa [sh', Vec4.get_set_same] using c0WriteWordsImem_preserves_loaded hload ws hlo hhi
  obtain ⟨dRet, hdecRet, _, hopRet, hwfRet, hngRet⟩ := c0BioDecode_at_of_checkHw hload' hdRet
  let cEnd : BioCoreState :=
    { c with pc := 0x07b4#32,
             regs := { c.regs with X10 := dst + BitVec.ofNat 32 (4 * ws.length), X12 := 0#32 } }
  have hRet := c0_coreIoExec_jalr_ret_step (cid := 0) (c := cEnd) (sh := sh') clkRet hnt hnp
    (by simpa [cEnd] using hdecRet) hwfRet hngRet hopRet
  dsimp only [cEnd] at hRet
  rw [show ({ c.regs with X10 := dst + BitVec.ofNat 32 (4 * ws.length), X12 := 0#32 } : BioRegs).get
    .x1 = c.regs.get .x1 from rfl] at hRet
  simpa using hLoop.trans hRet

/-- **Core 0 `c0_pop16_8` (`0x07a8..0x07b4`, 34 cycles, ZERO Kraken):**
Pops an 8-word (256-bit) block `ws` from `fifo0` (`x16`) into aligned local SRAM `[dst, dst+32)`
and returns to `ra &&& ~~~1#32`, preserving `C0ImemLoaded`. -/
theorem c0_pop16_8_exec (ws : List (BitVec 32)) {c : BioCoreState} {sh : BioSharedState}
    {rest : List (BitVec 32)} {dst : BitVec 32} (clk0 : BitVec 30) (clks : List (BitVec 30))
    (clkRet : BitVec 30)
    (hlen : ws.length = 8) (hcl : clks.length = 32)
    (hload : C0ImemLoaded (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x07a8#32)
    (h10 : c.regs.get .x10 = dst) (hfifo : (sh.fifos.get 0).entries = ws ++ rest)
    (hlo : 0x0ec8 ≤ dst.toNat) (hal : dst.toNat % 4 = 0) (hhi : dst.toNat + 32 ≤ 0x1000) :
    let hne : ws ≠ [] := fun h => by
      rw [h] at hlen
      cases hlen
    let sh' := { sh with
      fifos := sh.fifos.set 0 { entries := rest, lastRead := ws.getLast hne }
      imems := sh.imems.set 0 (c0WriteWordsImem (sh.imems.get 0) dst ws) }
    CoreIoExec 0 c sh (clk0 :: clks ++ [clkRet])
      { c with pc := c.regs.get .x1 &&& ~~~1#32,
               regs := { c.regs with X10 := dst + 32#32, X12 := 0#32 } }
      sh' (ws.map (.fifoPop 0)) (0x07a8#32 :: c0Pop16LoopPcs 8 ++ [0x07b4#32]) := by
  have hne : ws ≠ [] := fun h => by
    rw [h] at hlen
    cases hlen
  have ⟨_, _, _, _, _, _, hdInit, _⟩ := c0_io_hw_certs
  obtain ⟨d0, hdec0, hsz0, hop0, hwf0, hng0⟩ := c0BioDecode_at_of_checkHw hload hdInit
  have hS0 := c0_coreIoExec_addi_step (cid := 0) (c := c) (sh := sh) clk0 hnt hnp
    (by simpa [hpc] using hdec0) hwf0 hng0 hop0 (by decide) (by decide) (by decide)
  dsimp only at hS0
  rw [hpc, hsz0, BioRegs.get_x0, BitVec.zero_add,
    show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
    show ((0x07a8#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x07aa#32 by decide] at hS0
  let c1 : BioCoreState := { c with pc := 0x07aa#32, regs := c.regs.set .x12 8#32 }
  have hBody := c0_pop16_n_exec ws (c := c1) (sh := sh) clks clkRet hne (by omega) hload hnt hnp
    rfl (by rw [BioRegs.get_set_of_ne _ (by decide), h10])
    (by rw [BioRegs.get_set_same _ (by decide) (by decide), hlen])
    hfifo hlo hal (by omega)
  have hregEq : ({ (c.regs.set .x12 8#32) with
      X10 := dst + BitVec.ofNat 32 (4 * ws.length), X12 := 0#32 } : BioRegs) =
      { c.regs with X10 := dst + 32#32, X12 := 0#32 } := by
    rw [hlen]
    cases c.regs
    rfl
  dsimp only [c1] at hBody
  rw [BioRegs.get_set_of_ne _ (by decide), hregEq, hlen] at hBody
  simpa using hS0.trans hBody

/-- Deterministic 4-PC loop body trace for `c0_push19_n` (`0x07b8..0x07c0`). -/
noncomputable def c0Push19LoopPcs (n : Nat) : List (BitVec 32) :=
  (List.replicate n [0x07b8#32, 0x07bc#32, 0x07be#32, 0x07c0#32]).flatten

/-- **Core 0 `c0_push19_n` Loop (`0x07b8 → 0x07c2`, `4*n` cycles, ZERO Kraken):**
Pushes `n ≥ 1` sequential words from aligned local SRAM `[src, src+4n)` to `fifo3` (`x19`),
leaving IMEM/SRAM completely untouched. -/
theorem c0_push19_loop_exec : ∀ (n : Nat) {c : BioCoreState} {sh : BioSharedState}
    {src : BitVec 32} (clks : List (BitVec 30)),
    n ≠ 0 →
    clks.length = 4 * n →
    C0ImemLoaded (sh.imems.get 0) →
    c.trapped = false → c.pendingWb = none → c.pc = 0x07b8#32 →
    c.regs.get .x10 = src → c.regs.get .x12 = BitVec.ofNat 32 n →
    (sh.fifos.get 3).entries.length + n ≤ bioFifoDepth →
    src.toNat % 4 = 0 → src.toNat + 4 * n ≤ 0x1000 →
    let ws := c0ReadWordsImem (sh.imems.get 0) src n
    let f' : BioFifo :=
      { entries := (sh.fifos.get 3).entries ++ ws, lastRead := (sh.fifos.get 3).lastRead }
    CoreIoExec 0 c sh clks
      { c with pc := 0x07c2#32,
               regs := { c.regs with X10 := src + BitVec.ofNat 32 (4 * n), X12 := 0#32 } }
      { sh with fifos := sh.fifos.set 3 f' }
      (ws.map (.fifoPush 3)) (c0Push19LoopPcs n)
  | 0, _, _, _, _, hne, _, _, _, _, _, _, _, _, _, _ => absurd rfl hne
  | m + 1, c, sh, src, clks, _, hcl, hload, hnt, hnp, hpc, h10, h12, hcap, hal, hhi => by
    rcases clks with _ | ⟨clk0, _ | ⟨clk1, _ | ⟨clk2, _ | ⟨clk3, clkRest⟩⟩⟩⟩
    · simp only [List.length_nil] at hcl
      omega
    · simp only [List.length_nil, List.length_cons] at hcl
      omega
    · simp only [List.length_nil, List.length_cons] at hcl
      omega
    · simp only [List.length_nil, List.length_cons] at hcl
      omega
    · simp only [List.length_cons] at hcl
      have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hdLw, hdA10, hdA12, hdBne, _⟩ := c0_io_hw_certs
      obtain ⟨dLw, hdecLw, hszLw, hopLw, hwfLw, hngLw⟩ := c0BioDecode_at_of_checkHw hload hdLw
      have hw0 : (sh.fifos.get 3).writable = true := by
        unfold BioFifo.writable
        simp only [decide_eq_true_eq]
        omega
      have haddr0 : (c.regs.get .x10 + (0 : Int64).toBitVec.setWidth 32).toNat % 4 = 0 ∧
          (c.regs.get .x10 + (0 : Int64).toBitVec.setWidth 32).toNat < 0x1000 := by
        rw [h10, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
        exact ⟨hal, by omega⟩
      have hS0 := coreIoExec_lw_fifoPush (cid := 0) (fid := 3) (c := c) (sh := sh) clk0 hnt hnp
        (by simpa [hpc] using hdecLw) hwfLw hngLw hopLw (by decide) hw0 haddr0
      dsimp only at hS0
      let w0 := (sh.imems.get 0).readWord (src.extractLsb' 2 10)
      have hpush0 : (sh.fifos.get 3).push w0 =
          { entries := (sh.fifos.get 3).entries ++ [w0], lastRead := (sh.fifos.get 3).lastRead } :=
        by simp [BioFifo.push, hw0]
      rw [hpc, hszLw, h10, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
        hpush0,
        show ((0x07b8#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x07bc#32 by decide] at hS0
      let sh1 : BioSharedState := { sh with
        fifos := sh.fifos.set 3
          { entries := (sh.fifos.get 3).entries ++ [w0], lastRead := (sh.fifos.get 3).lastRead } }
      have hload1 : C0ImemLoaded (sh1.imems.get 0) := hload
      obtain ⟨dA10, hdecA10, hszA10, hopA10, hwfA10, hngA10⟩ :=
        c0BioDecode_at_of_checkHw hload1 hdA10
      obtain ⟨dA12, hdecA12, hszA12, hopA12, hwfA12, hngA12⟩ :=
        c0BioDecode_at_of_checkHw hload1 hdA12
      obtain ⟨dBne, hdecBne, hszBne, hopBne, hwfBne, hngBne⟩ :=
        c0BioDecode_at_of_checkHw hload1 hdBne
      let c1 : BioCoreState := { c with pc := 0x07bc#32 }
      have hS1 := c0_coreIoExec_addi_step (cid := 0) (c := c1) (sh := sh1) clk1 hnt hnp
        (by simpa [c1] using hdecA10) hwfA10 hngA10 hopA10 (by decide) (by decide) (by decide)
      dsimp only [c1] at hS1
      rw [hszA10, h10, show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
        show ((0x07bc#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x07be#32 by decide] at hS1
      let c2 : BioCoreState := { c with pc := 0x07be#32, regs := c.regs.set .x10 (src + 4#32) }
      have hS2 := c0_coreIoExec_addi_step (cid := 0) (c := c2) (sh := sh1) clk2 hnt hnp
        (by simpa [c2] using hdecA12) hwfA12 hngA12 hopA12 (by decide) (by decide) (by decide)
      dsimp only [c2] at hS2
      rw [hszA12, BioRegs.get_set_of_ne c.regs (by decide : Reg.x10 ≠ .x12), h12,
        show BitVec.ofNat 32 (m + 1) + (-1 : Int64).toBitVec.setWidth 32 =
          BitVec.ofNat 32 m by wnf_omega,
        show ((0x07be#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x07c0#32 by decide] at hS2
      have hreg2 : (c.regs.set .x10 (src + 4#32)).set .x12 (BitVec.ofNat 32 m) =
          { c.regs with X10 := src + 4#32, X12 := BitVec.ofNat 32 m } := by
        cases c.regs
        rfl
      rw [hreg2] at hS2
      let c3 : BioCoreState :=
        { c with pc := 0x07c0#32,
                 regs := { c.regs with X10 := src + 4#32, X12 := BitVec.ofNat 32 m } }
      have hS3 := c0_coreIoExec_bne_zero_step (cid := 0) (c := c3) (sh := sh1) clk3 hnt hnp
        (by simpa [c3] using hdecBne) hwfBne hngBne hopBne (by decide)
      dsimp only [c3] at hS3
      rw [hszBne,
        show ({ c.regs with X10 := src + 4#32, X12 := BitVec.ofNat 32 m } : BioRegs).get .x12 =
          BitVec.ofNat 32 m from rfl,
        show ((Int64.ofBitVec ((0x07c0#32 &&& ~~~1#32).zeroExtend 64) +
          (-8 : Int64)).toBitVec.setWidth 32) &&& ~~~1#32 = 0x07b8#32 by decide,
        show ((0x07c0#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x07c2#32 by decide] at hS3
      have hIter := ((hS0.trans hS1).trans hS2).trans hS3
      cases m with
      | zero =>
        cases clkRest with
        | nil =>
          simpa [c0Push19LoopPcs, c0ReadWordsImem, sh1, w0] using hIter
        | cons _ _ =>
          simp only [List.length_cons] at hcl
          omega
      | succ m2 =>
        have hnz : (BitVec.ofNat 32 (m2 + 1) != 0#32) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro h0
          have hn := congrArg BitVec.toNat h0
          simp only [BitVec.toNat_ofNat] at hn
          omega
        simp only [hnz, ↓reduceIte] at hIter
        have hadd : (src + 4#32).toNat = src.toNat + 4 := by wnf_omega
        let cRec : BioCoreState :=
          { c with pc := 0x07b8#32,
                   regs := { c.regs with X10 := src + 4#32, X12 := BitVec.ofNat 32 (m2 + 1) } }
        have hRec := c0_push19_loop_exec (m2 + 1) (c := cRec) (sh := sh1) (src := src + 4#32)
          clkRest (by omega) (by omega) hload1 hnt hnp rfl rfl rfl
          (by
            simp only [sh1, Vec4.get_set_same, List.length_append, List.length_singleton]
            omega)
          (by omega) (by omega)
        have hAll := hIter.trans hRec
        let fRec : BioFifo :=
          { entries := (sh1.fifos.get 3).entries ++
              c0ReadWordsImem (sh1.imems.get 0) (src + 4#32) (m2 + 1),
            lastRead := (sh1.fifos.get 3).lastRead }
        let fGoal : BioFifo :=
          { entries := (sh.fifos.get 3).entries ++ c0ReadWordsImem (sh.imems.get 0) src (m2 + 2),
            lastRead := (sh.fifos.get 3).lastRead }
        have hshEq :
            ({ sh1 with fifos := sh1.fifos.set 3 fRec } : BioSharedState) =
            { sh with fifos := sh.fifos.set 3 fGoal } := by
          have hfEq : fRec = fGoal := by
            dsimp only [fRec, fGoal, sh1, w0]
            rw [Vec4.get_set_same]
            simp [c0ReadWordsImem, List.append_assoc]
          dsimp only [sh1]
          rw [hfEq]
          cases sh.fifos
          rfl
        have hregEq :
            ({ ({ c.regs with X10 := src + 4#32, X12 := BitVec.ofNat 32 (m2 + 1) } : BioRegs) with
              X10 := src + 4#32 + BitVec.ofNat 32 (4 * (m2 + 1)), X12 := 0#32 } : BioRegs) =
            { c.regs with X10 := src + BitVec.ofNat 32 (4 * (m2 + 2)), X12 := 0#32 } := by
          cases c.regs
          simp only [BioRegs.mk.injEq, true_and, and_true]
          wnf_omega
        rw [hshEq, hregEq] at hAll
        simpa [c0Push19LoopPcs, c0ReadWordsImem, w0, fGoal, cRec, sh1,
          List.replicate_succ] using hAll

/-- **Core 0 `c0_push19_n` (`0x07b8..0x07c2`, `4*n + 1` cycles, ZERO Kraken):**
Pushes `n ≥ 1` sequential words from aligned local SRAM `[src, src+4n)` to `fifo3` and returns
to `ra &&& ~~~1#32`, leaving IMEM/SRAM untouched. -/
theorem c0_push19_n_exec (n : Nat) {c : BioCoreState} {sh : BioSharedState}
    {src : BitVec 32} (clks : List (BitVec 30)) (clkRet : BitVec 30)
    (hne : n ≠ 0) (hcl : clks.length = 4 * n)
    (hload : C0ImemLoaded (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x07b8#32)
    (h10 : c.regs.get .x10 = src) (h12 : c.regs.get .x12 = BitVec.ofNat 32 n)
    (hcap : (sh.fifos.get 3).entries.length + n ≤ bioFifoDepth)
    (hal : src.toNat % 4 = 0) (hhi : src.toNat + 4 * n ≤ 0x1000) :
    let ws := c0ReadWordsImem (sh.imems.get 0) src n
    let f' : BioFifo :=
      { entries := (sh.fifos.get 3).entries ++ ws, lastRead := (sh.fifos.get 3).lastRead }
    CoreIoExec 0 c sh (clks ++ [clkRet])
      { c with pc := c.regs.get .x1 &&& ~~~1#32,
               regs := { c.regs with X10 := src + BitVec.ofNat 32 (4 * n), X12 := 0#32 } }
      { sh with fifos := sh.fifos.set 3 f' }
      (ws.map (.fifoPush 3)) (c0Push19LoopPcs n ++ [0x07c2#32]) := by
  have hLoop := c0_push19_loop_exec n clks hne hcl hload hnt hnp hpc h10 h12 hcap hal hhi
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdRet, _⟩ := c0_io_hw_certs
  let ws := c0ReadWordsImem (sh.imems.get 0) src n
  let sh' : BioSharedState := { sh with
    fifos := sh.fifos.set 3
      { entries := (sh.fifos.get 3).entries ++ ws, lastRead := (sh.fifos.get 3).lastRead } }
  have hload' : C0ImemLoaded (sh'.imems.get 0) := hload
  obtain ⟨dRet, hdecRet, _, hopRet, hwfRet, hngRet⟩ := c0BioDecode_at_of_checkHw hload' hdRet
  let cEnd : BioCoreState :=
    { c with pc := 0x07c2#32,
             regs := { c.regs with X10 := src + BitVec.ofNat 32 (4 * n), X12 := 0#32 } }
  have hRet := c0_coreIoExec_jalr_ret_step (cid := 0) (c := cEnd) (sh := sh') clkRet hnt hnp
    (by simpa [cEnd] using hdecRet) hwfRet hngRet hopRet
  dsimp only [cEnd] at hRet
  rw [show ({ c.regs with X10 := src + BitVec.ofNat 32 (4 * n), X12 := 0#32 } : BioRegs).get .x1 =
    c.regs.get .x1 from rfl] at hRet
  simpa [ws] using hLoop.trans hRet

/-- **Core 0 `c0_push19_8` (`0x07b6..0x07c2`, 34 cycles, ZERO Kraken):**
Pushes an 8-word (256-bit) block from aligned local SRAM `[src, src+32)` to `fifo3` (`x19`)
and returns to `ra &&& ~~~1#32`, leaving IMEM/SRAM untouched. -/
theorem c0_push19_8_exec {c : BioCoreState} {sh : BioSharedState}
    {src : BitVec 32} (clk0 : BitVec 30) (clks : List (BitVec 30)) (clkRet : BitVec 30)
    (hcl : clks.length = 32)
    (hload : C0ImemLoaded (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x07b6#32)
    (h10 : c.regs.get .x10 = src)
    (hcap : (sh.fifos.get 3).entries.length + 8 ≤ bioFifoDepth)
    (hal : src.toNat % 4 = 0) (hhi : src.toNat + 32 ≤ 0x1000) :
    let ws := c0ReadWordsImem (sh.imems.get 0) src 8
    let f' : BioFifo :=
      { entries := (sh.fifos.get 3).entries ++ ws, lastRead := (sh.fifos.get 3).lastRead }
    CoreIoExec 0 c sh (clk0 :: clks ++ [clkRet])
      { c with pc := c.regs.get .x1 &&& ~~~1#32,
               regs := { c.regs with X10 := src + 32#32, X12 := 0#32 } }
      { sh with fifos := sh.fifos.set 3 f' }
      (ws.map (.fifoPush 3)) (0x07b6#32 :: c0Push19LoopPcs 8 ++ [0x07c2#32]) := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, hdInit, _⟩ := c0_io_hw_certs
  obtain ⟨d0, hdec0, hsz0, hop0, hwf0, hng0⟩ := c0BioDecode_at_of_checkHw hload hdInit
  have hS0 := c0_coreIoExec_addi_step (cid := 0) (c := c) (sh := sh) clk0 hnt hnp
    (by simpa [hpc] using hdec0) hwf0 hng0 hop0 (by decide) (by decide) (by decide)
  dsimp only at hS0
  rw [hpc, hsz0, BioRegs.get_x0, BitVec.zero_add,
    show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
    show ((0x07b6#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x07b8#32 by decide] at hS0
  let c1 : BioCoreState := { c with pc := 0x07b8#32, regs := c.regs.set .x12 8#32 }
  have hBody := c0_push19_n_exec 8 (c := c1) (sh := sh) clks clkRet (by omega) hcl hload hnt hnp
    rfl (by rw [BioRegs.get_set_of_ne _ (by decide), h10])
    (by rw [BioRegs.get_set_same _ (by decide) (by decide)])
    hcap hal hhi
  have hregEq : ({ (c.regs.set .x12 8#32) with X10 := src + 32#32, X12 := 0#32 } : BioRegs) =
      { c.regs with X10 := src + 32#32, X12 := 0#32 } := by
    cases c.regs
    rfl
  dsimp only [c1] at hBody
  rw [BioRegs.get_set_of_ne _ (by decide), hregEq] at hBody
  simpa using hS0.trans hBody

/-- **Core 0 Architectural Halt Trap (`0x0a3c`, 1 cycle, ZERO Kraken):**
Executes the terminating `.word 0x00000000` at `0x0a3c`, transitioning cleanly to
`trapped := true` with IO `[.halt]` and PC `[0x0a3c#32]`. -/
theorem c0_halt_trap_exec {c : BioCoreState} {sh : BioSharedState} (clk : BitVec 30)
    (hload : C0ImemLoaded (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0a3c#32) :
    CoreIoExec 0 c sh [clk] { c with trapped := true } sh [.halt] [0x0a3c#32] := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, hdTrap⟩ := c0_io_hw_certs
  have hnone := c0BioDecode_none_of_checkHw hload hdTrap
  have h := coreIoExec_halt_trap (cid := 0) (c := c) (sh := sh) clk hnt hnp
    (by simpa [hpc] using hnone)
  have hpc' : [c.pc] = [0x0a3c#32] := by rw [hpc]
  exact hpc' ▸ h

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio
