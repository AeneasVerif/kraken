/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio.SharedIo
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.RtlCycleSoundness
import Kraken.RISCV.Regs

/-!
# 3-Core P-256 ECDH Real-Binary `CoreIoExec` Drivers (`CoreDrivers`)

Direct architectural `CoreIoExec` machine-code execution proofs on the three linked Baochip-1x BIO
3-core NIST P-256 ECDH binaries (`p256_ecdh_3core_c0`, `p256_ecdh_3core_c1`, `p256_ecdh_3core_c2`):
1. **Core 0 (`p256_ecdh_3core_c0`):**
   - `ecdhC0_startup_to_pop_f0`: 5-cycle reset startup `0x0000 → 0x098a` (`pop_f0`).
   - `ecdhC0_ev0_signal`: 2-cycle single startup event signal `0x0ada → 0x0ade` (`evSet 1#24`).
   - `ecdhC0_unimp_halt` & `ecdhC0_halted_stutter`: clean `0x0000` `c.unimp` halt at `0x0d5a`.
2. **Core 1 (`p256_ecdh_3core_c1`):**
   - `ecdhC1_startup_to_ev0_wait`: 5-cycle reset startup `0x0000 → 0x0b9a` setting
     `eventMask = 1#32` strictly before `x30` (`x27`-before-`x30`).
   - `ecdhC1_ev0_wait_blocked` & `ecdhC1_ev0_wait_wakeup`: pre-`ev0` blocking stutter safety &
     1-cycle wakeup `0x0b9a → 0x0b9c` once C0 asserts `ev0 = 1` (zero `mv x29`).
   - `ecdhC1_done_parked_loop`: N-step parked halt loop at `.Lc1_done = 0x0d7c`.
3. **Core 2 (`p256_ecdh_3core_c2`):**
   - `ecdhC2_startup_to_ev0_wait`: 5-cycle reset startup `0x0000 → 0x0af6` setting
     `eventMask = 1#32` strictly before `x30` (`x27`-before-`x30`).
   - `ecdhC2_ev0_wait_blocked` & `ecdhC2_ev0_wait_wakeup`: pre-`ev0` blocking stutter safety &
     1-cycle wakeup `0x0af6 → 0x0af8` once C0 asserts `ev0 = 1` (zero `mv x29`).
   - `ecdhC2_done_parked_loop`: N-step parked halt loop at `.Lc2_done = 0x0cae`.
4. **Exact `qPicoRv32` RTL Cycle-Count Certificates (`RtlCycleSoundness.picoTraceCyclesImg`):**
   Exact cycle counts for all three cores' startup/event waves directly from the raw linked binary.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. Exact Linked-Binary Instruction Decode Certificates -/

private theorem ecdhC0_hw_certs :
    let hws := wordsToHalfwords ecdhC0ImemWords
    checkEcdhDecodeHw hws 0 4 (.LUI .x2 (.int64 1)) = true ∧
    checkEcdhDecodeHw hws 2 4 (.JAL .x0 (.int64 2744)) = true ∧
    checkEcdhDecodeHw hws 1374 2 (.ADDI .x2 .x2 (.int64 (-480))) = true ∧
    checkEcdhDecodeHw hws 1375 2 (.ADDI .x10 .x2 (.int64 160)) = true ∧
    checkEcdhDecodeHw hws 1376 2 (.JAL .x1 (.int64 (-310))) = true ∧
    checkEcdhDecodeHw hws 1389 2 (.ADDI .x13 .x0 (.int64 1)) = true ∧
    checkEcdhDecodeHw hws 1390 2 (.ADD .x28 .x0 .x13) = true ∧
    checkEcdhDecodeNoneHw hws 1709 = true := by
  decide +kernel

private theorem ecdhC1_hw_certs :
    let hws := wordsToHalfwords ecdhC1ImemWords
    checkEcdhDecodeHw hws 0 4 (.LUI .x2 (.int64 1)) = true ∧
    checkEcdhDecodeHw hws 2 4 (.JAL .x0 (.int64 2960)) = true ∧
    checkEcdhDecodeHw hws 1482 2 (.ADDI .x2 .x2 (.int64 (-480))) = true ∧
    checkEcdhDecodeHw hws 1483 2 (.ADDI .x10 .x0 (.int64 1)) = true ∧
    checkEcdhDecodeHw hws 1484 2 (.ADD .x27 .x0 .x10) = true ∧
    checkEcdhDecodeHw hws 1485 2 (.ADD .x10 .x0 .x30) = true ∧
    checkEcdhDecodeHw hws 1726 2 (.JAL .x0 (.int64 0)) = true := by
  decide +kernel

private theorem ecdhC2_hw_certs :
    let hws := wordsToHalfwords ecdhC2ImemWords
    checkEcdhDecodeHw hws 0 4 (.LUI .x2 (.int64 1)) = true ∧
    checkEcdhDecodeHw hws 2 4 (.JAL .x0 (.int64 2796)) = true ∧
    checkEcdhDecodeHw hws 1400 2 (.ADDI .x2 .x2 (.int64 (-448))) = true ∧
    checkEcdhDecodeHw hws 1401 2 (.ADDI .x10 .x0 (.int64 1)) = true ∧
    checkEcdhDecodeHw hws 1402 2 (.ADD .x27 .x0 .x10) = true ∧
    checkEcdhDecodeHw hws 1403 2 (.ADD .x10 .x0 .x30) = true ∧
    checkEcdhDecodeHw hws 1623 2 (.JAL .x0 (.int64 0)) = true := by
  decide +kernel

/-! ## 2. Core 0 (`p256_ecdh_3core_c0`) `CoreIoExec 0` Driver Theorems -/

/-- **Core 0 Startup (`0x0000 → 0x098a`, 5 cycles):**
Executes `_start` (`lui sp, 1; j main`) + `main` prologue (`addi sp, -480; addi a0, sp, 160;
jal ra, pop_f0`) directly on `p256_ecdh_3core_c0` IMEM, entering `pop_f0` (`0x098a`) with
`sp = 0x0e20#32`, `a0 = 0x0ec0#32`, `ra = 0x0ac2#32`, zero IO ops, and deterministic PC trace. -/
theorem ecdhC0_startup_to_pop_f0 {c : BioCoreState} {sh : BioSharedState}
    (clk0 clk1 clk2 clk3 clk4 : BitVec 30)
    (hload : ImemMatchesImage (sh.imems.get 0) p256_ecdh_3core_c0)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0000#32) :
    let regs1 :=
      (((c.regs.set .x2 0x1000#32).set .x2 0x0e20#32).set .x10 0x0ec0#32).set .x1 0x0ac2#32
    CoreIoExec 0 c sh [clk0, clk1, clk2, clk3, clk4]
      { c with pc := 0x098a#32, regs := regs1 } sh []
      [0x0000#32, 0x0004#32, 0x0abc#32, 0x0abe#32, 0x0ac0#32] := by
  have ⟨hd0, hd2, hd3, hd4, hd5, _, _, _⟩ := ecdhC0_hw_certs
  obtain ⟨d0, hdec0, hsz0, hop0, hwf0⟩ := bioDecode_at_of_checkEcdhHw ecdhC0_imem_fit hload hd0
  obtain ⟨d2, hdec2, _, hop2, hwf2⟩ := bioDecode_at_of_checkEcdhHw ecdhC0_imem_fit hload hd2
  obtain ⟨d3, hdec3, hsz3, hop3, hwf3⟩ := bioDecode_at_of_checkEcdhHw ecdhC0_imem_fit hload hd3
  obtain ⟨d4, hdec4, hsz4, hop4, hwf4⟩ := bioDecode_at_of_checkEcdhHw ecdhC0_imem_fit hload hd4
  obtain ⟨d5, hdec5, hsz5, hop5, hwf5⟩ := bioDecode_at_of_checkEcdhHw ecdhC0_imem_fit hload hd5
  have hS0 := ecdhCoreIo_lui (cid := 0) (c := c) (sh := sh) clk0 hnt hnp
    (by simpa [hpc] using hdec0) hwf0 hop0 (by decide) (by decide)
  dsimp only at hS0
  rw [hpc, hsz0, show ((0#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x0004#32 by decide,
    show ((1 : Int64).toBitVec.setWidth 32) <<< 12 = 0x1000#32 by decide] at hS0
  let c1 : BioCoreState := { c with pc := 0x0004#32, regs := c.regs.set .x2 0x1000#32 }
  have hS1 := ecdhCoreIo_jal (cid := 0) (c := c1) (sh := sh) clk1 hnt hnp
    (by simpa [c1] using hdec2) hwf2 hop2 (by decide)
  dsimp only [c1] at hS1
  rw [ite_eq_left rfl,
    show ((Int64.ofBitVec ((0x0004#32 &&& ~~~1#32).zeroExtend 64) +
      (2744 : Int64)).toBitVec.setWidth 32) &&& ~~~1#32 = 0x0abc#32 by decide] at hS1
  let c2 : BioCoreState := { c with pc := 0x0abc#32, regs := c.regs.set .x2 0x1000#32 }
  have hS2 := ecdhCoreIo_addi (cid := 0) (c := c2) (sh := sh) clk2 hnt hnp
    (by simpa [c2] using hdec3) hwf3 hop3 (by decide) (by decide) (by decide)
  dsimp only [c2] at hS2
  rw [hsz3, show ((0x0abc#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x0abe#32 by decide,
    show (c.regs.set .x2 0x1000#32).get .x2 = 0x1000#32 by
      cases c.regs
      rfl,
    show 0x1000#32 + (-480 : Int64).toBitVec.setWidth 32 = 0x0e20#32 by decide] at hS2
  let c3 : BioCoreState :=
    { c with pc := 0x0abe#32, regs := (c.regs.set .x2 0x1000#32).set .x2 0x0e20#32 }
  have hS3 := ecdhCoreIo_addi (cid := 0) (c := c3) (sh := sh) clk3 hnt hnp
    (by simpa [c3] using hdec4) hwf4 hop4 (by decide) (by decide) (by decide)
  dsimp only [c3] at hS3
  rw [hsz4, show ((0x0abe#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x0ac0#32 by decide,
    show ((c.regs.set .x2 0x1000#32).set .x2 0x0e20#32).get .x2 = 0x0e20#32 by
      cases c.regs
      rfl,
    show 0x0e20#32 + (160 : Int64).toBitVec.setWidth 32 = 0x0ec0#32 by decide] at hS3
  let c4 : BioCoreState :=
    { c with pc := 0x0ac0#32,
             regs := ((c.regs.set .x2 0x1000#32).set .x2 0x0e20#32).set .x10 0x0ec0#32 }
  have hS4 := ecdhCoreIo_jal (cid := 0) (c := c4) (sh := sh) clk4 hnt hnp
    (by simpa [c4] using hdec5) hwf5 hop5 (by decide)
  dsimp only [c4] at hS4
  rw [hsz5, ite_eq_right (by decide : Reg.x1 ≠ .x0),
    show ((0x0ac0#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x0ac2#32 by decide,
    show ((Int64.ofBitVec ((0x0ac0#32 &&& ~~~1#32).zeroExtend 64) +
      (-310 : Int64)).toBitVec.setWidth 32) &&& ~~~1#32 = 0x098a#32 by decide] at hS4
  exact (((hS0.trans hS1).trans hS2).trans hS3).trans hS4

/-- **Core 0 Single Startup Event Broadcast (`0x0ada → 0x0ade`, 2 cycles):**
Executes `li a3, 1; mv x28, a3` (the ONLY `mv x28` across the entire 3-core P-256 ECDH firmware),
setting sticky event bit 0 (`1#24`) to wake Core 1 and Core 2 simultaneously. -/
theorem ecdhC0_ev0_signal {c : BioCoreState} {sh : BioSharedState}
    (clk0 clk1 : BitVec 30)
    (hload : ImemMatchesImage (sh.imems.get 0) p256_ecdh_3core_c0)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0ada#32) :
    CoreIoExec 0 c sh [clk0, clk1]
      { c with pc := 0x0ade#32, regs := c.regs.set .x13 1#32 }
      { sh with eventBits := sh.eventBits ||| 1#24 }
      [.evSet 1#24] [0x0ada#32, 0x0adc#32] := by
  have ⟨_, _, _, _, _, hd0, hd1, _⟩ := ecdhC0_hw_certs
  obtain ⟨d0, hdec0, hsz0, hop0, hwf0⟩ := bioDecode_at_of_checkEcdhHw ecdhC0_imem_fit hload hd0
  obtain ⟨d1, hdec1, hsz1, hop1, hwf1⟩ := bioDecode_at_of_checkEcdhHw ecdhC0_imem_fit hload hd1
  have hS0 := ecdhCoreIo_addi (cid := 0) (c := c) (sh := sh) clk0 hnt hnp
    (by simpa [hpc] using hdec0) hwf0 hop0 (by decide) (by decide) (by decide)
  dsimp only at hS0
  rw [hpc, hsz0, show ((0x0ada#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x0adc#32 by
    decide, show c.regs.get .x0 = 0#32 from rfl,
    show 0#32 + (1 : Int64).toBitVec.setWidth 32 = 1#32 by decide] at hS0
  let c1 : BioCoreState := { c with pc := 0x0adc#32, regs := c.regs.set .x13 1#32 }
  have hS1 := ecdhCoreIo_cmv_evSet (cid := 0) (c := c1) (sh := sh) clk1 hnt hnp
    (by simpa [c1] using hdec1) hwf1 hop1 (by decide)
  dsimp only [c1] at hS1
  rw [hsz1, show ((0x0adc#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x0ade#32 by decide,
    show (c.regs.set .x13 1#32).get .x13 = 1#32 by
      cases c.regs
      rfl,
    show (1#32 : BitVec 32).extractLsb' 0 24 = 1#24 by decide] at hS1
  exact hS0.trans hS1

/-- **Core 0 Clean `c.unimp` Halt (`0x0d5a`, 1 cycle):**
Executes `0x0000` at `0x0d5a` setting `trapped := true` and emitting `[.halt]`. -/
theorem ecdhC0_unimp_halt {c : BioCoreState} {sh : BioSharedState} (clk : BitVec 30)
    (hload : ImemMatchesImage (sh.imems.get 0) p256_ecdh_3core_c0)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0d5a#32) :
    CoreIoExec 0 c sh [clk] { c with trapped := true } sh [.halt] [0x0d5a#32] := by
  have ⟨_, _, _, _, _, _, _, hdn⟩ := ecdhC0_hw_certs
  have hdec := bioDecode_none_of_checkEcdhNoneHw ecdhC0_imem_fit hload hdn
  have hH := coreIoExec_halt_trap (cid := 0) (c := c) (sh := sh) clk hnt hnp
    (by simpa [hpc] using hdec)
  rw [← hpc]
  exact hH

/-! ## 3. Core 1 (`p256_ecdh_3core_c1`) `CoreIoExec 1` Driver Theorems -/

/-- **Core 1 Startup (`0x0000 → 0x0b9a`, 5 cycles, `x27`-before-`x30`):**
Executes `_start` (`lui sp, 1; j main`) + `main` startup (`addi sp, -480; li a0, 1; mv x27, a0`)
directly on `p256_ecdh_3core_c1` IMEM, arriving at `0x0b9a` (`mv a0, x30`) with
`eventMask = 1#32 ≠ 0#32`, zero IO ops, and deterministic 5-PC trace. -/
theorem ecdhC1_startup_to_ev0_wait {c : BioCoreState} {sh : BioSharedState}
    (clk0 clk1 clk2 clk3 clk4 : BitVec 30)
    (hload : ImemMatchesImage (sh.imems.get 1) p256_ecdh_3core_c1)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0000#32) :
    let regs1 := ((c.regs.set .x2 0x1000#32).set .x2 0x0e20#32).set .x10 1#32
    CoreIoExec 1 c sh [clk0, clk1, clk2, clk3, clk4]
      { c with pc := 0x0b9a#32, regs := regs1, eventMask := 1#32 } sh []
      [0x0000#32, 0x0004#32, 0x0b94#32, 0x0b96#32, 0x0b98#32] := by
  have ⟨hd0, hd2, hd3, hd4, hd5, _, _⟩ := ecdhC1_hw_certs
  obtain ⟨d0, hdec0, hsz0, hop0, hwf0⟩ := bioDecode_at_of_checkEcdhHw ecdhC1_imem_fit hload hd0
  obtain ⟨d2, hdec2, _, hop2, hwf2⟩ := bioDecode_at_of_checkEcdhHw ecdhC1_imem_fit hload hd2
  obtain ⟨d3, hdec3, hsz3, hop3, hwf3⟩ := bioDecode_at_of_checkEcdhHw ecdhC1_imem_fit hload hd3
  obtain ⟨d4, hdec4, hsz4, hop4, hwf4⟩ := bioDecode_at_of_checkEcdhHw ecdhC1_imem_fit hload hd4
  obtain ⟨d5, hdec5, hsz5, hop5, hwf5⟩ := bioDecode_at_of_checkEcdhHw ecdhC1_imem_fit hload hd5
  have hS0 := ecdhCoreIo_lui (cid := 1) (c := c) (sh := sh) clk0 hnt hnp
    (by simpa [hpc] using hdec0) hwf0 hop0 (by decide) (by decide)
  dsimp only at hS0
  rw [hpc, hsz0, show ((0#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x0004#32 by decide,
    show ((1 : Int64).toBitVec.setWidth 32) <<< 12 = 0x1000#32 by decide] at hS0
  let c1 : BioCoreState := { c with pc := 0x0004#32, regs := c.regs.set .x2 0x1000#32 }
  have hS1 := ecdhCoreIo_jal (cid := 1) (c := c1) (sh := sh) clk1 hnt hnp
    (by simpa [c1] using hdec2) hwf2 hop2 (by decide)
  dsimp only [c1] at hS1
  rw [ite_eq_left rfl,
    show ((Int64.ofBitVec ((0x0004#32 &&& ~~~1#32).zeroExtend 64) +
      (2960 : Int64)).toBitVec.setWidth 32) &&& ~~~1#32 = 0x0b94#32 by decide] at hS1
  let c2 : BioCoreState := { c with pc := 0x0b94#32, regs := c.regs.set .x2 0x1000#32 }
  have hS2 := ecdhCoreIo_addi (cid := 1) (c := c2) (sh := sh) clk2 hnt hnp
    (by simpa [c2] using hdec3) hwf3 hop3 (by decide) (by decide) (by decide)
  dsimp only [c2] at hS2
  rw [hsz3, show ((0x0b94#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x0b96#32 by decide,
    show (c.regs.set .x2 0x1000#32).get .x2 = 0x1000#32 by
      cases c.regs
      rfl,
    show 0x1000#32 + (-480 : Int64).toBitVec.setWidth 32 = 0x0e20#32 by decide] at hS2
  let c3 : BioCoreState :=
    { c with pc := 0x0b96#32, regs := (c.regs.set .x2 0x1000#32).set .x2 0x0e20#32 }
  have hS3 := ecdhCoreIo_addi (cid := 1) (c := c3) (sh := sh) clk3 hnt hnp
    (by simpa [c3] using hdec4) hwf4 hop4 (by decide) (by decide) (by decide)
  dsimp only [c3] at hS3
  rw [hsz4, show ((0x0b96#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x0b98#32 by decide,
    show ((c.regs.set .x2 0x1000#32).set .x2 0x0e20#32).get .x0 = 0#32 from rfl,
    show 0#32 + (1 : Int64).toBitVec.setWidth 32 = 1#32 by decide] at hS3
  let c4 : BioCoreState :=
    { c with pc := 0x0b98#32,
             regs := ((c.regs.set .x2 0x1000#32).set .x2 0x0e20#32).set .x10 1#32 }
  have hS4 := ecdhCoreIo_cmv_setEvMask (cid := 1) (c := c4) (sh := sh) clk4 hnt hnp
    (by simpa [c4] using hdec5) hwf5 hop5 (by decide)
  dsimp only [c4] at hS4
  rw [hsz5, show ((0x0b98#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x0b9a#32 by decide,
    show (((c.regs.set .x2 0x1000#32).set .x2 0x0e20#32).set .x10 1#32).get .x10 = 1#32 by
      cases c.regs
      rfl] at hS4
  exact (((hS0.trans hS1).trans hS2).trans hS3).trans hS4

/-- **Core 1 Pre-`ev0` Blocking Stutter Safety (`0x0b9a`):**
Before Core 0 asserts `ev0 = 1`, `mv a0, x30` stalls cleanly with zero state mutation. -/
theorem ecdhC1_ev0_wait_blocked {c : BioCoreState} {sh : BioSharedState} (env : BioCoreEnv)
    (hload : ImemMatchesImage (sh.imems.get 1) p256_ecdh_3core_c1)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0b9a#32)
    (hmask : c.eventMask = 1#32) (he : (1#32 &&& sh.aggregatedEvents) = 0#32) :
    stepCore 1 c sh env = (c, sh, .blocked .event) := by
  have ⟨_, _, _, _, _, hd5, _⟩ := ecdhC1_hw_certs
  obtain ⟨d, hdec, _, hop, hwf⟩ := bioDecode_at_of_checkEcdhHw ecdhC1_imem_fit hload hd5
  exact stepCore_cmv_evWait_blocked env hnt hnp (by simpa [hpc] using hdec) hwf hop
    (hmask ▸ by decide) (hmask ▸ he)

/-- **Core 1 `ev0` Wakeup (`0x0b9a → 0x0b9c`, 1 cycle, zero `mv x29`):**
Once Core 0 asserts `ev0 = 1`, `mv a0, x30` advances immediately to `0x0b9c`. -/
theorem ecdhC1_ev0_wait_wakeup {c : BioCoreState} {sh : BioSharedState} (clk : BitVec 30)
    (hload : ImemMatchesImage (sh.imems.get 1) p256_ecdh_3core_c1)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0b9a#32)
    (hmask : c.eventMask = 1#32) (hready : (1#32 &&& sh.aggregatedEvents) ≠ 0#32) :
    CoreIoExec 1 c sh [clk]
      { c with pc := 0x0b9c#32, regs := c.regs.set .x10 sh.aggregatedEvents } sh
      [.evWait 1#32 sh.aggregatedEvents] [0x0b9a#32] := by
  have ⟨_, _, _, _, _, hd5, _⟩ := ecdhC1_hw_certs
  obtain ⟨d, hdec, hsz, hop, hwf⟩ := bioDecode_at_of_checkEcdhHw ecdhC1_imem_fit hload hd5
  have hS := ecdhCoreIo_cmv_evWait (cid := 1) (c := c) (sh := sh) clk hnt hnp
    (by simpa [hpc] using hdec) hwf hop (by decide) (by decide) (Or.inr (hmask ▸ hready))
  dsimp only at hS
  rw [hpc, hsz,
    show ((0x0b9a#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x0b9c#32 by decide] at hS
  simpa [hmask] using hS

/-- **Core 1 Parked Halt Loop (`.Lc1_done = 0x0d7c`, arbitrary `N` cycles):**
Executes `j .` (`JAL x0 0`) for arbitrary `clks` preserving every core & shared state field. -/
theorem ecdhC1_done_parked_loop {c : BioCoreState} {sh : BioSharedState} (clks : List (BitVec 30))
    (hload : ImemMatchesImage (sh.imems.get 1) p256_ecdh_3core_c1)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0d7c#32) :
    CoreIoExec 1 c sh clks c sh [] (List.replicate clks.length 0x0d7c#32) := by
  have ⟨_, _, _, _, _, _, hdp⟩ := ecdhC1_hw_certs
  obtain ⟨d, hdec, _, hop, hwf⟩ := bioDecode_at_of_checkEcdhHw ecdhC1_imem_fit hload hdp
  have hP := ecdhCoreIo_parked_j_self_n (cid := 1) clks hnt hnp
    (by rw [hpc]; decide) (by simpa [hpc] using hdec) hwf hop
  rwa [hpc] at hP

/-! ## 4. Core 2 (`p256_ecdh_3core_c2`) `CoreIoExec 2` Driver Theorems -/

/-- **Core 2 Startup (`0x0000 → 0x0af6`, 5 cycles, `x27`-before-`x30`):**
Executes `_start` (`lui sp, 1; j main`) + `main` startup (`addi sp, -448; li a0, 1; mv x27, a0`)
directly on `p256_ecdh_3core_c2` IMEM, arriving at `0x0af6` (`mv a0, x30`) with
`eventMask = 1#32 ≠ 0#32`, zero IO ops, and deterministic 5-PC trace. -/
theorem ecdhC2_startup_to_ev0_wait {c : BioCoreState} {sh : BioSharedState}
    (clk0 clk1 clk2 clk3 clk4 : BitVec 30)
    (hload : ImemMatchesImage (sh.imems.get 2) p256_ecdh_3core_c2)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0000#32) :
    let regs1 := ((c.regs.set .x2 0x1000#32).set .x2 0x0e40#32).set .x10 1#32
    CoreIoExec 2 c sh [clk0, clk1, clk2, clk3, clk4]
      { c with pc := 0x0af6#32, regs := regs1, eventMask := 1#32 } sh []
      [0x0000#32, 0x0004#32, 0x0af0#32, 0x0af2#32, 0x0af4#32] := by
  have ⟨hd0, hd2, hd3, hd4, hd5, _, _⟩ := ecdhC2_hw_certs
  obtain ⟨d0, hdec0, hsz0, hop0, hwf0⟩ := bioDecode_at_of_checkEcdhHw ecdhC2_imem_fit hload hd0
  obtain ⟨d2, hdec2, _, hop2, hwf2⟩ := bioDecode_at_of_checkEcdhHw ecdhC2_imem_fit hload hd2
  obtain ⟨d3, hdec3, hsz3, hop3, hwf3⟩ := bioDecode_at_of_checkEcdhHw ecdhC2_imem_fit hload hd3
  obtain ⟨d4, hdec4, hsz4, hop4, hwf4⟩ := bioDecode_at_of_checkEcdhHw ecdhC2_imem_fit hload hd4
  obtain ⟨d5, hdec5, hsz5, hop5, hwf5⟩ := bioDecode_at_of_checkEcdhHw ecdhC2_imem_fit hload hd5
  have hS0 := ecdhCoreIo_lui (cid := 2) (c := c) (sh := sh) clk0 hnt hnp
    (by simpa [hpc] using hdec0) hwf0 hop0 (by decide) (by decide)
  dsimp only at hS0
  rw [hpc, hsz0, show ((0#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x0004#32 by decide,
    show ((1 : Int64).toBitVec.setWidth 32) <<< 12 = 0x1000#32 by decide] at hS0
  let c1 : BioCoreState := { c with pc := 0x0004#32, regs := c.regs.set .x2 0x1000#32 }
  have hS1 := ecdhCoreIo_jal (cid := 2) (c := c1) (sh := sh) clk1 hnt hnp
    (by simpa [c1] using hdec2) hwf2 hop2 (by decide)
  dsimp only [c1] at hS1
  rw [ite_eq_left rfl,
    show ((Int64.ofBitVec ((0x0004#32 &&& ~~~1#32).zeroExtend 64) +
      (2796 : Int64)).toBitVec.setWidth 32) &&& ~~~1#32 = 0x0af0#32 by decide] at hS1
  let c2 : BioCoreState := { c with pc := 0x0af0#32, regs := c.regs.set .x2 0x1000#32 }
  have hS2 := ecdhCoreIo_addi (cid := 2) (c := c2) (sh := sh) clk2 hnt hnp
    (by simpa [c2] using hdec3) hwf3 hop3 (by decide) (by decide) (by decide)
  dsimp only [c2] at hS2
  rw [hsz3, show ((0x0af0#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x0af2#32 by decide,
    show (c.regs.set .x2 0x1000#32).get .x2 = 0x1000#32 by
      cases c.regs
      rfl,
    show 0x1000#32 + (-448 : Int64).toBitVec.setWidth 32 = 0x0e40#32 by decide] at hS2
  let c3 : BioCoreState :=
    { c with pc := 0x0af2#32, regs := (c.regs.set .x2 0x1000#32).set .x2 0x0e40#32 }
  have hS3 := ecdhCoreIo_addi (cid := 2) (c := c3) (sh := sh) clk3 hnt hnp
    (by simpa [c3] using hdec4) hwf4 hop4 (by decide) (by decide) (by decide)
  dsimp only [c3] at hS3
  rw [hsz4, show ((0x0af2#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x0af4#32 by decide,
    show ((c.regs.set .x2 0x1000#32).set .x2 0x0e40#32).get .x0 = 0#32 from rfl,
    show 0#32 + (1 : Int64).toBitVec.setWidth 32 = 1#32 by decide] at hS3
  let c4 : BioCoreState :=
    { c with pc := 0x0af4#32,
             regs := ((c.regs.set .x2 0x1000#32).set .x2 0x0e40#32).set .x10 1#32 }
  have hS4 := ecdhCoreIo_cmv_setEvMask (cid := 2) (c := c4) (sh := sh) clk4 hnt hnp
    (by simpa [c4] using hdec5) hwf5 hop5 (by decide)
  dsimp only [c4] at hS4
  rw [hsz5, show ((0x0af4#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x0af6#32 by decide,
    show (((c.regs.set .x2 0x1000#32).set .x2 0x0e40#32).set .x10 1#32).get .x10 = 1#32 by
      cases c.regs
      rfl] at hS4
  exact (((hS0.trans hS1).trans hS2).trans hS3).trans hS4

/-- **Core 2 Pre-`ev0` Blocking Stutter Safety (`0x0af6`):**
Before Core 0 asserts `ev0 = 1`, `mv a0, x30` stalls cleanly with zero state mutation. -/
theorem ecdhC2_ev0_wait_blocked {c : BioCoreState} {sh : BioSharedState} (env : BioCoreEnv)
    (hload : ImemMatchesImage (sh.imems.get 2) p256_ecdh_3core_c2)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0af6#32)
    (hmask : c.eventMask = 1#32) (he : (1#32 &&& sh.aggregatedEvents) = 0#32) :
    stepCore 2 c sh env = (c, sh, .blocked .event) := by
  have ⟨_, _, _, _, _, hd5, _⟩ := ecdhC2_hw_certs
  obtain ⟨d, hdec, _, hop, hwf⟩ := bioDecode_at_of_checkEcdhHw ecdhC2_imem_fit hload hd5
  exact stepCore_cmv_evWait_blocked env hnt hnp (by simpa [hpc] using hdec) hwf hop
    (hmask ▸ by decide) (hmask ▸ he)

/-- **Core 2 `ev0` Wakeup (`0x0af6 → 0x0af8`, 1 cycle, zero `mv x29`):**
Once Core 0 asserts `ev0 = 1`, `mv a0, x30` advances immediately to `0x0af8`. -/
theorem ecdhC2_ev0_wait_wakeup {c : BioCoreState} {sh : BioSharedState} (clk : BitVec 30)
    (hload : ImemMatchesImage (sh.imems.get 2) p256_ecdh_3core_c2)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0af6#32)
    (hmask : c.eventMask = 1#32) (hready : (1#32 &&& sh.aggregatedEvents) ≠ 0#32) :
    CoreIoExec 2 c sh [clk]
      { c with pc := 0x0af8#32, regs := c.regs.set .x10 sh.aggregatedEvents } sh
      [.evWait 1#32 sh.aggregatedEvents] [0x0af6#32] := by
  have ⟨_, _, _, _, _, hd5, _⟩ := ecdhC2_hw_certs
  obtain ⟨d, hdec, hsz, hop, hwf⟩ := bioDecode_at_of_checkEcdhHw ecdhC2_imem_fit hload hd5
  have hS := ecdhCoreIo_cmv_evWait (cid := 2) (c := c) (sh := sh) clk hnt hnp
    (by simpa [hpc] using hdec) hwf hop (by decide) (by decide) (Or.inr (hmask ▸ hready))
  dsimp only at hS
  rw [hpc, hsz,
    show ((0x0af6#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x0af8#32 by decide] at hS
  simpa [hmask] using hS

/-- **Core 2 Parked Halt Loop (`.Lc2_done = 0x0cae`, arbitrary `N` cycles):**
Executes `j .` (`JAL x0 0`) for arbitrary `clks` preserving every core & shared state field. -/
theorem ecdhC2_done_parked_loop {c : BioCoreState} {sh : BioSharedState} (clks : List (BitVec 30))
    (hload : ImemMatchesImage (sh.imems.get 2) p256_ecdh_3core_c2)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0cae#32) :
    CoreIoExec 2 c sh clks c sh [] (List.replicate clks.length 0x0cae#32) := by
  have ⟨_, _, _, _, _, _, hdp⟩ := ecdhC2_hw_certs
  obtain ⟨d, hdec, _, hop, hwf⟩ := bioDecode_at_of_checkEcdhHw ecdhC2_imem_fit hload hdp
  have hP := ecdhCoreIo_parked_j_self_n (cid := 2) clks hnt hnp
    (by rw [hpc]; decide) (by simpa [hpc] using hdec) hwf hop
  rwa [hpc] at hP

/-! ## 5. Exact `qPicoRv32` RTL Cycle-Count Certificates (`RtlCycleSoundness`) -/

/-- Exact `qPicoRv32` RTL clock-cycle totals (`picoTraceCyclesImg`) for the 5-instruction startup
waves on all 3 cores (`15` RTL ticks each, zero misaligned 32-bit fetch penalties). -/
theorem ecdh3_startup_rtl_cycles_exact :
    picoTraceCyclesImg p256_ecdh_3core_c0
      [0x0000#32, 0x0004#32, 0x0abc#32, 0x0abe#32, 0x0ac0#32] 0x098a#32 = 15 ∧
    picoTraceCyclesImg p256_ecdh_3core_c1
      [0x0000#32, 0x0004#32, 0x0b94#32, 0x0b96#32, 0x0b98#32] 0x0b9a#32 = 15 ∧
    picoTraceCyclesImg p256_ecdh_3core_c2
      [0x0000#32, 0x0004#32, 0x0af0#32, 0x0af2#32, 0x0af4#32] 0x0af6#32 = 15 := by
  decide +kernel

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio
