/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio.Core1Driver
import Kraken.RISCV.Regs

/-!
# Core 2 (`p256_3core_c2`) Verified Firmware Driver (`P256.Ecdsa3Bio.Core2Driver`)

Machine-code verification of Baochip-1x BIO 3-Core NIST P-256 ECDSA Sign Core 2 (`p256_3core_c2`,
`2466 B` `.text`, `1220 B` `.rodata`, `3688 B` image, `400 B` peak stack, `4088 ≤ 4096 B` SRAM):
1. Strict `BLEP-001` errata freedom & 4 KiB SRAM fit (`c2_blep001_cert`).
2. Exact `.rodata` certificates (`bc_dbl`, `bc_mmadd`, `const_e0_sg_p_zz = constE0SgPZz`,
   `const_e0_sg_n = constE0SgN`, `const_R2_n = n256R2`, `const_N = n256`).
3. Direct `CoreIoExec 2` execution from reset (`_start 0x0000 → main 0x085c → 0x0866`),
   `ev0`/`ev4` event signals (`0x0882`, `0x0948`, `0x099c`), all 3 inline event waits + blocking
   stutters (`ev1=2` at `0x0820`, `ev4=16` at `0x0906`, `ev2=4` at `0x0958`), 55-cycle CT
   `comb3c_extract` (`0x0700`), and N-step parked halt loop (`.Lc2_done 0x09a0`).
4. Phase 1/2/4 mathematical certificates (`combSlice_inner_exception_free` for `(176, 10)` and
   `safegcd_600_ecdsa_s_multicore` instantiated directly with Core 2's verified `.rodata` tables).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency (divstep2Iter)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. Static `BLEP-001` Errata Freedom & Exact `.rodata` Certificates -/

/-- Exact `BLEP-001` errata freedom, alignment & 4 KiB SRAM fit for `p256_3core_c2`. -/
theorem c2_blep001_cert :
    checkBioHalfwords p256_3core_c2.execHalfwords = true ∧
    checkBlep001RawHalfwords p256_3core_c2.execHalfwords = true ∧
    p256_3core_c2.textRegions.all checkP256TextRegion = true ∧
    p256_3core_c2.imageBytes + p256_3core_c2.peakStackBytes ≤ 4096 ∧
    p256_3core_c2.rodataBase % 4 = 0 ∧
    p256_3core_c2.imageBytes % 4 = 0 := by
  have h := checkP256CryptoImage_sound p256_3core_c2 p256_3core_c2_cert
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- Core 2 `.rodata` constants: `const_e0_sg_p_zz` (`0x09e8`), `const_e0_sg_n` (`0x0a08`),
`const_R2_n` (`0x0a28`), `const_N` (`0x0a48`). -/
noncomputable def c2ConstE0SgPZzWords : List (BitVec 32) := (c2ImemWords.drop 634).take 8
noncomputable def c2ConstE0SgNWords : List (BitVec 32) := (c2ImemWords.drop 642).take 8
noncomputable def c2ConstR2NWords : List (BitVec 32) := (c2ImemWords.drop 650).take 8
noncomputable def c2ConstNWords : List (BitVec 32) := (c2ImemWords.drop 658).take 8

/-- Every Core 2 `.rodata` SafeGCD & mod-`n256` constant matches `P256Math` bit-for-bit. -/
theorem c2_rodata_constants_exact :
    ecdsa3WordsVal c2ConstE0SgPZzWords = constE0SgPZz ∧
    ecdsa3WordsVal c2ConstE0SgNWords = constE0SgN ∧
    ecdsa3WordsVal c2ConstR2NWords = n256R2 ∧
    ecdsa3WordsVal c2ConstNWords = n256 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Core 2 `.rodata` `bc_dbl` (`0x09a4`) and `bc_mmadd` (`0x09ca`) exact table match. -/
theorem c2_rodata_bc_exact :
    SubImageAt c2Bytes sharedBcRodata 0#32 0x09a4#32 ∧
    (wordsToHalfwords sharedBcRodataWords).take 19 = bcDblHalfwords ∧
    ((wordsToHalfwords sharedBcRodataWords).drop 19).take 14 = bcMmaddHalfwords :=
  ⟨sharedBcRodata_c2, sharedBcRodata_exact.1, sharedBcRodata_exact.2⟩

/-! ## 2. Exact Decoded Instruction Certificate on `c2ImemWords` -/

private theorem c2_hw_certs_start :
    let hws := wordsToHalfwords c2ImemWords
    checkBioDecodeHw hws 0 4 (.LUI .x2 (.int64 1)) = true ∧
    checkBioDecodeHw hws 2 4 (.JAL .x0 (.int64 2136)) = true ∧
    checkBioDecodeHw hws 1070 2 (.ADDI .x2 .x2 (.int64 (-352))) = true ∧
    checkBioDecodeHw hws 1071 2 (.LUI .x10 (.int64 1)) = true ∧
    checkBioDecodeHw hws 1072 4 (.ADDI .x10 .x10 (.int64 (-1464))) = true ∧
    checkBioDecodeHw hws 1074 2 (.ADDI .x12 .x0 (.int64 8)) = true ∧
    checkBioDecodeHw hws 1089 2 (.ADDI .x13 .x0 (.int64 1)) = true ∧
    checkBioDecodeHw hws 1090 2 (.ADD .x28 .x0 .x13) = true := by
  decide +kernel

private theorem c2_hw_certs_events :
    let hws := wordsToHalfwords c2ImemWords
    checkBioDecodeHw hws 1040 2 (.ADDI .x10 .x0 (.int64 2)) = true ∧
    checkBioDecodeHw hws 1041 2 (.ADD .x27 .x0 .x10) = true ∧
    checkBioDecodeHw hws 1042 2 (.ADD .x11 .x0 .x30) = true ∧
    checkBioDecodeHw hws 1043 2 (.ADD .x29 .x0 .x10) = true ∧
    checkBioDecodeHw hws 1155 2 (.ADDI .x10 .x0 (.int64 16)) = true ∧
    checkBioDecodeHw hws 1156 2 (.ADD .x27 .x0 .x10) = true ∧
    checkBioDecodeHw hws 1157 2 (.ADD .x11 .x0 .x30) = true ∧
    checkBioDecodeHw hws 1158 2 (.ADD .x29 .x0 .x10) = true ∧
    checkBioDecodeHw hws 1188 2 (.ADDI .x13 .x0 (.int64 16)) = true ∧
    checkBioDecodeHw hws 1189 2 (.ADD .x28 .x0 .x13) = true ∧
    checkBioDecodeHw hws 1196 2 (.ADDI .x10 .x0 (.int64 4)) = true ∧
    checkBioDecodeHw hws 1197 2 (.ADD .x27 .x0 .x10) = true ∧
    checkBioDecodeHw hws 1198 2 (.ADD .x11 .x0 .x30) = true ∧
    checkBioDecodeHw hws 1199 2 (.ADD .x29 .x0 .x10) = true ∧
    checkBioDecodeHw hws 1230 2 (.ADDI .x13 .x0 (.int64 16)) = true ∧
    checkBioDecodeHw hws 1231 2 (.ADD .x28 .x0 .x13) = true ∧
    checkBioDecodeHw hws 1232 2 (.JAL .x0 (.int64 0)) = true := by
  decide +kernel

private theorem c2_imem_fit : (imemWordsOfImage p256_3core_c2).length ≤ 1024 := by
  change c2ImemWords.length ≤ 1024
  rw [c2ImemWords_length]
  decide

/-! ## 3. Core 2 Real Binary `CoreIoExec 2` Theorems (`_start`, Events, `comb3c`, `.Lc2_done`) -/

/-- **Core 2 Startup (`0x0000 → 0x0866`, 6 cycles, ZERO Kraken):**
Executes `_start` (`lui sp, 1; j main`) + `main` setup (`addi sp, sp, -352; LA_RO a0, const_N;
li a2, 8`) directly on `p256_3core_c2` IMEM, reaching `0x0866` (`const_N → FIFO3` loop) with
`sp = 0x0ea0#32`, `a0 = 0x0a48#32` (`const_N`), `a2 = 8#32`, zero IO ops, and deterministic PCs. -/
theorem c2_startup_to_constN_push {c : BioCoreState} {sh : BioSharedState}
    (clk0 clk1 clk2 clk3 clk4 clk5 : BitVec 30)
    (hload : C2ImemLoaded sh.imems)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0000#32) :
    let regs1 :=
      ((((c.regs.set .x2 0x1000#32).set .x2 0x0ea0#32).set .x10 0x1000#32).set
        .x10 0x0a48#32).set .x12 8#32
    CoreIoExec 2 c sh [clk0, clk1, clk2, clk3, clk4, clk5]
      { c with pc := 0x0866#32, regs := regs1 } sh []
      [0x0000#32, 0x0004#32, 0x085c#32, 0x085e#32, 0x0860#32, 0x0864#32] := by
  have ⟨hd0, hd2, hd3, hd4, hd5, hd6, _, _⟩ := c2_hw_certs_start
  obtain ⟨d0, hdec0, hsz0, hop0, hwf0⟩ := bioDecode_at_of_checkHw c2_imem_fit hload hd0
  obtain ⟨d2, hdec2, _, hop2, hwf2⟩ := bioDecode_at_of_checkHw c2_imem_fit hload hd2
  obtain ⟨d3, hdec3, hsz3, hop3, hwf3⟩ := bioDecode_at_of_checkHw c2_imem_fit hload hd3
  obtain ⟨d4, hdec4, hsz4, hop4, hwf4⟩ := bioDecode_at_of_checkHw c2_imem_fit hload hd4
  obtain ⟨d5, hdec5, hsz5, hop5, hwf5⟩ := bioDecode_at_of_checkHw c2_imem_fit hload hd5
  obtain ⟨d6, hdec6, hsz6, hop6, hwf6⟩ := bioDecode_at_of_checkHw c2_imem_fit hload hd6
  have hS0 := coreIoExec_lui_step (cid := 2) (c := c) (sh := sh) clk0 hnt hnp
    (by simpa [hpc] using hdec0) hwf0 hop0 (by decide) (by decide)
  dsimp only at hS0
  rw [hpc, hsz0, show ((0#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x0004#32 by decide,
    show ((1 : Int64).toBitVec.setWidth 32) <<< 12 = 0x1000#32 by decide] at hS0
  let c1 : BioCoreState := { c with pc := 0x0004#32, regs := c.regs.set .x2 0x1000#32 }
  have hS1 := coreIoExec_jal_step (cid := 2) (c := c1) (sh := sh) clk1 hnt hnp
    (by simpa [c1] using hdec2) hwf2 hop2 (by decide)
  dsimp only [c1] at hS1
  rw [ite_eq_left rfl,
    show ((Int64.ofBitVec ((0x0004#32 &&& ~~~1#32).zeroExtend 64) +
      (2136 : Int64)).toBitVec.setWidth 32) &&& ~~~1#32 = 0x085c#32 by decide] at hS1
  let c2 : BioCoreState := { c with pc := 0x085c#32, regs := c.regs.set .x2 0x1000#32 }
  have hS2 := coreIoExec_addi_step (cid := 2) (c := c2) (sh := sh) clk2 hnt hnp
    (by simpa [c2] using hdec3) hwf3 hop3 (by decide) (by decide) (by decide)
  dsimp only [c2] at hS2
  rw [hsz3, show ((0x085c#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x085e#32 by decide,
    show (c.regs.set .x2 0x1000#32).get .x2 = 0x1000#32 by
      cases c.regs
      rfl,
    show 0x1000#32 + (-352 : Int64).toBitVec.setWidth 32 = 0x0ea0#32 by decide] at hS2
  let c3 : BioCoreState :=
    { c with pc := 0x085e#32, regs := (c.regs.set .x2 0x1000#32).set .x2 0x0ea0#32 }
  have hS3 := coreIoExec_lui_step (cid := 2) (c := c3) (sh := sh) clk3 hnt hnp
    (by simpa [c3] using hdec4) hwf4 hop4 (by decide) (by decide)
  dsimp only [c3] at hS3
  rw [hsz4, show ((0x085e#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x0860#32 by decide,
    show ((1 : Int64).toBitVec.setWidth 32) <<< 12 = 0x1000#32 by decide] at hS3
  let r4 := ((c.regs.set .x2 0x1000#32).set .x2 0x0ea0#32).set .x10 0x1000#32
  let c4 : BioCoreState := { c with pc := 0x0860#32, regs := r4 }
  have hS4 := coreIoExec_addi_step (cid := 2) (c := c4) (sh := sh) clk4 hnt hnp
    (by simpa [c4] using hdec5) hwf5 hop5 (by decide) (by decide) (by decide)
  dsimp only [c4] at hS4
  rw [hsz5, show ((0x0860#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x0864#32 by decide,
    show r4.get .x10 = 0x1000#32 by
      dsimp only [r4]
      cases c.regs
      rfl,
    show 0x1000#32 + (-1464 : Int64).toBitVec.setWidth 32 = 0x0a48#32 by decide] at hS4
  let c5 : BioCoreState := { c with pc := 0x0864#32, regs := r4.set .x10 0x0a48#32 }
  have hS5 := coreIoExec_addi_step (cid := 2) (c := c5) (sh := sh) clk5 hnt hnp
    (by simpa [c5] using hdec6) hwf6 hop6 (by decide) (by decide) (by decide)
  dsimp only [c5] at hS5
  rw [hsz6, show ((0x0864#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x0866#32 by decide,
    show (r4.set .x10 0x0a48#32).get .x0 = 0#32 from rfl,
    show 0#32 + (8 : Int64).toBitVec.setWidth 32 = 8#32 by decide] at hS5
  exact ((((hS0.trans hS1).trans hS2).trans hS3).trans hS4).trans hS5

/-- Generic 2-step `CoreIoExec 2` for Core 2's `li a3, mask; mv x28, a3` event signal sites
(`0x0882` `ev0=1`, `0x0948` `ev4=16`, `0x099c` `ev4=16`). -/
private theorem c2_signal_ev_2step {c : BioCoreState} {sh : BioSharedState}
    {k : Nat} {mask : Int64} (clk0 clk1 : BitVec 30)
    (hload : C2ImemLoaded sh.imems)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 (2 * k))
    (hk0 : checkBioDecodeHw (wordsToHalfwords c2ImemWords) k 2
      (.ADDI .x13 .x0 (.int64 mask)) = true)
    (hk1 : checkBioDecodeHw (wordsToHalfwords c2ImemWords) (k + 1) 2 (.ADD .x28 .x0 .x13) = true)
    (he0 : ((BitVec.ofNat 32 (2 * k) &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 =
      BitVec.ofNat 32 (2 * (k + 1)))
    (he1 : ((BitVec.ofNat 32 (2 * (k + 1)) &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 =
      BitVec.ofNat 32 (2 * (k + 2))) :
    let m := mask.toBitVec.setWidth 32
    let m24 := m.extractLsb' 0 24
    CoreIoExec 2 c sh [clk0, clk1]
      { c with pc := BitVec.ofNat 32 (2 * (k + 2)), regs := c.regs.set .x13 m }
      { sh with eventBits := sh.eventBits ||| m24 }
      [.evSet m24]
      [BitVec.ofNat 32 (2 * k), BitVec.ofNat 32 (2 * (k + 1))] := by
  obtain ⟨d0, hdec0, hsz0, hop0, hwf0⟩ := bioDecode_at_of_checkHw c2_imem_fit hload hk0
  obtain ⟨d1, hdec1, hsz1, hop1, hwf1⟩ := bioDecode_at_of_checkHw c2_imem_fit hload hk1
  have hS0 := coreIoExec_addi_step (cid := 2) (c := c) (sh := sh) clk0 hnt hnp
    (by simpa [hpc] using hdec0) hwf0 hop0 (by decide) (by decide) (by decide)
  dsimp only at hS0
  rw [hpc, hsz0, he0, show c.regs.get .x0 = 0#32 from rfl, BitVec.zero_add] at hS0
  let c1 : BioCoreState :=
    { c with pc := BitVec.ofNat 32 (2 * (k + 1)),
             regs := c.regs.set .x13 (mask.toBitVec.setWidth 32) }
  have hS1 := coreIoExec_cmv_evSet (cid := 2) (c := c1) (sh := sh) clk1 hnt hnp
    (by simpa [c1] using hdec1) hwf1 hop1 (by decide)
  dsimp only [c1, readCoreScratchReg] at hS1
  rw [hsz1, he1, show (c.regs.set .x13 (mask.toBitVec.setWidth 32)).get .x13 =
    mask.toBitVec.setWidth 32 by
      cases c.regs
      rfl] at hS1
  simpa using hS0.trans hS1

/-- Core 2 Phase 0 signal `ev0 = 1#24` (`0x0882..0x0886`, wakes Core 0). -/
theorem c2_signal_ev0_exec {c : BioCoreState} {sh : BioSharedState}
    (clk0 clk1 : BitVec 30) (hload : C2ImemLoaded sh.imems)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0882#32) :
    CoreIoExec 2 c sh [clk0, clk1]
      { c with pc := 0x0886#32, regs := c.regs.set .x13 1#32 }
      { sh with eventBits := sh.eventBits ||| 1#24 }
      [.evSet 1#24] [0x0882#32, 0x0884#32] := by
  have ⟨_, _, _, _, _, _, h0, h1⟩ := c2_hw_certs_start
  exact c2_signal_ev_2step (k := 1089) (mask := 1) clk0 clk1 hload hnt hnp hpc h0 h1
    (by decide) (by decide)

/-- Core 2 Phase 3 signal `ev4 = 16#24` (`0x0948..0x094c`, wakes Core 0 after pushing `e0_zz`). -/
theorem c2_signal_ev4_p3_exec {c : BioCoreState} {sh : BioSharedState}
    (clk0 clk1 : BitVec 30) (hload : C2ImemLoaded sh.imems)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0948#32) :
    CoreIoExec 2 c sh [clk0, clk1]
      { c with pc := 0x094c#32, regs := c.regs.set .x13 16#32 }
      { sh with eventBits := sh.eventBits ||| 16#24 }
      [.evSet 16#24] [0x0948#32, 0x094a#32] := by
  have ⟨_, _, _, _, _, _, _, _, h0, h1, _, _, _, _, _, _, _⟩ := c2_hw_certs_events
  exact c2_signal_ev_2step (k := 1188) (mask := 16) clk0 clk1 hload hnt hnp hpc h0 h1
    (by decide) (by decide)

/-- Core 2 Final Done signal `ev4 = 16#24` (`0x099c..0x09a0`, signals Host `(r, s)` ready & enters
`.Lc2_done = 0x09a0`). -/
theorem c2_signal_ev4_done_exec {c : BioCoreState} {sh : BioSharedState}
    (clk0 clk1 : BitVec 30) (hload : C2ImemLoaded sh.imems)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x099c#32) :
    CoreIoExec 2 c sh [clk0, clk1]
      { c with pc := 0x09a0#32, regs := c.regs.set .x13 16#32 }
      { sh with eventBits := sh.eventBits ||| 16#24 }
      [.evSet 16#24] [0x099c#32, 0x099e#32] := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h0, h1, _⟩ := c2_hw_certs_events
  exact c2_signal_ev_2step (k := 1230) (mask := 16) clk0 clk1 hload hnt hnp hpc h0 h1
    (by decide) (by decide)

/-- Generic 4-step `CoreIoExec 2` for Core 2's inline `li a0, mask; mv x27, a0; mv a1, x30;
mv x29, a0` event waits (`ev1=2` at `0x0820`, `ev4=16` at `0x0906`, `ev2=4` at `0x0958`). -/
private theorem c2_wait_ev_inline_4step {c : BioCoreState} {sh : BioSharedState}
    {k : Nat} {mask : Int64} (clk0 clk1 clk2 clk3 : BitVec 30)
    (hload : C2ImemLoaded sh.imems)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 (2 * k))
    (hready : (mask.toBitVec.setWidth 32 &&& sh.aggregatedEvents) ≠ 0#32)
    (hk0 : checkBioDecodeHw (wordsToHalfwords c2ImemWords) k 2
      (.ADDI .x10 .x0 (.int64 mask)) = true)
    (hk1 : checkBioDecodeHw (wordsToHalfwords c2ImemWords) (k + 1) 2 (.ADD .x27 .x0 .x10) = true)
    (hk2 : checkBioDecodeHw (wordsToHalfwords c2ImemWords) (k + 2) 2 (.ADD .x11 .x0 .x30) = true)
    (hk3 : checkBioDecodeHw (wordsToHalfwords c2ImemWords) (k + 3) 2 (.ADD .x29 .x0 .x10) = true)
    (he0 : ((BitVec.ofNat 32 (2 * k) &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 =
      BitVec.ofNat 32 (2 * (k + 1)))
    (he1 : ((BitVec.ofNat 32 (2 * (k + 1)) &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 =
      BitVec.ofNat 32 (2 * (k + 2)))
    (he2 : ((BitVec.ofNat 32 (2 * (k + 2)) &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 =
      BitVec.ofNat 32 (2 * (k + 3)))
    (he3 : ((BitVec.ofNat 32 (2 * (k + 3)) &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 =
      BitVec.ofNat 32 (2 * (k + 4))) :
    let m := mask.toBitVec.setWidth 32
    let m24 := m.extractLsb' 0 24
    let agg := sh.aggregatedEvents
    CoreIoExec 2 c sh [clk0, clk1, clk2, clk3]
      { c with pc := BitVec.ofNat 32 (2 * (k + 4)),
               regs := (c.regs.set .x10 m).set .x11 agg,
               eventMask := m }
      { sh with eventBits := sh.eventBits &&& ~~~m24 }
      [.evWait m agg, .evClr m24]
      [BitVec.ofNat 32 (2 * k), BitVec.ofNat 32 (2 * (k + 1)),
       BitVec.ofNat 32 (2 * (k + 2)), BitVec.ofNat 32 (2 * (k + 3))] := by
  obtain ⟨d0, hdec0, hsz0, hop0, hwf0⟩ := bioDecode_at_of_checkHw c2_imem_fit hload hk0
  obtain ⟨d1, hdec1, hsz1, hop1, hwf1⟩ := bioDecode_at_of_checkHw c2_imem_fit hload hk1
  obtain ⟨d2, hdec2, hsz2, hop2, hwf2⟩ := bioDecode_at_of_checkHw c2_imem_fit hload hk2
  obtain ⟨d3, hdec3, hsz3, hop3, hwf3⟩ := bioDecode_at_of_checkHw c2_imem_fit hload hk3
  let m := mask.toBitVec.setWidth 32
  have hS0 := coreIoExec_addi_step (cid := 2) (c := c) (sh := sh) clk0 hnt hnp
    (by simpa [hpc] using hdec0) hwf0 hop0 (by decide) (by decide) (by decide)
  dsimp only at hS0
  rw [hpc, hsz0, he0, show c.regs.get .x0 = 0#32 from rfl, BitVec.zero_add] at hS0
  let c1 : BioCoreState := { c with pc := BitVec.ofNat 32 (2 * (k + 1)), regs := c.regs.set .x10 m }
  have hS1 := coreIoExec_cmv_setEvMask (cid := 2) (c := c1) (sh := sh) clk1 hnt hnp
    (by simpa [c1] using hdec1) hwf1 hop1 (by decide)
  dsimp only [c1, readCoreScratchReg] at hS1
  rw [hsz1, he1, show (c.regs.set .x10 m).get .x10 = m by
    cases c.regs
    rfl] at hS1
  let c2 : BioCoreState :=
    { c with pc := BitVec.ofNat 32 (2 * (k + 2)), regs := c.regs.set .x10 m, eventMask := m }
  have hS2 := coreIoExec_cmv_evWait (cid := 2) (c := c2) (sh := sh) clk2 hnt hnp
    (by simpa [c2] using hdec2) hwf2 hop2 (by decide) (by decide) (Or.inr hready)
  dsimp only [c2] at hS2
  rw [hsz2, he2] at hS2
  let c3 : BioCoreState :=
    { c with pc := BitVec.ofNat 32 (2 * (k + 3)),
             regs := (c.regs.set .x10 m).set .x11 sh.aggregatedEvents, eventMask := m }
  have hS3 := coreIoExec_cmv_evClr (cid := 2) (c := c3) (sh := sh) clk3 hnt hnp
    (by simpa [c3] using hdec3) hwf3 hop3 (by decide)
  dsimp only [c3, readCoreScratchReg] at hS3
  rw [hsz3, he3,
    show ((c.regs.set .x10 m).set .x11 sh.aggregatedEvents).get .x10 = m by
      cases c.regs
      rfl] at hS3
  simpa using ((hS0.trans hS1).trans hS2).trans hS3

/-- Core 2 `c2_ds_master` inline `ev1 = 2` wait (`0x0820..0x0828`, before pushing `Q2`). -/
theorem c2_wait_ev1_exec {c : BioCoreState} {sh : BioSharedState}
    (clk0 clk1 clk2 clk3 : BitVec 30) (hload : C2ImemLoaded sh.imems)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0820#32)
    (hready : (2#32 &&& sh.aggregatedEvents) ≠ 0#32) :
    CoreIoExec 2 c sh [clk0, clk1, clk2, clk3]
      { c with pc := 0x0828#32, regs := (c.regs.set .x10 2#32).set .x11 sh.aggregatedEvents,
               eventMask := 2#32 }
      { sh with eventBits := sh.eventBits &&& ~~~2#24 }
      [.evWait 2#32 sh.aggregatedEvents, .evClr 2#24]
      [0x0820#32, 0x0822#32, 0x0824#32, 0x0826#32] := by
  have ⟨h0, h1, h2, h3, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := c2_hw_certs_events
  exact c2_wait_ev_inline_4step (k := 1040) (mask := 2) clk0 clk1 clk2 clk3 hload hnt hnp hpc
    hready h0 h1 h2 h3 (by decide) (by decide) (by decide) (by decide)

/-- Core 2 post-Phase-1 inline `ev4 = 16` wait (`0x0906..0x090e`, waits for C1's `Q1` done). -/
theorem c2_wait_ev4_exec {c : BioCoreState} {sh : BioSharedState}
    (clk0 clk1 clk2 clk3 : BitVec 30) (hload : C2ImemLoaded sh.imems)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0906#32)
    (hready : (16#32 &&& sh.aggregatedEvents) ≠ 0#32) :
    CoreIoExec 2 c sh [clk0, clk1, clk2, clk3]
      { c with pc := 0x090e#32, regs := (c.regs.set .x10 16#32).set .x11 sh.aggregatedEvents,
               eventMask := 16#32 }
      { sh with eventBits := sh.eventBits &&& ~~~16#24 }
      [.evWait 16#32 sh.aggregatedEvents, .evClr 16#24]
      [0x0906#32, 0x0908#32, 0x090a#32, 0x090c#32] := by
  have ⟨_, _, _, _, h0, h1, h2, h3, _, _, _, _, _, _, _, _, _⟩ := c2_hw_certs_events
  exact c2_wait_ev_inline_4step (k := 1155) (mask := 16) clk0 clk1 clk2 clk3 hload hnt hnp hpc
    hready h0 h1 h2 h3 (by decide) (by decide) (by decide) (by decide)

/-- Core 2 Phase 4 inline `ev2 = 4` wait (`0x0958..0x0960`, waits for C0's `x_R` in `FIFO3`). -/
theorem c2_wait_ev2_exec {c : BioCoreState} {sh : BioSharedState}
    (clk0 clk1 clk2 clk3 : BitVec 30) (hload : C2ImemLoaded sh.imems)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0958#32)
    (hready : (4#32 &&& sh.aggregatedEvents) ≠ 0#32) :
    CoreIoExec 2 c sh [clk0, clk1, clk2, clk3]
      { c with pc := 0x0960#32, regs := (c.regs.set .x10 4#32).set .x11 sh.aggregatedEvents,
               eventMask := 4#32 }
      { sh with eventBits := sh.eventBits &&& ~~~4#24 }
      [.evWait 4#32 sh.aggregatedEvents, .evClr 4#24]
      [0x0958#32, 0x095a#32, 0x095c#32, 0x095e#32] := by
  have ⟨_, _, _, _, _, _, _, _, _, _, h0, h1, h2, h3, _, _, _⟩ := c2_hw_certs_events
  exact c2_wait_ev_inline_4step (k := 1196) (mask := 4) clk0 clk1 clk2 clk3 hload hnt hnp hpc
    hready h0 h1 h2 h3 (by decide) (by decide) (by decide) (by decide)

/-- Core 2 blocking stutter covering ALL 3 inline event waits (`0x0824`, `0x090a`, `0x095c`). -/
theorem c2_wait_ev_blocked {c : BioCoreState} {sh : BioSharedState} (env : BioCoreEnv)
    (hload : C2ImemLoaded sh.imems)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0824#32 ∨ c.pc = 0x090a#32 ∨ c.pc = 0x095c#32)
    (hm : c.eventMask ≠ 0#32) (he : (c.eventMask &&& sh.aggregatedEvents) = 0#32) :
    stepCore 2 c sh env = (c, sh, .blocked .event) := by
  have ⟨_, _, h1, _, _, _, h2, _, _, _, _, _, h3, _, _, _, _⟩ := c2_hw_certs_events
  rcases hpc with hpc | hpc | hpc
  · obtain ⟨_, hdec, _, hop, hwf⟩ := bioDecode_at_of_checkHw c2_imem_fit hload h1
    exact stepCore_cmv_evWait_blocked env hnt hnp (by simpa [hpc] using hdec) hwf hop hm he
  · obtain ⟨_, hdec, _, hop, hwf⟩ := bioDecode_at_of_checkHw c2_imem_fit hload h2
    exact stepCore_cmv_evWait_blocked env hnt hnp (by simpa [hpc] using hdec) hwf hop hm he
  · obtain ⟨_, hdec, _, hop, hwf⟩ := bioDecode_at_of_checkHw c2_imem_fit hload h3
    exact stepCore_cmv_evWait_blocked env hnt hnp (by simpa [hpc] using hdec) hwf hop hm he

/-- **Core 2 Parked Halt Loop (`.Lc2_done = 0x09a0`, N cycles, ZERO Kraken):**
Once Core 2 signals final `ev4` and reaches `.Lc2_done` (`0x09a0`), arbitrary clock traces safely
stutter forever with zero FIFO/event/IMEM mutations and constant PC `0x09a0#32`. -/
theorem c2_done_parked_loop {c : BioCoreState} {sh : BioSharedState} (clks : List (BitVec 30))
    (hload : C2ImemLoaded sh.imems)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x09a0#32) :
    CoreIoExec 2 c sh clks c sh [] (List.replicate clks.length 0x09a0#32) := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdDone⟩ := c2_hw_certs_events
  obtain ⟨_, hdec, _, hop, hwf⟩ := bioDecode_at_of_checkHw c2_imem_fit hload hdDone
  have h := coreIoExec_parked_j_self_n (cid := 2) (c := c) (sh := sh) clks hnt hnp
    (by
      rw [hpc]
      decide) (by simpa [hpc] using hdec) hwf hop
  rwa [hpc] at h

/-- **Core 2 `comb3c_extract` (`0x0700`, 55 cycles, `CtProfile.bao1x` → `CoreIoExec 2`):**
Lifts the shared `CtReach` proof of `comb3c_extract` at `0x0700` directly into `CoreIoExec 2` on
the full linked `p256_3core_c2` binary (`c2Bytes`). -/
theorem c2_comb3c_extract_exec {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : MachineState 32} {sl : List (BitVec 32)} {slAddr : BitVec 32} {R : Mem 32 → Prop}
    {bitPos stride : Nat}
    (hrel₀ : BioKrakenRelScratch 2 c2Bytes 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = Int64.ofNat (0x0700#32 : BitVec 32).toNat)
    (hlen : sl.length = 3) (haddrAl : slAddr.toNat % 4 = 0)
    (hmem : ks₀.data.dmem =⋆ Eq ((words32ToBytes sl).At slAddr) ⋆ R)
    (ha0 : ks₀.data.regs.get .x10 = slAddr)
    (ha1 : ks₀.data.regs.get .x11 = BitVec.ofNat 32 bitPos)
    (ha2 : ks₀.data.regs.get .x12 = BitVec.ofNat 32 stride)
    (hbound : bitPos + 3 * stride < 96) :
    let s0 := combExtractAcc sl stride 4 (bitPos + 3 * stride) 0#32
    let mask := s0.ushiftRight 3 + 0xffffffff#32
    let idx := (s0 ^^^ mask) &&& 7#32
    let retPc := Int64.ofBitVec ((ks₀.data.regs.get .x1 &&& ~~~1#32).zeroExtend 64)
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (regs' : RegFile 32) (L : LeakTrace 32),
      (∀ clks : List (BitVec 30), clks.length = 55 →
        CoreIoExec 2 core₀ shared₀ clks core' shared' [] (fetchPcsOfLeak L)) ∧
      BioKrakenRelScratch 2 c2Bytes 0#32 core' shared' ⟨{ ks₀.data with regs := regs' }, retPc⟩ ∧
      regs'.get .x12 = idx ∧ regs'.get .x7 = mask ∧
      regs'.get .x5 = ks₀.data.regs.get .x5 ∧ regs'.get .x2 = ks₀.data.regs.get .x2 ∧
      regs'.get .x1 = ks₀.data.regs.get .x1 := by
  cases ks₀ with
  | mk d₀ pc₀ =>
    dsimp only at hpc₀ hlocal₀ hmem ha0 ha1 ha2 ⊢
    subst hpc₀
    obtain ⟨regs', L, hct, h12, h7, h5, h2, h1, hlenL⟩ :=
      shared_comb3c_extract_ct (baseAddr := 0x0700#32) (Or.inr rfl)
        hlen haddrAl hmem ha0 ha1 ha2 hbound
    obtain ⟨core', shared', hExec, hrel', _, _⟩ :=
      coreIoExec_of_ctReach_subimage sharedCombExtract_c2
        (sharedCombExtractImg_pure (by decide)) hrel₀ hlocal₀ hct
    exact ⟨core', shared', regs', L, fun clks hcl => hExec clks (hcl.trans hlenL.symm),
      hrel', h12, h7, h5, h2, h1⟩

/-! ## 4. Core 2 Phase 1 & Phase 2/4 ECDSA `(r, s)` Mathematical Certificates -/

/-- Core 2 Phase 1 comb `(B = 176, d = 10)` is unconditionally exception-free (`mod n256 ≠ 0`),
and Phase 2/4 instantiated with Core 2's verified `.rodata` constants (`c2ConstE0SgNWords`,
`c2ConstR2NWords`, `c2ConstNWords`) computes exact canonical `s = ((z + r * d) * k⁻¹) % n256`. -/
theorem c2_phases_math_cert (b : Nat) (k z r d : Nat) (hk : 0 < k) (hk_lt : k < n256) :
    (((combSliceHi b 176 10 9 + combSliceLo b 176 10 9) % (n256 : Int) ≠ 0 ∧
      (combSliceHi b 176 10 9 - combSliceLo b 176 10 9) % (n256 : Int) ≠ 0) ∧
      ∀ n, 1 ≤ n → n < 10 →
        let j := 9 - n
        let accDbl := 2 * combSliceAccAux b 176 10 n
        let accMid := accDbl + combSliceHi b 176 10 j
        (accDbl + combSliceHi b 176 10 j) % (n256 : Int) ≠ 0 ∧
        (accDbl - combSliceHi b 176 10 j) % (n256 : Int) ≠ 0 ∧
        (accMid + combSliceLo b 176 10 j) % (n256 : Int) ≠ 0 ∧
        (accMid - combSliceLo b 176 10 j) % (n256 : Int) ≠ 0) ∧
    ∀ dk fk gk mat,
      divstep2Iter safeGcdSteps600 1 (ecdsa3WordsVal c2ConstNWords : Int) (k : Int) =
        (dk, fk, gk, mat) →
      let kInvM : Nat :=
        ((fk * mat.v * (ecdsa3WordsVal c2ConstE0SgNWords : Int)).emod
          (ecdsa3WordsVal c2ConstNWords : Int)).toNat
      let dM := ordMontMul d (ecdsa3WordsVal c2ConstR2NWords)
      let s3c := ordMontMul ((z + ordMontMul r dM) % ecdsa3WordsVal c2ConstNWords) kInvM
      (fk = 1 ∨ fk = -1) ∧ gk = 0 ∧
      (k * ordFromMont kInvM) % n256 = 1 ∧
      s3c = ((z + r * d) * ordFromMont kInvM) % n256 := by
  have ⟨_, hE0N, hR2, hN⟩ := c2_rodata_constants_exact
  refine ⟨combSlice_inner_exception_free b 176 10 (by decide) (by decide) (by decide),
    fun dk fk gk mat hiter => ?_⟩
  rw [hN] at hiter
  dsimp only
  rw [hE0N, hR2, hN]
  obtain ⟨hfk, hgk, hinv, _, hs3c⟩ :=
    safegcd_600_ecdsa_s_multicore k z r d hk hk_lt dk fk gk mat hiter
  exact ⟨hfk, hgk, hinv, hs3c⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio
