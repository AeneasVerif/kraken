/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio.SharedC12Io
import Kraken.RISCV.Regs

/-!
# Core 1 (`p256_3core_c1`) Verified Firmware Driver (`P256.Ecdsa3Bio.Core1Driver`)

Machine-code verification of Baochip-1x BIO 3-Core NIST P-256 ECDSA Sign Core 1 (`p256_3core_c1`,
`2658 B` `.text`, `1108 B` `.rodata`, `3768 B` image, `324 B` peak stack, `4092 ≤ 4096 B` SRAM):
1. Strict `BLEP-001` errata freedom & 4 KiB SRAM fit (`c1_blep001_cert`).
2. Exact `.rodata` certificates (`bc_dbl`, `bc_mmadd`, `const_KN4 = kN % 2^128`, `tbl_lo/hi`).
3. Direct `CoreIoExec 1` execution from reset (`_start 0x0000 → main 0x0976 → c1_wait_ev 0x089c`),
   reusable 4-step `c1_wait_ev` + blocking stutter lemma (covering `ev4=16`, `ev1=2`, `ev3=8`),
   55-cycle CT `comb3c_extract` (`0x07d0`), and N-step parked halt loop (`.Lc1_done 0x0a60`).
4. Phase 1/2/3 mathematical certificates (`combSlice_inner_exception_free`, `sgUpdateDeN_spec`,
   `divstep2_600_converges_n256`, `divstep2_600_converges_p256`).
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

/-- Exact `BLEP-001` errata freedom, alignment & 4 KiB SRAM fit for `p256_3core_c1`. -/
theorem c1_blep001_cert :
    checkBioHalfwords p256_3core_c1.execHalfwords = true ∧
    checkBlep001RawHalfwords p256_3core_c1.execHalfwords = true ∧
    p256_3core_c1.textRegions.all checkP256TextRegion = true ∧
    p256_3core_c1.imageBytes + p256_3core_c1.peakStackBytes ≤ 4096 ∧
    p256_3core_c1.rodataBase % 4 = 0 ∧
    p256_3core_c1.imageBytes % 4 = 0 := by
  have h := checkP256CryptoImage_sound p256_3core_c1 p256_3core_c1_cert
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- Core 1 `.rodata` `const_KN4` at `0x0aa8` (words `682..685`): exact low 128 bits of `kN`. -/
noncomputable def c1ConstKN4Words : List (BitVec 32) := (c1ImemWords.drop 682).take 4

theorem c1_rodata_const_KN4_exact :
    c1ConstKN4Words.length = 4 ∧ ecdsa3WordsVal c1ConstKN4Words = kN % 2 ^ 128 := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/-- Core 1 `.rodata` `bc_dbl` (`0x0a64`) and `bc_mmadd` (`0x0a8a`) exact table match. -/
theorem c1_rodata_bc_exact :
    SubImageAt c1Bytes sharedBcRodata 0#32 0x0a64#32 ∧
    (wordsToHalfwords sharedBcRodataWords).take 19 = bcDblHalfwords ∧
    ((wordsToHalfwords sharedBcRodataWords).drop 19).take 14 = bcMmaddHalfwords :=
  ⟨sharedBcRodata_c1, sharedBcRodata_exact.1, sharedBcRodata_exact.2⟩

/-! ## 2. Exact Decoded Instruction Certificate on `c1ImemWords` -/

/-- Check decoded instruction at halfword index `k` of `wordsToHalfwords ws`. -/
noncomputable def checkBioDecodeHw (hws : List (BitVec 16)) (k : Nat) (sz : Nat)
    (op : Operation) : Bool :=
  if hk : k + 1 < hws.length then
    let lo := hws[k]'(by omega)
    let hi := hws[k + 1]'hk
    match bioDecode lo (hi ++ lo) with
    | some d => decide (d.size = sz ∧ d.instr.op = op ∧ bioWellFormedInstr d = true)
    | none => false
  else false

theorem bioDecode_at_of_checkHw {cid : CoreId} {sh : BioSharedState} {img : BioCryptoImage}
    (hfit : (imemWordsOfImage img).length ≤ 1024)
    (hload : ImemMatchesImage (sh.imems.get cid) img)
    {k sz : Nat} {op : Operation}
    (hchk : checkBioDecodeHw (wordsToHalfwords (imemWordsOfImage img)) k sz op = true) :
    ∃ d : DecodedBioInstr,
      bioDecode (bioFetchHalf cid sh (BitVec.ofNat 32 (2 * k) &&& ~~~1#32))
        (bioFetchWord32 cid sh (BitVec.ofNat 32 (2 * k) &&& ~~~1#32)) = some d ∧
      d.size = sz ∧ d.instr.op = op ∧ bioWellFormedInstr d = true := by
  unfold checkBioDecodeHw at hchk
  split at hchk
  · rename_i hk
    have hk2 : k + 1 < 2 * (imemWordsOfImage img).length := by
      rwa [wordsToHalfwords_length] at hk
    dsimp only at hchk
    cases hbd : bioDecode ((wordsToHalfwords (imemWordsOfImage img))[k]'(by omega))
      ((wordsToHalfwords (imemWordsOfImage img))[k + 1]'hk ++
        (wordsToHalfwords (imemWordsOfImage img))[k]'(by omega)) with
    | none =>
      rw [hbd] at hchk
      cases hchk
    | some d =>
      rw [hbd] at hchk
      simp only [decide_eq_true_eq] at hchk
      exact ⟨d, bioDecode_at_of_imemMatches hfit hload hk2 hbd, hchk⟩
  · cases hchk

private theorem c1_hw_certs :
    let hws := wordsToHalfwords c1ImemWords
    checkBioDecodeHw hws 0 4 (.LUI .x2 (.int64 1)) = true ∧
    checkBioDecodeHw hws 2 4 (.JAL .x0 (.int64 2418)) = true ∧
    checkBioDecodeHw hws 1211 2 (.ADDI .x2 .x2 (.int64 (-304))) = true ∧
    checkBioDecodeHw hws 1212 2 (.ADDI .x10 .x0 (.int64 16)) = true ∧
    checkBioDecodeHw hws 1213 2 (.JAL .x1 (.int64 (-222))) = true ∧
    checkBioDecodeHw hws 1102 2 (.ADD .x27 .x0 .x10) = true ∧
    checkBioDecodeHw hws 1103 2 (.ADD .x11 .x0 .x30) = true ∧
    checkBioDecodeHw hws 1104 2 (.ADD .x29 .x0 .x10) = true ∧
    checkBioDecodeHw hws 1105 2 (.JALR .x0 .x1 (.int64 0)) = true ∧
    checkBioDecodeHw hws 1328 2 (.JAL .x0 (.int64 0)) = true := by
  decide +kernel

private theorem c1_imem_fit : (imemWordsOfImage p256_3core_c1).length ≤ 1024 := by
  change c1ImemWords.length ≤ 1024
  rw [c1ImemWords_length]
  decide

/-! ## 3. Core 1 Real Binary `CoreIoExec 1` (`_start`, `c1_wait_ev`, `comb3c`, `.Lc1_done`) -/

/-- **Core 1 Startup (`0x0000 → 0x089c`, 5 cycles, ZERO Kraken):**
Executes `_start` (`lui sp, 1; j main`) + `main` prologue (`addi sp, sp, -304; li a0, 16;
jal ra, c1_wait_ev`) directly on `p256_3core_c1` IMEM, reaching `c1_wait_ev` (`0x089c`) with
`sp = 0x0ed0#32`, `a0 = 16#32`, `ra = 0x097c#32`, zero IO ops, and deterministic 5-PC trace. -/
theorem c1_startup_to_wait_ev4 {c : BioCoreState} {sh : BioSharedState}
    (clk0 clk1 clk2 clk3 clk4 : BitVec 30)
    (hload : C1ImemLoaded sh.imems)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0000#32) :
    let regs1 := (((c.regs.set .x2 0x1000#32).set .x2 0x0ed0#32).set .x10 16#32).set .x1 0x097c#32
    CoreIoExec 1 c sh [clk0, clk1, clk2, clk3, clk4]
      { c with pc := 0x089c#32, regs := regs1 } sh []
      [0x0000#32, 0x0004#32, 0x0976#32, 0x0978#32, 0x097a#32] := by
  have ⟨hd0, hd2, hd1211, hd1212, hd1213, _, _, _, _, _⟩ := c1_hw_certs
  obtain ⟨d0, hdec0, hsz0, hop0, hwf0⟩ := bioDecode_at_of_checkHw c1_imem_fit hload hd0
  obtain ⟨d2, hdec2, hsz2, hop2, hwf2⟩ := bioDecode_at_of_checkHw c1_imem_fit hload hd2
  obtain ⟨d3, hdec3, hsz3, hop3, hwf3⟩ := bioDecode_at_of_checkHw c1_imem_fit hload hd1211
  obtain ⟨d4, hdec4, hsz4, hop4, hwf4⟩ := bioDecode_at_of_checkHw c1_imem_fit hload hd1212
  obtain ⟨d5, hdec5, hsz5, hop5, hwf5⟩ := bioDecode_at_of_checkHw c1_imem_fit hload hd1213
  -- Step 0: 0x0000 LUI x2, 1
  have hS0 := coreIoExec_lui_step (cid := 1) (c := c) (sh := sh) clk0 hnt hnp
    (by simpa [hpc] using hdec0) hwf0 hop0 (by decide) (by decide)
  dsimp only at hS0
  rw [hpc, hsz0, show ((0#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x0004#32 by decide,
    show ((1 : Int64).toBitVec.setWidth 32) <<< 12 = 0x1000#32 by decide] at hS0
  -- Step 1: 0x0004 JAL x0, +2418 -> 0x0976
  let c1 : BioCoreState := { c with pc := 0x0004#32, regs := c.regs.set .x2 0x1000#32 }
  have hS1 := coreIoExec_jal_step (cid := 1) (c := c1) (sh := sh) clk1 hnt hnp
    (by simpa [c1] using hdec2) hwf2 hop2 (by decide)
  dsimp only [c1] at hS1
  rw [ite_eq_left rfl,
    show ((Int64.ofBitVec ((0x0004#32 &&& ~~~1#32).zeroExtend 64) +
      (2418 : Int64)).toBitVec.setWidth 32) &&& ~~~1#32 = 0x0976#32 by decide] at hS1
  -- Step 2: 0x0976 ADDI x2, x2, -304 -> sp = 0x0ed0
  let c2 : BioCoreState := { c with pc := 0x0976#32, regs := c.regs.set .x2 0x1000#32 }
  have hS2 := coreIoExec_addi_step (cid := 1) (c := c2) (sh := sh) clk2 hnt hnp
    (by simpa [c2] using hdec3) hwf3 hop3 (by decide) (by decide) (by decide)
  dsimp only [c2] at hS2
  rw [hsz3, show ((0x0976#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x0978#32 by decide,
    show (c.regs.set .x2 0x1000#32).get .x2 = 0x1000#32 by
      cases c.regs
      rfl,
    show 0x1000#32 + (-304 : Int64).toBitVec.setWidth 32 = 0x0ed0#32 by decide] at hS2
  -- Step 3: 0x0978 ADDI x10, x0, 16 -> a0 = 16
  let c3 : BioCoreState :=
    { c with pc := 0x0978#32, regs := (c.regs.set .x2 0x1000#32).set .x2 0x0ed0#32 }
  have hS3 := coreIoExec_addi_step (cid := 1) (c := c3) (sh := sh) clk3 hnt hnp
    (by simpa [c3] using hdec4) hwf4 hop4 (by decide) (by decide) (by decide)
  dsimp only [c3] at hS3
  rw [hsz4, show ((0x0978#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x097a#32 by decide,
    show ((c.regs.set .x2 0x1000#32).set .x2 0x0ed0#32).get .x0 = 0#32 from rfl,
    show 0#32 + (16 : Int64).toBitVec.setWidth 32 = 16#32 by decide] at hS3
  -- Step 4: 0x097a JAL x1, -222 -> pc = 0x089c, ra = 0x097c
  let c4 : BioCoreState :=
    { c with pc := 0x097a#32,
             regs := ((c.regs.set .x2 0x1000#32).set .x2 0x0ed0#32).set .x10 16#32 }
  have hS4 := coreIoExec_jal_step (cid := 1) (c := c4) (sh := sh) clk4 hnt hnp
    (by simpa [c4] using hdec5) hwf5 hop5 (by decide)
  dsimp only [c4] at hS4
  rw [hsz5, ite_eq_right (by decide : Reg.x1 ≠ .x0),
    show ((0x097a#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x097c#32 by decide,
    show ((Int64.ofBitVec ((0x097a#32 &&& ~~~1#32).zeroExtend 64) +
      (-222 : Int64)).toBitVec.setWidth 32) &&& ~~~1#32 = 0x089c#32 by decide] at hS4
  exact (((hS0.trans hS1).trans hS2).trans hS3).trans hS4

/-- **Core 1 `c1_wait_ev` (`0x089c..0x08a4`, 4 cycles, reusable for `ev4=16`, `ev1=2`, `ev3=8`):**
Sets `eventMask := a0`, waits on `x30` (non-blocking when `(a0 &&& aggregatedEvents) ≠ 0`),
clears `a0[0..23]` from `eventBits`, and returns to `ra &&& ~~~1#32`. -/
theorem c1_wait_ev_exec {c : BioCoreState} {sh : BioSharedState}
    (clk0 clk1 clk2 clk3 : BitVec 30)
    (hload : C1ImemLoaded sh.imems)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x089c#32)
    (hready : c.regs.get .x10 = 0#32 ∨ (c.regs.get .x10 &&& sh.aggregatedEvents) ≠ 0#32) :
    let m := c.regs.get .x10
    let m24 := m.extractLsb' 0 24
    let agg := sh.aggregatedEvents
    CoreIoExec 1 c sh [clk0, clk1, clk2, clk3]
      { c with pc := c.regs.get .x1 &&& ~~~1#32,
               regs := c.regs.set .x11 agg,
               eventMask := m }
      { sh with eventBits := sh.eventBits &&& ~~~m24 }
      [.evWait m agg, .evClr m24]
      [0x089c#32, 0x089e#32, 0x08a0#32, 0x08a2#32] := by
  have ⟨_, _, _, _, _, hd0, hd1, hd2, hd3, _⟩ := c1_hw_certs
  obtain ⟨d0, hdec0, hsz0, hop0, hwf0⟩ := bioDecode_at_of_checkHw c1_imem_fit hload hd0
  obtain ⟨d1, hdec1, hsz1, hop1, hwf1⟩ := bioDecode_at_of_checkHw c1_imem_fit hload hd1
  obtain ⟨d2, hdec2, hsz2, hop2, hwf2⟩ := bioDecode_at_of_checkHw c1_imem_fit hload hd2
  obtain ⟨d3, hdec3, _, hop3, hwf3⟩ := bioDecode_at_of_checkHw c1_imem_fit hload hd3
  have hS0 := coreIoExec_cmv_setEvMask (cid := 1) (c := c) (sh := sh) clk0 hnt hnp
    (by simpa [hpc] using hdec0) hwf0 hop0 (by decide)
  dsimp only [readCoreScratchReg] at hS0
  rw [hpc, hsz0,
    show ((0x089c#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x089e#32 by decide] at hS0
  let c1 : BioCoreState := { c with pc := 0x089e#32, eventMask := c.regs.get .x10 }
  have hS1 := coreIoExec_cmv_evWait (cid := 1) (c := c1) (sh := sh) clk1 hnt hnp
    (by simpa [c1] using hdec1) hwf1 hop1 (by decide) (by decide) hready
  dsimp only [c1] at hS1
  rw [hsz1,
    show ((0x089e#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x08a0#32 by decide] at hS1
  let c2 : BioCoreState :=
    { c with pc := 0x08a0#32, regs := c.regs.set .x11 sh.aggregatedEvents,
             eventMask := c.regs.get .x10 }
  have hS2 := coreIoExec_cmv_evClr (cid := 1) (c := c2) (sh := sh) clk2 hnt hnp
    (by simpa [c2] using hdec2) hwf2 hop2 (by decide)
  dsimp only [c2, readCoreScratchReg] at hS2
  have hg10 : (c.regs.set .x11 sh.aggregatedEvents).get .x10 = c.regs.get .x10 := by
    cases c.regs
    rfl
  rw [hsz2, hg10,
    show ((0x08a0#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x08a2#32 by decide] at hS2
  let sh3 : BioSharedState :=
    { sh with eventBits := sh.eventBits &&& ~~~(c.regs.get .x10).extractLsb' 0 24 }
  have hload3 : C1ImemLoaded sh3.imems := hload
  obtain ⟨d3', hdec3', _, hop3', hwf3'⟩ := bioDecode_at_of_checkHw c1_imem_fit hload3 hd3
  let c3 : BioCoreState :=
    { c with pc := 0x08a2#32, regs := c.regs.set .x11 sh.aggregatedEvents,
             eventMask := c.regs.get .x10 }
  have hS3 := coreIoExec_jalr_ret_step (cid := 1) (c := c3) (sh := sh3) clk3 hnt hnp
    (by simpa [c3] using hdec3') hwf3' hop3'
  dsimp only [c3] at hS3
  have hg1 : (c.regs.set .x11 sh.aggregatedEvents).get .x1 = c.regs.get .x1 := by
    cases c.regs
    rfl
  rw [hg1] at hS3
  simpa using ((hS0.trans hS1).trans hS2).trans hS3

/-- **Core 1 `c1_wait_ev` Blocking Stutter (`0x089e`):**
When `eventMask ≠ 0` and `(eventMask &&& aggregatedEvents) = 0`, Core 1 safely blocks on
`.event` at `0x089e` with zero state change. -/
theorem c1_wait_ev_blocked {c : BioCoreState} {sh : BioSharedState} (env : BioCoreEnv)
    (hload : C1ImemLoaded sh.imems)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x089e#32)
    (hm : c.eventMask ≠ 0#32) (he : (c.eventMask &&& sh.aggregatedEvents) = 0#32) :
    stepCore 1 c sh env = (c, sh, .blocked .event) := by
  have ⟨_, _, _, _, _, _, hd1, _, _, _⟩ := c1_hw_certs
  obtain ⟨_, hdec1, _, hop1, hwf1⟩ := bioDecode_at_of_checkHw c1_imem_fit hload hd1
  exact stepCore_cmv_evWait_blocked env hnt hnp (by simpa [hpc] using hdec1) hwf1 hop1 hm he

/-- **Core 1 Parked Halt Loop (`.Lc1_done = 0x0a60`, N cycles, ZERO Kraken):**
Once Core 1 reaches `.Lc1_done` (`0x0a60`), arbitrary clock traces safely stutter forever with
zero FIFO/event/IMEM mutations and constant PC `0x0a60#32`. -/
theorem c1_done_parked_loop {c : BioCoreState} {sh : BioSharedState} (clks : List (BitVec 30))
    (hload : C1ImemLoaded sh.imems)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0a60#32) :
    CoreIoExec 1 c sh clks c sh [] (List.replicate clks.length 0x0a60#32) := by
  have ⟨_, _, _, _, _, _, _, _, _, hdDone⟩ := c1_hw_certs
  obtain ⟨_, hdec, _, hop, hwf⟩ := bioDecode_at_of_checkHw c1_imem_fit hload hdDone
  have h := coreIoExec_parked_j_self_n (cid := 1) (c := c) (sh := sh) clks hnt hnp
    (by
      rw [hpc]
      decide) (by simpa [hpc] using hdec) hwf hop
  rwa [hpc] at h

/-- **Core 1 `comb3c_extract` (`0x07d0`, 55 cycles, `CtProfile.bao1x` → `CoreIoExec 1`):**
Lifts the shared `CtReach` proof of `comb3c_extract` at `0x07d0` directly into `CoreIoExec 1` on
the full linked `p256_3core_c1` binary (`c1Bytes`). -/
theorem c1_comb3c_extract_exec {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : MachineState 32} {sl : List (BitVec 32)} {slAddr : BitVec 32} {R : Mem 32 → Prop}
    {bitPos stride : Nat}
    (hrel₀ : BioKrakenRelScratch 1 c1Bytes 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = Int64.ofNat (0x07d0#32 : BitVec 32).toNat)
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
        CoreIoExec 1 core₀ shared₀ clks core' shared' [] (fetchPcsOfLeak L)) ∧
      BioKrakenRelScratch 1 c1Bytes 0#32 core' shared' ⟨{ ks₀.data with regs := regs' }, retPc⟩ ∧
      regs'.get .x12 = idx ∧ regs'.get .x7 = mask ∧
      regs'.get .x5 = ks₀.data.regs.get .x5 ∧ regs'.get .x2 = ks₀.data.regs.get .x2 ∧
      regs'.get .x1 = ks₀.data.regs.get .x1 := by
  cases ks₀ with
  | mk d₀ pc₀ =>
    dsimp only at hpc₀ hlocal₀ hmem ha0 ha1 ha2 ⊢
    subst hpc₀
    obtain ⟨regs', L, hct, h12, h7, h5, h2, h1, hlenL⟩ :=
      shared_comb3c_extract_ct (baseAddr := 0x07d0#32) (Or.inl rfl)
        hlen haddrAl hmem ha0 ha1 ha2 hbound
    obtain ⟨core', shared', hExec, hrel', _, _⟩ :=
      coreIoExec_of_ctReach_subimage sharedCombExtract_c1
        (sharedCombExtractImg_pure (by decide)) hrel₀ hlocal₀ hct
    exact ⟨core', shared', regs', L, fun clks hcl => hExec clks (hcl.trans hlenL.symm),
      hrel', h12, h7, h5, h2, h1⟩

/-! ## 4. Core 1 Phase 1/2/3 Mathematical Certificates -/

/-- Core 1 Phase 1 signed `2×4` comb (`B = 88, d = 11`) is unconditionally exception-free
(`mod n256 ≠ 0`), Phase 2 SafeGCD mod `n256` converges in 600 steps, and Phase 3 SafeGCD
mod `p256` converges in 600 steps. -/
theorem c1_phases_math_cert (b : Nat) {k ZZ : Nat} (hk1 : 1 ≤ k) (hk_lt : k < n256)
    (hZZ : ZZ % p256 ≠ 0) :
    (((combSliceHi b 88 11 10 + combSliceLo b 88 11 10) % (n256 : Int) ≠ 0 ∧
      (combSliceHi b 88 11 10 - combSliceLo b 88 11 10) % (n256 : Int) ≠ 0) ∧
      ∀ n, 1 ≤ n → n < 11 →
        let j := 10 - n
        let accDbl := 2 * combSliceAccAux b 88 11 n
        let accMid := accDbl + combSliceHi b 88 11 j
        (accDbl + combSliceHi b 88 11 j) % (n256 : Int) ≠ 0 ∧
        (accDbl - combSliceHi b 88 11 j) % (n256 : Int) ≠ 0 ∧
        (accMid + combSliceLo b 88 11 j) % (n256 : Int) ≠ 0 ∧
        (accMid - combSliceLo b 88 11 j) % (n256 : Int) ≠ 0) ∧
    (∀ dk fk gk mat,
      divstep2Iter safeGcdSteps600 1 (n256 : Int) ((k % n256 : Nat) : Int) = (dk, fk, gk, mat) →
      (fk = 1 ∨ fk = -1) ∧ gk = 0) ∧
    (∀ dk fk gk mat,
      divstep2Iter safeGcdSteps600 1 (p256 : Int) ((ZZ % p256 : Nat) : Int) = (dk, fk, gk, mat) →
      (fk = 1 ∨ fk = -1) ∧ gk = 0) :=
  ⟨combSlice_inner_exception_free b 88 11 (by decide) (by decide) (by decide),
   divstep2_600_converges_n256 k (by
     rw [Nat.mod_eq_of_lt hk_lt]
     omega),
   divstep2_600_converges_p256 ZZ hZZ⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio
