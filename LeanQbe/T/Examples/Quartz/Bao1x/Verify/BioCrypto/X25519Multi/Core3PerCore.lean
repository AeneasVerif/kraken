/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519Multi.Common
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopCoreGpioBridge
import Kraken.RISCV.Regs

/-!
# Per-Core Assembly-Level Verification of `x25519_3bio` (3 Binaries: `c0, c1, c2`)

Verifies the finalized linked binaries `ImageDataX25519.x25519_3core_c{0,1,2}` directly over
`BioIsa.stepCore` / `BioCoreSteps` and fabricated 1,202-FF `qPicoRv32` (`CoreRefinesBioMachine`),
with **ZERO `Kraken` types in any top-level theorem signature**:

1. **Loaded IMEMs, Static Errata/SRAM & Pure-Scratch Kernel Certificates:**
   - All 3 linked binaries load cleanly into per-core 4 KiB `Imem` (`x25519_3core_imems_loaded`),
     all pure RV32E+C+Zmmul+`{x26,x27}` compute kernels are kernel-certified
     (`x25519_3core_pure_scratch_kernels`), and `x30` event-wait sites are exhaustively pinned
     (`C1` waits ONLY once at `0x0c0c`, leaving `x27` 100% free GPR thereafter; `C0` waits ONLY
     at `0x0dbc`; `C2` never reads `x30`).
2. **Per-Core Assembly Symbolic Proofs (`BioIsa.stepCore` / `BioCoreSteps`):**
   - `C0`: `_start -> main` (`KrakenBridgeScratch`), startup `bit 0` set (`x28`), swap-mask
     FIFO ordering (`a2 -> x17` strictly before `x18`), `B[7] -> x18` strictly before `A[7] -> x17`,
     alternating 2-bit `bits 1 & 2 (2 <-> 4)` wait/block/wake/clear/toggle before `fe_e_t2`, and
     intentional final halt trap (`0x0000`).
   - `C1`: `_start -> main` (`KrakenBridgeScratch`), startup `bit 0` wait/block/wake (`0x0c0c`),
     **full 14-instruction `divsteps_n` 2×2 matrix multiplication (`0x0bcc..0x0bfe`) using BOTH
     `x26` and `x27` scratch GPRs lifted internally via `KrakenBridgeScratch`**, SafeGCD `rem == 0`
     causal FIFO ordering (`(u,v) -> x18` strictly before `x16`), and park loop frame.
   - `C2`: `_start -> main` (`KrakenBridgeScratch`), `fe_mul_mem` bypass of `x18` (zero self-push),
     `CB[6] -> x19` push followed by alternating 2-bit `bits 1 & 2` set (`x28`) & toggle,
     `fe_freeze` `x26` scratch-GPR save lifted via `KrakenBridgeScratch`, and final C0 ack + park.
3. **Quartz 1,202-FF `qPicoRv32` Hardware Lifts (all 3 cores)** & **Per-Core Uniform-PC CT**.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519Multi

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

/-! ## 1. IMEM Layout, Pure-Scratch Compute Kernels & Exhaustive `x30` Event-Wait Sites -/

@[expose] public section

set_option maxRecDepth 2048 in
/-- Load all 3 finalized `x25519_3bio` binaries (`c0, c1, c2`) into cores `0..2`, leaving core 3
untouched (`coreEnabled = ⟨true, true, true, false⟩`). -/
def loadX25519Core3Imems (init : Vec4 Imem := Vec4.replicate {}) : Vec4 Imem :=
  ⟨ loadBioImageImem x25519_3core_c0 (init.get 0)
  , loadBioImageImem x25519_3core_c1 (init.get 1)
  , loadBioImageImem x25519_3core_c2 (init.get 2)
  , init.get 3 ⟩

/-- Predicate: cores `0, 1, 2` hold the exact linked binaries `x25519_3core_c{0,1,2}`. -/
def Core3ImemsLoaded (imems : Vec4 Imem) : Prop :=
  bioImageLoaded x25519_3core_c0 (imems.get 0) ∧
  bioImageLoaded x25519_3core_c1 (imems.get 1) ∧
  bioImageLoaded x25519_3core_c2 (imems.get 2)

end

public section

theorem x25519_3core_imems_loaded (init : Vec4 Imem) :
    Core3ImemsLoaded (loadX25519Core3Imems init) := by
  dsimp [Core3ImemsLoaded, loadX25519Core3Imems, Vec4.get]
  exact ⟨bioImageLoaded_loadBioImageImem _ _ (by
      rw [bioImageWords_length_fast]
      decide),
         bioImageLoaded_loadBioImageImem _ _ (by
             rw [bioImageWords_length_fast]
             decide),
         bioImageLoaded_loadBioImageImem _ _ (by
             rw [bioImageWords_length_fast]
             decide)⟩

set_option maxRecDepth 2048 in
/-- Pure RV32E+C+Zmmul+`{x26,x27}` compute kernels across `x25519_3core_c{0,1,2}` are
kernel-certified errata-free and device-side-effect-free. -/
theorem x25519_3core_pure_scratch_kernels :
    checkBioSlicePureScratch x25519_3core_c0 0x0000 0x0008 = true ∧
    checkBioSlicePureScratch x25519_3core_c0 0x0ab4 0x0aec = true ∧
    checkBioSlicePureScratch x25519_3core_c0 0x0aec 0x0b58 = true ∧
    checkBioSlicePureScratch x25519_3core_c1 0x0000 0x0008 = true ∧
    checkBioSlicePureScratch x25519_3core_c1 0x0b4c 0x0c04 = true ∧
    checkBioSlicePureScratch x25519_3core_c2 0x0000 0x0008 = true ∧
    checkBioSlicePureScratch x25519_3core_c2 0x0008 0x0024 = true ∧
    checkBioSlicePureScratch x25519_3core_c2 0x09c4 0x0a68 = true ∧
    checkBioSlicePureScratch x25519_3core_c2 0x0e4e 0x0eb4 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 2048 in
/-- Exhaustive `x30` event-wait site certificate for `x25519_3bio`:
- Core 0 reads `x30` ONLY at `0x0dbc` (alternating 2-bit `CB` vs `E` wait before `fe_e_t2`),
- Core 1 reads `x30` ONLY ONCE at `0x0c0c` (startup bit-0 wait, leaving `x27` 100% free GPR
  throughout the entire ladder and SafeGCD!),
- Core 2 NEVER reads `x30` anywhere in its linked binary. -/
theorem x25519_3core_event_wait_sites :
    checkOnlyEventWaitsAt x25519_3core_c0 [0x0dbc] = true ∧
    checkOnlyEventWaitsAt x25519_3core_c1 [0x0c0c] = true ∧
    checkOnlyEventWaitsAt x25519_3core_c2 [] = true :=
  ⟨rfl, rfl, rfl⟩

end

/-! ## 2. Core 0 (`x25519_3core_c0`) Assembly-Level Symbolic Proofs -/

public section

/-- **Core 0 `_start -> main` (`0x0000 -> 0x0b58`, lifted internally via `KrakenBridgeScratch`):**
Sets `sp = 0x1000`, jumps to `main` (`0x0b58`), frames all shared BIO state. -/
theorem c0_3core_start_to_main (c : BioCoreState) (sh : BioSharedState)
    (hload : bioImageLoaded x25519_3core_c0 (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32) :
    ∃ n c' sh',
      (∀ envs : List BioCoreEnv, envs.length = n → bioCoreRunEnvs 0 c sh envs = (c', sh')) ∧
      BioCoreSteps 0 n c sh c' sh' ∧
      c'.pc = 0x0b58#32 ∧ c'.regs.X2 = 0x1000#32 ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      PureComputeSharedFrame 0 sh sh' :=
  bioCore_exec_start_via_kraken_scratch 0 x25519_3core_c0 2900 c sh hload
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) hnt hnp hpc

/-- **Core 0 Startup `bit 0 (1)` Signal (`0x0b6e..0x0b72`):**
After popping `u` from `FIFO1`, Core 0 executes `li a0, 1; mv x28, a0`, setting `eventBits |= 1`
to unblock Core 1's single startup `x30` wait, preserving all FIFOs and other cores' IMEMs. -/
theorem c0_3core_startup_set_bit0 (c : BioCoreState) (sh : BioSharedState) (e0 e1 : BioCoreEnv)
    (hload : bioImageLoaded x25519_3core_c0 (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0b6e#32) :
    let c1 := { c with pc := 0x0b70#32, regs := { c.regs with X10 := 1#32 } }
    let c2 := { c1 with pc := 0x0b72#32 }
    let sh' := { sh with eventBits := sh.eventBits ||| 1#24 }
    stepCore 0 c sh e0 = (c1, sh, .stepped) ∧
    stepCore 0 c1 sh e1 = (c2, sh', .stepped) ∧
    BioCoreSteps 0 2 c sh c2 sh' := by
  have hw731 := bioImageLoaded_readWord_of_getWord hload 731 0x4505fa75#32 (by decide)
  have hw732 := bioImageLoaded_readWord_of_getWord hload 732 0x857e8e2a#32 (by decide)
  have hs0 : stepCore 0 c sh e0 =
      ({ c with pc := 0x0b70#32, regs := { c.regs with X10 := 1#32 } }, sh, .stepped) := by
    have hf : bioFetchHalf 0 sh (c.pc &&& ~~~1#32) = (0x4505fa75#32).extractLsb' 16 16 := by
      rw [hpc]
      exact bioFetchHalf_of_word2 0 sh (0x0b6e#32 &&& ~~~1#32) 731#10 _ (by decide) rfl rfl hw731
    have hdec : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) =
        some ⟨⟨.ADDI .x10 .x0 (.int64 1)⟩, 2, .x0, .x0, true, false, some .x10⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 0 c sh e0 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_li_dev 0 c sh e0 .x10 1 2 (by decide) rfl]
    simp [hpc, BioRegs.set]
  let c1 := { c with pc := 0x0b70#32, regs := { c.regs with X10 := 1#32 } }
  have hs1 : stepCore 0 c1 sh e1 =
      ({ c1 with pc := 0x0b72#32 }, { sh with eventBits := sh.eventBits ||| 1#24 }, .stepped) := by
    have hf : bioFetchHalf 0 sh (0x0b70#32 &&& ~~~1#32) = (0x857e8e2a#32).extractLsb' 0 16 :=
      bioFetchHalf_of_word0 0 sh (0x0b70#32 &&& ~~~1#32) 732#10 _ (by decide) rfl rfl hw732
    have hdec : bioDecode (bioFetchHalf 0 sh (0x0b70#32 &&& ~~~1#32))
        (bioFetchWord32 0 sh (0x0b70#32 &&& ~~~1#32)) =
        some ⟨⟨.ADD .x28 .x0 .x10⟩, 2, .x0, .x10, true, true, some .x28⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 0 c1 sh e1 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_deviceWrite 0 c1 sh e1 .x28 .x10 2 (by decide) rfl (by decide)]
    simp +zetaDelta only [BioRegs.get]
    rfl
  exact ⟨hs0, hs1, .step e0 hs0 (bioCoreSteps_single hs1)⟩

/-- **Core 0 Causal Swap-Mask Forwarding (`0x0bdc..0x0be2`):**
Proves `mv x17, a2` pushes `a2` to `FIFO1` **strictly before** `mv a4, x16` pops `x3[0]` from
`FIFO0` (strict HB sync with C1) **strictly before** `mv x18, a2` pushes `a2` to `FIFO2`. -/
theorem c0_3core_swap_mask_fifo_order (c : BioCoreState) (sh : BioSharedState)
    (e0 e1 e2 : BioCoreEnv) (hload : bioImageLoaded x25519_3core_c0 (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0bdc#32)
    (hw1 : (sh.fifos.get 1).writable = true) (hr0 : (sh.fifos.get 0).readable = true)
    (hw2 : (sh.fifos.get 2).writable = true) :
    let sh1 := { sh with fifos := sh.fifos.set 1 ((sh.fifos.get 1).push c.regs.X12) }
    let c2 := { c with pc := 0x0be0#32, regs := { c.regs with X14 := (sh.fifos.get 0).pop.1 } }
    let sh2 := { sh1 with fifos := sh1.fifos.set 0 (sh.fifos.get 0).pop.2 }
    let sh3 := { sh2 with fifos := sh2.fifos.set 2 ((sh2.fifos.get 2).push c.regs.X12) }
    stepCore 0 c sh e0 = ({ c with pc := 0x0bde#32 }, sh1, .stepped) ∧
    stepCore 0 { c with pc := 0x0bde#32 } sh1 e1 = (c2, sh2, .stepped) ∧
    stepCore 0 c2 sh2 e2 = ({ c2 with pc := 0x0be2#32 }, sh3, .stepped) ∧
    BioCoreSteps 0 3 c sh { c2 with pc := 0x0be2#32 } sh3 := by
  have hw759 := bioImageLoaded_readWord_of_getWord hload 759 0x874288b2#32 (by decide)
  have hw760 := bioImageLoaded_readWord_of_getWord hload 760 0x46828932#32 (by decide)
  let sh1 := { sh with fifos := sh.fifos.set 1 ((sh.fifos.get 1).push c.regs.X12) }
  have hs0 : stepCore 0 c sh e0 = ({ c with pc := 0x0bde#32 }, sh1, .stepped) := by
    have hf : bioFetchHalf 0 sh (c.pc &&& ~~~1#32) = (0x874288b2#32).extractLsb' 0 16 := by
      rw [hpc]
      exact bioFetchHalf_of_word0 0 sh (0x0bdc#32 &&& ~~~1#32) 759#10 _ (by decide) rfl rfl hw759
    have hdec : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) =
        some ⟨⟨.ADD .x17 .x0 .x12⟩, 2, .x0, .x12, true, true, some .x17⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 0 c sh e0 hnt hnp hdec (by decide)]
    dsimp only
    refine Eq.trans (stepCoreCleanOp_cmv_pushFifo_ok 0 c sh e0 1 .x12 2 (by decide) hw1)
      (by simp [hpc, sh1, BioRegs.get])
  have hf0_1 : sh1.fifos.get 0 = sh.fifos.get 0 := by
    dsimp only [sh1]
    rw [Vec4.get_set_of_ne _ (by decide)]
  have hr0_1 : (sh1.fifos.get 0).readable = true := hf0_1 ▸ hr0
  let c2 := { c with pc := 0x0be0#32, regs := { c.regs with X14 := (sh.fifos.get 0).pop.1 } }
  let sh2 := { sh1 with fifos := sh1.fifos.set 0 (sh.fifos.get 0).pop.2 }
  have hs1 : stepCore 0 { c with pc := 0x0bde#32 } sh1 e1 = (c2, sh2, .stepped) := by
    have hf : bioFetchHalf 0 sh1 (0x0bde#32 &&& ~~~1#32) = (0x874288b2#32).extractLsb' 16 16 :=
      bioFetchHalf_of_word2 0 sh1 (0x0bde#32 &&& ~~~1#32) 759#10 _ (by decide) rfl rfl hw759
    have hdec : bioDecode (bioFetchHalf 0 sh1 (0x0bde#32 &&& ~~~1#32))
        (bioFetchWord32 0 sh1 (0x0bde#32 &&& ~~~1#32)) =
        some ⟨⟨.ADD .x14 .x0 .x16⟩, 2, .x0, .x16, true, true, some .x14⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 0 { c with pc :=
      0x0bde#32 } sh1 e1 hnt hnp hdec (by decide)]
    dsimp only
    exact (stepCoreCleanOp_cmv_popFifo_ok 0 { c with pc :=
      0x0bde#32 } sh1 e1 0 .x14 2 (by decide) (by decide) hr0_1).trans (by
      simp only [hf0_1, BioRegs.set, c2, sh2]
      rfl)
  have hw2_2 : (sh2.fifos.get 2).writable = true := by
    dsimp only [sh2, sh1]
    rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
    exact hw2
  have hs2 : stepCore 0 c2 sh2 e2 =
      ({ c2 with pc := 0x0be2#32 },
       { sh2 with fifos := sh2.fifos.set 2 ((sh2.fifos.get 2).push c.regs.X12) }, .stepped) := by
    have hf : bioFetchHalf 0 sh2 (0x0be0#32 &&& ~~~1#32) = (0x46828932#32).extractLsb' 0 16 :=
      bioFetchHalf_of_word0 0 sh2 (0x0be0#32 &&& ~~~1#32) 760#10 _ (by decide) rfl rfl hw760
    have hdec : bioDecode (bioFetchHalf 0 sh2 (0x0be0#32 &&& ~~~1#32))
        (bioFetchWord32 0 sh2 (0x0be0#32 &&& ~~~1#32)) =
        some ⟨⟨.ADD .x18 .x0 .x12⟩, 2, .x0, .x12, true, true, some .x18⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 0 c2 sh2 e2 hnt hnp hdec (by decide)]
    dsimp only
    exact (stepCoreCleanOp_cmv_pushFifo_ok 0 c2 sh2 e2 2 .x12 2 (by decide) hw2_2).trans (by
      simp +zetaDelta only [BioRegs.get]
      rfl)
  exact ⟨hs0, hs1, hs2, .step e0 hs0 (.step e1 hs1 (bioCoreSteps_single hs2))⟩

/-- **Core 0 Causal `B[7] -> x18` Strictly Before `A[7] -> x17` (`0x0d9c..0x0da0`):**
Closes the `B` vs `DA` FIFO2 (`x18`) race: `B[7]` (`t1/x6`) is pushed to `FIFO2` strictly before
`A[7]` (`a5/x15`) is pushed to `FIFO1`. -/
theorem c0_3core_b7_before_a7_fifo_order (c : BioCoreState) (sh : BioSharedState)
    (e0 e1 : BioCoreEnv) (hload : bioImageLoaded x25519_3core_c0 (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0d9c#32)
    (hw2 : (sh.fifos.get 2).writable = true) (hw1 : (sh.fifos.get 1).writable = true) :
    let sh1 := { sh with fifos := sh.fifos.set 2 ((sh.fifos.get 2).push c.regs.X6) }
    let sh2 := { sh1 with fifos := sh1.fifos.set 1 ((sh1.fifos.get 1).push c.regs.X15) }
    stepCore 0 c sh e0 = ({ c with pc := 0x0d9e#32 }, sh1, .stepped) ∧
    stepCore 0 { c with pc := 0x0d9e#32 } sh1 e1 = ({ c with pc := 0x0da0#32 }, sh2, .stepped) ∧
    BioCoreSteps 0 2 c sh { c with pc := 0x0da0#32 } sh2 := by
  have hw871 := bioImageLoaded_readWord_of_getWord hload 871 0x88be891a#32 (by decide)
  let sh1 := { sh with fifos := sh.fifos.set 2 ((sh.fifos.get 2).push c.regs.X6) }
  have hs0 : stepCore 0 c sh e0 = ({ c with pc := 0x0d9e#32 }, sh1, .stepped) := by
    have hf : bioFetchHalf 0 sh (c.pc &&& ~~~1#32) = (0x88be891a#32).extractLsb' 0 16 := by
      rw [hpc]
      exact bioFetchHalf_of_word0 0 sh (0x0d9c#32 &&& ~~~1#32) 871#10 _ (by decide) rfl rfl hw871
    have hdec : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) =
        some ⟨⟨.ADD .x18 .x0 .x6⟩, 2, .x0, .x6, true, true, some .x18⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 0 c sh e0 hnt hnp hdec (by decide)]
    dsimp only
    refine Eq.trans (stepCoreCleanOp_cmv_pushFifo_ok 0 c sh e0 2 .x6 2 (by decide) hw2)
      (by simp [hpc, sh1, BioRegs.get])
  have hw1_1 : (sh1.fifos.get 1).writable = true := by
    dsimp only [sh1]
    rw [Vec4.get_set_of_ne _ (by decide)]
    exact hw1
  have hs1 : stepCore 0 { c with pc := 0x0d9e#32 } sh1 e1 =
      ({ c with pc := 0x0da0#32 },
       { sh1 with fifos := sh1.fifos.set 1 ((sh1.fifos.get 1).push c.regs.X15) }, .stepped) := by
    have hf : bioFetchHalf 0 sh1 (0x0d9e#32 &&& ~~~1#32) = (0x88be891a#32).extractLsb' 16 16 :=
      bioFetchHalf_of_word2 0 sh1 (0x0d9e#32 &&& ~~~1#32) 871#10 _ (by decide) rfl rfl hw871
    have hdec : bioDecode (bioFetchHalf 0 sh1 (0x0d9e#32 &&& ~~~1#32))
        (bioFetchWord32 0 sh1 (0x0d9e#32 &&& ~~~1#32)) =
        some ⟨⟨.ADD .x17 .x0 .x15⟩, 2, .x0, .x15, true, true, some .x17⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 0 { c with pc :=
      0x0d9e#32 } sh1 e1 hnt hnp hdec (by decide)]
    dsimp only
    exact (stepCoreCleanOp_cmv_pushFifo_ok 0 { c with pc :=
      0x0d9e#32 } sh1 e1 1 .x15 2 (by decide) hw1_1).trans (by
      simp +zetaDelta only [BioRegs.get]
      rfl)
  exact ⟨hs0, hs1, .step e0 hs0 (bioCoreSteps_single hs1)⟩

/-- **Core 0 Alternating 2-Bit `bits 1 & 2 (2 <-> 4)` Event Wait Blocks When Unset
(`0x0dba..0x0dbe`).** -/
theorem c0_3core_ev12_wait_blocks_when_unset (c : BioCoreState) (sh : BioSharedState)
    (e0 e1 : BioCoreEnv) (ev : BitVec 32)
    (hload : bioImageLoaded x25519_3core_c0 (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0dba#32)
    (hev : c.regs.X13 = ev) (hevNz : ev ≠ 0#32)
    (hunset : (ev &&& sh.aggregatedEvents) = 0#32) :
    let c1 := { c with pc := 0x0dbc#32, eventMask := ev }
    stepCore 0 c sh e0 = (c1, sh, .stepped) ∧
    stepCore 0 c1 sh e1 = (c1, sh, .blocked .event) := by
  have hw878 := bioImageLoaded_readWord_of_getWord hload 878 0x8db646ca#32 (by decide)
  have hw879 := bioImageLoaded_readWord_of_getWord hload 879 0x8eb6877a#32 (by decide)
  have hs0 : stepCore 0 c sh e0 = ({ c with pc := 0x0dbc#32, eventMask := ev }, sh, .stepped) := by
    have hf : bioFetchHalf 0 sh (c.pc &&& ~~~1#32) = (0x8db646ca#32).extractLsb' 16 16 := by
      rw [hpc]
      exact bioFetchHalf_of_word2 0 sh (0x0dba#32 &&& ~~~1#32) 878#10 _ (by decide) rfl rfl hw878
    have hdec : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) =
        some ⟨⟨.ADD .x27 .x0 .x13⟩, 2, .x0, .x13, true, true, some .x27⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 0 c sh e0 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_deviceWrite 0 c sh e0 .x27 .x13 2 (by decide) rfl (by decide)]
    simp [hpc, BioRegs.get, hev]
  have hs1 : stepCore 0 { c with pc := 0x0dbc#32, eventMask := ev } sh e1 =
      ({ c with pc := 0x0dbc#32, eventMask := ev }, sh, .blocked .event) := by
    have hf : bioFetchHalf 0 sh (0x0dbc#32 &&& ~~~1#32) = (0x8eb6877a#32).extractLsb' 0 16 :=
      bioFetchHalf_of_word0 0 sh (0x0dbc#32 &&& ~~~1#32) 879#10 _ (by decide) rfl rfl hw879
    have hdec : bioDecode (bioFetchHalf 0 sh (0x0dbc#32 &&& ~~~1#32))
        (bioFetchWord32 0 sh (0x0dbc#32 &&& ~~~1#32)) =
        some ⟨⟨.ADD .x14 .x0 .x30⟩, 2, .x0, .x30, true, true, some .x14⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 0 { c with pc := 0x0dbc#32, eventMask :=
      ev } sh e1 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_eventWait_block 0 { c with pc := 0x0dbc#32, eventMask :=
      ev } sh e1 .x14 2 hevNz hunset]
  exact ⟨hs0, hs1⟩

/-- **Core 0 Alternating 2-Bit `bits 1 & 2 (2 <-> 4)` Wake, Clear & Toggle (`0x0dbc..0x0dc4`).** -/
theorem c0_3core_ev12_wake_clear_toggle (c : BioCoreState) (sh : BioSharedState)
    (e0 e1 e2 : BioCoreEnv) (ev : BitVec 32)
    (hload : bioImageLoaded x25519_3core_c0 (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0dbc#32)
    (hev : c.regs.X13 = ev) (hm : c.eventMask = ev)
    (hset : (ev &&& sh.aggregatedEvents) ≠ 0#32) :
    let c1 := { c with pc := 0x0dbe#32, regs := { c.regs with X14 := sh.aggregatedEvents } }
    let c2 := { c1 with pc := 0x0dc0#32 }
    let sh' := { sh with eventBits := sh.eventBits &&& ~~~(ev.extractLsb' 0 24) }
    let c3 := { c2 with pc := 0x0dc4#32, regs := { c1.regs with X13 := ev ^^^ 6#32 } }
    stepCore 0 c sh e0 = (c1, sh, .stepped) ∧
    stepCore 0 c1 sh e1 = (c2, sh', .stepped) ∧
    stepCore 0 c2 sh' e2 = (c3, sh', .stepped) ∧
    BioCoreSteps 0 3 c sh c3 sh' := by
  have hw879 := bioImageLoaded_readWord_of_getWord hload 879 0x8eb6877a#32 (by decide)
  have hw880 := bioImageLoaded_readWord_of_getWord hload 880 0x0066c693#32 (by decide)
  have hs0 : stepCore 0 c sh e0 =
      ({ c with pc := 0x0dbe#32, regs := { c.regs with X14 :=
        sh.aggregatedEvents } }, sh, .stepped) := by
    have hf : bioFetchHalf 0 sh (c.pc &&& ~~~1#32) = (0x8eb6877a#32).extractLsb' 0 16 := by
      rw [hpc]
      exact bioFetchHalf_of_word0 0 sh (0x0dbc#32 &&& ~~~1#32) 879#10 _ (by decide) rfl rfl hw879
    have hdec : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) =
        some ⟨⟨.ADD .x14 .x0 .x30⟩, 2, .x0, .x30, true, true, some .x14⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 0 c sh e0 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_eventWait_ok 0 c sh e0 .x14 2 (by decide) (by decide) (Or.inr (hm ▸
      hset))]
    simp [hpc, BioRegs.set]
  let c1 := { c with pc := 0x0dbe#32, regs := { c.regs with X14 := sh.aggregatedEvents } }
  let sh' := { sh with eventBits := sh.eventBits &&& ~~~(ev.extractLsb' 0 24) }
  have hs1 : stepCore 0 c1 sh e1 = ({ c1 with pc := 0x0dc0#32 }, sh', .stepped) := by
    have hf : bioFetchHalf 0 sh (0x0dbe#32 &&& ~~~1#32) = (0x8eb6877a#32).extractLsb' 16 16 :=
      bioFetchHalf_of_word2 0 sh (0x0dbe#32 &&& ~~~1#32) 879#10 _ (by decide) rfl rfl hw879
    have hdec : bioDecode (bioFetchHalf 0 sh (0x0dbe#32 &&& ~~~1#32))
        (bioFetchWord32 0 sh (0x0dbe#32 &&& ~~~1#32)) =
        some ⟨⟨.ADD .x29 .x0 .x13⟩, 2, .x0, .x13, true, true, some .x29⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 0 c1 sh e1 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_deviceWrite 0 c1 sh e1 .x29 .x13 2 (by decide) rfl (by decide)]
    rw [show ((c1.pc &&& ~~~1#32) + 2#32 &&& ~~~1#32) = 0x0dc0#32 by
      dsimp only [c1]
      decide]
    simp [c1, sh', BioRegs.get, hev]
  let c2 := { c1 with pc := 0x0dc0#32 }
  have hs2 : stepCore 0 c2 sh' e2 =
      ({ c2 with pc := 0x0dc4#32, regs := { c1.regs with X13 :=
        ev ^^^ 6#32 } }, sh', .stepped) := by
    have hf : bioFetchHalf 0 sh' (0x0dc0#32 &&& ~~~1#32) = (0x0066c693#32).extractLsb' 0 16 :=
      bioFetchHalf_of_word0 0 sh' (0x0dc0#32 &&& ~~~1#32) 880#10 _ (by decide) rfl rfl hw880
    have fw : bioFetchWord32 0 sh' (0x0dc0#32 &&& ~~~1#32) = 0x0066c693#32 :=
      bioFetchWord32_of_aligned_word 0 sh' (0x0dc0#32 &&& ~~~1#32) 880#10 _
        (by decide) rfl rfl rfl hw880
    have hdec : bioDecode (bioFetchHalf 0 sh' (0x0dc0#32 &&& ~~~1#32))
        (bioFetchWord32 0 sh' (0x0dc0#32 &&& ~~~1#32)) =
        some ⟨⟨.XORI .x13 .x13 (.int64 6)⟩, 4, .x13, .x6, true, false, some .x13⟩ := by
      rw [hf, fw]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 0 c2 sh' e2 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_xori_gpr 0 c2 sh' e2 .x13 .x13 6 4 (by decide) (by decide) (by decide)]
    rw [show ((c2.pc &&& ~~~1#32) + 4#32 &&& ~~~1#32) = 0x0dc4#32 by
      dsimp only [c2, c1]
      decide]
    simp [c2, c1, BioRegs.set, BioRegs.get, hev]
  exact ⟨hs0, hs1, hs2, .step e0 hs0 (.step e1 hs1 (bioCoreSteps_single hs2))⟩

/-- **Core 0 Intentional Final Halt Trap (`0x0ef8: 0x0000#16`).** -/
theorem c0_3core_halt_trap (c : BioCoreState) (sh : BioSharedState) (e : BioCoreEnv)
    (hload : bioImageLoaded x25519_3core_c0 (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0ef8#32) :
    stepCore 0 c sh e = ({ c with trapped := true }, sh, .trapped) := by
  have hw958 := bioImageLoaded_readWord_of_getWord hload 958 0x00000000#32 (by decide)
  exact stepCore_halt_trap 0 c sh e hnt hnp (by
    rw [hpc]
    exact bioFetchHalf_of_word0 0 sh (0x0ef8#32 &&& ~~~1#32) 958#10 _ (by decide) rfl rfl hw958)

end

/-! ## 3. Core 1 (`x25519_3core_c1`) Assembly-Level Symbolic Proofs + `KrakenBridgeScratch`
`divsteps_n` -/

private def c1_3core_matmul_hws : List (BitVec 16) :=
  [34611#16, 934#16, 435#16, 596#16, 1843#16, 55#16, 33203#16, 950#16, 563#16, 612#16,
   33203#16, 65#16, 33331#16, 951#16, 33587#16, 612#16, 819#16, 67#16, 33331#16, 935#16,
   33459#16, 596#16, 37522#16, 33850#16, 33934#16]

private def c1_3core_matmul_img : ByteArray :=
  bioHalfwordsToBytes c1_3core_matmul_hws

private theorem c1_3core_matmul_img_eq :
    bioHalfwordsToBytes (bioImageSliceHws x25519_3core_c1 0x0bcc 0x0bfe) = c1_3core_matmul_img :=
  congrArg bioHalfwordsToBytes
    (show bioImageSliceHws x25519_3core_c1 0x0bcc 0x0bfe = c1_3core_matmul_hws from rfl)

private theorem c1_3core_matmul_pure :
    BioImagePureRv32eScratch c1_3core_matmul_img 0x0bcc#32 :=
  bioImagePureRv32eScratch_of_check rfl (by decide)

private theorem kraken_mul32_step (img : ByteArray) (base : BitVec 32) (pc : Nat)
    (rf : Kraken.RISCV.RegFile 32) (rd rs1 rs2 : Kraken.RISCV.Reg) (v1 v2 : BitVec 32)
    (h1 : rf.get rs1 = v1) (h2 : rf.get rs2 = v2)
    (hin : Kraken.RISCV.pcInImage base img.size (Int64.ofNat pc))
    (hev : (Int64.ofNat pc).toUInt64.toNat % 2 = 0)
    (hbd : (Int64.ofNat pc).toUInt64.toNat - base.toNat + 4 ≤ img.size)
    (hdec : Kraken.RISCV.decode32 .RV32
      (Kraken.RISCV.readU32LE img ((Int64.ofNat pc).toUInt64.toNat - base.toNat)) =
      some ⟨.MUL rd rs1 rs2⟩)
    (hpc : Int64.ofBitVec
      ((((Int64.ofNat pc).toBitVec.setWidth 32) + BitVec.ofNat 32 4).zeroExtend 64) =
      Int64.ofNat (pc + 4)) :
    Kraken.RISCV.byteStep1 .rv32imc img base
      ⟨{ regs := rf, dmem := ∅, csrs := {} }, Int64.ofNat pc⟩
      (· = ⟨{ regs := rf.set rd (v1 * v2), dmem := ∅, csrs := {} }, Int64.ofNat (pc + 4)⟩) := by
  refine Kraken.RISCV.byteStep1_of_fetch32 hin hev hbd hdec ?_
  unfold Kraken.RISCV.execDecoded
  dsimp only [Kraken.RISCV.Instr.interp, Kraken.RISCV.Directive.interp,
    Kraken.RISCV.Operation.interp, Kraken.RISCV.MachineData.setReg, Kraken.Effects.All]
  rw [h1, h2, hpc]

private theorem kraken_add32_step (img : ByteArray) (base : BitVec 32) (pc : Nat)
    (rf : Kraken.RISCV.RegFile 32) (rd rs1 rs2 : Kraken.RISCV.Reg) (v1 v2 : BitVec 32)
    (h1 : rf.get rs1 = v1) (h2 : rf.get rs2 = v2)
    (hin : Kraken.RISCV.pcInImage base img.size (Int64.ofNat pc))
    (hev : (Int64.ofNat pc).toUInt64.toNat % 2 = 0)
    (hbd : (Int64.ofNat pc).toUInt64.toNat - base.toNat + 4 ≤ img.size)
    (hdec : Kraken.RISCV.decode32 .RV32
      (Kraken.RISCV.readU32LE img ((Int64.ofNat pc).toUInt64.toNat - base.toNat)) =
      some ⟨.ADD rd rs1 rs2⟩)
    (hpc : Int64.ofBitVec
      ((((Int64.ofNat pc).toBitVec.setWidth 32) + BitVec.ofNat 32 4).zeroExtend 64) =
      Int64.ofNat (pc + 4)) :
    Kraken.RISCV.byteStep1 .rv32imc img base
      ⟨{ regs := rf, dmem := ∅, csrs := {} }, Int64.ofNat pc⟩
      (· = ⟨{ regs := rf.set rd (v1 + v2), dmem := ∅, csrs := {} }, Int64.ofNat (pc + 4)⟩) := by
  refine Kraken.RISCV.byteStep1_of_fetch32 hin hev hbd hdec ?_
  unfold Kraken.RISCV.execDecoded
  dsimp only [Kraken.RISCV.Instr.interp, Kraken.RISCV.Directive.interp,
    Kraken.RISCV.Operation.interp, Kraken.RISCV.MachineData.setReg, Kraken.Effects.All]
  rw [h1, h2, hpc]

private theorem kraken_add16_step (img : ByteArray) (base : BitVec 32) (pc : Nat)
    (rf : Kraken.RISCV.RegFile 32) (rd rs1 rs2 : Kraken.RISCV.Reg) (v1 v2 : BitVec 32)
    (h1 : rf.get rs1 = v1) (h2 : rf.get rs2 = v2)
    (hin : Kraken.RISCV.pcInImage base img.size (Int64.ofNat pc))
    (hev : (Int64.ofNat pc).toUInt64.toNat % 2 = 0)
    (hbd : (Int64.ofNat pc).toUInt64.toNat - base.toNat + 2 ≤ img.size)
    (hdec : Kraken.RISCV.decode16 .RV32
      (Kraken.RISCV.readU16LE img ((Int64.ofNat pc).toUInt64.toNat - base.toNat)) =
      some ⟨.ADD rd rs1 rs2⟩)
    (hpc : Int64.ofBitVec
      ((((Int64.ofNat pc).toBitVec.setWidth 32) + BitVec.ofNat 32 2).zeroExtend 64) =
      Int64.ofNat (pc + 2)) :
    Kraken.RISCV.byteStep1 .rv32imc img base
      ⟨{ regs := rf, dmem := ∅, csrs := {} }, Int64.ofNat pc⟩
      (· = ⟨{ regs := rf.set rd (v1 + v2), dmem := ∅, csrs := {} }, Int64.ofNat (pc + 2)⟩) := by
  refine Kraken.RISCV.byteStep1_of_fetch16 rfl hin hev hbd hdec ?_
  unfold Kraken.RISCV.execDecoded
  dsimp only [Kraken.RISCV.Instr.interp, Kraken.RISCV.Directive.interp,
    Kraken.RISCV.Operation.interp, Kraken.RISCV.MachineData.setReg, Kraken.Effects.All]
  rw [h1, h2, hpc]

public section

/-- **Core 1 `_start -> main` (`0x0000 -> 0x0c04`, lifted internally via `KrakenBridgeScratch`).**
-/
theorem c1_3core_start_to_main (c : BioCoreState) (sh : BioSharedState)
    (hload : bioImageLoaded x25519_3core_c1 (sh.imems.get 1))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32) :
    ∃ n c' sh',
      (∀ envs : List BioCoreEnv, envs.length = n → bioCoreRunEnvs 1 c sh envs = (c', sh')) ∧
      BioCoreSteps 1 n c sh c' sh' ∧
      c'.pc = 0x0c04#32 ∧ c'.regs.X2 = 0x1000#32 ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      PureComputeSharedFrame 1 sh sh' :=
  bioCore_exec_start_via_kraken_scratch 1 x25519_3core_c1 3072 c sh hload
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) hnt hnp hpc

/-- **Core 1 Startup `bit 0` Wait (`0x0c08..0x0c0e`) Blocks When Unset and Wakes When Set.** -/
theorem c1_3core_startup_wait_bit0 (c : BioCoreState) (sh : BioSharedState)
    (e0 e1 e2 : BioCoreEnv)
    (hload : bioImageLoaded x25519_3core_c1 (sh.imems.get 1))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0c08#32) :
    let c1 := { c with pc := 0x0c0a#32, regs := { c.regs with X10 := 1#32 } }
    let c2 := { c1 with pc := 0x0c0c#32, eventMask := 1#32 }
    stepCore 1 c sh e0 = (c1, sh, .stepped) ∧
    stepCore 1 c1 sh e1 = (c2, sh, .stepped) ∧
    ((1#32 &&& sh.aggregatedEvents) = 0#32 →
      stepCore 1 c2 sh e2 = (c2, sh, .blocked .event)) ∧
    ((1#32 &&& sh.aggregatedEvents) ≠ 0#32 →
      stepCore 1 c2 sh e2 =
        ({ c2 with pc := 0x0c0e#32, regs := { c1.regs with X10 := sh.aggregatedEvents } },
         sh, .stepped)) := by
  have hw770 := bioImageLoaded_readWord_of_getWord hload 770 0x8daa4505#32 (by decide)
  have hw771 := bioImageLoaded_readWord_of_getWord hload 771 0x850a857a#32 (by decide)
  have hs0 : stepCore 1 c sh e0 =
      ({ c with pc := 0x0c0a#32, regs := { c.regs with X10 := 1#32 } }, sh, .stepped) := by
    have hf : bioFetchHalf 1 sh (c.pc &&& ~~~1#32) = (0x8daa4505#32).extractLsb' 0 16 := by
      rw [hpc]
      exact bioFetchHalf_of_word0 1 sh (0x0c08#32 &&& ~~~1#32) 770#10 _ (by decide) rfl rfl hw770
    have hdec : bioDecode (bioFetchHalf 1 sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 1 sh (c.pc &&& ~~~1#32)) =
        some ⟨⟨.ADDI .x10 .x0 (.int64 1)⟩, 2, .x0, .x0, true, false, some .x10⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 1 c sh e0 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_li_dev 1 c sh e0 .x10 1 2 (by decide) rfl]
    simp [hpc, BioRegs.set]
  let c1 := { c with pc := 0x0c0a#32, regs := { c.regs with X10 := 1#32 } }
  have hs1 : stepCore 1 c1 sh e1 = ({ c1 with pc := 0x0c0c#32, eventMask :=
    1#32 }, sh, .stepped) := by
    have hf : bioFetchHalf 1 sh (0x0c0a#32 &&& ~~~1#32) = (0x8daa4505#32).extractLsb' 16 16 :=
      bioFetchHalf_of_word2 1 sh (0x0c0a#32 &&& ~~~1#32) 770#10 _ (by decide) rfl rfl hw770
    have hdec : bioDecode (bioFetchHalf 1 sh (0x0c0a#32 &&& ~~~1#32))
        (bioFetchWord32 1 sh (0x0c0a#32 &&& ~~~1#32)) =
        some ⟨⟨.ADD .x27 .x0 .x10⟩, 2, .x0, .x10, true, true, some .x27⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 1 c1 sh e1 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_deviceWrite 1 c1 sh e1 .x27 .x10 2 (by decide) rfl (by decide)]
    simp +zetaDelta only [BioRegs.get]
    rfl
  let c2 := { c1 with pc := 0x0c0c#32, eventMask := 1#32 }
  have hdec2 : bioDecode (bioFetchHalf 1 sh (0x0c0c#32 &&& ~~~1#32))
      (bioFetchWord32 1 sh (0x0c0c#32 &&& ~~~1#32)) =
      some ⟨⟨.ADD .x10 .x0 .x30⟩, 2, .x0, .x30, true, true, some .x10⟩ := by
    rw [bioFetchHalf_of_word0 1 sh (0x0c0c#32 &&& ~~~1#32) 771#10 _ (by decide) rfl rfl hw771,
        bioDecode_rvc _ _ rfl]
    rfl
  refine ⟨hs0, hs1, fun h0 => ?_, fun hnz => ?_⟩
  · rw [stepCore_eq_clean_of_wellFormed 1 c2 sh e2 hnt hnp hdec2 (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_eventWait_block 1 c2 sh e2 .x10 2 (by
      dsimp only [c2]
      decide) h0]
  · rw [stepCore_eq_clean_of_wellFormed 1 c2 sh e2 hnt hnp hdec2 (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_eventWait_ok 1 c2 sh e2 .x10 2 (by decide) (by decide) (Or.inr hnz)]
    simp +zetaDelta only [BioRegs.set]
    rfl

/-- **Core 1 `divsteps_n` 2×2 Matrix Composition (`0x0bcc..0x0bfe`) Lifted via `KrakenBridgeScratch`
(ZERO Kraken in signature!):**
Verifies all 14 linked instructions of `x25519_3core_c1` at `0x0bcc..0x0bfe`, reading **BOTH**
`x26` (`u1 = core.gpioMask`) and `x27` (`v1 = core.eventMask`) alongside `(q1, r1)` in `(X5, X6)`
and `(u2, v2, q2, r2)` in `(X13, X8, X15, X9)`, producing the exact 2×2 SafeGCD matrix product
`DivstepMat.mul` modulo `2^32` in `(X8, X9, X5, X6)` while framing ALL shared BIO state! -/
theorem c1_3core_divsteps_n_matmul (c : BioCoreState) (sh : BioSharedState)
    (u1 v1 q1 r1 u2 v2 q2 r2 : BitVec 32)
    (hload : bioImageLoaded x25519_3core_c1 (sh.imems.get 1))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0bcc#32)
    (hu1 : c.gpioMask = u1) (hv1 : c.eventMask = v1)
    (hq1 : c.regs.X5 = q1) (hr1 : c.regs.X6 = r1)
    (hu2 : c.regs.X13 = u2) (hv2 : c.regs.X8 = v2)
    (hq2 : c.regs.X15 = q2) (hr2 : c.regs.X9 = r2) :
    ∃ n c' sh',
      (∀ envs : List BioCoreEnv, envs.length = n → bioCoreRunEnvs 1 c sh envs = (c', sh')) ∧
      BioCoreSteps 1 n c sh c' sh' ∧
      c'.pc = 0x0bfe#32 ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.regs.X8 = u2 * u1 + v2 * q1 ∧
      c'.regs.X9 = u2 * v1 + v2 * r1 ∧
      c'.regs.X5 = r2 * q1 + q2 * u1 ∧
      c'.regs.X6 = r2 * r1 + q2 * v1 ∧
      c'.gpioMask = u1 ∧ c'.eventMask = v1 ∧
      PureComputeSharedFrame 1 sh sh' := by
  have hcode : bioCodeMatchesImage 1 sh c1_3core_matmul_img 0x0bcc#32 :=
    c1_3core_matmul_img_eq ▸
      bioCodeMatchesImage_of_bioImageLoaded_fast 1 x25519_3core_c1 sh 0x0bcc 0x0bfe hload
        rfl rfl (by omega) (by decide) (by omega)
  let mk (rf : Kraken.RISCV.RegFile 32) (pc : Nat) : Kraken.RISCV.MachineState 32 :=
    ⟨{ regs := rf, dmem := ∅, csrs := {} }, Int64.ofNat pc⟩
  have hrel0 : BioKrakenRelScratch 1 c1_3core_matmul_img 0x0bcc#32 c sh
      (mk c.toScratchRegFile 0x0bcc) :=
    ⟨⟨hnt, hnp, hpc ▸ rfl, hpc ▸ rfl,
      fun _ hr => c.toScratchRegFile_get_lt16 hr,
      fun _ _ hg => by
        dsimp only [mk] at hg
        simp [Std.ExtHashMap.get?_eq_getElem?] at hg,
      fun _ ha => by
        dsimp only [mk] at ha
        simp at ha,
      hcode,
      fun _ ha => by
        dsimp only [mk] at ha
        simp at ha⟩,
      c.toScratchRegFile_get_x26, c.toScratchRegFile_get_x27⟩
  have h0_u1 : c.toScratchRegFile.get .x26 = u1 := by rw [c.toScratchRegFile_get_x26, hu1]
  have h0_v1 : c.toScratchRegFile.get .x27 = v1 := by rw [c.toScratchRegFile_get_x27, hv1]
  have h0_q1 : c.toScratchRegFile.get .x5  = q1 := by
    rw [c.toScratchRegFile_get_lt16 (by decide)]
    exact hq1
  have h0_r1 : c.toScratchRegFile.get .x6  = r1 := by
    rw [c.toScratchRegFile_get_lt16 (by decide)]
    exact hr1
  have h0_u2 : c.toScratchRegFile.get .x13 = u2 := by
    rw [c.toScratchRegFile_get_lt16 (by decide)]
    exact hu2
  have h0_v2 : c.toScratchRegFile.get .x8  = v2 := by
    rw [c.toScratchRegFile_get_lt16 (by decide)]
    exact hv2
  have h0_q2 : c.toScratchRegFile.get .x15 = q2 := by
    rw [c.toScratchRegFile_get_lt16 (by decide)]
    exact hq2
  have h0_r2 : c.toScratchRegFile.get .x9  = r2 := by
    rw [c.toScratchRegFile_get_lt16 (by decide)]
    exact hr2
  have run : ∀ (rf0 : Kraken.RISCV.RegFile 32),
      rf0.get .x26 = u1 → rf0.get .x27 = v1 → rf0.get .x5 = q1 → rf0.get .x6 = r1 →
      rf0.get .x13 = u2 → rf0.get .x8 = v2 → rf0.get .x15 = q2 → rf0.get .x9 = r2 →
      ∃ rf14 : Kraken.RISCV.RegFile 32,
        Eventually (Kraken.RISCV.byteStep1 .rv32imc c1_3core_matmul_img 0x0bcc#32)
          (fun ks => ks.pc = Int64.ofNat 0x0bfe ∧ ks = mk rf14 0x0bfe) (mk rf0 0x0bcc) ∧
        rf14.get .x8 = u2 * u1 + v2 * q1 ∧ rf14.get .x9 = u2 * v1 + v2 * r1 ∧
        rf14.get .x5 = r2 * q1 + q2 * u1 ∧ rf14.get .x6 = r2 * r1 + q2 * v1 ∧
        rf14.get .x26 = u1 ∧ rf14.get .x27 = v1 := by
    intro rf0 h_u1 h_v1 h_q1 h_r1 h_u2 h_v2 h_q2 h_r2
    have s0 := kraken_mul32_step c1_3core_matmul_img 0x0bcc#32 0x0bcc rf0 .x14 .x13 .x26 u2 u1
      h_u2 h_u1 (by decide) rfl (by decide) (by decide) rfl
    generalize hrf1 : rf0.set .x14 (u2 * u1) = rf1 at s0
    have h1_x14 : rf1.get .x14 = u2 * u1 := by rw [← hrf1]; simp
    have h1_v2  : rf1.get .x8  = v2 := by rw [← hrf1]; simp [h_v2]
    have h1_q1  : rf1.get .x5  = q1 := by rw [← hrf1]; simp [h_q1]
    have h1_u2  : rf1.get .x13 = u2 := by rw [← hrf1]; simp [h_u2]
    have h1_v1  : rf1.get .x27 = v1 := by rw [← hrf1]; simp [h_v1]
    have h1_r1  : rf1.get .x6  = r1 := by rw [← hrf1]; simp [h_r1]
    have h1_q2  : rf1.get .x15 = q2 := by rw [← hrf1]; simp [h_q2]
    have h1_r2  : rf1.get .x9  = r2 := by rw [← hrf1]; simp [h_r2]
    have h1_u1  : rf1.get .x26 = u1 := by rw [← hrf1]; simp [h_u1]
    have s1 := kraken_mul32_step c1_3core_matmul_img 0x0bcc#32 0x0bd0 rf1 .x3 .x8 .x5 v2 q1
      h1_v2 h1_q1 (by decide) rfl (by decide) (by decide) rfl
    generalize hrf2 : rf1.set .x3 (v2 * q1) = rf2 at s1
    have h2_x3  : rf2.get .x3  = v2 * q1 := by rw [← hrf2]; simp
    have h2_x14 : rf2.get .x14 = u2 * u1 := by rw [← hrf2]; simp [h1_x14]
    have h2_u2  : rf2.get .x13 = u2 := by rw [← hrf2]; simp [h1_u2]
    have h2_v1  : rf2.get .x27 = v1 := by rw [← hrf2]; simp [h1_v1]
    have h2_v2  : rf2.get .x8  = v2 := by rw [← hrf2]; simp [h1_v2]
    have h2_r1  : rf2.get .x6  = r1 := by rw [← hrf2]; simp [h1_r1]
    have h2_q2  : rf2.get .x15 = q2 := by rw [← hrf2]; simp [h1_q2]
    have h2_r2  : rf2.get .x9  = r2 := by rw [← hrf2]; simp [h1_r2]
    have h2_u1  : rf2.get .x26 = u1 := by rw [← hrf2]; simp [h1_u1]
    have h2_q1  : rf2.get .x5  = q1 := by rw [← hrf2]; simp [h1_q1]
    have s2 := kraken_add32_step c1_3core_matmul_img 0x0bcc#32 0x0bd4 rf2 .x14 .x14 .x3 _ _
      h2_x14 h2_x3 (by decide) rfl (by decide) (by decide) rfl
    generalize hrf3 : rf2.set .x14 (u2 * u1 + v2 * q1) = rf3 at s2
    have h3_x14 : rf3.get .x14 = u2 * u1 + v2 * q1 := by rw [← hrf3]; simp
    have h3_u2  : rf3.get .x13 = u2 := by rw [← hrf3]; simp [h2_u2]
    have h3_v1  : rf3.get .x27 = v1 := by rw [← hrf3]; simp [h2_v1]
    have h3_v2  : rf3.get .x8  = v2 := by rw [← hrf3]; simp [h2_v2]
    have h3_r1  : rf3.get .x6  = r1 := by rw [← hrf3]; simp [h2_r1]
    have h3_q2  : rf3.get .x15 = q2 := by rw [← hrf3]; simp [h2_q2]
    have h3_r2  : rf3.get .x9  = r2 := by rw [← hrf3]; simp [h2_r2]
    have h3_u1  : rf3.get .x26 = u1 := by rw [← hrf3]; simp [h2_u1]
    have h3_q1  : rf3.get .x5  = q1 := by rw [← hrf3]; simp [h2_q1]
    have s3 := kraken_mul32_step c1_3core_matmul_img 0x0bcc#32 0x0bd8 rf3 .x3 .x13 .x27 u2 v1
      h3_u2 h3_v1 (by decide) rfl (by decide) (by decide) rfl
    generalize hrf4 : rf3.set .x3 (u2 * v1) = rf4 at s3
    have h4_x3  : rf4.get .x3  = u2 * v1 := by rw [← hrf4]; simp
    have h4_x14 : rf4.get .x14 = u2 * u1 + v2 * q1 := by rw [← hrf4]; simp [h3_x14]
    have h4_v2  : rf4.get .x8  = v2 := by rw [← hrf4]; simp [h3_v2]
    have h4_r1  : rf4.get .x6  = r1 := by rw [← hrf4]; simp [h3_r1]
    have h4_q2  : rf4.get .x15 = q2 := by rw [← hrf4]; simp [h3_q2]
    have h4_v1  : rf4.get .x27 = v1 := by rw [← hrf4]; simp [h3_v1]
    have h4_r2  : rf4.get .x9  = r2 := by rw [← hrf4]; simp [h3_r2]
    have h4_u1  : rf4.get .x26 = u1 := by rw [← hrf4]; simp [h3_u1]
    have h4_q1  : rf4.get .x5  = q1 := by rw [← hrf4]; simp [h3_q1]
    have s4 := kraken_mul32_step c1_3core_matmul_img 0x0bcc#32 0x0bdc rf4 .x4 .x8 .x6 v2 r1
      h4_v2 h4_r1 (by decide) rfl (by decide) (by decide) rfl
    generalize hrf5 : rf4.set .x4 (v2 * r1) = rf5 at s4
    have h5_x4  : rf5.get .x4  = v2 * r1 := by rw [← hrf5]; simp
    have h5_x3  : rf5.get .x3  = u2 * v1 := by rw [← hrf5]; simp [h4_x3]
    have h5_x14 : rf5.get .x14 = u2 * u1 + v2 * q1 := by rw [← hrf5]; simp [h4_x14]
    have h5_q2  : rf5.get .x15 = q2 := by rw [← hrf5]; simp [h4_q2]
    have h5_v1  : rf5.get .x27 = v1 := by rw [← hrf5]; simp [h4_v1]
    have h5_r2  : rf5.get .x9  = r2 := by rw [← hrf5]; simp [h4_r2]
    have h5_r1  : rf5.get .x6  = r1 := by rw [← hrf5]; simp [h4_r1]
    have h5_u1  : rf5.get .x26 = u1 := by rw [← hrf5]; simp [h4_u1]
    have h5_q1  : rf5.get .x5  = q1 := by rw [← hrf5]; simp [h4_q1]
    have s5 := kraken_add32_step c1_3core_matmul_img 0x0bcc#32 0x0be0 rf5 .x3 .x3 .x4 _ _
      h5_x3 h5_x4 (by decide) rfl (by decide) (by decide) rfl
    generalize hrf6 : rf5.set .x3 (u2 * v1 + v2 * r1) = rf6 at s5
    have h6_x3  : rf6.get .x3  = u2 * v1 + v2 * r1 := by rw [← hrf6]; simp
    have h6_x14 : rf6.get .x14 = u2 * u1 + v2 * q1 := by rw [← hrf6]; simp [h5_x14]
    have h6_q2  : rf6.get .x15 = q2 := by rw [← hrf6]; simp [h5_q2]
    have h6_v1  : rf6.get .x27 = v1 := by rw [← hrf6]; simp [h5_v1]
    have h6_r2  : rf6.get .x9  = r2 := by rw [← hrf6]; simp [h5_r2]
    have h6_r1  : rf6.get .x6  = r1 := by rw [← hrf6]; simp [h5_r1]
    have h6_u1  : rf6.get .x26 = u1 := by rw [← hrf6]; simp [h5_u1]
    have h6_q1  : rf6.get .x5  = q1 := by rw [← hrf6]; simp [h5_q1]
    have s6 := kraken_mul32_step c1_3core_matmul_img 0x0bcc#32 0x0be4 rf6 .x4 .x15 .x27 q2 v1
      h6_q2 h6_v1 (by decide) rfl (by decide) (by decide) rfl
    generalize hrf7 : rf6.set .x4 (q2 * v1) = rf7 at s6
    have h7_x4  : rf7.get .x4  = q2 * v1 := by rw [← hrf7]; simp
    have h7_r2  : rf7.get .x9  = r2 := by rw [← hrf7]; simp [h6_r2]
    have h7_r1  : rf7.get .x6  = r1 := by rw [← hrf7]; simp [h6_r1]
    have h7_q2  : rf7.get .x15 = q2 := by rw [← hrf7]; simp [h6_q2]
    have h7_u1  : rf7.get .x26 = u1 := by rw [← hrf7]; simp [h6_u1]
    have h7_q1  : rf7.get .x5  = q1 := by rw [← hrf7]; simp [h6_q1]
    have h7_x14 : rf7.get .x14 = u2 * u1 + v2 * q1 := by rw [← hrf7]; simp [h6_x14]
    have h7_x3  : rf7.get .x3  = u2 * v1 + v2 * r1 := by rw [← hrf7]; simp [h6_x3]
    have h7_v1  : rf7.get .x27 = v1 := by rw [← hrf7]; simp [h6_v1]
    have s7 := kraken_mul32_step c1_3core_matmul_img 0x0bcc#32 0x0be8 rf7 .x6 .x9 .x6 r2 r1
      h7_r2 h7_r1 (by decide) rfl (by decide) (by decide) rfl
    generalize hrf8 : rf7.set .x6 (r2 * r1) = rf8 at s7
    have h8_x6  : rf8.get .x6  = r2 * r1 := by rw [← hrf8]; simp
    have h8_x4  : rf8.get .x4  = q2 * v1 := by rw [← hrf8]; simp [h7_x4]
    have h8_q2  : rf8.get .x15 = q2 := by rw [← hrf8]; simp [h7_q2]
    have h8_u1  : rf8.get .x26 = u1 := by rw [← hrf8]; simp [h7_u1]
    have h8_r2  : rf8.get .x9  = r2 := by rw [← hrf8]; simp [h7_r2]
    have h8_q1  : rf8.get .x5  = q1 := by rw [← hrf8]; simp [h7_q1]
    have h8_x14 : rf8.get .x14 = u2 * u1 + v2 * q1 := by rw [← hrf8]; simp [h7_x14]
    have h8_x3  : rf8.get .x3  = u2 * v1 + v2 * r1 := by rw [← hrf8]; simp [h7_x3]
    have h8_v1  : rf8.get .x27 = v1 := by rw [← hrf8]; simp [h7_v1]
    have s8 := kraken_add32_step c1_3core_matmul_img 0x0bcc#32 0x0bec rf8 .x6 .x6 .x4 _ _
      h8_x6 h8_x4 (by decide) rfl (by decide) (by decide) rfl
    generalize hrf9 : rf8.set .x6 (r2 * r1 + q2 * v1) = rf9 at s8
    have h9_x6  : rf9.get .x6  = r2 * r1 + q2 * v1 := by rw [← hrf9]; simp
    have h9_q2  : rf9.get .x15 = q2 := by rw [← hrf9]; simp [h8_q2]
    have h9_u1  : rf9.get .x26 = u1 := by rw [← hrf9]; simp [h8_u1]
    have h9_r2  : rf9.get .x9  = r2 := by rw [← hrf9]; simp [h8_r2]
    have h9_q1  : rf9.get .x5  = q1 := by rw [← hrf9]; simp [h8_q1]
    have h9_x14 : rf9.get .x14 = u2 * u1 + v2 * q1 := by rw [← hrf9]; simp [h8_x14]
    have h9_x3  : rf9.get .x3  = u2 * v1 + v2 * r1 := by rw [← hrf9]; simp [h8_x3]
    have h9_v1  : rf9.get .x27 = v1 := by rw [← hrf9]; simp [h8_v1]
    have s9 := kraken_mul32_step c1_3core_matmul_img 0x0bcc#32 0x0bf0 rf9 .x4 .x15 .x26 q2 u1
      h9_q2 h9_u1 (by decide) rfl (by decide) (by decide) rfl
    generalize hrf10 : rf9.set .x4 (q2 * u1) = rf10 at s9
    have h10_x4  : rf10.get .x4  = q2 * u1 := by rw [← hrf10]; simp
    have h10_r2  : rf10.get .x9  = r2 := by rw [← hrf10]; simp [h9_r2]
    have h10_q1  : rf10.get .x5  = q1 := by rw [← hrf10]; simp [h9_q1]
    have h10_x6  : rf10.get .x6  = r2 * r1 + q2 * v1 := by rw [← hrf10]; simp [h9_x6]
    have h10_x14 : rf10.get .x14 = u2 * u1 + v2 * q1 := by rw [← hrf10]; simp [h9_x14]
    have h10_x3  : rf10.get .x3  = u2 * v1 + v2 * r1 := by rw [← hrf10]; simp [h9_x3]
    have h10_u1  : rf10.get .x26 = u1 := by rw [← hrf10]; simp [h9_u1]
    have h10_v1  : rf10.get .x27 = v1 := by rw [← hrf10]; simp [h9_v1]
    have s10 := kraken_mul32_step c1_3core_matmul_img 0x0bcc#32 0x0bf4 rf10 .x5 .x9 .x5 r2 q1
      h10_r2 h10_q1 (by decide) rfl (by decide) (by decide) rfl
    generalize hrf11 : rf10.set .x5 (r2 * q1) = rf11 at s10
    have h11_x5  : rf11.get .x5  = r2 * q1 := by rw [← hrf11]; simp
    have h11_x4  : rf11.get .x4  = q2 * u1 := by rw [← hrf11]; simp [h10_x4]
    have h11_x6  : rf11.get .x6  = r2 * r1 + q2 * v1 := by rw [← hrf11]; simp [h10_x6]
    have h11_x14 : rf11.get .x14 = u2 * u1 + v2 * q1 := by rw [← hrf11]; simp [h10_x14]
    have h11_x3  : rf11.get .x3  = u2 * v1 + v2 * r1 := by rw [← hrf11]; simp [h10_x3]
    have h11_u1  : rf11.get .x26 = u1 := by rw [← hrf11]; simp [h10_u1]
    have h11_v1  : rf11.get .x27 = v1 := by rw [← hrf11]; simp [h10_v1]
    have s11 := kraken_add16_step c1_3core_matmul_img 0x0bcc#32 0x0bf8 rf11 .x5 .x5 .x4 _ _
      h11_x5 h11_x4 (by decide) rfl (by decide) (by decide) rfl
    generalize hrf12 : rf11.set .x5 (r2 * q1 + q2 * u1) = rf12 at s11
    have h12_x5  : rf12.get .x5  = r2 * q1 + q2 * u1 := by rw [← hrf12]; simp
    have h12_x6  : rf12.get .x6  = r2 * r1 + q2 * v1 := by rw [← hrf12]; simp [h11_x6]
    have h12_x14 : rf12.get .x14 = u2 * u1 + v2 * q1 := by rw [← hrf12]; simp [h11_x14]
    have h12_x3  : rf12.get .x3  = u2 * v1 + v2 * r1 := by rw [← hrf12]; simp [h11_x3]
    have h12_u1  : rf12.get .x26 = u1 := by rw [← hrf12]; simp [h11_u1]
    have h12_v1  : rf12.get .x27 = v1 := by rw [← hrf12]; simp [h11_v1]
    have s12 := kraken_add16_step c1_3core_matmul_img 0x0bcc#32 0x0bfa rf12 .x8 .x0 .x14 0#32 _
      rfl h12_x14 (by decide) rfl (by decide) (by decide) rfl
    generalize hrf13 : rf12.set .x8 (0#32 + (u2 * u1 + v2 * q1)) = rf13 at s12
    have h13_x8  : rf13.get .x8  = u2 * u1 + v2 * q1 := by rw [← hrf13]; simp
    have h13_x3  : rf13.get .x3  = u2 * v1 + v2 * r1 := by rw [← hrf13]; simp [h12_x3]
    have h13_x5  : rf13.get .x5  = r2 * q1 + q2 * u1 := by rw [← hrf13]; simp [h12_x5]
    have h13_x6  : rf13.get .x6  = r2 * r1 + q2 * v1 := by rw [← hrf13]; simp [h12_x6]
    have h13_u1  : rf13.get .x26 = u1 := by rw [← hrf13]; simp [h12_u1]
    have h13_v1  : rf13.get .x27 = v1 := by rw [← hrf13]; simp [h12_v1]
    have s13 := kraken_add16_step c1_3core_matmul_img 0x0bcc#32 0x0bfc rf13 .x9 .x0 .x3 0#32 _
      rfl h13_x3 (by decide) rfl (by decide) (by decide) rfl
    generalize hrf14 : rf13.set .x9 (0#32 + (u2 * v1 + v2 * r1)) = rf14 at s13
    refine ⟨rf14,
      .step _ _ s0 fun _ h => h ▸ .step _ _ s1 fun _ h => h ▸ .step _ _ s2 fun _ h => h ▸
      .step _ _ s3 fun _ h => h ▸ .step _ _ s4 fun _ h => h ▸ .step _ _ s5 fun _ h => h ▸
      .step _ _ s6 fun _ h => h ▸ .step _ _ s7 fun _ h => h ▸ .step _ _ s8 fun _ h => h ▸
      .step _ _ s9 fun _ h => h ▸ .step _ _ s10 fun _ h => h ▸ .step _ _ s11 fun _ h => h ▸
      .step _ _ s12 fun _ h => h ▸ .step _ _ s13 fun _ h => h ▸ .done _ ⟨rfl, rfl⟩,
      by rw [← hrf14]; simp [h13_x8],
      by rw [← hrf14]; simp,
      by rw [← hrf14]; simp [h13_x5],
      by rw [← hrf14]; simp [h13_x6],
      by rw [← hrf14]; simp [h13_u1],
      by
        rw [← hrf14]
        simp [h13_v1]⟩
  obtain ⟨rf14, hev, hx8, hx9, hx5, hx6, hx26, hx27⟩ :=
    run c.toScratchRegFile h0_u1 h0_v1 h0_q1 h0_r1 h0_u2 h0_v2 h0_q2 h0_r2
  obtain ⟨n, c', sh', ks', hrun, hsteps, hrel', _, rfl, _, _,
    hfif, hgp, hevb, hfev, hflt, hirq, him⟩ :=
    bioCore_runs_of_kraken_scratch_eventually_anyEnv hrel0 c1_3core_matmul_pure hev
  have hpc' : c'.pc = 0x0bfe#32 := by
    have h := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) hrel'.pcEq
    rw [int64_setWidth32_zeroExtend_c] at h
    exact h.symm
  exact ⟨n, c', sh', hrun, hsteps, hpc', hrel'.notTrapped, hrel'.noPending,
    (hrel'.regsEq .x8 (by decide)).symm.trans hx8,
    (hrel'.regsEq .x9 (by decide)).symm.trans hx9,
    (hrel'.regsEq .x5 (by decide)).symm.trans hx5,
    (hrel'.regsEq .x6 (by decide)).symm.trans hx6,
    hrel'.x26Eq.symm.trans hx26, hrel'.x27Eq.symm.trans hx27,
    hfif, hgp, hevb, hfev, hflt, hirq, him⟩

/-- **Core 1 SafeGCD `rem == 0` Causal FIFO Ordering (`0x0f3e..0x0f46`):**
Pushes `(u, v)` to `FIFO2` (`x18`) **strictly before** pushing `(u, v)` to `FIFO0` (`x16`). -/
theorem c1_3core_safegcd_uv_fifo_order (c : BioCoreState) (sh : BioSharedState)
    (e0 e1 e2 e3 : BioCoreEnv)
    (hload : bioImageLoaded x25519_3core_c1 (sh.imems.get 1))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0f3e#32)
    (hw2 : (sh.fifos.get 2).entries.length + 2 ≤ bioFifoDepth)
    (hw0 : (sh.fifos.get 0).entries.length + 2 ≤ bioFifoDepth) :
    let f2' := ((sh.fifos.get 2).push c.regs.X8).push c.regs.X9
    let f0' := ((sh.fifos.get 0).push c.regs.X8).push c.regs.X9
    let sh' := { sh with fifos := (sh.fifos.set 2 f2').set 0 f0' }
    BioCoreSteps 1 4 c sh { c with pc := 0x0f46#32 } sh' := by
  have hw975 := bioImageLoaded_readWord_of_getWord hload 975 0x89223141#32 (by decide)
  have hw976 := bioImageLoaded_readWord_of_getWord hload 976 0x88228926#32 (by decide)
  have hw977 := bioImageLoaded_readWord_of_getWord hload 977 0x46928826#32 (by decide)
  have hwr2a : (sh.fifos.get 2).writable = true := by
    unfold BioFifo.writable
    simp only [decide_eq_true_eq]
    omega
  have hpushLen : ∀ (f : BioFifo) (v : BitVec 32), f.entries.length < bioFifoDepth →
      (f.push v).entries.length = f.entries.length + 1 := fun f v h => by
    unfold BioFifo.push BioFifo.writable
    simp [h]
  let sh1 := { sh with fifos := sh.fifos.set 2 ((sh.fifos.get 2).push c.regs.X8) }
  have hs0 : stepCore 1 c sh e0 = ({ c with pc := 0x0f40#32 }, sh1, .stepped) := by
    have hf : bioFetchHalf 1 sh (c.pc &&& ~~~1#32) = (0x89223141#32).extractLsb' 16 16 := by
      rw [hpc]
      exact bioFetchHalf_of_word2 1 sh (0x0f3e#32 &&& ~~~1#32) 975#10 _ (by decide) rfl rfl hw975
    have hdec : bioDecode (bioFetchHalf 1 sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 1 sh (c.pc &&& ~~~1#32)) =
        some ⟨⟨.ADD .x18 .x0 .x8⟩, 2, .x0, .x8, true, true, some .x18⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 1 c sh e0 hnt hnp hdec (by decide)]
    dsimp only
    refine Eq.trans (stepCoreCleanOp_cmv_pushFifo_ok 1 c sh e0 2 .x8 2 (by decide) hwr2a)
      (by simp [hpc, sh1, BioRegs.get])
  have hwr2b : (sh1.fifos.get 2).writable = true := by
    unfold BioFifo.writable
    simp only [sh1, Vec4.get_set_same, decide_eq_true_eq]
    rw [hpushLen _ _ (by omega)]
    omega
  let sh2 := { sh1 with fifos := sh1.fifos.set 2 ((sh1.fifos.get 2).push c.regs.X9) }
  have hs1 : stepCore 1 { c with pc := 0x0f40#32 } sh1 e1 = ({ c with pc :=
    0x0f42#32 }, sh2, .stepped) := by
    have hf : bioFetchHalf 1 sh1 (0x0f40#32 &&& ~~~1#32) = (0x88228926#32).extractLsb' 0 16 :=
      bioFetchHalf_of_word0 1 sh1 (0x0f40#32 &&& ~~~1#32) 976#10 _ (by decide) rfl rfl hw976
    have hdec : bioDecode (bioFetchHalf 1 sh1 (0x0f40#32 &&& ~~~1#32))
        (bioFetchWord32 1 sh1 (0x0f40#32 &&& ~~~1#32)) =
        some ⟨⟨.ADD .x18 .x0 .x9⟩, 2, .x0, .x9, true, true, some .x18⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 1 { c with pc :=
      0x0f40#32 } sh1 e1 hnt hnp hdec (by decide)]
    dsimp only
    exact (stepCoreCleanOp_cmv_pushFifo_ok 1 { c with pc :=
      0x0f40#32 } sh1 e1 2 .x9 2 (by decide) hwr2b).trans (by
      simp +zetaDelta only [BioRegs.get]
      rfl)
  have hwr0a : (sh2.fifos.get 0).writable = true := by
    unfold BioFifo.writable
    dsimp only [sh2, sh1]
    rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
    simp only [decide_eq_true_eq]
    omega
  let sh3 := { sh2 with fifos := sh2.fifos.set 0 ((sh2.fifos.get 0).push c.regs.X8) }
  have hs2 : stepCore 1 { c with pc := 0x0f42#32 } sh2 e2 = ({ c with pc :=
    0x0f44#32 }, sh3, .stepped) := by
    have hf : bioFetchHalf 1 sh2 (0x0f42#32 &&& ~~~1#32) = (0x88228926#32).extractLsb' 16 16 :=
      bioFetchHalf_of_word2 1 sh2 (0x0f42#32 &&& ~~~1#32) 976#10 _ (by decide) rfl rfl hw976
    have hdec : bioDecode (bioFetchHalf 1 sh2 (0x0f42#32 &&& ~~~1#32))
        (bioFetchWord32 1 sh2 (0x0f42#32 &&& ~~~1#32)) =
        some ⟨⟨.ADD .x16 .x0 .x8⟩, 2, .x0, .x8, true, true, some .x16⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 1 { c with pc :=
      0x0f42#32 } sh2 e2 hnt hnp hdec (by decide)]
    dsimp only
    exact (stepCoreCleanOp_cmv_pushFifo_ok 1 { c with pc :=
      0x0f42#32 } sh2 e2 0 .x8 2 (by decide) hwr0a).trans (by
      simp +zetaDelta only [BioRegs.get]
      rfl)
  have hwr0b : (sh3.fifos.get 0).writable = true := by
    unfold BioFifo.writable
    dsimp only [sh3, sh2, sh1]
    rw [Vec4.get_set_same, Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
    simp only [decide_eq_true_eq]
    rw [hpushLen _ _ (by omega)]
    omega
  let sh4 := { sh3 with fifos := sh3.fifos.set 0 ((sh3.fifos.get 0).push c.regs.X9) }
  have hs3 : stepCore 1 { c with pc := 0x0f44#32 } sh3 e3 = ({ c with pc :=
    0x0f46#32 }, sh4, .stepped) := by
    have hf : bioFetchHalf 1 sh3 (0x0f44#32 &&& ~~~1#32) = (0x46928826#32).extractLsb' 0 16 :=
      bioFetchHalf_of_word0 1 sh3 (0x0f44#32 &&& ~~~1#32) 977#10 _ (by decide) rfl rfl hw977
    have hdec : bioDecode (bioFetchHalf 1 sh3 (0x0f44#32 &&& ~~~1#32))
        (bioFetchWord32 1 sh3 (0x0f44#32 &&& ~~~1#32)) =
        some ⟨⟨.ADD .x16 .x0 .x9⟩, 2, .x0, .x9, true, true, some .x16⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 1 { c with pc :=
      0x0f44#32 } sh3 e3 hnt hnp hdec (by decide)]
    dsimp only
    exact (stepCoreCleanOp_cmv_pushFifo_ok 1 { c with pc :=
      0x0f44#32 } sh3 e3 0 .x9 2 (by decide) hwr0b).trans (by
      simp +zetaDelta only [BioRegs.get]
      rfl)
  have hshEq : sh4 = { sh with
      fifos := (sh.fifos.set 2 (((sh.fifos.get 2).push c.regs.X8).push c.regs.X9)).set 0
        (((sh.fifos.get 0).push c.regs.X8).push c.regs.X9) } := by
    dsimp only [sh4, sh3, sh2, sh1]
    rcases sh with ⟨⟨f0, f1, f2, f3⟩, _, _, _, _, _, _, _⟩
    rfl
  dsimp only
  rw [← hshEq]
  exact .step e0 hs0 (.step e1 hs1 (.step e2 hs2 (bioCoreSteps_single hs3)))

/-- **Core 1 Permanent Park Loop (`0x0f58: c.j 0`):** zero shared side effects forever. -/
theorem c1_3core_park_loop_step (c : BioCoreState) (sh : BioSharedState) (e : BioCoreEnv)
    (hload : bioImageLoaded x25519_3core_c1 (sh.imems.get 1))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0f58#32) :
    stepCore 1 c sh e = (c, sh, .stepped) := by
  have hw982 := bioImageLoaded_readWord_of_getWord hload 982 0x0001a001#32 (by decide)
  have hf : bioFetchHalf 1 sh (c.pc &&& ~~~1#32) = (0x0001a001#32).extractLsb' 0 16 := by
    rw [hpc]
    exact bioFetchHalf_of_word0 1 sh (0x0f58#32 &&& ~~~1#32) 982#10 _ (by decide) rfl rfl hw982
  have hdec : bioDecode (bioFetchHalf 1 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 1 sh (c.pc &&& ~~~1#32)) =
      some ⟨⟨.JAL .x0 (.int64 0)⟩, 2, .x0, .x0, false, false, none⟩ := by
    rw [hf, bioDecode_rvc _ _ rfl]
    rfl
  rw [stepCore_eq_clean_of_wellFormed 1 c sh e hnt hnp hdec (by decide)]
  dsimp only
  rw [stepCoreCleanOp_jal_x0]
  cases c
  simp_all

end

/-! ## 4. Core 2 (`x25519_3core_c2`) Assembly-Level Symbolic Proofs -/

private def c2_3core_freeze_img : ByteArray :=
  bioHalfwordsToBytes [4353#16, 36102#16]

private theorem c2_3core_freeze_img_eq :
    bioHalfwordsToBytes (bioImageSliceHws x25519_3core_c2 0x0e4e 0x0e52) = c2_3core_freeze_img :=
  congrArg bioHalfwordsToBytes
    (show bioImageSliceHws x25519_3core_c2 0x0e4e 0x0e52 = [4353#16, 36102#16] from rfl)

private theorem c2_3core_freeze_prologue_pure :
    BioImagePureRv32eScratch c2_3core_freeze_img 0x0e4e#32 :=
  bioImagePureRv32eScratch_of_check rfl (by decide)

public section

/-- **Core 2 `_start -> main` (`0x0000 -> 0x0a68`, lifted internally via `KrakenBridgeScratch`).**
-/
theorem c2_3core_start_to_main (c : BioCoreState) (sh : BioSharedState)
    (hload : bioImageLoaded x25519_3core_c2 (sh.imems.get 2))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32) :
    ∃ n c' sh',
      (∀ envs : List BioCoreEnv, envs.length = n → bioCoreRunEnvs 2 c sh envs = (c', sh')) ∧
      BioCoreSteps 2 n c sh c' sh' ∧
      c'.pc = 0x0a68#32 ∧ c'.regs.X2 = 0x1000#32 ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      PureComputeSharedFrame 2 sh sh' :=
  bioCore_exec_start_via_kraken_scratch 2 x25519_3core_c2 2660 c sh hload
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) hnt hnp hpc

/-- **Core 2 `fe_mul_mem` Zero `x18` Self-Push Bypass (`0x0020 -> 0x0036`).** -/
theorem c2_3core_fe_mul_mem_bypasses_x18 (c : BioCoreState) (sh : BioSharedState) (e : BioCoreEnv)
    (hload : bioImageLoaded x25519_3core_c2 (sh.imems.get 2))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0020#32) :
    stepCore 2 c sh e = ({ c with pc := 0x0036#32 }, sh, .stepped) := by
  have hw8 := bioImageLoaded_readWord_of_getWord hload 8 0x0001a819#32 (by decide)
  have hf : bioFetchHalf 2 sh (c.pc &&& ~~~1#32) = (0x0001a819#32).extractLsb' 0 16 := by
    rw [hpc]
    exact bioFetchHalf_of_word0 2 sh (0x0020#32 &&& ~~~1#32) 8#10 _ (by decide) rfl rfl hw8
  have hdec : bioDecode (bioFetchHalf 2 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 2 sh (c.pc &&& ~~~1#32)) =
      some ⟨⟨.JAL .x0 (.int64 22)⟩, 2, .x0, .x0, false, false, none⟩ := by
    rw [hf, bioDecode_rvc _ _ rfl]
    rfl
  rw [stepCore_eq_clean_of_wellFormed 2 c sh e hnt hnp hdec (by decide)]
  dsimp only
  rw [stepCoreCleanOp_jal_x0]
  simp [hpc]

/-- **Core 2 `CB[6] -> x19` Push + Alternating 2-Bit `bits 1 & 2 (2 <-> 4)` Set & Toggle.** -/
theorem c2_3core_cb6_push_and_ev12_set (c : BioCoreState) (sh : BioSharedState)
    (e0 e1 e2 : BioCoreEnv) (ev : BitVec 32)
    (hload : bioImageLoaded x25519_3core_c2 (sh.imems.get 2))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hw3 : (sh.fifos.get 3).writable = true) :
    let shPush := { sh with fifos := sh.fifos.set 3 ((sh.fifos.get 3).push c.regs.X14) }
    let cEv := { c with pc := 0x0c12#32, regs := { c.regs with X13 := ev } }
    let shEv := { shPush with eventBits := shPush.eventBits ||| ev.extractLsb' 0 24 }
    let cEv2 := { cEv with pc := 0x0c18#32, regs := { cEv.regs with X13 := ev ^^^ 6#32 } }
    (c.pc = 0x0c0c#32 → stepCore 2 c sh e0 = ({ c with pc := 0x0c0e#32 }, shPush, .stepped)) ∧
    stepCore 2 cEv shPush e1 = ({ cEv with pc := 0x0c14#32 }, shEv, .stepped) ∧
    stepCore 2 { cEv with pc := 0x0c14#32 } shEv e2 = (cEv2, shEv, .stepped) ∧
    BioCoreSteps 2 2 cEv shPush cEv2 shEv := by
  have hw771 := bioImageLoaded_readWord_of_getWord hload 771 0x000189ba#32 (by decide)
  have hw772 := bioImageLoaded_readWord_of_getWord hload 772 0x8e36469a#32 (by decide)
  have hw773 := bioImageLoaded_readWord_of_getWord hload 773 0x0066c693#32 (by decide)
  have hp : c.pc = 0x0c0c#32 →
      stepCore 2 c sh e0 =
        ({ c with pc := 0x0c0e#32 },
         { sh with fifos := sh.fifos.set 3 ((sh.fifos.get 3).push c.regs.X14) }, .stepped) := by
    intro hpc
    have hf : bioFetchHalf 2 sh (c.pc &&& ~~~1#32) = (0x000189ba#32).extractLsb' 0 16 := by
      rw [hpc]
      exact bioFetchHalf_of_word0 2 sh (0x0c0c#32 &&& ~~~1#32) 771#10 _ (by decide) rfl rfl hw771
    have hdec : bioDecode (bioFetchHalf 2 sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 2 sh (c.pc &&& ~~~1#32)) =
        some ⟨⟨.ADD .x19 .x0 .x14⟩, 2, .x0, .x14, true, true, some .x19⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 2 c sh e0 hnt hnp hdec (by decide)]
    dsimp only
    refine Eq.trans (stepCoreCleanOp_cmv_pushFifo_ok 2 c sh e0 3 .x14 2 (by decide) hw3)
      (by simp [hpc, BioRegs.get])
  let shPush := { sh with fifos := sh.fifos.set 3 ((sh.fifos.get 3).push c.regs.X14) }
  let cEv := { c with pc := 0x0c12#32, regs := { c.regs with X13 := ev } }
  let shEv := { shPush with eventBits := shPush.eventBits ||| ev.extractLsb' 0 24 }
  have hs1 : stepCore 2 cEv shPush e1 = ({ cEv with pc := 0x0c14#32 }, shEv, .stepped) := by
    have hf : bioFetchHalf 2 shPush (0x0c12#32 &&& ~~~1#32) = (0x8e36469a#32).extractLsb' 16 16 :=
      bioFetchHalf_of_word2 2 shPush (0x0c12#32 &&& ~~~1#32) 772#10 _ (by decide) rfl rfl hw772
    have hdec : bioDecode (bioFetchHalf 2 shPush (0x0c12#32 &&& ~~~1#32))
        (bioFetchWord32 2 shPush (0x0c12#32 &&& ~~~1#32)) =
        some ⟨⟨.ADD .x28 .x0 .x13⟩, 2, .x0, .x13, true, true, some .x28⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 2 cEv shPush e1 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_deviceWrite 2 cEv shPush e1 .x28 .x13 2 (by decide) rfl (by decide)]
    simp +zetaDelta only [BioRegs.get]
    rfl
  have hs2 : stepCore 2 { cEv with pc := 0x0c14#32 } shEv e2 =
      ({ cEv with pc := 0x0c18#32, regs := { cEv.regs with X13 :=
        ev ^^^ 6#32 } }, shEv, .stepped) := by
    have hf : bioFetchHalf 2 shEv (0x0c14#32 &&& ~~~1#32) = (0x0066c693#32).extractLsb' 0 16 :=
      bioFetchHalf_of_word0 2 shEv (0x0c14#32 &&& ~~~1#32) 773#10 _ (by decide) rfl rfl hw773
    have fw : bioFetchWord32 2 shEv (0x0c14#32 &&& ~~~1#32) = 0x0066c693#32 :=
      bioFetchWord32_of_aligned_word 2 shEv (0x0c14#32 &&& ~~~1#32) 773#10 _ (by decide) rfl rfl rfl
      hw773
    have hdec : bioDecode (bioFetchHalf 2 shEv (0x0c14#32 &&& ~~~1#32))
        (bioFetchWord32 2 shEv (0x0c14#32 &&& ~~~1#32)) =
        some ⟨⟨.XORI .x13 .x13 (.int64 6)⟩, 4, .x13, .x6, true, false, some .x13⟩ := by
      rw [hf, fw]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 2 { cEv with pc :=
      0x0c14#32 } shEv e2 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_xori_gpr 2 { cEv with pc :=
      0x0c14#32 } shEv e2 .x13 .x13 6 4 (by decide) (by decide) (by decide)]
    dsimp only
    rw [show ((0x0c14#32 &&& ~~~1#32) + 4#32 &&& ~~~1#32) = 0x0c18#32 by decide]
    simp [cEv, BioRegs.set, BioRegs.get]
  exact ⟨hp, hs1, hs2, .step e1 hs1 (bioCoreSteps_single hs2)⟩

/-- **Core 2 `fe_freeze` Scratch-GPR Prologue (`0x0e4e..0x0e52`, lifted via
`KrakenBridgeScratch`):**
Saves `ra` in scratch GPR `x26` (`core.gpioMask`) with zero shared-state side effects. -/
theorem c2_3core_fe_freeze_save_ra_x26 (c : BioCoreState) (sh : BioSharedState)
    (spVal raVal : BitVec 32)
    (hload : bioImageLoaded x25519_3core_c2 (sh.imems.get 2))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0e4e#32)
    (hsp : c.regs.X2 = spVal) (hra : c.regs.X1 = raVal) :
    ∃ n c' sh',
      (∀ envs : List BioCoreEnv, envs.length = n → bioCoreRunEnvs 2 c sh envs = (c', sh')) ∧
      BioCoreSteps 2 n c sh c' sh' ∧
      c'.pc = 0x0e52#32 ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.regs.X2 = spVal + BitVec.ofInt 32 (-32) ∧ c'.gpioMask = raVal ∧
      PureComputeSharedFrame 2 sh sh' := by
  have hcode : bioCodeMatchesImage 2 sh c2_3core_freeze_img 0x0e4e#32 :=
    c2_3core_freeze_img_eq ▸
      bioCodeMatchesImage_of_bioImageLoaded_fast 2 x25519_3core_c2 sh 0x0e4e 0x0e52 hload
        rfl rfl (by omega) (by decide) (by omega)
  let rf0 := c.toScratchRegFile
  let rf1 := rf0.set .x2 (spVal + BitVec.ofInt 32 (-32))
  let rf2 := rf1.set .x26 raVal
  let mk (rf : Kraken.RISCV.RegFile 32) (pc : Nat) : Kraken.RISCV.MachineState 32 :=
    ⟨{ regs := rf, dmem := ∅, csrs := {} }, Int64.ofNat pc⟩
  have hrel0 : BioKrakenRelScratch 2 c2_3core_freeze_img 0x0e4e#32 c sh (mk rf0 0x0e4e) :=
    ⟨⟨hnt, hnp, hpc ▸ rfl, hpc ▸ rfl,
      fun _ hr => c.toScratchRegFile_get_lt16 hr,
      fun _ _ hg => by
        dsimp only [mk] at hg
        simp [Std.ExtHashMap.get?_eq_getElem?] at hg,
      fun _ ha => by
        dsimp only [mk] at ha
        simp at ha,
      hcode,
      fun _ ha => by
        dsimp only [mk] at ha
        simp at ha⟩,
      c.toScratchRegFile_get_x26, c.toScratchRegFile_get_x27⟩
  have s0 : Kraken.RISCV.byteStep1 .rv32imc c2_3core_freeze_img 0x0e4e#32 (mk rf0 0x0e4e) (· =
    mk rf1 0x0e50) := by
    refine Kraken.RISCV.byteStep1_of_fetch16 (ins := ⟨.ADDI .x2 .x2 (.int64 (-32))⟩) rfl
      (show Kraken.RISCV.pcInImage 0x0e4e#32 c2_3core_freeze_img.size (Int64.ofNat 0x0e4e) by
        decide)
      (show (Int64.ofNat 0x0e4e).toUInt64.toNat % 2 = 0 from rfl)
      (show (Int64.ofNat 0x0e4e).toUInt64.toNat - (0x0e4e#32).toNat + 2 ≤ c2_3core_freeze_img.size
        by decide)
      (show Kraken.RISCV.decode16 .RV32 (Kraken.RISCV.readU16LE c2_3core_freeze_img ((Int64.ofNat
        0x0e4e).toUInt64.toNat - (0x0e4e#32).toNat)) = some ⟨.ADDI .x2 .x2 (.int64 (-32))⟩ by
        decide) ?_
    unfold Kraken.RISCV.execDecoded
    dsimp only [Kraken.RISCV.Instr.interp, Kraken.RISCV.Directive.interp,
      Kraken.RISCV.Operation.interp, Kraken.RISCV.MachineData.setReg,
      Kraken.RISCV.ConstExpr.interp!, Kraken.Effects.All, mk, rf1]
    rw [c.toScratchRegFile_get_lt16 (by decide)]
    dsimp only [BioRegs.get]
    rw [hsp]
    rfl
  have s1 : Kraken.RISCV.byteStep1 .rv32imc c2_3core_freeze_img 0x0e4e#32 (mk rf1 0x0e50) (· =
    mk rf2 0x0e52) := by
    have h1_x1 : rf1.get .x1 = raVal := by
      dsimp only [rf1, rf0]
      rw [Kraken.RISCV.RegFile.get_set_of_ne _ (by decide),
        c.toScratchRegFile_get_lt16 (by decide)]
      exact hra
    simpa [mk, rf2] using kraken_add16_step c2_3core_freeze_img 0x0e4e#32 0x0e50 rf1 .x26 .x0 .x1
      0#32 raVal rfl h1_x1 (by decide) rfl (by decide) (by decide) rfl
  have hev : Eventually (Kraken.RISCV.byteStep1 .rv32imc c2_3core_freeze_img 0x0e4e#32)
      (fun ks => ks.pc = Int64.ofNat 0x0e52 ∧ ks = mk rf2 0x0e52) (mk rf0 0x0e4e) :=
    .step _ _ s0 fun _ h => by
      rw [h]
      exact .step _ _ s1 fun _ h2 => by
        rw [h2]
        exact .done _ ⟨rfl, rfl⟩
  obtain ⟨n, c', sh', ks', hrun, hsteps, hrel', _, rfl, _, _,
    hfif, hgp, hevb, hfev, hflt, hirq, him⟩ :=
    bioCore_runs_of_kraken_scratch_eventually_anyEnv hrel0 c2_3core_freeze_prologue_pure hev
  have hpc' : c'.pc = 0x0e52#32 := by
    have h := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) hrel'.pcEq
    rw [int64_setWidth32_zeroExtend_c] at h
    exact h.symm
  have hx2' : c'.regs.X2 = spVal + BitVec.ofInt 32 (-32) := by
    have h := hrel'.regsEq .x2 (by decide)
    dsimp only [mk, rf2, rf1] at h
    rw [Kraken.RISCV.RegFile.get_set_of_ne _ (by decide),
        Kraken.RISCV.RegFile.get_set_same _ (by decide)] at h
    exact h.symm
  have hx26' : c'.gpioMask = raVal := by
    have h := hrel'.x26Eq
    dsimp only [mk, rf2] at h
    rw [Kraken.RISCV.RegFile.get_set_same _ (by decide)] at h
    exact h.symm
  exact ⟨n, c', sh', hrun, hsteps, hpc', hrel'.notTrapped, hrel'.noPending,
    hx2', hx26', hfif, hgp, hevb, hfev, hflt, hirq, him⟩

/-- **Core 2 Final C0 Ack (`0x0e22: mv x16, zero`) & Permanent Park (`0x0e24: c.j 0`).** -/
theorem c2_3core_ack_and_park (c : BioCoreState) (sh : BioSharedState) (e0 e1 : BioCoreEnv)
    (hload : bioImageLoaded x25519_3core_c2 (sh.imems.get 2))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0e22#32)
    (hw0 : (sh.fifos.get 0).writable = true) :
    let sh' := { sh with fifos := sh.fifos.set 0 ((sh.fifos.get 0).push 0#32) }
    stepCore 2 c sh e0 = ({ c with pc := 0x0e24#32 }, sh', .stepped) ∧
    stepCore 2 { c with pc := 0x0e24#32 } sh' e1 = ({ c with pc := 0x0e24#32 }, sh', .stepped) := by
  have hw904 := bioImageLoaded_readWord_of_getWord hload 904 0x4801fe03#32 (by decide)
  have hw905 := bioImageLoaded_readWord_of_getWord hload 905 0x818aa001#32 (by decide)
  let sh' := { sh with fifos := sh.fifos.set 0 ((sh.fifos.get 0).push 0#32) }
  have hs0 : stepCore 2 c sh e0 = ({ c with pc := 0x0e24#32 }, sh', .stepped) := by
    have hf : bioFetchHalf 2 sh (c.pc &&& ~~~1#32) = (0x4801fe03#32).extractLsb' 16 16 := by
      rw [hpc]
      exact bioFetchHalf_of_word2 2 sh (0x0e22#32 &&& ~~~1#32) 904#10 _ (by decide) rfl rfl hw904
    have hdec : bioDecode (bioFetchHalf 2 sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 2 sh (c.pc &&& ~~~1#32)) =
        some ⟨⟨.ADDI .x16 .x0 (.int64 0)⟩, 2, .x0, .x0, true, false, some .x16⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 2 c sh e0 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_li_dev 2 c sh e0 .x16 0 2 (by decide)
        (by
            unfold checkWriteBlock
            dsimp only
            exact ite_eq_left hw0)]
    simp [hpc, sh']
  have hs1 : stepCore 2 { c with pc := 0x0e24#32 } sh' e1 = ({ c with pc :=
    0x0e24#32 }, sh', .stepped) := by
    have hf : bioFetchHalf 2 sh' (0x0e24#32 &&& ~~~1#32) = (0x818aa001#32).extractLsb' 0 16 :=
      bioFetchHalf_of_word0 2 sh' (0x0e24#32 &&& ~~~1#32) 905#10 _ (by decide) rfl rfl hw905
    have hdec : bioDecode (bioFetchHalf 2 sh' (0x0e24#32 &&& ~~~1#32))
        (bioFetchWord32 2 sh' (0x0e24#32 &&& ~~~1#32)) =
        some ⟨⟨.JAL .x0 (.int64 0)⟩, 2, .x0, .x0, false, false, none⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 2 { c with pc :=
      0x0e24#32 } sh' e1 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_jal_x0]
    simp
  exact ⟨hs0, hs1⟩

/-! ## 5. Quartz 1,202-FF `qPicoRv32` Hardware Lifts (All 3 Cores) -/

theorem qPicoRv32_exec_x25519_3core_c0_start (q0 : PicoRv32State) (core0 : BioCoreState)
    (sh0 : BioSharedState) (rstInp : PicoRv32In) (envs : Nat → BioCoreEnv)
    (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys) (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0Dec : FetchNoQuantaRd q0.core.dec) (hrst : rstInp.resetn = 0#1)
    (hload : bioImageLoaded x25519_3core_c0 (sh0.imems.get 0)) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    let cRst := BioCoreState.reset core0
    let cFinal : BioCoreState := { cRst with pc := 0x0b58#32, regs := { cRst.regs with X2 :=
      0x1000#32 } }
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ 2 ∧ stepEnvs.length = 2 ∧ StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
      bioCoreSteps 0 cRst sh0 stepEnvs = (cFinal, sh0) ∧
      runPicoCoreStream 0 qRst sh0 envs readys t0 (1 + K) = (q', sh0) ∧
      CoreBoundaryRel 0 q' cFinal sh0 :=
  qPicoRv32_exec_start_trampoline 0 x25519_3core_c0 q0 core0 sh0 rstInp envs readys t0
    0x3550006f#32 2900 0x0b58#32 hlive hregs0 hnqr0Dec hrst hload (by decide) (by decide)
    ⟨_, rfl, by decide, rfl, rfl⟩ ⟨by decide, by decide⟩
    (LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.noQuantaRdAt_of_local_word 0 sh0 2
      0x4d785d54#32 (by omega)
      (bioImageLoaded_readWord_of_getWord hload 2 0x4d785d54#32 (by decide))
      (by decide) (by decide)) rfl

theorem qPicoRv32_exec_x25519_3core_c1_start (q0 : PicoRv32State) (core0 : BioCoreState)
    (sh0 : BioSharedState) (rstInp : PicoRv32In) (envs : Nat → BioCoreEnv)
    (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys) (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0Dec : FetchNoQuantaRd q0.core.dec) (hrst : rstInp.resetn = 0#1)
    (hload : bioImageLoaded x25519_3core_c1 (sh0.imems.get 1)) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    let cRst := BioCoreState.reset core0
    let cFinal : BioCoreState := { cRst with pc := 0x0c04#32, regs := { cRst.regs with X2 :=
      0x1000#32 } }
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ 2 ∧ stepEnvs.length = 2 ∧ StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
      bioCoreSteps 1 cRst sh0 stepEnvs = (cFinal, sh0) ∧
      runPicoCoreStream 1 qRst sh0 envs readys t0 (1 + K) = (q', sh0) ∧
      CoreBoundaryRel 1 q' cFinal sh0 :=
  qPicoRv32_exec_start_trampoline 1 x25519_3core_c1 q0 core0 sh0 rstInp envs readys t0
    0x4010006f#32 3072 0x0c04#32 hlive hregs0 hnqr0Dec hrst hload (by decide) (by decide)
    ⟨_, rfl, by decide, rfl, rfl⟩ ⟨by decide, by decide⟩
    (LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.noQuantaRdAt_of_local_word 1 sh0 2
      0xfc810113#32 (by omega)
      (bioImageLoaded_readWord_of_getWord hload 2 0xfc810113#32 (by decide))
      (by decide) (by decide)) rfl

theorem qPicoRv32_exec_x25519_3core_c2_start (q0 : PicoRv32State) (core0 : BioCoreState)
    (sh0 : BioSharedState) (rstInp : PicoRv32In) (envs : Nat → BioCoreEnv)
    (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys) (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0Dec : FetchNoQuantaRd q0.core.dec) (hrst : rstInp.resetn = 0#1)
    (hload : bioImageLoaded x25519_3core_c2 (sh0.imems.get 2)) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    let cRst := BioCoreState.reset core0
    let cFinal : BioCoreState := { cRst with pc := 0x0a68#32, regs := { cRst.regs with X2 :=
      0x1000#32 } }
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ 2 ∧ stepEnvs.length = 2 ∧ StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
      bioCoreSteps 2 cRst sh0 stepEnvs = (cFinal, sh0) ∧
      runPicoCoreStream 2 qRst sh0 envs readys t0 (1 + K) = (q', sh0) ∧
      CoreBoundaryRel 2 q' cFinal sh0 :=
  qPicoRv32_exec_start_trampoline 2 x25519_3core_c2 q0 core0 sh0 rstInp envs readys t0
    0x2650006f#32 2660 0x0a68#32 hlive hregs0 hnqr0Dec hrst hload (by decide) (by decide)
    ⟨_, rfl, by decide, rfl, rfl⟩ ⟨by decide, by decide⟩
    (LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.noQuantaRdAt_of_local_word 2 sh0 2
      0xfc410113#32 (by omega)
      (bioImageLoaded_readWord_of_getWord hload 2 0xfc410113#32 (by decide))
      (by decide) (by decide)) rfl

/-! ## 6. Per-Core Uniform-PC / Fixed-Step-Count CT Witness (`x25519_3core`) -/

/-- **Per-Core Uniform-PC CT for `x25519_3bio`:**
Core 0's swap-mask forwarding (`0x0bdc, 0x0bde, 0x0be0`) follows the exact 3-step
secret-independent PC schedule for ANY two secret swap masks `a2₁, a2₂ : BitVec 32`. -/
theorem c0_3core_swap_mask_uniform_pc_ct (c1 c2 : BioCoreState) (sh : BioSharedState)
    (envs : Fin 3 → BioCoreEnv)
    (hload : bioImageLoaded x25519_3core_c0 (sh.imems.get 0))
    (ht1 : c1.trapped = false) (hp1 : c1.pendingWb = none) (hpc1 : c1.pc = 0x0bdc#32)
    (ht2 : c2.trapped = false) (hp2 : c2.pendingWb = none) (hpc2 : c2.pc = 0x0bdc#32)
    (hw1 : (sh.fifos.get 1).writable = true) (hr0 : (sh.fifos.get 0).readable = true)
    (hw2 : (sh.fifos.get 2).writable = true) :
    let pcs : Fin 3 → BitVec 32 := fun i =>
      match i.val with | 0 => 0x0bdc#32 | 1 => 0x0bde#32 | _ => 0x0be0#32
    UniformPcCoreRun 0 3 pcs envs c1 sh ∧ UniformPcCoreRun 0 3 pcs envs c2 sh := by
  have mkRun : ∀ (c : BioCoreState), c.trapped = false → c.pendingWb = none → c.pc = 0x0bdc#32 →
      UniformPcCoreRun 0 3
        (fun i => match i.val with | 0 => 0x0bdc#32 | 1 => 0x0bde#32 | _ => 0x0be0#32)
        envs c sh :=
    fun c ht hp hpc => by
      have ⟨hs0, hs1, hs2, _⟩ :=
        c0_3core_swap_mask_fifo_order c sh (envs 0) (envs 1) (envs 2) hload ht hp hpc hw1 hr0 hw2
      let sh1 := { sh with fifos := sh.fifos.set 1 ((sh.fifos.get 1).push c.regs.X12) }
      let c2 := { c with pc := 0x0be0#32, regs := { c.regs with X14 := (sh.fifos.get 0).pop.1 } }
      let sh2 := { sh1 with fifos := sh1.fifos.set 0 (sh.fifos.get 0).pop.2 }
      let sh3 := { sh2 with fifos := sh2.fifos.set 2 ((sh2.fifos.get 2).push c.regs.X12) }
      refine ⟨fun i => match i.val with
                | 0 => c | 1 => { c with pc := 0x0bde#32 }
                | 2 => c2 | _ => { c2 with pc := 0x0be2#32 },
              fun i => match i.val with | 0 => sh | 1 => sh1 | 2 => sh2 | _ => sh3,
              rfl, rfl, fun t => ?_⟩
      rcases t with ⟨v, hv⟩
      match v, hv with
      | 0, _ => exact ⟨hpc, hs0⟩
      | 1, _ => exact ⟨rfl, hs1⟩
      | 2, _ => exact ⟨rfl, hs2⟩
  exact ⟨mkRun c1 ht1 hp1 hpc1, mkRun c2 ht2 hp2 hpc2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519Multi
