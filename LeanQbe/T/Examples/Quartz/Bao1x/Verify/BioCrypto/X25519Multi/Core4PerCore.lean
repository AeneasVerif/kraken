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
# Per-Core Assembly-Level Verification of `x25519_4bio` (4 Binaries: `c0, c1, c2, c3`)

Verifies the finalized linked binaries `ImageDataX25519.x25519_4core_c{0,1,2,3}` directly over
`BioIsa.stepCore` / `BioCoreSteps` and fabricated 1,202-FF `qPicoRv32` (`CoreRefinesBioMachine`),
with **ZERO `Kraken` types in any top-level theorem signature**:

1. **Loaded IMEMs, Static Pure-Scratch Kernel Certificates & Exhaustive `x30` Wait Sites:**
   - All 4 linked binaries load cleanly into `Imem` (`x25519_4core_imems_loaded`),
     pure RV32E+C+Zmmul+`{x26,x27}` compute kernels are kernel-certified
     (`x25519_4core_pure_scratch_kernels`), and every `x30` event-wait PC across all 4 cores is
     exhaustively pinned (`x25519_4core_event_wait_sites`).
2. **Exact Finalized 10-Bit Event Protocol Verification on Linked Binary Bytes:**
   - `bit 0 (1)`: Startup `FIFO1` free — C0 sets (`0x0cac`); C1 waits once (`0x0c4e`).
   - `bits 1 & 2 (2 <-> 4)`: Packed ladder barrier — C3 clears `b_prev(barrier|x3|aa)` (`0x0f3c`,
     XOR `0x7E`) & sets `b_cur_barrier` (`0x0f3e`); C0 (`0x0e18`), C1 (`0x0db0`), C2 (`0x0e2a`)
     wait.
   - `bits 3 & 4 (8 <-> 16)`: `ev_x3_done` — C3 sets inside limb 6 of `fe_add_x19` (`0x00c0`);
     C0 (`0x00b8`) & C1 (`0x00c8`) wait before streaming `A -> x18` / `B -> x19`.
   - `bits 5 & 6 (32 <-> 64)`: `ev_aa_done` — C1 sets after popping `AA[7]` (`0x0d3c`);
     C2 (`0x0e0a`) waits before `fe_mul_3rows_push`.
   - `bits 7, 8, 9 (128, 256, 512)`: SafeGCD `x19` 3-event causal token ring —
     `C1(set 8 @ 0x0e1c) -> C2(wait/clr 8 @ 0x0e66..0x0e68, push g_new[0] -> x19, set 9 @ 0x0eac)
      -> C0(wait/clr 9 @ 0x0e8e..0x0e90, pop x19 @ 0x0e92, set 7 @ 0x0e98)
      -> C1(wait/clr 7 @ 0x0ea6..0x0ea8)`.
3. **`KrakenBridgeScratch` Compute Kernel Lift:** full 14-instruction `divsteps_n` 2×2 matrix
   multiplication on `x25519_4core_c0` (`0x0bc4..0x0bf0`) using BOTH `x26` and `x27` scratch GPRs.
4. **Quartz 1,202-FF `qPicoRv32` Hardware Lifts (all 4 cores)** & **Per-Core Uniform-PC CT**.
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
/-- Load all 4 finalized `x25519_4bio` binaries (`c0, c1, c2, c3`) into cores `0..3`. -/
def loadX25519Core4Imems (init : Vec4 Imem := Vec4.replicate {}) : Vec4 Imem :=
  ⟨ loadBioImageImem x25519_4core_c0 (init.get 0)
  , loadBioImageImem x25519_4core_c1 (init.get 1)
  , loadBioImageImem x25519_4core_c2 (init.get 2)
  , loadBioImageImem x25519_4core_c3 (init.get 3) ⟩

/-- Predicate: all 4 cores hold the exact linked binaries `x25519_4core_c{0,1,2,3}`. -/
def Core4ImemsLoaded (imems : Vec4 Imem) : Prop :=
  bioImageLoaded x25519_4core_c0 (imems.get 0) ∧
  bioImageLoaded x25519_4core_c1 (imems.get 1) ∧
  bioImageLoaded x25519_4core_c2 (imems.get 2) ∧
  bioImageLoaded x25519_4core_c3 (imems.get 3)

end

public section

theorem x25519_4core_imems_loaded (init : Vec4 Imem) :
    Core4ImemsLoaded (loadX25519Core4Imems init) := by
  dsimp [Core4ImemsLoaded, loadX25519Core4Imems, Vec4.get]
  exact ⟨bioImageLoaded_loadBioImageImem _ _ (by
      rw [bioImageWords_length_fast]
      decide),
         bioImageLoaded_loadBioImageImem _ _ (by
             rw [bioImageWords_length_fast]
             decide),
         bioImageLoaded_loadBioImageImem _ _ (by
             rw [bioImageWords_length_fast]
             decide),
         bioImageLoaded_loadBioImageImem _ _ (by
             rw [bioImageWords_length_fast]
             decide)⟩

set_option maxRecDepth 2048 in
/-- Pure RV32E+C+Zmmul+`{x26,x27}` compute kernels across `x25519_4core_c{0,1,2,3}` are
kernel-certified errata-free and device-side-effect-free. -/
theorem x25519_4core_pure_scratch_kernels :
    checkBioSlicePureScratch x25519_4core_c0 0x0000 0x0008 = true ∧
    checkBioSlicePureScratch x25519_4core_c0 0x0a50 0x0bf4 = true ∧
    checkBioSlicePureScratch x25519_4core_c0 0x0bf4 0x0c90 = true ∧
    checkBioSlicePureScratch x25519_4core_c1 0x0000 0x0008 = true ∧
    checkBioSlicePureScratch x25519_4core_c1 0x00fc 0x01b0 = true ∧
    checkBioSlicePureScratch x25519_4core_c1 0x01b0 0x0218 = true ∧
    checkBioSlicePureScratch x25519_4core_c1 0x0bac 0x0c48 = true ∧
    checkBioSlicePureScratch x25519_4core_c2 0x0000 0x0008 = true ∧
    checkBioSlicePureScratch x25519_4core_c2 0x0c9c 0x0d58 = true ∧
    checkBioSlicePureScratch x25519_4core_c3 0x0000 0x0008 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 2048 in
/-- Exhaustive `x30` event-wait site certificate across all 4 linked binaries:
- C0 waits ONLY at `0x00b8` (`ev_x3_done`), `0x0e18` (ladder barrier), `0x0e8e` (SafeGCD bit 9),
- C1 waits ONLY at `0x00c8` (`ev_x3_done`), `0x0c4e` (startup bit 0), `0x0db0` (ladder barrier),
  `0x0ea6` (SafeGCD bit 7),
- C2 waits ONLY at `0x0e0a` (`ev_aa_done`), `0x0e2a` (ladder barrier), `0x0e66` (SafeGCD bit 8),
- C3 NEVER waits on `x30`. -/
theorem x25519_4core_event_wait_sites :
    checkOnlyEventWaitsAt x25519_4core_c0 [0x00b8, 0x0e18, 0x0e8e] = true ∧
    checkOnlyEventWaitsAt x25519_4core_c1 [0x00c8, 0x0c4e, 0x0db0, 0x0ea6] = true ∧
    checkOnlyEventWaitsAt x25519_4core_c2 [0x0e0a, 0x0e2a, 0x0e66] = true ∧
    checkOnlyEventWaitsAt x25519_4core_c3 [] = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 2. All 4 `_start -> main` Trampolines (`KrakenBridgeScratch`) & Startup `bit 0` Handshake -/

theorem c0_4core_start_to_main (c : BioCoreState) (sh : BioSharedState)
    (hload : bioImageLoaded x25519_4core_c0 (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32) :
    ∃ n c' sh',
      (∀ envs : List BioCoreEnv, envs.length = n → bioCoreRunEnvs 0 c sh envs = (c', sh')) ∧
      BioCoreSteps 0 n c sh c' sh' ∧
      c'.pc = 0x0c90#32 ∧ c'.regs.X2 = 0x1000#32 ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      PureComputeSharedFrame 0 sh sh' :=
  bioCore_exec_start_via_kraken_scratch 0 x25519_4core_c0 3212 c sh hload
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) hnt hnp hpc

theorem c1_4core_start_to_main (c : BioCoreState) (sh : BioSharedState)
    (hload : bioImageLoaded x25519_4core_c1 (sh.imems.get 1))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32) :
    ∃ n c' sh',
      (∀ envs : List BioCoreEnv, envs.length = n → bioCoreRunEnvs 1 c sh envs = (c', sh')) ∧
      BioCoreSteps 1 n c sh c' sh' ∧
      c'.pc = 0x0c48#32 ∧ c'.regs.X2 = 0x1000#32 ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      PureComputeSharedFrame 1 sh sh' :=
  bioCore_exec_start_via_kraken_scratch 1 x25519_4core_c1 3140 c sh hload
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) hnt hnp hpc

theorem c2_4core_start_to_main (c : BioCoreState) (sh : BioSharedState)
    (hload : bioImageLoaded x25519_4core_c2 (sh.imems.get 2))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32) :
    ∃ n c' sh',
      (∀ envs : List BioCoreEnv, envs.length = n → bioCoreRunEnvs 2 c sh envs = (c', sh')) ∧
      BioCoreSteps 2 n c sh c' sh' ∧
      c'.pc = 0x0d58#32 ∧ c'.regs.X2 = 0x1000#32 ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      PureComputeSharedFrame 2 sh sh' :=
  bioCore_exec_start_via_kraken_scratch 2 x25519_4core_c2 3412 c sh hload
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) hnt hnp hpc

theorem c3_4core_start_to_main (c : BioCoreState) (sh : BioSharedState)
    (hload : bioImageLoaded x25519_4core_c3 (sh.imems.get 3))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32) :
    ∃ n c' sh',
      (∀ envs : List BioCoreEnv, envs.length = n → bioCoreRunEnvs 3 c sh envs = (c', sh')) ∧
      BioCoreSteps 3 n c sh c' sh' ∧
      c'.pc = 0x0e84#32 ∧ c'.regs.X2 = 0x1000#32 ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      PureComputeSharedFrame 3 sh sh' :=
  bioCore_exec_start_via_kraken_scratch 3 x25519_4core_c3 3712 c sh hload
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) hnt hnp hpc

/-- **Core 0 Startup `bit 0 (1)` Signal (`0x0caa..0x0cae`):** sets `eventBits |= 1`. -/
theorem c0_4core_startup_set_bit0 (c : BioCoreState) (sh : BioSharedState) (e0 e1 : BioCoreEnv)
    (hload : bioImageLoaded x25519_4core_c0 (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0caa#32) :
    let c1 := { c with pc := 0x0cac#32, regs := { c.regs with X10 := 1#32 } }
    let c2 := { c1 with pc := 0x0cae#32 }
    let sh' := { sh with eventBits := sh.eventBits ||| 1#24 }
    stepCore 0 c sh e0 = (c1, sh, .stepped) ∧
    stepCore 0 c1 sh e1 = (c2, sh', .stepped) ∧
    BioCoreSteps 0 2 c sh c2 sh' := by
  have hw810 := bioImageLoaded_readWord_of_getWord hload 810 0x4505fa6d#32 (by decide)
  have hw811 := bioImageLoaded_readWord_of_getWord hload 811 0x857e8e2a#32 (by decide)
  have hs0 : stepCore 0 c sh e0 =
      ({ c with pc := 0x0cac#32, regs := { c.regs with X10 := 1#32 } }, sh, .stepped) := by
    have hf : bioFetchHalf 0 sh (c.pc &&& ~~~1#32) = (0x4505fa6d#32).extractLsb' 16 16 := by
      rw [hpc]
      exact bioFetchHalf_of_word2 0 sh (0x0caa#32 &&& ~~~1#32) 810#10 _ (by decide) rfl rfl hw810
    have hdec : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) =
        some ⟨⟨.ADDI .x10 .x0 (.int64 1)⟩, 2, .x0, .x0, true, false, some .x10⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 0 c sh e0 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_li_dev 0 c sh e0 .x10 1 2 (by decide) rfl]
    simp [hpc, BioRegs.set]
  let c1 := { c with pc := 0x0cac#32, regs := { c.regs with X10 := 1#32 } }
  have hs1 : stepCore 0 c1 sh e1 =
      ({ c1 with pc := 0x0cae#32 }, { sh with eventBits := sh.eventBits ||| 1#24 }, .stepped) := by
    have hf : bioFetchHalf 0 sh (0x0cac#32 &&& ~~~1#32) = (0x857e8e2a#32).extractLsb' 0 16 :=
      bioFetchHalf_of_word0 0 sh (0x0cac#32 &&& ~~~1#32) 811#10 _ (by decide) rfl rfl hw811
    have hdec : bioDecode (bioFetchHalf 0 sh (0x0cac#32 &&& ~~~1#32))
        (bioFetchWord32 0 sh (0x0cac#32 &&& ~~~1#32)) =
        some ⟨⟨.ADD .x28 .x0 .x10⟩, 2, .x0, .x10, true, true, some .x28⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 0 c1 sh e1 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_deviceWrite 0 c1 sh e1 .x28 .x10 2 (by decide) rfl (by decide)]
    simp +zetaDelta only [BioRegs.get]
    rfl
  exact ⟨hs0, hs1, .step e0 hs0 (bioCoreSteps_single hs1)⟩

/-- **Core 1 Startup `bit 0 (1)` Wait (`0x0c4a..0x0c50`):** blocks when unset, wakes when set. -/
theorem c1_4core_startup_wait_bit0 (c : BioCoreState) (sh : BioSharedState)
    (e0 e1 e2 : BioCoreEnv)
    (hload : bioImageLoaded x25519_4core_c1 (sh.imems.get 1))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0c4a#32) :
    let c1 := { c with pc := 0x0c4c#32, regs := { c.regs with X10 := 1#32 } }
    let c2 := { c1 with pc := 0x0c4e#32, eventMask := 1#32 }
    stepCore 1 c sh e0 = (c1, sh, .stepped) ∧
    stepCore 1 c1 sh e1 = (c2, sh, .stepped) ∧
    ((1#32 &&& sh.aggregatedEvents) = 0#32 → stepCore 1 c2 sh e2 = (c2, sh, .blocked .event)) ∧
    ((1#32 &&& sh.aggregatedEvents) ≠ 0#32 →
      stepCore 1 c2 sh e2 =
        ({ c2 with pc := 0x0c50#32, regs := { c1.regs with X10 := sh.aggregatedEvents } },
         sh, .stepped)) := by
  have hw786 := bioImageLoaded_readWord_of_getWord hload 786 0x45057171#32 (by decide)
  have hw787 := bioImageLoaded_readWord_of_getWord hload 787 0x857a8daa#32 (by decide)
  have hs0 : stepCore 1 c sh e0 =
      ({ c with pc := 0x0c4c#32, regs := { c.regs with X10 := 1#32 } }, sh, .stepped) := by
    have hf : bioFetchHalf 1 sh (c.pc &&& ~~~1#32) = (0x45057171#32).extractLsb' 16 16 := by
      rw [hpc]
      exact bioFetchHalf_of_word2 1 sh (0x0c4a#32 &&& ~~~1#32) 786#10 _ (by decide) rfl rfl hw786
    have hdec : bioDecode (bioFetchHalf 1 sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 1 sh (c.pc &&& ~~~1#32)) =
        some ⟨⟨.ADDI .x10 .x0 (.int64 1)⟩, 2, .x0, .x0, true, false, some .x10⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 1 c sh e0 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_li_dev 1 c sh e0 .x10 1 2 (by decide) rfl]
    simp [hpc, BioRegs.set]
  let c1 := { c with pc := 0x0c4c#32, regs := { c.regs with X10 := 1#32 } }
  have hs1 : stepCore 1 c1 sh e1 = ({ c1 with pc := 0x0c4e#32, eventMask :=
    1#32 }, sh, .stepped) := by
    have hf : bioFetchHalf 1 sh (0x0c4c#32 &&& ~~~1#32) = (0x857a8daa#32).extractLsb' 0 16 :=
      bioFetchHalf_of_word0 1 sh (0x0c4c#32 &&& ~~~1#32) 787#10 _ (by decide) rfl rfl hw787
    have hdec : bioDecode (bioFetchHalf 1 sh (0x0c4c#32 &&& ~~~1#32))
        (bioFetchWord32 1 sh (0x0c4c#32 &&& ~~~1#32)) =
        some ⟨⟨.ADD .x27 .x0 .x10⟩, 2, .x0, .x10, true, true, some .x27⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 1 c1 sh e1 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_deviceWrite 1 c1 sh e1 .x27 .x10 2 (by decide) rfl (by decide)]
    simp +zetaDelta only [BioRegs.get]
    rfl
  let c2 := { c1 with pc := 0x0c4e#32, eventMask := 1#32 }
  have hdec2 : bioDecode (bioFetchHalf 1 sh (0x0c4e#32 &&& ~~~1#32))
      (bioFetchWord32 1 sh (0x0c4e#32 &&& ~~~1#32)) =
      some ⟨⟨.ADD .x10 .x0 .x30⟩, 2, .x0, .x30, true, true, some .x10⟩ := by
    rw [bioFetchHalf_of_word2 1 sh (0x0c4e#32 &&& ~~~1#32) 787#10 _ (by decide) rfl rfl hw787,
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

/-! ## 3. Ladder Alternating Event Protocols: `ev_x3_done` (3&4), `ev_aa_done` (5&6), Packed Barrier
(1&2) -/

/-- **Core 3 `ev_x3_done` (`bits 3 & 4`, `8 <-> 16`) Set Inside `fe_add_x19` (`0x00be..0x00c2`).**
-/
theorem c3_4core_ev_x3_done_set (c : BioCoreState) (sh : BioSharedState) (e0 e1 : BioCoreEnv)
    (packed : BitVec 32)
    (hload : bioImageLoaded x25519_4core_c3 (sh.imems.get 3))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x00be#32)
    (ha4 : c.regs.X14 = packed) :
    let m := packed &&& 24#32
    let c1 := { c with pc := 0x00c0#32, regs := { c.regs with X14 := m } }
    let c2 := { c1 with pc := 0x00c2#32 }
    let sh' := { sh with eventBits := sh.eventBits ||| m.extractLsb' 0 24 }
    stepCore 3 c sh e0 = (c1, sh, .stepped) ∧
    stepCore 3 c1 sh e1 = (c2, sh', .stepped) ∧
    BioCoreSteps 3 2 c sh c2 sh' := by
  have hw47 := bioImageLoaded_readWord_of_getWord hload 47 0x8b615706#32 (by decide)
  have hw48 := bioImageLoaded_readWord_of_getWord hload 48 0x96968e3a#32 (by decide)
  have hs0 : stepCore 3 c sh e0 =
      ({ c with pc := 0x00c0#32, regs := { c.regs with X14 :=
        packed &&& 24#32 } }, sh, .stepped) := by
    have hf : bioFetchHalf 3 sh (c.pc &&& ~~~1#32) = (0x8b615706#32).extractLsb' 16 16 := by
      rw [hpc]
      exact bioFetchHalf_of_word2 3 sh (0x00be#32 &&& ~~~1#32) 47#10 _ (by decide) rfl rfl hw47
    have hdec : bioDecode (bioFetchHalf 3 sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 3 sh (c.pc &&& ~~~1#32)) =
        some ⟨⟨.ANDI .x14 .x14 (.int64 24)⟩, 2, .x14, .x0, true, false, some .x14⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 3 c sh e0 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_andi_gpr 3 c sh e0 .x14 .x14 24 2 (by decide) (by decide) (by decide)]
    simp [hpc, BioRegs.set, BioRegs.get, ha4]
  let c1 := { c with pc := 0x00c0#32, regs := { c.regs with X14 := packed &&& 24#32 } }
  have hs1 : stepCore 3 c1 sh e1 =
      ({ c1 with pc := 0x00c2#32 },
       { sh with eventBits :=
         sh.eventBits ||| (packed &&& 24#32).extractLsb' 0 24 }, .stepped) := by
    have hf : bioFetchHalf 3 sh (0x00c0#32 &&& ~~~1#32) = (0x96968e3a#32).extractLsb' 0 16 :=
      bioFetchHalf_of_word0 3 sh (0x00c0#32 &&& ~~~1#32) 48#10 _ (by decide) rfl rfl hw48
    have hdec : bioDecode (bioFetchHalf 3 sh (0x00c0#32 &&& ~~~1#32))
        (bioFetchWord32 3 sh (0x00c0#32 &&& ~~~1#32)) =
        some ⟨⟨.ADD .x28 .x0 .x14⟩, 2, .x0, .x14, true, true, some .x28⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 3 c1 sh e1 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_deviceWrite 3 c1 sh e1 .x28 .x14 2 (by decide) rfl (by decide)]
    simp +zetaDelta only [BioRegs.get]
    rfl
  exact ⟨hs0, hs1, .step e0 hs0 (bioCoreSteps_single hs1)⟩

/-- **Core 0 `ev_x3_done` (`8 <-> 16`) Wait Before Streaming `A -> x18` (`0x00b6..0x00ba`).** -/
theorem c0_4core_ev_x3_done_wait (c : BioCoreState) (sh : BioSharedState) (e0 e1 : BioCoreEnv)
    (ev : BitVec 32)
    (hload : bioImageLoaded x25519_4core_c0 (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x00b6#32)
    (ht1 : c.regs.X6 = ev) (hevNz : ev ≠ 0#32) :
    let c1 := { c with pc := 0x00b8#32, eventMask := ev }
    stepCore 0 c sh e0 = (c1, sh, .stepped) ∧
    ((ev &&& sh.aggregatedEvents) = 0#32 → stepCore 0 c1 sh e1 = (c1, sh, .blocked .event)) ∧
    ((ev &&& sh.aggregatedEvents) ≠ 0#32 →
      stepCore 0 c1 sh e1 =
        ({ c1 with pc := 0x00ba#32, regs := { c1.regs with X7 := sh.aggregatedEvents } },
         sh, .stepped)) := by
  have hw45 := bioImageLoaded_readWord_of_getWord hload 45 0x8d9a8742#32 (by decide)
  have hw46 := bioImageLoaded_readWord_of_getWord hload 46 0x892e83fa#32 (by decide)
  have hs0 : stepCore 0 c sh e0 = ({ c with pc := 0x00b8#32, eventMask := ev }, sh, .stepped) := by
    have hf : bioFetchHalf 0 sh (c.pc &&& ~~~1#32) = (0x8d9a8742#32).extractLsb' 16 16 := by
      rw [hpc]
      exact bioFetchHalf_of_word2 0 sh (0x00b6#32 &&& ~~~1#32) 45#10 _ (by decide) rfl rfl hw45
    have hdec : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) =
        some ⟨⟨.ADD .x27 .x0 .x6⟩, 2, .x0, .x6, true, true, some .x27⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 0 c sh e0 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_deviceWrite 0 c sh e0 .x27 .x6 2 (by decide) rfl (by decide)]
    simp [hpc, BioRegs.get, ht1]
  let c1 := { c with pc := 0x00b8#32, eventMask := ev }
  have hdec1 : bioDecode (bioFetchHalf 0 sh (0x00b8#32 &&& ~~~1#32))
      (bioFetchWord32 0 sh (0x00b8#32 &&& ~~~1#32)) =
      some ⟨⟨.ADD .x7 .x0 .x30⟩, 2, .x0, .x30, true, true, some .x7⟩ := by
    rw [bioFetchHalf_of_word0 0 sh (0x00b8#32 &&& ~~~1#32) 46#10 _ (by decide) rfl rfl hw46,
        bioDecode_rvc _ _ rfl]
    rfl
  refine ⟨hs0, fun h0 => ?_, fun hnz => ?_⟩
  · rw [stepCore_eq_clean_of_wellFormed 0 c1 sh e1 hnt hnp hdec1 (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_eventWait_block 0 c1 sh e1 .x7 2 hevNz h0]
  · rw [stepCore_eq_clean_of_wellFormed 0 c1 sh e1 hnt hnp hdec1 (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_eventWait_ok 0 c1 sh e1 .x7 2 (by decide) (by decide) (Or.inr hnz)]
    simp +zetaDelta only [BioRegs.set]
    rfl

/-- **Core 1 `ev_x3_done` (`8 <-> 16`) Wait Before Streaming `B -> x19` (`0x00c4..0x00ca`).** -/
theorem c1_4core_ev_x3_done_wait (c : BioCoreState) (sh : BioSharedState) (e0 e1 : BioCoreEnv)
    (ev : BitVec 32)
    (hload : bioImageLoaded x25519_4core_c1 (sh.imems.get 1))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x00c4#32)
    (ht1 : c.regs.X6 = ev) (hevNz : ev ≠ 0#32) :
    let c1 := { c with pc := 0x00c8#32, eventMask := ev }
    stepCore 1 c sh e0 = (c1, sh, .stepped) ∧
    ((ev &&& sh.aggregatedEvents) = 0#32 → stepCore 1 c1 sh e1 = (c1, sh, .blocked .event)) ∧
    ((ev &&& sh.aggregatedEvents) ≠ 0#32 →
      stepCore 1 c1 sh e1 =
        ({ c1 with pc := 0x00ca#32, regs := { c1.regs with X12 := sh.aggregatedEvents } },
         sh, .stepped)) := by
  have hw49 := bioImageLoaded_readWord_of_getWord hload 49 0x00030d93#32 (by decide)
  have hw50 := bioImageLoaded_readWord_of_getWord hload 50 0x89ae867a#32 (by decide)
  have hs0 : stepCore 1 c sh e0 = ({ c with pc := 0x00c8#32, eventMask := ev }, sh, .stepped) := by
    have hf : bioFetchHalf 1 sh (c.pc &&& ~~~1#32) = (0x00030d93#32).extractLsb' 0 16 := by
      rw [hpc]
      exact bioFetchHalf_of_word0 1 sh (0x00c4#32 &&& ~~~1#32) 49#10 _ (by decide) rfl rfl hw49
    have fw : bioFetchWord32 1 sh (c.pc &&& ~~~1#32) = 0x00030d93#32 := by
      rw [hpc]
      exact bioFetchWord32_of_aligned_word 1 sh (0x00c4#32 &&& ~~~1#32) 49#10 _ (by decide) rfl rfl
        rfl hw49
    have hdec : bioDecode (bioFetchHalf 1 sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 1 sh (c.pc &&& ~~~1#32)) =
        some ⟨⟨.ADDI .x27 .x6 (.int64 0)⟩, 4, .x6, .x0, true, false, some .x27⟩ := by
      rw [hf, fw]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 1 c sh e0 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_mv_deviceWrite 1 c sh e0 .x27 .x6 4 (by decide) rfl (by decide)]
    simp [hpc, BioRegs.get, ht1]
  let c1 := { c with pc := 0x00c8#32, eventMask := ev }
  have hdec1 : bioDecode (bioFetchHalf 1 sh (0x00c8#32 &&& ~~~1#32))
      (bioFetchWord32 1 sh (0x00c8#32 &&& ~~~1#32)) =
      some ⟨⟨.ADD .x12 .x0 .x30⟩, 2, .x0, .x30, true, true, some .x12⟩ := by
    rw [bioFetchHalf_of_word0 1 sh (0x00c8#32 &&& ~~~1#32) 50#10 _ (by decide) rfl rfl hw50,
        bioDecode_rvc _ _ rfl]
    rfl
  refine ⟨hs0, fun h0 => ?_, fun hnz => ?_⟩
  · rw [stepCore_eq_clean_of_wellFormed 1 c1 sh e1 hnt hnp hdec1 (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_eventWait_block 1 c1 sh e1 .x12 2 hevNz h0]
  · rw [stepCore_eq_clean_of_wellFormed 1 c1 sh e1 hnt hnp hdec1 (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_eventWait_ok 1 c1 sh e1 .x12 2 (by decide) (by decide) (Or.inr hnz)]
    simp +zetaDelta only [BioRegs.set]
    rfl

/-- **Core 1 `ev_aa_done` (`bits 5 & 6`, `32 <-> 64`) Set After Popping `AA[7]`
(`0x0d30..0x0d3e`).** -/
theorem c1_4core_ev_aa_done_set (c : BioCoreState) (sh : BioSharedState)
    (e0 e1 e2 e3 : BioCoreEnv) (bitIdx : BitVec 32)
    (hload : bioImageLoaded x25519_4core_c1 (sh.imems.get 1))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0d30#32)
    (ha3 : c.regs.X13 = bitIdx) :
    let m : BitVec 32 := 32#32 <<< ((bitIdx &&& 1#32).toNat % 32)
    let sh' := { sh with eventBits := sh.eventBits ||| m.extractLsb' 0 24 }
    let c' := { c with pc := 0x0d3e#32,
                       regs := { c.regs with X13 := bitIdx &&& 1#32, X14 := m } }
    BioCoreSteps 1 4 c sh c' sh' := by
  have hw844 := bioImageLoaded_readWord_of_getWord hload 844 0x0016f693#32 (by decide)
  have hw845 := bioImageLoaded_readWord_of_getWord hload 845 0x02000713#32 (by decide)
  have hw846 := bioImageLoaded_readWord_of_getWord hload 846 0x00d71733#32 (by decide)
  have hw847 := bioImageLoaded_readWord_of_getWord hload 847 0x00888e3a#32 (by decide)
  let c1 := { c with pc := 0x0d34#32, regs := { c.regs with X13 := bitIdx &&& 1#32 } }
  let c2 := { c1 with pc := 0x0d38#32, regs := { c1.regs with X14 := 32#32 } }
  let m : BitVec 32 := 32#32 <<< ((bitIdx &&& 1#32).toNat % 32)
  let c3 := { c2 with pc := 0x0d3c#32, regs := { c2.regs with X14 := m } }
  let c4 := { c3 with pc := 0x0d3e#32 }
  let sh' := { sh with eventBits := sh.eventBits ||| m.extractLsb' 0 24 }
  have hs0 : stepCore 1 c sh e0 = (c1, sh, .stepped) := by
    have hf := bioFetchHalf_of_word0 1 sh (0x0d30#32 &&& ~~~1#32) 844#10 _ (by decide) rfl rfl hw844
    have fw :=
      bioFetchWord32_of_aligned_word 1 sh (0x0d30#32 &&& ~~~1#32) 844#10 _ (by decide) rfl rfl rfl
      hw844
    have hdec : bioDecode (bioFetchHalf 1 sh (c.pc &&& ~~~1#32)) (bioFetchWord32 1 sh (c.pc &&&
      ~~~1#32)) =
        some ⟨⟨.ANDI .x13 .x13 (.int64 1)⟩, 4, .x13, .x1, true, false, some .x13⟩ := by
      rw [hpc, hf, fw]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 1 c sh e0 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_andi_gpr 1 c sh e0 .x13 .x13 1 4 (by decide) (by decide) (by decide)]
    simp [c1, hpc, BioRegs.set, BioRegs.get, ha3]
  have hs1 : stepCore 1 c1 sh e1 = (c2, sh, .stepped) := by
    have hf := bioFetchHalf_of_word0 1 sh (0x0d34#32 &&& ~~~1#32) 845#10 _ (by decide) rfl rfl hw845
    have fw :=
      bioFetchWord32_of_aligned_word 1 sh (0x0d34#32 &&& ~~~1#32) 845#10 _ (by decide) rfl rfl rfl
      hw845
    have hdec : bioDecode (bioFetchHalf 1 sh (0x0d34#32 &&& ~~~1#32)) (bioFetchWord32 1 sh
      (0x0d34#32 &&& ~~~1#32)) =
        some ⟨⟨.ADDI .x14 .x0 (.int64 32)⟩, 4, .x0, .x0, true, false, some .x14⟩ := by
      rw [hf, fw]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 1 c1 sh e1 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_li_dev 1 c1 sh e1 .x14 32 4 (by decide) rfl]
    simp +zetaDelta only [BioRegs.set]
    rfl
  have hs2 : stepCore 1 c2 sh e2 = (c3, sh, .stepped) := by
    have hf := bioFetchHalf_of_word0 1 sh (0x0d38#32 &&& ~~~1#32) 846#10 _ (by decide) rfl rfl hw846
    have fw :=
      bioFetchWord32_of_aligned_word 1 sh (0x0d38#32 &&& ~~~1#32) 846#10 _ (by decide) rfl rfl rfl
      hw846
    have hdec : bioDecode (bioFetchHalf 1 sh (0x0d38#32 &&& ~~~1#32)) (bioFetchWord32 1 sh
      (0x0d38#32 &&& ~~~1#32)) =
        some ⟨⟨.SLL .x14 .x14 .x13⟩, 4, .x14, .x13, true, true, some .x14⟩ := by
      rw [hf, fw]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 1 c2 sh e2 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_sll_gpr 1 c2 sh e2 .x14 .x14 .x13 4 (by decide) (by decide) (by decide) (by
      decide)]
    simp +zetaDelta only [BioRegs.set, BioRegs.get]
    rfl
  have hs3 : stepCore 1 c3 sh e3 = (c4, sh', .stepped) := by
    have hf := bioFetchHalf_of_word0 1 sh (0x0d3c#32 &&& ~~~1#32) 847#10 _ (by decide) rfl rfl hw847
    have hdec : bioDecode (bioFetchHalf 1 sh (0x0d3c#32 &&& ~~~1#32))
        (bioFetchWord32 1 sh (0x0d3c#32 &&& ~~~1#32)) =
        some ⟨⟨.ADD .x28 .x0 .x14⟩, 2, .x0, .x14, true, true, some .x28⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 1 c3 sh e3 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_deviceWrite 1 c3 sh e3 .x28 .x14 2 (by decide) rfl (by decide)]
    simp +zetaDelta only [BioRegs.get]
    rfl
  have h := BioCoreSteps.step e0 hs0 (.step e1 hs1 (.step e2 hs2 (bioCoreSteps_single hs3)))
  simpa [c4, c3, c2, c1, sh', m] using h

/-- **Core 2 `ev_aa_done` (`32 <-> 64`) Wait Before `fe_mul_3rows_push` (`0x0e04..0x0e0c`).** -/
theorem c2_4core_ev_aa_done_wait (c : BioCoreState) (sh : BioSharedState)
    (e0 e1 e2 : BioCoreEnv) (packed : BitVec 32)
    (hload : bioImageLoaded x25519_4core_c2 (sh.imems.get 2))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0e04#32)
    (ha0 : c.regs.X10 = packed) (hmNz : (packed &&& 96#32) ≠ 0#32) :
    let m := packed &&& 96#32
    let c1 := { c with pc := 0x0e08#32, regs := { c.regs with X12 := m } }
    let c2 := { c1 with pc := 0x0e0a#32, eventMask := m }
    stepCore 2 c sh e0 = (c1, sh, .stepped) ∧
    stepCore 2 c1 sh e1 = (c2, sh, .stepped) ∧
    ((m &&& sh.aggregatedEvents) = 0#32 → stepCore 2 c2 sh e2 = (c2, sh, .blocked .event)) ∧
    ((m &&& sh.aggregatedEvents) ≠ 0#32 →
      stepCore 2 c2 sh e2 =
        ({ c2 with pc := 0x0e0c#32, regs := { c2.regs with X10 := sh.aggregatedEvents } },
         sh, .stepped)) := by
  have hw897 := bioImageLoaded_readWord_of_getWord hload 897 0x06057613#32 (by decide)
  have hw898 := bioImageLoaded_readWord_of_getWord hload 898 0x857a8db2#32 (by decide)
  let m := packed &&& 96#32
  let c1 := { c with pc := 0x0e08#32, regs := { c.regs with X12 := m } }
  let c2 := { c1 with pc := 0x0e0a#32, eventMask := m }
  have hs0 : stepCore 2 c sh e0 = (c1, sh, .stepped) := by
    have hf := bioFetchHalf_of_word0 2 sh (0x0e04#32 &&& ~~~1#32) 897#10 _ (by decide) rfl rfl hw897
    have fw :=
      bioFetchWord32_of_aligned_word 2 sh (0x0e04#32 &&& ~~~1#32) 897#10 _ (by decide) rfl rfl rfl
      hw897
    have hdec : bioDecode (bioFetchHalf 2 sh (c.pc &&& ~~~1#32)) (bioFetchWord32 2 sh (c.pc &&&
      ~~~1#32)) =
        some ⟨⟨.ANDI .x12 .x10 (.int64 96)⟩, 4, .x10, .x0, true, false, some .x12⟩ := by
      rw [hpc, hf, fw]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 2 c sh e0 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_andi_gpr 2 c sh e0 .x12 .x10 96 4 (by decide) (by decide) (by decide)]
    simp [c1, m, hpc, BioRegs.set, BioRegs.get, ha0]
  have hs1 : stepCore 2 c1 sh e1 = (c2, sh, .stepped) := by
    have hf := bioFetchHalf_of_word0 2 sh (0x0e08#32 &&& ~~~1#32) 898#10 _ (by decide) rfl rfl hw898
    have hdec : bioDecode (bioFetchHalf 2 sh (0x0e08#32 &&& ~~~1#32))
        (bioFetchWord32 2 sh (0x0e08#32 &&& ~~~1#32)) =
        some ⟨⟨.ADD .x27 .x0 .x12⟩, 2, .x0, .x12, true, true, some .x27⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 2 c1 sh e1 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_deviceWrite 2 c1 sh e1 .x27 .x12 2 (by decide) rfl (by decide)]
    simp +zetaDelta only [BioRegs.get]
    rfl
  have hdec2 : bioDecode (bioFetchHalf 2 sh (0x0e0a#32 &&& ~~~1#32))
      (bioFetchWord32 2 sh (0x0e0a#32 &&& ~~~1#32)) =
      some ⟨⟨.ADD .x10 .x0 .x30⟩, 2, .x0, .x30, true, true, some .x10⟩ := by
    rw [bioFetchHalf_of_word2 2 sh (0x0e0a#32 &&& ~~~1#32) 898#10 _ (by decide) rfl rfl hw898,
        bioDecode_rvc _ _ rfl]
    rfl
  refine ⟨hs0, hs1, fun h0 => ?_, fun hnz => ?_⟩
  · rw [stepCore_eq_clean_of_wellFormed 2 c2 sh e2 hnt hnp hdec2 (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_eventWait_block 2 c2 sh e2 .x10 2 hmNz h0]
  · rw [stepCore_eq_clean_of_wellFormed 2 c2 sh e2 hnt hnp hdec2 (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_eventWait_ok 2 c2 sh e2 .x10 2 (by decide) (by decide) (Or.inr hnz)]
    simp +zetaDelta only [BioRegs.set]
    rfl

/-- **Core 3 Packed 2-Bit Alternating Ladder Barrier (`0x0f34..0x0f40`):**
Atomically clears `b_prev(barrier|x3|aa)` (`(packed ^^^ 0x7E)[23:0]` via `x29`, clearing all 3
previous alternating bits `1..6`) and sets `b_cur_barrier` (`(packed &&& 6)[23:0]` via `x28`). -/
theorem c3_4core_packed_barrier_fire (c : BioCoreState) (sh : BioSharedState)
    (e0 e1 e2 e3 : BioCoreEnv) (packed : BitVec 32)
    (hload : bioImageLoaded x25519_4core_c3 (sh.imems.get 3))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0f34#32)
    (ha0 : c.regs.X10 = packed) :
    let bCur := packed &&& 6#32
    let bPrev := packed ^^^ 126#32
    let shClr := { sh with eventBits := sh.eventBits &&& ~~~(bPrev.extractLsb' 0 24) }
    let shSet := { shClr with eventBits := shClr.eventBits ||| bCur.extractLsb' 0 24 }
    let c' := { c with pc := 0x0f40#32, regs := { c.regs with X12 := bCur, X13 := bPrev } }
    BioCoreSteps 3 4 c sh c' shSet := by
  have hw973 := bioImageLoaded_readWord_of_getWord hload 973 0x00657613#32 (by decide)
  have hw974 := bioImageLoaded_readWord_of_getWord hload 974 0x07e54693#32 (by decide)
  have hw975 := bioImageLoaded_readWord_of_getWord hload 975 0x8e328eb6#32 (by decide)
  let bCur := packed &&& 6#32
  let bPrev := packed ^^^ 126#32
  let c1 := { c with pc := 0x0f38#32, regs := { c.regs with X12 := bCur } }
  let c2 := { c1 with pc := 0x0f3c#32, regs := { c1.regs with X13 := bPrev } }
  let c3 := { c2 with pc := 0x0f3e#32 }
  let c4 := { c2 with pc := 0x0f40#32 }
  let shClr := { sh with eventBits := sh.eventBits &&& ~~~(bPrev.extractLsb' 0 24) }
  let shSet := { shClr with eventBits := shClr.eventBits ||| bCur.extractLsb' 0 24 }
  have hs0 : stepCore 3 c sh e0 = (c1, sh, .stepped) := by
    have hf := bioFetchHalf_of_word0 3 sh (0x0f34#32 &&& ~~~1#32) 973#10 _ (by decide) rfl rfl hw973
    have fw :=
      bioFetchWord32_of_aligned_word 3 sh (0x0f34#32 &&& ~~~1#32) 973#10 _ (by decide) rfl rfl rfl
      hw973
    have hdec : bioDecode (bioFetchHalf 3 sh (c.pc &&& ~~~1#32)) (bioFetchWord32 3 sh (c.pc &&&
      ~~~1#32)) =
        some ⟨⟨.ANDI .x12 .x10 (.int64 6)⟩, 4, .x10, .x6, true, false, some .x12⟩ := by
      rw [hpc, hf, fw]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 3 c sh e0 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_andi_gpr 3 c sh e0 .x12 .x10 6 4 (by decide) (by decide) (by decide)]
    simp [c1, bCur, hpc, BioRegs.set, BioRegs.get, ha0]
  have hs1 : stepCore 3 c1 sh e1 = (c2, sh, .stepped) := by
    have hf := bioFetchHalf_of_word0 3 sh (0x0f38#32 &&& ~~~1#32) 974#10 _ (by decide) rfl rfl hw974
    have fw :=
      bioFetchWord32_of_aligned_word 3 sh (0x0f38#32 &&& ~~~1#32) 974#10 _ (by decide) rfl rfl rfl
      hw974
    have hdec : bioDecode (bioFetchHalf 3 sh (0x0f38#32 &&& ~~~1#32)) (bioFetchWord32 3 sh
      (0x0f38#32 &&& ~~~1#32)) =
        some ⟨⟨.XORI .x13 .x10 (.int64 126)⟩, 4, .x10, .x30, true, false, some .x13⟩ := by
      rw [hf, fw]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 3 c1 sh e1 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_xori_gpr 3 c1 sh e1 .x13 .x10 126 4 (by decide) (by decide) (by decide)]
    rw [show ((c1.pc &&& ~~~1#32) + 4#32 &&& ~~~1#32) = 0x0f3c#32 by
      dsimp only [c1]
      decide]
    simp [c2, c1, bPrev, BioRegs.set, BioRegs.get, ha0]
  have hs2 : stepCore 3 c2 sh e2 = (c3, shClr, .stepped) := by
    have hf := bioFetchHalf_of_word0 3 sh (0x0f3c#32 &&& ~~~1#32) 975#10 _ (by decide) rfl rfl hw975
    have hdec : bioDecode (bioFetchHalf 3 sh (0x0f3c#32 &&& ~~~1#32))
        (bioFetchWord32 3 sh (0x0f3c#32 &&& ~~~1#32)) =
        some ⟨⟨.ADD .x29 .x0 .x13⟩, 2, .x0, .x13, true, true, some .x29⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 3 c2 sh e2 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_deviceWrite 3 c2 sh e2 .x29 .x13 2 (by decide) rfl (by decide)]
    simp +zetaDelta only [BioRegs.get]
    rfl
  have hs3 : stepCore 3 c3 shClr e3 = (c4, shSet, .stepped) := by
    have hf :=
      bioFetchHalf_of_word2 3 shClr (0x0f3e#32 &&& ~~~1#32) 975#10 _ (by decide) rfl rfl hw975
    have hdec : bioDecode (bioFetchHalf 3 shClr (0x0f3e#32 &&& ~~~1#32))
        (bioFetchWord32 3 shClr (0x0f3e#32 &&& ~~~1#32)) =
        some ⟨⟨.ADD .x28 .x0 .x12⟩, 2, .x0, .x12, true, true, some .x28⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 3 c3 shClr e3 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_deviceWrite 3 c3 shClr e3 .x28 .x12 2 (by decide) rfl (by decide)]
    simp +zetaDelta only [BioRegs.get]
    rfl
  have h := BioCoreSteps.step e0 hs0 (.step e1 hs1 (.step e2 hs2 (bioCoreSteps_single hs3)))
  have hcEq : c4 = { c with pc := 0x0f40#32, regs := { c.regs with X12 := bCur, X13 :=
    bPrev } } := by
    cases c with
    | mk _ regs _ _ _ _ =>
      cases regs
      rfl
  rwa [hcEq] at h

/-- **Workers C0 (`0x0e18`), C1 (`0x0db0`), C2 (`0x0e2a`) Ladder Barrier Waits (`bits 1 & 2`).** -/
theorem c0_c1_c2_4core_barrier_waits (c0 c1 c2 : BioCoreState) (sh : BioSharedState)
    (e0 e1 e2 : BioCoreEnv) (bCur : BitVec 32)
    (hload : Core4ImemsLoaded sh.imems)
    (hbNz : bCur ≠ 0#32)
    (ht0 : c0.trapped = false) (hp0 : c0.pendingWb = none) (hpc0 : c0.pc =
      0x0e18#32) (hm0 : c0.eventMask = bCur)
    (ht1 : c1.trapped = false) (hp1 : c1.pendingWb = none) (hpc1 : c1.pc =
      0x0db0#32) (hm1 : c1.eventMask = bCur)
    (ht2 : c2.trapped = false) (hp2 : c2.pendingWb = none) (hpc2 : c2.pc =
      0x0e2a#32) (hm2 : c2.eventMask = bCur) :
    ((bCur &&& sh.aggregatedEvents) = 0#32 →
      stepCore 0 c0 sh e0 = (c0, sh, .blocked .event) ∧
      stepCore 1 c1 sh e1 = (c1, sh, .blocked .event) ∧
      stepCore 2 c2 sh e2 = (c2, sh, .blocked .event)) ∧
    ((bCur &&& sh.aggregatedEvents) ≠ 0#32 →
      stepCore 0 c0 sh e0 = ({ c0 with pc := 0x0e1c#32, regs := { c0.regs with X11 :=
        sh.aggregatedEvents } }, sh, .stepped) ∧
      stepCore 1 c1 sh e1 = ({ c1 with pc := 0x0db4#32, regs := { c1.regs with X11 :=
        sh.aggregatedEvents } }, sh, .stepped) ∧
      stepCore 2 c2 sh e2 = ({ c2 with pc := 0x0e2c#32, regs := { c2.regs with X11 :=
        sh.aggregatedEvents } }, sh, .stepped)) := by
  have hw0 := bioImageLoaded_readWord_of_getWord hload.1 902 0x000f0593#32 (by decide)
  have hw1 := bioImageLoaded_readWord_of_getWord hload.2.1 876 0x000f0593#32 (by decide)
  have hw2 := bioImageLoaded_readWord_of_getWord hload.2.2.1 906 0x85fac12a#32 (by decide)
  have hd0 : bioDecode (bioFetchHalf 0 sh (c0.pc &&& ~~~1#32)) (bioFetchWord32 0 sh (c0.pc &&&
    ~~~1#32)) =
      some ⟨⟨.ADDI .x11 .x30 (.int64 0)⟩, 4, .x30, .x0, true, false, some .x11⟩ := by
    rw [hpc0, bioFetchHalf_of_word0 0 sh (0x0e18#32 &&& ~~~1#32) 902#10 _ (by decide) rfl rfl hw0,
        bioFetchWord32_of_aligned_word 0 sh (0x0e18#32 &&& ~~~1#32) 902#10 _ (by decide) rfl rfl rfl
        hw0]
    rfl
  have hd1 : bioDecode (bioFetchHalf 1 sh (c1.pc &&& ~~~1#32)) (bioFetchWord32 1 sh (c1.pc &&&
    ~~~1#32)) =
      some ⟨⟨.ADDI .x11 .x30 (.int64 0)⟩, 4, .x30, .x0, true, false, some .x11⟩ := by
    rw [hpc1, bioFetchHalf_of_word0 1 sh (0x0db0#32 &&& ~~~1#32) 876#10 _ (by decide) rfl rfl hw1,
        bioFetchWord32_of_aligned_word 1 sh (0x0db0#32 &&& ~~~1#32) 876#10 _ (by decide) rfl rfl rfl
        hw1]
    rfl
  have hd2 : bioDecode (bioFetchHalf 2 sh (c2.pc &&& ~~~1#32)) (bioFetchWord32 2 sh (c2.pc &&&
    ~~~1#32)) =
      some ⟨⟨.ADD .x11 .x0 .x30⟩, 2, .x0, .x30, true, true, some .x11⟩ := by
    rw [hpc2, bioFetchHalf_of_word2 2 sh (0x0e2a#32 &&& ~~~1#32) 906#10 _ (by decide) rfl rfl hw2,
        bioDecode_rvc _ _ rfl]
    rfl
  refine ⟨fun h0 => ⟨?_, ?_, ?_⟩, fun hnz => ⟨?_, ?_, ?_⟩⟩
  · rw [stepCore_eq_clean_of_wellFormed 0 c0 sh e0 ht0 hp0 hd0 (by decide)]
    dsimp only
    rw [stepCoreCleanOp_eventWait_block 0 c0 sh e0 .x11 4 (hm0 ▸ hbNz) (hm0 ▸ h0)]
  · rw [stepCore_eq_clean_of_wellFormed 1 c1 sh e1 ht1 hp1 hd1 (by decide)]
    dsimp only
    rw [stepCoreCleanOp_eventWait_block 1 c1 sh e1 .x11 4 (hm1 ▸ hbNz) (hm1 ▸ h0)]
  · rw [stepCore_eq_clean_of_wellFormed 2 c2 sh e2 ht2 hp2 hd2 (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_eventWait_block 2 c2 sh e2 .x11 2 (hm2 ▸ hbNz) (hm2 ▸ h0)]
  · rw [stepCore_eq_clean_of_wellFormed 0 c0 sh e0 ht0 hp0 hd0 (by decide)]
    dsimp only
    rw [stepCoreCleanOp_eventWait_ok 0 c0 sh e0 .x11 4 (by decide) (by decide) (Or.inr (hm0 ▸ hnz))]
    simp [hpc0, BioRegs.set]
  · rw [stepCore_eq_clean_of_wellFormed 1 c1 sh e1 ht1 hp1 hd1 (by decide)]
    dsimp only
    rw [stepCoreCleanOp_eventWait_ok 1 c1 sh e1 .x11 4 (by decide) (by decide) (Or.inr (hm1 ▸ hnz))]
    simp [hpc1, BioRegs.set]
  · rw [stepCore_eq_clean_of_wellFormed 2 c2 sh e2 ht2 hp2 hd2 (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_eventWait_ok 2 c2 sh e2 .x11 2 (by decide) (by decide) (Or.inr (hm2 ▸
      hnz))]
    simp [hpc2, BioRegs.set]

/-! ## 4. SafeGCD `x19` 3-Event Causal Token Ring (`bits 7, 8, 9 = 128, 256, 512`) -/

/-- **Token Ring Edge 1 (`C1 sets bit 8 = 256` at `0x0e18..0x0e1e`).** -/
theorem c1_4core_safegcd_set_bit8 (c : BioCoreState) (sh : BioSharedState) (e0 e1 : BioCoreEnv)
    (hload : bioImageLoaded x25519_4core_c1 (sh.imems.get 1))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0e18#32) :
    let c' := { c with pc := 0x0e1e#32, regs := { c.regs with X13 := 256#32 } }
    let sh' := { sh with eventBits := sh.eventBits ||| 256#24 }
    BioCoreSteps 1 2 c sh c' sh' := by
  have hw902 := bioImageLoaded_readWord_of_getWord hload 902 0x10000693#32 (by decide)
  have hw903 := bioImageLoaded_readWord_of_getWord hload 903 0x4d518e36#32 (by decide)
  let c1 := { c with pc := 0x0e1c#32, regs := { c.regs with X13 := 256#32 } }
  have hs0 : stepCore 1 c sh e0 = (c1, sh, .stepped) := by
    have hf := bioFetchHalf_of_word0 1 sh (0x0e18#32 &&& ~~~1#32) 902#10 _ (by decide) rfl rfl hw902
    have fw :=
      bioFetchWord32_of_aligned_word 1 sh (0x0e18#32 &&& ~~~1#32) 902#10 _ (by decide) rfl rfl rfl
      hw902
    have hdec : bioDecode (bioFetchHalf 1 sh (c.pc &&& ~~~1#32)) (bioFetchWord32 1 sh (c.pc &&&
      ~~~1#32)) =
        some ⟨⟨.ADDI .x13 .x0 (.int64 256)⟩, 4, .x0, .x0, true, false, some .x13⟩ := by
      rw [hpc, hf, fw]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 1 c sh e0 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_li_dev 1 c sh e0 .x13 256 4 (by decide) rfl]
    simp [c1, hpc, BioRegs.set]
  have hs1 : stepCore 1 c1 sh e1 =
      ({ c1 with pc := 0x0e1e#32 }, { sh with eventBits :=
        sh.eventBits ||| 256#24 }, .stepped) := by
    have hf := bioFetchHalf_of_word0 1 sh (0x0e1c#32 &&& ~~~1#32) 903#10 _ (by decide) rfl rfl hw903
    have hdec : bioDecode (bioFetchHalf 1 sh (0x0e1c#32 &&& ~~~1#32))
        (bioFetchWord32 1 sh (0x0e1c#32 &&& ~~~1#32)) =
        some ⟨⟨.ADD .x28 .x0 .x13⟩, 2, .x0, .x13, true, true, some .x28⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 1 c1 sh e1 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_deviceWrite 1 c1 sh e1 .x28 .x13 2 (by decide) rfl (by decide)]
    simp +zetaDelta only [BioRegs.get]
    rfl
  exact .step e0 hs0 (bioCoreSteps_single hs1)

/-- **Token Ring Edge 2 (`C2 waits & clears bit 8 = 256` at `0x0e60..0x0e6a`).** -/
theorem c2_4core_safegcd_wait_clr_bit8 (c : BioCoreState) (sh : BioSharedState)
    (e0 e1 e2 e3 : BioCoreEnv)
    (hload : bioImageLoaded x25519_4core_c2 (sh.imems.get 2))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0e60#32) :
    let c2 := { c with pc := 0x0e66#32, regs := { c.regs with X13 := 256#32 }, eventMask := 256#32 }
    let c' := { c2 with pc := 0x0e6a#32, regs := { c2.regs with X14 := sh.aggregatedEvents } }
    let sh' := { sh with eventBits := sh.eventBits &&& ~~~256#24 }
    BioCoreSteps 2 2 c sh c2 sh ∧
    ((256#32 &&& sh.aggregatedEvents) = 0#32 → stepCore 2 c2 sh e2 = (c2, sh, .blocked .event)) ∧
    ((256#32 &&& sh.aggregatedEvents) ≠ 0#32 → BioCoreSteps 2 4 c sh c' sh') := by
  have hw920 := bioImageLoaded_readWord_of_getWord hload 920 0x10000693#32 (by decide)
  have hw921 := bioImageLoaded_readWord_of_getWord hload 921 0x877a8db6#32 (by decide)
  have hw922 := bioImageLoaded_readWord_of_getWord hload 922 0x85ce8eb6#32 (by decide)
  let c1 := { c with pc := 0x0e64#32, regs := { c.regs with X13 := 256#32 } }
  let c2 := { c1 with pc := 0x0e66#32, eventMask := 256#32 }
  have hs0 : stepCore 2 c sh e0 = (c1, sh, .stepped) := by
    have hf := bioFetchHalf_of_word0 2 sh (0x0e60#32 &&& ~~~1#32) 920#10 _ (by decide) rfl rfl hw920
    have fw :=
      bioFetchWord32_of_aligned_word 2 sh (0x0e60#32 &&& ~~~1#32) 920#10 _ (by decide) rfl rfl rfl
      hw920
    have hdec : bioDecode (bioFetchHalf 2 sh (c.pc &&& ~~~1#32)) (bioFetchWord32 2 sh (c.pc &&&
      ~~~1#32)) =
        some ⟨⟨.ADDI .x13 .x0 (.int64 256)⟩, 4, .x0, .x0, true, false, some .x13⟩ := by
      rw [hpc, hf, fw]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 2 c sh e0 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_li_dev 2 c sh e0 .x13 256 4 (by decide) rfl]
    simp [c1, hpc, BioRegs.set]
  have hs1 : stepCore 2 c1 sh e1 = (c2, sh, .stepped) := by
    have hf := bioFetchHalf_of_word0 2 sh (0x0e64#32 &&& ~~~1#32) 921#10 _ (by decide) rfl rfl hw921
    have hdec : bioDecode (bioFetchHalf 2 sh (0x0e64#32 &&& ~~~1#32))
        (bioFetchWord32 2 sh (0x0e64#32 &&& ~~~1#32)) =
        some ⟨⟨.ADD .x27 .x0 .x13⟩, 2, .x0, .x13, true, true, some .x27⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 2 c1 sh e1 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_deviceWrite 2 c1 sh e1 .x27 .x13 2 (by decide) rfl (by decide)]
    simp +zetaDelta only [BioRegs.get]
    rfl
  have hdec2 : bioDecode (bioFetchHalf 2 sh (0x0e66#32 &&& ~~~1#32))
      (bioFetchWord32 2 sh (0x0e66#32 &&& ~~~1#32)) =
      some ⟨⟨.ADD .x14 .x0 .x30⟩, 2, .x0, .x30, true, true, some .x14⟩ := by
    rw [bioFetchHalf_of_word2 2 sh (0x0e66#32 &&& ~~~1#32) 921#10 _ (by decide) rfl rfl hw921,
        bioDecode_rvc _ _ rfl]
    rfl
  refine ⟨.step e0 hs0 (bioCoreSteps_single hs1), fun h0 => ?_, fun hnz => ?_⟩
  · rw [stepCore_eq_clean_of_wellFormed 2 c2 sh e2 hnt hnp hdec2 (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_eventWait_block 2 c2 sh e2 .x14 2 (by
      dsimp only [c2]
      decide) h0]
  · have hs2 : stepCore 2 c2 sh e2 =
        ({ c2 with pc := 0x0e68#32, regs := { c2.regs with X14 := sh.aggregatedEvents } },
         sh, .stepped) := by
      rw [stepCore_eq_clean_of_wellFormed 2 c2 sh e2 hnt hnp hdec2 (by decide)]
      dsimp only
      rw [stepCoreCleanOp_cmv_eventWait_ok 2 c2 sh e2 .x14 2 (by decide) (by decide) (Or.inr hnz)]
      simp +zetaDelta only [BioRegs.set]
      rfl
    let c3 := { c2 with pc := 0x0e68#32, regs := { c2.regs with X14 := sh.aggregatedEvents } }
    have hs3 : stepCore 2 c3 sh e3 =
        ({ c3 with pc := 0x0e6a#32 }, { sh with eventBits :=
          sh.eventBits &&& ~~~256#24 }, .stepped) := by
      have hf :=
        bioFetchHalf_of_word0 2 sh (0x0e68#32 &&& ~~~1#32) 922#10 _ (by decide) rfl rfl hw922
      have hdec : bioDecode (bioFetchHalf 2 sh (0x0e68#32 &&& ~~~1#32))
          (bioFetchWord32 2 sh (0x0e68#32 &&& ~~~1#32)) =
          some ⟨⟨.ADD .x29 .x0 .x13⟩, 2, .x0, .x13, true, true, some .x29⟩ := by
        rw [hf, bioDecode_rvc _ _ rfl]
        rfl
      rw [stepCore_eq_clean_of_wellFormed 2 c3 sh e3 hnt hnp hdec (by decide)]
      dsimp only
      rw [stepCoreCleanOp_cmv_deviceWrite 2 c3 sh e3 .x29 .x13 2 (by decide) rfl (by decide)]
      simp +zetaDelta only [BioRegs.get]
      rfl
    exact .step e0 hs0 (.step e1 hs1 (.step e2 hs2 (bioCoreSteps_single hs3)))

/-- **Token Ring Edge 3 (`C2 pushes g_new[0] -> x19` at `0x0ea4` and `sets bit 9 = 512` at
`0x0ea8..0x0eae`).** -/
theorem c2_4core_safegcd_push_g0_set_bit9 (c : BioCoreState) (sh : BioSharedState)
    (e0 e1 e2 : BioCoreEnv)
    (hload : bioImageLoaded x25519_4core_c2 (sh.imems.get 2))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hw3 : (sh.fifos.get 3).writable = true) :
    let shP := { sh with fifos := sh.fifos.set 3 ((sh.fifos.get 3).push c.regs.X13) }
    let cS := { c with pc := 0x0ea8#32 }
    let shS := { shP with eventBits := shP.eventBits ||| 512#24 }
    let cS' := { cS with pc := 0x0eae#32, regs := { cS.regs with X13 := 512#32 } }
    (c.pc = 0x0ea4#32 → stepCore 2 c sh e0 = ({ c with pc := 0x0ea6#32 }, shP, .stepped)) ∧
    BioCoreSteps 2 2 cS shP cS' shS := by
  have hw937 := bioImageLoaded_readWord_of_getWord hload 937 0xcaa289b6#32 (by decide)
  have hw938 := bioImageLoaded_readWord_of_getWord hload 938 0x20000693#32 (by decide)
  have hw939 := bioImageLoaded_readWord_of_getWord hload 939 0xcca68e36#32 (by decide)
  have hp : c.pc = 0x0ea4#32 →
      stepCore 2 c sh e0 =
        ({ c with pc := 0x0ea6#32 },
         { sh with fifos := sh.fifos.set 3 ((sh.fifos.get 3).push c.regs.X13) }, .stepped) := by
    intro hpc
    have hf := bioFetchHalf_of_word0 2 sh (0x0ea4#32 &&& ~~~1#32) 937#10 _ (by decide) rfl rfl hw937
    have hdec : bioDecode (bioFetchHalf 2 sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 2 sh (c.pc &&& ~~~1#32)) =
        some ⟨⟨.ADD .x19 .x0 .x13⟩, 2, .x0, .x13, true, true, some .x19⟩ := by
      rw [hpc, hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 2 c sh e0 hnt hnp hdec (by decide)]
    dsimp only
    refine Eq.trans (stepCoreCleanOp_cmv_pushFifo_ok 2 c sh e0 3 .x13 2 (by decide) hw3)
      (by simp [hpc, BioRegs.get])
  let shP := { sh with fifos := sh.fifos.set 3 ((sh.fifos.get 3).push c.regs.X13) }
  let cS := { c with pc := 0x0ea8#32 }
  let cS1 := { cS with pc := 0x0eac#32, regs := { cS.regs with X13 := 512#32 } }
  have hs1 : stepCore 2 cS shP e1 = (cS1, shP, .stepped) := by
    have hf :=
      bioFetchHalf_of_word0 2 shP (0x0ea8#32 &&& ~~~1#32) 938#10 _ (by decide) rfl rfl hw938
    have fw :=
      bioFetchWord32_of_aligned_word 2 shP (0x0ea8#32 &&& ~~~1#32) 938#10 _ (by decide) rfl rfl rfl
      hw938
    have hdec : bioDecode (bioFetchHalf 2 shP (0x0ea8#32 &&& ~~~1#32)) (bioFetchWord32 2 shP
      (0x0ea8#32 &&& ~~~1#32)) =
        some ⟨⟨.ADDI .x13 .x0 (.int64 512)⟩, 4, .x0, .x0, true, false, some .x13⟩ := by
      rw [hf, fw]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 2 cS shP e1 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_li_dev 2 cS shP e1 .x13 512 4 (by decide) rfl]
    simp +zetaDelta only [BioRegs.set]
    rfl
  have hs2 : stepCore 2 cS1 shP e2 =
      ({ cS1 with pc := 0x0eae#32 }, { shP with eventBits :=
        shP.eventBits ||| 512#24 }, .stepped) := by
    have hf :=
      bioFetchHalf_of_word0 2 shP (0x0eac#32 &&& ~~~1#32) 939#10 _ (by decide) rfl rfl hw939
    have hdec : bioDecode (bioFetchHalf 2 shP (0x0eac#32 &&& ~~~1#32))
        (bioFetchWord32 2 shP (0x0eac#32 &&& ~~~1#32)) =
        some ⟨⟨.ADD .x28 .x0 .x13⟩, 2, .x0, .x13, true, true, some .x28⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 2 cS1 shP e2 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_deviceWrite 2 cS1 shP e2 .x28 .x13 2 (by decide) rfl (by decide)]
    simp +zetaDelta only [BioRegs.get]
    rfl
  exact ⟨hp, .step e1 hs1 (bioCoreSteps_single hs2)⟩

/-- **Token Ring Edge 4 (`C0 waits/clears bit 9 = 512`, pops `g_new[0] <- x19`, `sets bit 7 =
128`).** -/
theorem c0_4core_safegcd_ring_pop_set_bit7 (c : BioCoreState) (sh : BioSharedState)
    (e0 e1 e2 e3 e4 e5 e6 : BioCoreEnv)
    (hload : bioImageLoaded x25519_4core_c0 (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0e88#32)
    (hset9 : (512#32 &&& sh.aggregatedEvents) ≠ 0#32)
    (hr3 : (sh.fifos.get 3).readable = true) :
    let (g0, f3') := (sh.fifos.get 3).pop
    let sh' := { sh with
      fifos := sh.fifos.set 3 f3'
      eventBits := (sh.eventBits &&& ~~~512#24) ||| 128#24 }
    let c' := { c with pc := 0x0e9a#32, eventMask := 512#32,
                       regs := { c.regs with X12 := g0, X13 := 128#32 } }
    BioCoreSteps 0 7 c sh c' sh' := by
  have hw930 := bioImageLoaded_readWord_of_getWord hload 930 0x20000693#32 (by decide)
  have hw931 := bioImageLoaded_readWord_of_getWord hload 931 0x867a8db6#32 (by decide)
  have hw932 := bioImageLoaded_readWord_of_getWord hload 932 0x864e8eb6#32 (by decide)
  have hw933 := bioImageLoaded_readWord_of_getWord hload 933 0x08000693#32 (by decide)
  have hw934 := bioImageLoaded_readWord_of_getWord hload 934 0xb7e98e36#32 (by decide)
  let c1 := { c with pc := 0x0e8c#32, regs := { c.regs with X13 := 512#32 } }
  let c2 := { c1 with pc := 0x0e8e#32, eventMask := 512#32 }
  let c3 := { c2 with pc := 0x0e90#32, regs := { c2.regs with X12 := sh.aggregatedEvents } }
  let shClr := { sh with eventBits := sh.eventBits &&& ~~~512#24 }
  let c4 := { c3 with pc := 0x0e92#32 }
  let shPop := { shClr with fifos := shClr.fifos.set 3 (sh.fifos.get 3).pop.2 }
  let c5 := { c4 with pc := 0x0e94#32, regs := { c4.regs with X12 := (sh.fifos.get 3).pop.1 } }
  let c6 := { c5 with pc := 0x0e98#32, regs := { c5.regs with X13 := 128#32 } }
  let shSet := { shPop with eventBits := shPop.eventBits ||| 128#24 }
  let c7 := { c6 with pc := 0x0e9a#32 }
  have hs0 : stepCore 0 c sh e0 = (c1, sh, .stepped) := by
    have hf := bioFetchHalf_of_word0 0 sh (0x0e88#32 &&& ~~~1#32) 930#10 _ (by decide) rfl rfl hw930
    have fw :=
      bioFetchWord32_of_aligned_word 0 sh (0x0e88#32 &&& ~~~1#32) 930#10 _ (by decide) rfl rfl rfl
      hw930
    have hdec : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32)) (bioFetchWord32 0 sh (c.pc &&&
      ~~~1#32)) =
        some ⟨⟨.ADDI .x13 .x0 (.int64 512)⟩, 4, .x0, .x0, true, false, some .x13⟩ := by
      rw [hpc, hf, fw]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 0 c sh e0 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_li_dev 0 c sh e0 .x13 512 4 (by decide) rfl]
    simp [c1, hpc, BioRegs.set]
  have hs1 : stepCore 0 c1 sh e1 = (c2, sh, .stepped) := by
    have hf := bioFetchHalf_of_word0 0 sh (0x0e8c#32 &&& ~~~1#32) 931#10 _ (by decide) rfl rfl hw931
    have hdec : bioDecode (bioFetchHalf 0 sh (0x0e8c#32 &&& ~~~1#32))
        (bioFetchWord32 0 sh (0x0e8c#32 &&& ~~~1#32)) =
        some ⟨⟨.ADD .x27 .x0 .x13⟩, 2, .x0, .x13, true, true, some .x27⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 0 c1 sh e1 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_deviceWrite 0 c1 sh e1 .x27 .x13 2 (by decide) rfl (by decide)]
    simp +zetaDelta only [BioRegs.get]
    rfl
  have hs2 : stepCore 0 c2 sh e2 = (c3, sh, .stepped) := by
    have hf := bioFetchHalf_of_word2 0 sh (0x0e8e#32 &&& ~~~1#32) 931#10 _ (by decide) rfl rfl hw931
    have hdec : bioDecode (bioFetchHalf 0 sh (0x0e8e#32 &&& ~~~1#32))
        (bioFetchWord32 0 sh (0x0e8e#32 &&& ~~~1#32)) =
        some ⟨⟨.ADD .x12 .x0 .x30⟩, 2, .x0, .x30, true, true, some .x12⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 0 c2 sh e2 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_eventWait_ok 0 c2 sh e2 .x12 2 (by decide) (by decide) (Or.inr hset9)]
    simp +zetaDelta only [BioRegs.set]
    rfl
  have hs3 : stepCore 0 c3 sh e3 = (c4, shClr, .stepped) := by
    have hf := bioFetchHalf_of_word0 0 sh (0x0e90#32 &&& ~~~1#32) 932#10 _ (by decide) rfl rfl hw932
    have hdec : bioDecode (bioFetchHalf 0 sh (0x0e90#32 &&& ~~~1#32))
        (bioFetchWord32 0 sh (0x0e90#32 &&& ~~~1#32)) =
        some ⟨⟨.ADD .x29 .x0 .x13⟩, 2, .x0, .x13, true, true, some .x29⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 0 c3 sh e3 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_deviceWrite 0 c3 sh e3 .x29 .x13 2 (by decide) rfl (by decide)]
    simp +zetaDelta only [BioRegs.get]
    rfl
  have hs4 : stepCore 0 c4 shClr e4 = (c5, shPop, .stepped) := by
    have hf :=
      bioFetchHalf_of_word2 0 shClr (0x0e92#32 &&& ~~~1#32) 932#10 _ (by decide) rfl rfl hw932
    have hdec : bioDecode (bioFetchHalf 0 shClr (0x0e92#32 &&& ~~~1#32))
        (bioFetchWord32 0 shClr (0x0e92#32 &&& ~~~1#32)) =
        some ⟨⟨.ADD .x12 .x0 .x19⟩, 2, .x0, .x19, true, true, some .x12⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 0 c4 shClr e4 hnt hnp hdec (by decide)]
    dsimp only
    exact (stepCoreCleanOp_cmv_popFifo_ok 0 c4 shClr e4 3 .x12 2 (by decide) (by decide) hr3).trans
      (by
      simp +zetaDelta only [BioRegs.set]
      rfl)
  have hs5 : stepCore 0 c5 shPop e5 = (c6, shPop, .stepped) := by
    have hf :=
      bioFetchHalf_of_word0 0 shPop (0x0e94#32 &&& ~~~1#32) 933#10 _ (by decide) rfl rfl hw933
    have fw :=
      bioFetchWord32_of_aligned_word 0 shPop (0x0e94#32 &&& ~~~1#32) 933#10 _ (by decide) rfl rfl
      rfl hw933
    have hdec : bioDecode (bioFetchHalf 0 shPop (0x0e94#32 &&& ~~~1#32)) (bioFetchWord32 0 shPop
      (0x0e94#32 &&& ~~~1#32)) =
        some ⟨⟨.ADDI .x13 .x0 (.int64 128)⟩, 4, .x0, .x0, true, false, some .x13⟩ := by
      rw [hf, fw]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 0 c5 shPop e5 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_li_dev 0 c5 shPop e5 .x13 128 4 (by decide) rfl]
    simp +zetaDelta only [BioRegs.set]
    rfl
  have hs6 : stepCore 0 c6 shPop e6 = (c7, shSet, .stepped) := by
    have hf :=
      bioFetchHalf_of_word0 0 shPop (0x0e98#32 &&& ~~~1#32) 934#10 _ (by decide) rfl rfl hw934
    have hdec : bioDecode (bioFetchHalf 0 shPop (0x0e98#32 &&& ~~~1#32))
        (bioFetchWord32 0 shPop (0x0e98#32 &&& ~~~1#32)) =
        some ⟨⟨.ADD .x28 .x0 .x13⟩, 2, .x0, .x13, true, true, some .x28⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 0 c6 shPop e6 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_deviceWrite 0 c6 shPop e6 .x28 .x13 2 (by decide) rfl (by decide)]
    simp +zetaDelta only [BioRegs.get]
    rfl
  exact .step e0 hs0 (.step e1 hs1 (.step e2 hs2 (.step e3 hs3
    (.step e4 hs4 (.step e5 hs5 (bioCoreSteps_single hs6))))))

/-- **Token Ring Edge 5 (`C1 waits & clears bit 7 = 128` at `0x0ea0..0x0eaa`).** -/
theorem c1_4core_safegcd_wait_clr_bit7 (c : BioCoreState) (sh : BioSharedState)
    (e0 e1 e2 e3 : BioCoreEnv)
    (hload : bioImageLoaded x25519_4core_c1 (sh.imems.get 1))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0ea0#32) :
    let c2 := { c with pc := 0x0ea6#32, regs := { c.regs with X13 := 128#32 }, eventMask := 128#32 }
    let c' := { c2 with pc := 0x0eaa#32, regs := { c2.regs with X14 := sh.aggregatedEvents } }
    let sh' := { sh with eventBits := sh.eventBits &&& ~~~128#24 }
    BioCoreSteps 1 2 c sh c2 sh ∧
    ((128#32 &&& sh.aggregatedEvents) = 0#32 → stepCore 1 c2 sh e2 = (c2, sh, .blocked .event)) ∧
    ((128#32 &&& sh.aggregatedEvents) ≠ 0#32 → BioCoreSteps 1 4 c sh c' sh') := by
  have hw936 := bioImageLoaded_readWord_of_getWord hload 936 0x08000693#32 (by decide)
  have hw937 := bioImageLoaded_readWord_of_getWord hload 937 0x877a8db6#32 (by decide)
  have hw938 := bioImageLoaded_readWord_of_getWord hload 938 0x00018eb6#32 (by decide)
  let c1 := { c with pc := 0x0ea4#32, regs := { c.regs with X13 := 128#32 } }
  let c2 := { c1 with pc := 0x0ea6#32, eventMask := 128#32 }
  have hs0 : stepCore 1 c sh e0 = (c1, sh, .stepped) := by
    have hf := bioFetchHalf_of_word0 1 sh (0x0ea0#32 &&& ~~~1#32) 936#10 _ (by decide) rfl rfl hw936
    have fw :=
      bioFetchWord32_of_aligned_word 1 sh (0x0ea0#32 &&& ~~~1#32) 936#10 _ (by decide) rfl rfl rfl
      hw936
    have hdec : bioDecode (bioFetchHalf 1 sh (c.pc &&& ~~~1#32)) (bioFetchWord32 1 sh (c.pc &&&
      ~~~1#32)) =
        some ⟨⟨.ADDI .x13 .x0 (.int64 128)⟩, 4, .x0, .x0, true, false, some .x13⟩ := by
      rw [hpc, hf, fw]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 1 c sh e0 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_li_dev 1 c sh e0 .x13 128 4 (by decide) rfl]
    simp [c1, hpc, BioRegs.set]
  have hs1 : stepCore 1 c1 sh e1 = (c2, sh, .stepped) := by
    have hf := bioFetchHalf_of_word0 1 sh (0x0ea4#32 &&& ~~~1#32) 937#10 _ (by decide) rfl rfl hw937
    have hdec : bioDecode (bioFetchHalf 1 sh (0x0ea4#32 &&& ~~~1#32))
        (bioFetchWord32 1 sh (0x0ea4#32 &&& ~~~1#32)) =
        some ⟨⟨.ADD .x27 .x0 .x13⟩, 2, .x0, .x13, true, true, some .x27⟩ := by
      rw [hf, bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 1 c1 sh e1 hnt hnp hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_deviceWrite 1 c1 sh e1 .x27 .x13 2 (by decide) rfl (by decide)]
    simp +zetaDelta only [BioRegs.get]
    rfl
  have hdec2 : bioDecode (bioFetchHalf 1 sh (0x0ea6#32 &&& ~~~1#32))
      (bioFetchWord32 1 sh (0x0ea6#32 &&& ~~~1#32)) =
      some ⟨⟨.ADD .x14 .x0 .x30⟩, 2, .x0, .x30, true, true, some .x14⟩ := by
    rw [bioFetchHalf_of_word2 1 sh (0x0ea6#32 &&& ~~~1#32) 937#10 _ (by decide) rfl rfl hw937,
        bioDecode_rvc _ _ rfl]
    rfl
  refine ⟨.step e0 hs0 (bioCoreSteps_single hs1), fun h0 => ?_, fun hnz => ?_⟩
  · rw [stepCore_eq_clean_of_wellFormed 1 c2 sh e2 hnt hnp hdec2 (by decide)]
    dsimp only
    rw [stepCoreCleanOp_cmv_eventWait_block 1 c2 sh e2 .x14 2 (by
      dsimp only [c2]
      decide) h0]
  · have hs2 : stepCore 1 c2 sh e2 =
        ({ c2 with pc := 0x0ea8#32, regs := { c2.regs with X14 := sh.aggregatedEvents } },
         sh, .stepped) := by
      rw [stepCore_eq_clean_of_wellFormed 1 c2 sh e2 hnt hnp hdec2 (by decide)]
      dsimp only
      rw [stepCoreCleanOp_cmv_eventWait_ok 1 c2 sh e2 .x14 2 (by decide) (by decide) (Or.inr hnz)]
      simp +zetaDelta only [BioRegs.set]
      rfl
    let c3 := { c2 with pc := 0x0ea8#32, regs := { c2.regs with X14 := sh.aggregatedEvents } }
    have hs3 : stepCore 1 c3 sh e3 =
        ({ c3 with pc := 0x0eaa#32 }, { sh with eventBits :=
          sh.eventBits &&& ~~~128#24 }, .stepped) := by
      have hf :=
        bioFetchHalf_of_word0 1 sh (0x0ea8#32 &&& ~~~1#32) 938#10 _ (by decide) rfl rfl hw938
      have hdec : bioDecode (bioFetchHalf 1 sh (0x0ea8#32 &&& ~~~1#32))
          (bioFetchWord32 1 sh (0x0ea8#32 &&& ~~~1#32)) =
          some ⟨⟨.ADD .x29 .x0 .x13⟩, 2, .x0, .x13, true, true, some .x29⟩ := by
        rw [hf, bioDecode_rvc _ _ rfl]
        rfl
      rw [stepCore_eq_clean_of_wellFormed 1 c3 sh e3 hnt hnp hdec (by decide)]
      dsimp only
      rw [stepCoreCleanOp_cmv_deviceWrite 1 c3 sh e3 .x29 .x13 2 (by decide) rfl (by decide)]
      simp +zetaDelta only [BioRegs.get]
      rfl
    exact .step e0 hs0 (.step e1 hs1 (.step e2 hs2 (bioCoreSteps_single hs3)))

end

/-! ## 5. Core 0 `divsteps_n` 2×2 Matmul (`0x0bc4..0x0bf0`) via `KrakenBridgeScratch` + Halt/Parks
-/

private def c0_4core_matmul_hws : List (BitVec 16) :=
  [34611#16, 934#16, 435#16, 596#16, 33331#16, 950#16, 1459#16, 612#16, 38670#16, 37422#16,
   33203#16, 951#16, 33587#16, 612#16, 34227#16, 935#16, 33459#16, 596#16, 37646#16, 37550#16,
   33850#16, 33938#16]

private def c0_4core_matmul_img : ByteArray :=
  bioHalfwordsToBytes c0_4core_matmul_hws

private theorem c0_4core_matmul_img_eq :
    bioHalfwordsToBytes (bioImageSliceHws x25519_4core_c0 0x0bc4 0x0bf0) = c0_4core_matmul_img :=
  congrArg bioHalfwordsToBytes
    (show bioImageSliceHws x25519_4core_c0 0x0bc4 0x0bf0 = c0_4core_matmul_hws from rfl)

private theorem c0_4core_matmul_pure :
    BioImagePureRv32eScratch c0_4core_matmul_img 0x0bc4#32 :=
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

/-- **Core 0 `divsteps_n` 2×2 Matrix Composition (`0x0bc4..0x0bf0`) via `KrakenBridgeScratch`
(ZERO Kraken in signature!):**
Verifies all 14 linked instructions of `x25519_4core_c0` at `0x0bc4..0x0bf0`, reading **BOTH**
`x26` (`u1 = core.gpioMask`) and `x27` (`v1 = core.eventMask`) alongside `(q1, r1)` and `(u2, v2,
q2, r2)`,
producing the exact 2×2 SafeGCD matrix product `DivstepMat.mul` modulo `2^32`! -/
theorem c0_4core_divsteps_n_matmul (c : BioCoreState) (sh : BioSharedState)
    (u1 v1 q1 r1 u2 v2 q2 r2 : BitVec 32)
    (hload : bioImageLoaded x25519_4core_c0 (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0bc4#32)
    (hu1 : c.gpioMask = u1) (hv1 : c.eventMask = v1)
    (hq1 : c.regs.X5 = q1) (hr1 : c.regs.X6 = r1)
    (hu2 : c.regs.X13 = u2) (hv2 : c.regs.X8 = v2)
    (hq2 : c.regs.X15 = q2) (hr2 : c.regs.X9 = r2) :
    ∃ n c' sh',
      (∀ envs : List BioCoreEnv, envs.length = n → bioCoreRunEnvs 0 c sh envs = (c', sh')) ∧
      BioCoreSteps 0 n c sh c' sh' ∧
      c'.pc = 0x0bf0#32 ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.regs.X8 = u2 * u1 + v2 * q1 ∧
      c'.regs.X9 = u2 * v1 + v2 * r1 ∧
      c'.regs.X5 = r2 * q1 + q2 * u1 ∧
      c'.regs.X6 = r2 * r1 + q2 * v1 ∧
      c'.gpioMask = u1 ∧ c'.eventMask = v1 ∧
      PureComputeSharedFrame 0 sh sh' := by
  have hcode : bioCodeMatchesImage 0 sh c0_4core_matmul_img 0x0bc4#32 :=
    c0_4core_matmul_img_eq ▸
      bioCodeMatchesImage_of_bioImageLoaded_fast 0 x25519_4core_c0 sh 0x0bc4 0x0bf0 hload
        rfl rfl (by omega) (by decide) (by omega)
  let mk (rf : Kraken.RISCV.RegFile 32) (pc : Nat) : Kraken.RISCV.MachineState 32 :=
    ⟨{ regs := rf, dmem := ∅, csrs := {} }, Int64.ofNat pc⟩
  have hrel0 : BioKrakenRelScratch 0 c0_4core_matmul_img 0x0bc4#32 c sh
      (mk c.toScratchRegFile 0x0bc4) :=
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
        Eventually (Kraken.RISCV.byteStep1 .rv32imc c0_4core_matmul_img 0x0bc4#32)
          (fun ks => ks.pc = Int64.ofNat 0x0bf0 ∧ ks = mk rf14 0x0bf0) (mk rf0 0x0bc4) ∧
        rf14.get .x8 = u2 * u1 + v2 * q1 ∧ rf14.get .x9 = u2 * v1 + v2 * r1 ∧
        rf14.get .x5 = r2 * q1 + q2 * u1 ∧ rf14.get .x6 = r2 * r1 + q2 * v1 ∧
        rf14.get .x26 = u1 ∧ rf14.get .x27 = v1 := by
    intro rf0 h_u1 h_v1 h_q1 h_r1 h_u2 h_v2 h_q2 h_r2
    have s0 := kraken_mul32_step c0_4core_matmul_img 0x0bc4#32 0x0bc4 rf0 .x14 .x13 .x26 u2 u1
      h_u2 h_u1 (by decide) rfl (by decide) (by decide) rfl
    generalize hrf1 : rf0.set .x14 (u2 * u1) = rf1 at s0
    have h1_x14 : rf1.get .x14 = u2 * u1 := by
      rw [← hrf1]
      simp
    have h1_v2  : rf1.get .x8  = v2 := by
      rw [← hrf1]
      simp [h_v2]
    have h1_q1  : rf1.get .x5  = q1 := by
      rw [← hrf1]
      simp [h_q1]
    have h1_u2  : rf1.get .x13 = u2 := by
      rw [← hrf1]
      simp [h_u2]
    have h1_v1  : rf1.get .x27 = v1 := by
      rw [← hrf1]
      simp [h_v1]
    have h1_r1  : rf1.get .x6  = r1 := by
      rw [← hrf1]
      simp [h_r1]
    have h1_q2  : rf1.get .x15 = q2 := by
      rw [← hrf1]
      simp [h_q2]
    have h1_r2  : rf1.get .x9  = r2 := by
      rw [← hrf1]
      simp [h_r2]
    have h1_u1  : rf1.get .x26 = u1 := by
      rw [← hrf1]
      simp [h_u1]
    have s1 := kraken_mul32_step c0_4core_matmul_img 0x0bc4#32 0x0bc8 rf1 .x3 .x8 .x5 v2 q1
      h1_v2 h1_q1 (by decide) rfl (by decide) (by decide) rfl
    generalize hrf2 : rf1.set .x3 (v2 * q1) = rf2 at s1
    have h2_x3  : rf2.get .x3  = v2 * q1 := by
      rw [← hrf2]
      simp
    have h2_x14 : rf2.get .x14 = u2 * u1 := by
      rw [← hrf2]
      simp [h1_x14]
    have h2_u2  : rf2.get .x13 = u2 := by
      rw [← hrf2]
      simp [h1_u2]
    have h2_v1  : rf2.get .x27 = v1 := by
      rw [← hrf2]
      simp [h1_v1]
    have h2_v2  : rf2.get .x8  = v2 := by
      rw [← hrf2]
      simp [h1_v2]
    have h2_r1  : rf2.get .x6  = r1 := by
      rw [← hrf2]
      simp [h1_r1]
    have h2_q2  : rf2.get .x15 = q2 := by
      rw [← hrf2]
      simp [h1_q2]
    have h2_r2  : rf2.get .x9  = r2 := by
      rw [← hrf2]
      simp [h1_r2]
    have h2_u1  : rf2.get .x26 = u1 := by
      rw [← hrf2]
      simp [h1_u1]
    have h2_q1  : rf2.get .x5  = q1 := by
      rw [← hrf2]
      simp [h1_q1]
    have s2 := kraken_mul32_step c0_4core_matmul_img 0x0bc4#32 0x0bcc rf2 .x4 .x13 .x27 u2 v1
      h2_u2 h2_v1 (by decide) rfl (by decide) (by decide) rfl
    generalize hrf3 : rf2.set .x4 (u2 * v1) = rf3 at s2
    have h3_x4  : rf3.get .x4  = u2 * v1 := by
      rw [← hrf3]
      simp
    have h3_x14 : rf3.get .x14 = u2 * u1 := by
      rw [← hrf3]
      simp [h2_x14]
    have h3_x3  : rf3.get .x3  = v2 * q1 := by
      rw [← hrf3]
      simp [h2_x3]
    have h3_v2  : rf3.get .x8  = v2 := by
      rw [← hrf3]
      simp [h2_v2]
    have h3_r1  : rf3.get .x6  = r1 := by
      rw [← hrf3]
      simp [h2_r1]
    have h3_q2  : rf3.get .x15 = q2 := by
      rw [← hrf3]
      simp [h2_q2]
    have h3_v1  : rf3.get .x27 = v1 := by
      rw [← hrf3]
      simp [h2_v1]
    have h3_r2  : rf3.get .x9  = r2 := by
      rw [← hrf3]
      simp [h2_r2]
    have h3_u1  : rf3.get .x26 = u1 := by
      rw [← hrf3]
      simp [h2_u1]
    have h3_q1  : rf3.get .x5  = q1 := by
      rw [← hrf3]
      simp [h2_q1]
    have s3 := kraken_mul32_step c0_4core_matmul_img 0x0bc4#32 0x0bd0 rf3 .x11 .x8 .x6 v2 r1
      h3_v2 h3_r1 (by decide) rfl (by decide) (by decide) rfl
    generalize hrf4 : rf3.set .x11 (v2 * r1) = rf4 at s3
    have h4_x11 : rf4.get .x11 = v2 * r1 := by
      rw [← hrf4]
      simp
    have h4_x14 : rf4.get .x14 = u2 * u1 := by
      rw [← hrf4]
      simp [h3_x14]
    have h4_x3  : rf4.get .x3  = v2 * q1 := by
      rw [← hrf4]
      simp [h3_x3]
    have h4_x4  : rf4.get .x4  = u2 * v1 := by
      rw [← hrf4]
      simp [h3_x4]
    have h4_q2  : rf4.get .x15 = q2 := by
      rw [← hrf4]
      simp [h3_q2]
    have h4_v1  : rf4.get .x27 = v1 := by
      rw [← hrf4]
      simp [h3_v1]
    have h4_r2  : rf4.get .x9  = r2 := by
      rw [← hrf4]
      simp [h3_r2]
    have h4_r1  : rf4.get .x6  = r1 := by
      rw [← hrf4]
      simp [h3_r1]
    have h4_u1  : rf4.get .x26 = u1 := by
      rw [← hrf4]
      simp [h3_u1]
    have h4_q1  : rf4.get .x5  = q1 := by
      rw [← hrf4]
      simp [h3_q1]
    have s4 := kraken_add16_step c0_4core_matmul_img 0x0bc4#32 0x0bd4 rf4 .x14 .x14 .x3 _ _
      h4_x14 h4_x3 (by decide) rfl (by decide) (by decide) rfl
    generalize hrf5 : rf4.set .x14 (u2 * u1 + v2 * q1) = rf5 at s4
    have h5_x14 : rf5.get .x14 = u2 * u1 + v2 * q1 := by
      rw [← hrf5]
      simp
    have h5_x4  : rf5.get .x4  = u2 * v1 := by
      rw [← hrf5]
      simp [h4_x4]
    have h5_x11 : rf5.get .x11 = v2 * r1 := by
      rw [← hrf5]
      simp [h4_x11]
    have h5_q2  : rf5.get .x15 = q2 := by
      rw [← hrf5]
      simp [h4_q2]
    have h5_v1  : rf5.get .x27 = v1 := by
      rw [← hrf5]
      simp [h4_v1]
    have h5_r2  : rf5.get .x9  = r2 := by
      rw [← hrf5]
      simp [h4_r2]
    have h5_r1  : rf5.get .x6  = r1 := by
      rw [← hrf5]
      simp [h4_r1]
    have h5_u1  : rf5.get .x26 = u1 := by
      rw [← hrf5]
      simp [h4_u1]
    have h5_q1  : rf5.get .x5  = q1 := by
      rw [← hrf5]
      simp [h4_q1]
    have s5 := kraken_add16_step c0_4core_matmul_img 0x0bc4#32 0x0bd6 rf5 .x4 .x4 .x11 _ _
      h5_x4 h5_x11 (by decide) rfl (by decide) (by decide) rfl
    generalize hrf6 : rf5.set .x4 (u2 * v1 + v2 * r1) = rf6 at s5
    have h6_x4  : rf6.get .x4  = u2 * v1 + v2 * r1 := by
      rw [← hrf6]
      simp
    have h6_x14 : rf6.get .x14 = u2 * u1 + v2 * q1 := by
      rw [← hrf6]
      simp [h5_x14]
    have h6_q2  : rf6.get .x15 = q2 := by
      rw [← hrf6]
      simp [h5_q2]
    have h6_v1  : rf6.get .x27 = v1 := by
      rw [← hrf6]
      simp [h5_v1]
    have h6_r2  : rf6.get .x9  = r2 := by
      rw [← hrf6]
      simp [h5_r2]
    have h6_r1  : rf6.get .x6  = r1 := by
      rw [← hrf6]
      simp [h5_r1]
    have h6_u1  : rf6.get .x26 = u1 := by
      rw [← hrf6]
      simp [h5_u1]
    have h6_q1  : rf6.get .x5  = q1 := by
      rw [← hrf6]
      simp [h5_q1]
    have s6 := kraken_mul32_step c0_4core_matmul_img 0x0bc4#32 0x0bd8 rf6 .x3 .x15 .x27 q2 v1
      h6_q2 h6_v1 (by decide) rfl (by decide) (by decide) rfl
    generalize hrf7 : rf6.set .x3 (q2 * v1) = rf7 at s6
    have h7_x3  : rf7.get .x3  = q2 * v1 := by
      rw [← hrf7]
      simp
    have h7_r2  : rf7.get .x9  = r2 := by
      rw [← hrf7]
      simp [h6_r2]
    have h7_r1  : rf7.get .x6  = r1 := by
      rw [← hrf7]
      simp [h6_r1]
    have h7_q2  : rf7.get .x15 = q2 := by
      rw [← hrf7]
      simp [h6_q2]
    have h7_u1  : rf7.get .x26 = u1 := by
      rw [← hrf7]
      simp [h6_u1]
    have h7_q1  : rf7.get .x5  = q1 := by
      rw [← hrf7]
      simp [h6_q1]
    have h7_x14 : rf7.get .x14 = u2 * u1 + v2 * q1 := by
      rw [← hrf7]
      simp [h6_x14]
    have h7_x4  : rf7.get .x4  = u2 * v1 + v2 * r1 := by
      rw [← hrf7]
      simp [h6_x4]
    have h7_v1  : rf7.get .x27 = v1 := by
      rw [← hrf7]
      simp [h6_v1]
    have s7 := kraken_mul32_step c0_4core_matmul_img 0x0bc4#32 0x0bdc rf7 .x6 .x9 .x6 r2 r1
      h7_r2 h7_r1 (by decide) rfl (by decide) (by decide) rfl
    generalize hrf8 : rf7.set .x6 (r2 * r1) = rf8 at s7
    have h8_x6  : rf8.get .x6  = r2 * r1 := by
      rw [← hrf8]
      simp
    have h8_x3  : rf8.get .x3  = q2 * v1 := by
      rw [← hrf8]
      simp [h7_x3]
    have h8_q2  : rf8.get .x15 = q2 := by
      rw [← hrf8]
      simp [h7_q2]
    have h8_u1  : rf8.get .x26 = u1 := by
      rw [← hrf8]
      simp [h7_u1]
    have h8_r2  : rf8.get .x9  = r2 := by
      rw [← hrf8]
      simp [h7_r2]
    have h8_q1  : rf8.get .x5  = q1 := by
      rw [← hrf8]
      simp [h7_q1]
    have h8_x14 : rf8.get .x14 = u2 * u1 + v2 * q1 := by
      rw [← hrf8]
      simp [h7_x14]
    have h8_x4  : rf8.get .x4  = u2 * v1 + v2 * r1 := by
      rw [← hrf8]
      simp [h7_x4]
    have h8_v1  : rf8.get .x27 = v1 := by
      rw [← hrf8]
      simp [h7_v1]
    have s8 := kraken_mul32_step c0_4core_matmul_img 0x0bc4#32 0x0be0 rf8 .x11 .x15 .x26 q2 u1
      h8_q2 h8_u1 (by decide) rfl (by decide) (by decide) rfl
    generalize hrf9 : rf8.set .x11 (q2 * u1) = rf9 at s8
    have h9_x11 : rf9.get .x11 = q2 * u1 := by
      rw [← hrf9]
      simp
    have h9_r2  : rf9.get .x9  = r2 := by
      rw [← hrf9]
      simp [h8_r2]
    have h9_q1  : rf9.get .x5  = q1 := by
      rw [← hrf9]
      simp [h8_q1]
    have h9_x6  : rf9.get .x6  = r2 * r1 := by
      rw [← hrf9]
      simp [h8_x6]
    have h9_x3  : rf9.get .x3  = q2 * v1 := by
      rw [← hrf9]
      simp [h8_x3]
    have h9_x14 : rf9.get .x14 = u2 * u1 + v2 * q1 := by
      rw [← hrf9]
      simp [h8_x14]
    have h9_x4  : rf9.get .x4  = u2 * v1 + v2 * r1 := by
      rw [← hrf9]
      simp [h8_x4]
    have h9_u1  : rf9.get .x26 = u1 := by
      rw [← hrf9]
      simp [h8_u1]
    have h9_v1  : rf9.get .x27 = v1 := by
      rw [← hrf9]
      simp [h8_v1]
    have s9 := kraken_mul32_step c0_4core_matmul_img 0x0bc4#32 0x0be4 rf9 .x5 .x9 .x5 r2 q1
      h9_r2 h9_q1 (by decide) rfl (by decide) (by decide) rfl
    generalize hrf10 : rf9.set .x5 (r2 * q1) = rf10 at s9
    have h10_x5  : rf10.get .x5  = r2 * q1 := by
      rw [← hrf10]
      simp
    have h10_x11 : rf10.get .x11 = q2 * u1 := by
      rw [← hrf10]
      simp [h9_x11]
    have h10_x6  : rf10.get .x6  = r2 * r1 := by
      rw [← hrf10]
      simp [h9_x6]
    have h10_x3  : rf10.get .x3  = q2 * v1 := by
      rw [← hrf10]
      simp [h9_x3]
    have h10_x14 : rf10.get .x14 = u2 * u1 + v2 * q1 := by
      rw [← hrf10]
      simp [h9_x14]
    have h10_x4  : rf10.get .x4  = u2 * v1 + v2 * r1 := by
      rw [← hrf10]
      simp [h9_x4]
    have h10_u1  : rf10.get .x26 = u1 := by
      rw [← hrf10]
      simp [h9_u1]
    have h10_v1  : rf10.get .x27 = v1 := by
      rw [← hrf10]
      simp [h9_v1]
    have s10 := kraken_add16_step c0_4core_matmul_img 0x0bc4#32 0x0be8 rf10 .x6 .x6 .x3 _ _
      h10_x6 h10_x3 (by decide) rfl (by decide) (by decide) rfl
    generalize hrf11 : rf10.set .x6 (r2 * r1 + q2 * v1) = rf11 at s10
    have h11_x6  : rf11.get .x6  = r2 * r1 + q2 * v1 := by
      rw [← hrf11]
      simp
    have h11_x5  : rf11.get .x5  = r2 * q1 := by
      rw [← hrf11]
      simp [h10_x5]
    have h11_x11 : rf11.get .x11 = q2 * u1 := by
      rw [← hrf11]
      simp [h10_x11]
    have h11_x14 : rf11.get .x14 = u2 * u1 + v2 * q1 := by
      rw [← hrf11]
      simp [h10_x14]
    have h11_x4  : rf11.get .x4  = u2 * v1 + v2 * r1 := by
      rw [← hrf11]
      simp [h10_x4]
    have h11_u1  : rf11.get .x26 = u1 := by
      rw [← hrf11]
      simp [h10_u1]
    have h11_v1  : rf11.get .x27 = v1 := by
      rw [← hrf11]
      simp [h10_v1]
    have s11 := kraken_add16_step c0_4core_matmul_img 0x0bc4#32 0x0bea rf11 .x5 .x5 .x11 _ _
      h11_x5 h11_x11 (by decide) rfl (by decide) (by decide) rfl
    generalize hrf12 : rf11.set .x5 (r2 * q1 + q2 * u1) = rf12 at s11
    have h12_x5  : rf12.get .x5  = r2 * q1 + q2 * u1 := by
      rw [← hrf12]
      simp
    have h12_x6  : rf12.get .x6  = r2 * r1 + q2 * v1 := by
      rw [← hrf12]
      simp [h11_x6]
    have h12_x14 : rf12.get .x14 = u2 * u1 + v2 * q1 := by
      rw [← hrf12]
      simp [h11_x14]
    have h12_x4  : rf12.get .x4  = u2 * v1 + v2 * r1 := by
      rw [← hrf12]
      simp [h11_x4]
    have h12_u1  : rf12.get .x26 = u1 := by
      rw [← hrf12]
      simp [h11_u1]
    have h12_v1  : rf12.get .x27 = v1 := by
      rw [← hrf12]
      simp [h11_v1]
    have s12 := kraken_add16_step c0_4core_matmul_img 0x0bc4#32 0x0bec rf12 .x8 .x0 .x14 0#32 _
      rfl h12_x14 (by decide) rfl (by decide) (by decide) rfl
    generalize hrf13 : rf12.set .x8 (0#32 + (u2 * u1 + v2 * q1)) = rf13 at s12
    have h13_x8  : rf13.get .x8  = u2 * u1 + v2 * q1 := by
      rw [← hrf13]
      simp
    have h13_x4  : rf13.get .x4  = u2 * v1 + v2 * r1 := by
      rw [← hrf13]
      simp [h12_x4]
    have h13_x5  : rf13.get .x5  = r2 * q1 + q2 * u1 := by
      rw [← hrf13]
      simp [h12_x5]
    have h13_x6  : rf13.get .x6  = r2 * r1 + q2 * v1 := by
      rw [← hrf13]
      simp [h12_x6]
    have h13_u1  : rf13.get .x26 = u1 := by
      rw [← hrf13]
      simp [h12_u1]
    have h13_v1  : rf13.get .x27 = v1 := by
      rw [← hrf13]
      simp [h12_v1]
    have s13 := kraken_add16_step c0_4core_matmul_img 0x0bc4#32 0x0bee rf13 .x9 .x0 .x4 0#32 _
      rfl h13_x4 (by decide) rfl (by decide) (by decide) rfl
    generalize hrf14 : rf13.set .x9 (0#32 + (u2 * v1 + v2 * r1)) = rf14 at s13
    refine ⟨rf14,
      .step _ _ s0 fun _ h => h ▸ .step _ _ s1 fun _ h => h ▸ .step _ _ s2 fun _ h => h ▸
      .step _ _ s3 fun _ h => h ▸ .step _ _ s4 fun _ h => h ▸ .step _ _ s5 fun _ h => h ▸
      .step _ _ s6 fun _ h => h ▸ .step _ _ s7 fun _ h => h ▸ .step _ _ s8 fun _ h => h ▸
      .step _ _ s9 fun _ h => h ▸ .step _ _ s10 fun _ h => h ▸ .step _ _ s11 fun _ h => h ▸
      .step _ _ s12 fun _ h => h ▸ .step _ _ s13 fun _ h => h ▸ .done _ ⟨rfl, rfl⟩,
      by
        rw [← hrf14]
        simp [h13_x8],
      by
        rw [← hrf14]
        simp,
      by
        rw [← hrf14]
        simp [h13_x5],
      by
        rw [← hrf14]
        simp [h13_x6],
      by
        rw [← hrf14]
        simp [h13_u1],
      by
        rw [← hrf14]
        simp [h13_v1]⟩
  obtain ⟨rf14, hev, hx8, hx9, hx5, hx6, hx26, hx27⟩ :=
    run c.toScratchRegFile h0_u1 h0_v1 h0_q1 h0_r1 h0_u2 h0_v2 h0_q2 h0_r2
  obtain ⟨n, c', sh', ks', hrun, hsteps, hrel', _, rfl, _, _,
    hfif, hgp, hevb, hfev, hflt, hirq, him⟩ :=
    bioCore_runs_of_kraken_scratch_eventually_anyEnv hrel0 c0_4core_matmul_pure hev
  have hpc' : c'.pc = 0x0bf0#32 := by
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

/-- **Core 0 Halt Trap (`0x0f26`) & Cores 1/2/3 Permanent Park Loops (`0x0ed8`, `0x0ef6`,
`0x0f5c`).** -/
theorem x25519_4core_halt_and_park_loops (c0 c1 c2 c3 : BioCoreState) (sh : BioSharedState)
    (e0 e1 e2 e3 : BioCoreEnv) (hload : Core4ImemsLoaded sh.imems)
    (ht0 : c0.trapped = false) (hp0 : c0.pendingWb = none) (hpc0 : c0.pc = 0x0f26#32)
    (ht1 : c1.trapped = false) (hp1 : c1.pendingWb = none) (hpc1 : c1.pc = 0x0ed8#32)
    (ht2 : c2.trapped = false) (hp2 : c2.pendingWb = none) (hpc2 : c2.pc = 0x0ef6#32)
    (ht3 : c3.trapped = false) (hp3 : c3.pendingWb = none) (hpc3 : c3.pc = 0x0f5c#32) :
    stepCore 0 c0 sh e0 = ({ c0 with trapped := true }, sh, .trapped) ∧
    stepCore 1 c1 sh e1 = (c1, sh, .stepped) ∧
    stepCore 2 c2 sh e2 = (c2, sh, .stepped) ∧
    stepCore 3 c3 sh e3 = (c3, sh, .stepped) := by
  have hw0 := bioImageLoaded_readWord_of_getWord hload.1 969 0x000089b6#32 (by decide)
  have hw1 := bioImageLoaded_readWord_of_getWord hload.2.1 950 0x0001a001#32 (by decide)
  have hw2a := bioImageLoaded_readWord_of_getWord hload.2.2.1 957 0x006ffe03#32 (by decide)
  have hw2b := bioImageLoaded_readWord_of_getWord hload.2.2.1 958 0x00010000#32 (by decide)
  have hw3 := bioImageLoaded_readWord_of_getWord hload.2.2.2 983 0x0001a001#32 (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact stepCore_halt_trap 0 c0 sh e0 ht0 hp0 (by
      rw [hpc0]
      exact bioFetchHalf_of_word2 0 sh (0x0f26#32 &&& ~~~1#32) 969#10 _ (by decide) rfl rfl hw0)
  · have hdec : bioDecode (bioFetchHalf 1 sh (c1.pc &&& ~~~1#32)) (bioFetchWord32 1 sh (c1.pc &&&
    ~~~1#32)) =
        some ⟨⟨.JAL .x0 (.int64 0)⟩, 2, .x0, .x0, false, false, none⟩ := by
      rw [hpc1, bioFetchHalf_of_word0 1 sh (0x0ed8#32 &&& ~~~1#32) 950#10 _ (by decide) rfl rfl hw1,
          bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 1 c1 sh e1 ht1 hp1 hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_jal_x0]
    cases c1
    simp_all
  · have hdec : bioDecode (bioFetchHalf 2 sh (c2.pc &&& ~~~1#32)) (bioFetchWord32 2 sh (c2.pc &&&
    ~~~1#32)) =
        some ⟨⟨.JAL .x0 (.int64 0)⟩, 4, .x0, .x0, false, false, none⟩ := by
      rw [hpc2, bioFetchHalf_of_word2 2 sh (0x0ef6#32 &&& ~~~1#32) 957#10 _ (by decide) rfl rfl
        hw2a,
          bioFetchWord32_of_split_words 2 sh (0x0ef6#32 &&& ~~~1#32) 957#10 958#10 _ _
            (by decide) (by decide) rfl rfl rfl rfl hw2a hw2b]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 2 c2 sh e2 ht2 hp2 hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_jal_x0]
    cases c2
    simp_all
  · have hdec : bioDecode (bioFetchHalf 3 sh (c3.pc &&& ~~~1#32)) (bioFetchWord32 3 sh (c3.pc &&&
    ~~~1#32)) =
        some ⟨⟨.JAL .x0 (.int64 0)⟩, 2, .x0, .x0, false, false, none⟩ := by
      rw [hpc3, bioFetchHalf_of_word0 3 sh (0x0f5c#32 &&& ~~~1#32) 983#10 _ (by decide) rfl rfl hw3,
          bioDecode_rvc _ _ rfl]
      rfl
    rw [stepCore_eq_clean_of_wellFormed 3 c3 sh e3 ht3 hp3 hdec (by decide)]
    dsimp only
    rw [stepCoreCleanOp_jal_x0]
    cases c3
    simp_all

/-! ## 6. Quartz 1,202-FF `qPicoRv32` Hardware Lifts (All 4 Cores) & Per-Core Uniform-PC CT -/

theorem qPicoRv32_exec_x25519_4core_c0_start (q0 : PicoRv32State) (core0 : BioCoreState)
    (sh0 : BioSharedState) (rstInp : PicoRv32In) (envs : Nat → BioCoreEnv)
    (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys) (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0Dec : FetchNoQuantaRd q0.core.dec) (hrst : rstInp.resetn = 0#1)
    (hload : bioImageLoaded x25519_4core_c0 (sh0.imems.get 0)) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    let cRst := BioCoreState.reset core0
    let cFinal : BioCoreState := { cRst with pc := 0x0c90#32, regs := { cRst.regs with X2 :=
      0x1000#32 } }
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ 2 ∧ stepEnvs.length = 2 ∧ StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
      bioCoreSteps 0 cRst sh0 stepEnvs = (cFinal, sh0) ∧
      runPicoCoreStream 0 qRst sh0 envs readys t0 (1 + K) = (q', sh0) ∧
      CoreBoundaryRel 0 q' cFinal sh0 :=
  qPicoRv32_exec_start_trampoline 0 x25519_4core_c0 q0 core0 sh0 rstInp envs readys t0
    0x48d0006f#32 3212 0x0c90#32 hlive hregs0 hnqr0Dec hrst hload (by decide) (by decide)
    ⟨_, rfl, by decide, rfl, rfl⟩ ⟨by decide, by decide⟩
    (LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.noQuantaRdAt_of_local_word 0 sh0 2
      0x874246f2#32 (by omega)
      (bioImageLoaded_readWord_of_getWord hload 2 0x874246f2#32 (by decide))
      (by decide) (by decide)) rfl

theorem qPicoRv32_exec_x25519_4core_c1_start (q0 : PicoRv32State) (core0 : BioCoreState)
    (sh0 : BioSharedState) (rstInp : PicoRv32In) (envs : Nat → BioCoreEnv)
    (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys) (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0Dec : FetchNoQuantaRd q0.core.dec) (hrst : rstInp.resetn = 0#1)
    (hload : bioImageLoaded x25519_4core_c1 (sh0.imems.get 1)) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    let cRst := BioCoreState.reset core0
    let cFinal : BioCoreState := { cRst with pc := 0x0c48#32, regs := { cRst.regs with X2 :=
      0x1000#32 } }
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ 2 ∧ stepEnvs.length = 2 ∧ StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
      bioCoreSteps 1 cRst sh0 stepEnvs = (cFinal, sh0) ∧
      runPicoCoreStream 1 qRst sh0 envs readys t0 (1 + K) = (q', sh0) ∧
      CoreBoundaryRel 1 q' cFinal sh0 :=
  qPicoRv32_exec_start_trampoline 1 x25519_4core_c1 q0 core0 sh0 rstInp envs readys t0
    0x4450006f#32 3140 0x0c48#32 hlive hregs0 hnqr0Dec hrst hload (by decide) (by decide)
    ⟨_, rfl, by decide, rfl, rfl⟩ ⟨by decide, by decide⟩
    (LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.noQuantaRdAt_of_local_word 1 sh0 2
      0x883a4e58#32 (by omega)
      (bioImageLoaded_readWord_of_getWord hload 2 0x883a4e58#32 (by decide))
      (by decide) (by decide)) rfl

theorem qPicoRv32_exec_x25519_4core_c2_start (q0 : PicoRv32State) (core0 : BioCoreState)
    (sh0 : BioSharedState) (rstInp : PicoRv32In) (envs : Nat → BioCoreEnv)
    (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys) (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0Dec : FetchNoQuantaRd q0.core.dec) (hrst : rstInp.resetn = 0#1)
    (hload : bioImageLoaded x25519_4core_c2 (sh0.imems.get 2)) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    let cRst := BioCoreState.reset core0
    let cFinal : BioCoreState := { cRst with pc := 0x0d58#32, regs := { cRst.regs with X2 :=
      0x1000#32 } }
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ 2 ∧ stepEnvs.length = 2 ∧ StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
      bioCoreSteps 2 cRst sh0 stepEnvs = (cFinal, sh0) ∧
      runPicoCoreStream 2 qRst sh0 envs readys t0 (1 + K) = (q', sh0) ∧
      CoreBoundaryRel 2 q' cFinal sh0 :=
  qPicoRv32_exec_start_trampoline 2 x25519_4core_c2 q0 core0 sh0 rstInp envs readys t0
    0x5550006f#32 3412 0x0d58#32 hlive hregs0 hnqr0Dec hrst hload (by decide) (by decide)
    ⟨_, rfl, by decide, rfl, rfl⟩ ⟨by decide, by decide⟩
    (LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.noQuantaRdAt_of_local_word 2 sh0 2
      0x874a89b2#32 (by omega)
      (bioImageLoaded_readWord_of_getWord hload 2 0x874a89b2#32 (by decide))
      (by decide) (by decide)) rfl

theorem qPicoRv32_exec_x25519_4core_c3_start (q0 : PicoRv32State) (core0 : BioCoreState)
    (sh0 : BioSharedState) (rstInp : PicoRv32In) (envs : Nat → BioCoreEnv)
    (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys) (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0Dec : FetchNoQuantaRd q0.core.dec) (hrst : rstInp.resetn = 0#1)
    (hload : bioImageLoaded x25519_4core_c3 (sh0.imems.get 3)) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    let cRst := BioCoreState.reset core0
    let cFinal : BioCoreState := { cRst with pc := 0x0e84#32, regs := { cRst.regs with X2 :=
      0x1000#32 } }
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ 2 ∧ stepEnvs.length = 2 ∧ StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
      bioCoreSteps 3 cRst sh0 stepEnvs = (cFinal, sh0) ∧
      runPicoCoreStream 3 qRst sh0 envs readys t0 (1 + K) = (q', sh0) ∧
      CoreBoundaryRel 3 q' cFinal sh0 :=
  qPicoRv32_exec_start_trampoline 3 x25519_4core_c3 q0 core0 sh0 rstInp envs readys t0
    0x6810006f#32 3712 0x0e84#32 hlive hregs0 hnqr0Dec hrst hload (by decide) (by decide)
    ⟨_, rfl, by decide, rfl, rfl⟩ ⟨by decide, by decide⟩
    (LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.noQuantaRdAt_of_local_word 3 sh0 2
      0x893646f2#32 (by omega)
      (bioImageLoaded_readWord_of_getWord hload 2 0x893646f2#32 (by decide))
      (by decide) (by decide)) rfl

/-- **Per-Core Uniform-PC CT for `x25519_4bio`:**
Core 3's packed barrier fire (`0x0f34, 0x0f38, 0x0f3c, 0x0f3e`) follows the exact 4-step
secret-independent PC schedule for ANY two packed iteration states `p₁, p₂ : BitVec 32`. -/
theorem c3_4core_packed_barrier_uniform_pc_ct (c1 c2 : BioCoreState) (sh : BioSharedState)
    (envs : Fin 4 → BioCoreEnv)
    (hload : bioImageLoaded x25519_4core_c3 (sh.imems.get 3))
    (ht1 : c1.trapped = false) (hp1 : c1.pendingWb = none) (hpc1 : c1.pc = 0x0f34#32)
    (ht2 : c2.trapped = false) (hp2 : c2.pendingWb = none) (hpc2 : c2.pc = 0x0f34#32) :
    let pcs : Fin 4 → BitVec 32 := fun i => match i.val with
      | 0 => 0x0f34#32 | 1 => 0x0f38#32 | 2 => 0x0f3c#32 | _ => 0x0f3e#32
    UniformPcCoreRun 3 4 pcs envs c1 sh ∧ UniformPcCoreRun 3 4 pcs envs c2 sh := by
  have hw973 := bioImageLoaded_readWord_of_getWord hload 973 0x00657613#32 (by decide)
  have hw974 := bioImageLoaded_readWord_of_getWord hload 974 0x07e54693#32 (by decide)
  have hw975 := bioImageLoaded_readWord_of_getWord hload 975 0x8e328eb6#32 (by decide)
  have mkRun : ∀ (c : BioCoreState), c.trapped = false → c.pendingWb = none → c.pc = 0x0f34#32 →
      UniformPcCoreRun 3 4 (fun i => match i.val with
        | 0 => 0x0f34#32 | 1 => 0x0f38#32 | 2 => 0x0f3c#32 | _ => 0x0f3e#32) envs c sh :=
    fun c ht hp hpc => by
      let p := c.regs.X10
      let bCur := p &&& 6#32
      let bPrev := p ^^^ 126#32
      let s1 := { c with pc := 0x0f38#32, regs := { c.regs with X12 := bCur } }
      let s2 := { s1 with pc := 0x0f3c#32, regs := { s1.regs with X13 := bPrev } }
      let s3 := { s2 with pc := 0x0f3e#32 }
      let s4 := { s2 with pc := 0x0f40#32 }
      let shClr := { sh with eventBits := sh.eventBits &&& ~~~(bPrev.extractLsb' 0 24) }
      let shSet := { shClr with eventBits := shClr.eventBits ||| bCur.extractLsb' 0 24 }
      have hs0 : stepCore 3 c sh (envs 0) = (s1, sh, .stepped) := by
        have hf :=
          bioFetchHalf_of_word0 3 sh (0x0f34#32 &&& ~~~1#32) 973#10 _ (by decide) rfl rfl hw973
        have fw :=
          bioFetchWord32_of_aligned_word 3 sh (0x0f34#32 &&& ~~~1#32) 973#10 _ (by decide) rfl rfl
          rfl hw973
        have hdec : bioDecode (bioFetchHalf 3 sh (c.pc &&& ~~~1#32)) (bioFetchWord32 3 sh (c.pc &&&
          ~~~1#32)) =
            some ⟨⟨.ANDI .x12 .x10 (.int64 6)⟩, 4, .x10, .x6, true, false, some .x12⟩ := by
          rw [hpc, hf, fw]
          rfl
        rw [stepCore_eq_clean_of_wellFormed 3 c sh (envs 0) ht hp hdec (by decide)]
        dsimp only
        rw [stepCoreCleanOp_andi_gpr 3 c sh (envs 0) .x12 .x10 6 4 (by decide) (by decide) (by
          decide)]
        simp [s1, bCur, p, hpc, BioRegs.set, BioRegs.get]
      have hs1 : stepCore 3 s1 sh (envs 1) = (s2, sh, .stepped) := by
        have hf :=
          bioFetchHalf_of_word0 3 sh (0x0f38#32 &&& ~~~1#32) 974#10 _ (by decide) rfl rfl hw974
        have fw :=
          bioFetchWord32_of_aligned_word 3 sh (0x0f38#32 &&& ~~~1#32) 974#10 _ (by decide) rfl rfl
          rfl hw974
        have hdec : bioDecode (bioFetchHalf 3 sh (0x0f38#32 &&& ~~~1#32)) (bioFetchWord32 3 sh
          (0x0f38#32 &&& ~~~1#32)) =
            some ⟨⟨.XORI .x13 .x10 (.int64 126)⟩, 4, .x10, .x30, true, false, some .x13⟩ := by
          rw [hf, fw]
          rfl
        rw [stepCore_eq_clean_of_wellFormed 3 s1 sh (envs 1) ht hp hdec (by decide)]
        dsimp only
        rw [stepCoreCleanOp_xori_gpr 3 s1 sh (envs 1) .x13 .x10 126 4 (by decide) (by decide) (by
          decide)]
        simp +zetaDelta only [BioRegs.set, BioRegs.get]
        rfl
      have hs2 : stepCore 3 s2 sh (envs 2) = (s3, shClr, .stepped) := by
        have hf :=
          bioFetchHalf_of_word0 3 sh (0x0f3c#32 &&& ~~~1#32) 975#10 _ (by decide) rfl rfl hw975
        have hdec : bioDecode (bioFetchHalf 3 sh (0x0f3c#32 &&& ~~~1#32))
            (bioFetchWord32 3 sh (0x0f3c#32 &&& ~~~1#32)) =
            some ⟨⟨.ADD .x29 .x0 .x13⟩, 2, .x0, .x13, true, true, some .x29⟩ := by
          rw [hf, bioDecode_rvc _ _ rfl]
          rfl
        rw [stepCore_eq_clean_of_wellFormed 3 s2 sh (envs 2) ht hp hdec (by decide)]
        dsimp only
        rw [stepCoreCleanOp_cmv_deviceWrite 3 s2 sh (envs 2) .x29 .x13 2 (by decide) rfl (by
          decide)]
        simp +zetaDelta only [BioRegs.get]
        rfl
      have hs3 : stepCore 3 s3 shClr (envs 3) = (s4, shSet, .stepped) := by
        have hf :=
          bioFetchHalf_of_word2 3 shClr (0x0f3e#32 &&& ~~~1#32) 975#10 _ (by decide) rfl rfl hw975
        have hdec : bioDecode (bioFetchHalf 3 shClr (0x0f3e#32 &&& ~~~1#32))
            (bioFetchWord32 3 shClr (0x0f3e#32 &&& ~~~1#32)) =
            some ⟨⟨.ADD .x28 .x0 .x12⟩, 2, .x0, .x12, true, true, some .x28⟩ := by
          rw [hf, bioDecode_rvc _ _ rfl]
          rfl
        rw [stepCore_eq_clean_of_wellFormed 3 s3 shClr (envs 3) ht hp hdec (by decide)]
        dsimp only
        rw [stepCoreCleanOp_cmv_deviceWrite 3 s3 shClr (envs 3) .x28 .x12 2 (by decide) rfl (by
          decide)]
        simp +zetaDelta only [BioRegs.get]
        rfl
      refine ⟨fun i => match i.val with | 0 => c | 1 => s1 | 2 => s2 | 3 => s3 | _ => s4,
              fun i => match i.val with | 0 | 1 | 2 => sh | 3 => shClr | _ => shSet,
              rfl, rfl, fun t => ?_⟩
      rcases t with ⟨v, hv⟩
      match v, hv with
      | 0, _ => exact ⟨hpc, hs0⟩
      | 1, _ => exact ⟨rfl, hs1⟩
      | 2, _ => exact ⟨rfl, hs2⟩
      | 3, _ => exact ⟨rfl, hs3⟩
  exact ⟨mkRun c1 ht1 hp1 hpc1, mkRun c2 ht2 hp2 hpc2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519Multi
